/*
Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only

mcsp_search.rs -- exhaustive minimum-size search for 4-input Boolean functions.

This program computes, for every Boolean function on n = 4 inputs, the minimum
size of a circuit under the frozen gate model, tracking two size notions
SEPARATELY:

  * FORMULA (tree) size -- minimum number of binary gates in a tree; no gate
    output may be reused (each gate reads each child exactly once).
  * DAG (circuit) size  -- minimum number of binary gates in a circuit; a gate
    output may fan out and be read by any number of later gates for free.

It also validates the n = 3 formula table, certifies three named targets
(0x377a, 0x6996, 0x29D6) and characterises the first formula/DAG divergence
window.  It exits non-zero on any validation mismatch.

FROZEN MODEL
  Truth table = 2^n bits, bit r = output on assignment r, r the little-endian
  index of the n-bit input (n = 4 -> u16, n = 3 -> u8).
  Gates: the ten non-degenerate binary Boolean functions
      {a&b, a&!b, !a&b, !a&!b, a|b, a|!b, !a|b, !a|!b, a^b, a^!b},
  with free constants 0/1, free NOT, and unrestricted fan-out.
  Canonicalisation: t and t^mask are the same function up to a global NOT, so
  the canonical representative is min(t, t^mask); mask = 0xFFFF (n = 4) or
  0xFF (n = 3).
  Size units: binary gates counted.  The published Knuth-Saarinen-Seidler
  tables label the ten leaf functions (0, 1, +-x0..+-x3) as size 1, so their
  size-k bucket is this program's (k-1)-gate bucket.  Both labelings are
  printed.

ALGORITHMS
  Formula size: size-class Dijkstra.  L_s holds the canonical tables of exact
  formula size s (s = 0 = free leaves).  Pair L_i x L_j with i+j = k over the
  ten ops (five representatives suffice up to canonicalisation), keep first
  discovery.  Pairing disjoint size classes is what makes this a TREE size:
  the two children never share a gate.

  DAG size: available-set search (the "sharing" search).  A state is the
  sorted set of canonical tables available so far, starting from the five
  leaves {0, x0, x1, x2, x3} (with free NOT this is ten functions).  One step
  adds one gate: a pair of available wires plus one op, canonicalising the new
  wire, and deduplicating states.  Depth <= 4 is fully materialised.  The set
  DAG<=5 is the union of fifth-gate outputs over all depth <= 4 states.  The
  set DAG<=6 is the union of sixth-gate outputs over all depth-5 states; those
  ~1.4e7 states are deduplicated by a 128-bit state hash in an open-addressing
  table and swept on the fly, never materialised.

  Every count is exact for this finite model: the searches are exhaustive.
  All functions have formula size <= 7 gates in this model, and DAG <= formula,
  so DAG <= 7 everywhere; the size-7 DAG bucket is therefore
  65536 - |DAG<=6|.

EPISTEMIC SCOPE
  Finite-n counts, custom gate sets and LUT mappings prove ONLY exact fixed-n
  upper bounds (exhibiting a netlist) or exact fixed-n lower bounds (exhaustive
  search / SAT UNSAT).  They are NEVER an asymptotic MCSP lower bound and say
  nothing about P vs NP.  The asymptotic side is carried by the cited
  obligations in final_solution/magnification/obligations.md.

Build:
  rustup run stable-x86_64-pc-windows-gnu rustc -O search/mcsp_search.rs -o mcsp_search.exe
Run (writes witness_gates.txt into the current directory):
  .\mcsp_search.exe
*/

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::time::Instant;

const MASK: u16 = 0xFFFF;
const TABLES: usize = 1 << 16;

// Published leaf-labelled formula counts (size 1 = leaves).  n = 4, n = 3.
const EXPECT4: [usize; 8] = [10, 60, 456, 2474, 10624, 24184, 24640, 3088];
const EXPECT3: [usize; 5] = [8, 30, 114, 80, 24];

// Published DAG (circuit) counts, leaf-labelled.
const EXP_DAG4_CUM: usize = 13624; // DAG <= 4 gates == formula <= 4 gates
const EXP_DAG5_CUM: usize = 37808; // DAG <= 5 gates == formula <= 5 gates
const EXP_DAG6_NEW: usize = 25008; // exactly 6 gates
const EXP_DAG7_NEW: usize = 2720;  // exactly 7 gates

const OPS: [u8; 5] = [0, 1, 2, 3, 8]; // one representative per complementary pair
const OP_NAMES: [&str; 10] = [
    "AND", "GT", "LT", "NOR", "OR", "GE", "LE", "NAND", "XOR", "XNOR",
];

// ---------------------------------------------------------------------------
// Frozen-model helpers (n = 4)
// ---------------------------------------------------------------------------

fn var_table(i: usize) -> u16 {
    let mut t = 0u16;
    for r in 0..16u16 {
        if (r >> i) & 1 == 1 {
            t |= 1u16 << r;
        }
    }
    t
}

fn canon(t: u16) -> u16 {
    t.min(t ^ MASK)
}

fn is_var_rep(r: u16) -> bool {
    (0..4).any(|i| canon(var_table(i)) == r)
}

// op 0..=3: AND; 4..=7: OR; 8..=9: XOR.  Two polarity bits select which
// inputs are negated first (see the module header).
fn pols(op: u8) -> (bool, bool) {
    match op {
        0..=3 => ((op & 2) != 0, (op & 1) != 0),
        4..=7 => (((op - 4) & 2) != 0, ((op - 4) & 1) != 0),
        8 | 9 => (false, op == 9),
        _ => unreachable!("op index out of range"),
    }
}

fn eval_op(op: u8, a: u16, b: u16) -> u16 {
    let (pa, pb) = pols(op);
    let x = if pa { a ^ MASK } else { a };
    let y = if pb { b ^ MASK } else { b };
    match op {
        0..=3 => x & y,
        4..=7 => x | y,
        _ => x ^ y,
    }
}

// Same inputs, negated output: (0,7) (1,6) (2,5) (3,4) (8,9).
fn comp_op(op: u8) -> u8 {
    match op {
        0 => 7,
        1 => 6,
        2 => 5,
        3 => 4,
        4 => 3,
        5 => 2,
        6 => 1,
        7 => 0,
        8 => 9,
        9 => 8,
        _ => unreachable!("op index out of range"),
    }
}

// Insert cp into a sorted prefix of length len, returning the new length.
fn insert_sorted(dst: &mut [u16], len: usize, cp: u16) -> usize {
    let mut l = len;
    while l > 0 && dst[l - 1] > cp {
        dst[l] = dst[l - 1];
        l -= 1;
    }
    dst[l] = cp;
    len + 1
}

// 128-bit state hash (deterministic; collisions are negligible at this scale).
fn hash_state(s: &[u16]) -> u128 {
    let mut h1 = 0xcbf29ce484222325u64;
    let mut h2 = 0x9e3779b97f4a7c15u64;
    for &x in s {
        h1 ^= x as u64;
        h1 = h1.wrapping_mul(0x100000001b3);
        h2 ^= (x as u64).wrapping_add(h1);
        h2 = h2.rotate_left(31).wrapping_mul(0xbf58476d1ce4e5b9);
    }
    ((h1 as u128) << 64) | h2 as u128
}

// ---------------------------------------------------------------------------
// n = 3 formula oracle (u8 tables)
// ---------------------------------------------------------------------------

fn canon8(t: u8) -> u8 {
    t.min(t ^ 0xFF)
}

fn var8(i: usize) -> u8 {
    let mut t = 0u8;
    for r in 0..8usize {
        if (r >> i) & 1 == 1 {
            t |= 1u8 << r;
        }
    }
    t
}

fn eval8(op: u8, a: u8, b: u8) -> u8 {
    let (pa, pb) = pols(op);
    let x = if pa { a ^ 0xFF } else { a };
    let y = if pb { b ^ 0xFF } else { b };
    match op {
        0..=3 => x & y,
        4..=7 => x | y,
        _ => x ^ y,
    }
}

fn formula_counts3() -> Vec<usize> {
    let mut dist = vec![255u8; 256];
    let l0: Vec<u8> = {
        let mut v = vec![canon8(0)];
        for i in 0..3 {
            v.push(canon8(var8(i)));
        }
        v.sort_unstable();
        v.dedup();
        v
    };
    for &c in &l0 {
        dist[c as usize] = 0;
        dist[(c ^ 0xFF) as usize] = 0;
    }
    let mut levels = vec![l0];
    let mut k = 0usize;
    loop {
        let mut newset = HashSet::new();
        for i in 0..=k {
            let left = &levels[i];
            let right = &levels[k - i];
            for &a in left {
                for &b in right {
                    for &op in &OPS {
                        let cc = canon8(eval8(op, a, b));
                        if dist[cc as usize] == 255 {
                            newset.insert(cc);
                        }
                    }
                }
            }
        }
        if newset.is_empty() {
            break;
        }
        let mut nv: Vec<u8> = newset.into_iter().collect();
        nv.sort_unstable();
        for &cc in &nv {
            dist[cc as usize] = (k + 1) as u8;
            dist[(cc ^ 0xFF) as usize] = (k + 1) as u8;
        }
        levels.push(nv);
        k += 1;
    }
    let mut counts = vec![0usize; levels.len()];
    for &d in &dist {
        if d != 255 {
            counts[d as usize] += 1;
        }
    }
    counts
}

// ---------------------------------------------------------------------------
// n = 4 formula oracle (u16 tables), with construction parents
// ---------------------------------------------------------------------------

struct Oracle4 {
    dist: Vec<u8>,
    parent: Vec<(u16, u16, u8)>,
}

fn formula_oracle4() -> Oracle4 {
    let mut dist = vec![255u8; TABLES];
    let mut parent = vec![(0u16, 0u16, 0u8); TABLES];

    let l0: Vec<u16> = {
        let mut v = vec![canon(0)];
        for i in 0..4 {
            v.push(canon(var_table(i)));
        }
        v.sort_unstable();
        v.dedup();
        v
    };
    for &c in &l0 {
        dist[c as usize] = 0;
        dist[(c ^ MASK) as usize] = 0;
    }
    let mut levels: Vec<Vec<u16>> = vec![l0];
    let mut k = 0usize;
    loop {
        let mut newmap: HashMap<u16, (u16, u16, u8)> = HashMap::new();
        for i in 0..=k {
            let left = &levels[i];
            let right = &levels[k - i];
            for &a in left {
                for &b in right {
                    for &op in &OPS {
                        let cc = canon(eval_op(op, a, b));
                        if dist[cc as usize] == 255 {
                            newmap.entry(cc).or_insert((a, b, op));
                        }
                    }
                }
            }
        }
        if newmap.is_empty() {
            break;
        }
        let mut nv: Vec<u16> = newmap.keys().copied().collect();
        nv.sort_unstable();
        for &cc in &nv {
            dist[cc as usize] = (k + 1) as u8;
            dist[(cc ^ MASK) as usize] = (k + 1) as u8;
            parent[cc as usize] = newmap[&cc];
        }
        levels.push(nv);
        k += 1;
    }
    Oracle4 { dist, parent }
}

// Rebuild a formula (tree) for canonical table t as a gate list.
fn build_formula(t: u16, oracle: &Oracle4, gates: &mut Vec<Gate>) -> u16 {
    let d = oracle.dist[t as usize];
    if d == 0 {
        return t;
    }
    let (a, b, op) = oracle.parent[t as usize];
    let ra = build_formula(a, oracle, gates);
    let rb = build_formula(b, oracle, gates);
    let c = eval_op(op, ra, rb);
    let cp = canon(c);
    let gop = if c == cp { op } else { comp_op(op) };
    gates.push(Gate { op: gop, a: ra, b: rb });
    cp
}

// ---------------------------------------------------------------------------
// DAG available-set search
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Default)]
struct Gate {
    op: u8,
    a: u16, // canonical rep of input 1
    b: u16, // canonical rep of input 2
}

#[derive(Clone, Copy)]
struct Node {
    state: [u16; 11], // sorted canonical available reps
    len: u8,
    parent: u32, // index into the node vector, u32::MAX for the root
    gate: Gate,  // the gate that added this node's newest rep
}

// Open-addressing set of 128-bit state hashes.
struct U128Set {
    keys: Vec<u128>,
    used: Vec<u64>,
    mask: usize,
    len: usize,
}

impl U128Set {
    fn new(bits: usize) -> Self {
        let cap = 1usize << bits;
        U128Set {
            keys: vec![0u128; cap],
            used: vec![0u64; cap / 64],
            mask: cap - 1,
            len: 0,
        }
    }

    fn insert(&mut self, h: u128) -> bool {
        if (self.len + 1) * 10 > (self.mask + 1) * 7 {
            self.grow();
        }
        self.insert_no_grow(h)
    }

    fn insert_no_grow(&mut self, h: u128) -> bool {
        let mut idx = (h as usize) & self.mask;
        loop {
            let w = idx >> 6;
            let b = 1u64 << (idx & 63);
            if self.used[w] & b == 0 {
                self.used[w] |= b;
                self.keys[idx] = h;
                self.len += 1;
                return true;
            }
            if self.keys[idx] == h {
                return false;
            }
            idx = (idx + 1) & self.mask;
        }
    }

    fn grow(&mut self) {
        let old_keys = std::mem::take(&mut self.keys);
        let old_used = std::mem::take(&mut self.used);
        let newcap = (self.mask + 1) * 2;
        self.keys = vec![0u128; newcap];
        self.used = vec![0u64; newcap / 64];
        self.mask = newcap - 1;
        let saved = self.len;
        for (i, &k) in old_keys.iter().enumerate() {
            if old_used[i >> 6] & (1u64 << (i & 63)) != 0 {
                self.insert_no_grow(k);
            }
        }
        self.len = saved;
    }
}

struct Bfs4 {
    nodes: Vec<Node>,
    depth_start: [usize; 5],
    earliest: Vec<u8>,
    first_node: Vec<u32>,
}

fn bfs4() -> Bfs4 {
    let start: Vec<u16> = {
        let mut v = vec![canon(0)];
        for i in 0..4 {
            v.push(canon(var_table(i)));
        }
        v.sort_unstable();
        v.dedup();
        v
    };
    let mut nodes: Vec<Node> = Vec::new();
    let mut root = Node {
        state: [0u16; 11],
        len: start.len() as u8,
        parent: u32::MAX,
        gate: Gate::default(),
    };
    root.state[..start.len()].copy_from_slice(&start);
    nodes.push(root);

    let mut seen: HashSet<u128> = HashSet::new();
    seen.insert(hash_state(&start));

    let mut earliest = vec![255u8; TABLES];
    let mut first_node = vec![u32::MAX; TABLES];
    for &r in &start {
        earliest[r as usize] = 0;
        earliest[(r ^ MASK) as usize] = 0;
        first_node[r as usize] = 0;
    }

    let mut depth_start = [0usize; 5];
    let mut cur_start = 0usize;
    let mut cur_end = 1usize;
    for d in 0..4u8 {
        depth_start[d as usize] = cur_start;
        for idx in cur_start..cur_end {
            let node = nodes[idx];
            let len = node.len as usize;
            let mut cur = [0u16; 11];
            cur[..len].copy_from_slice(&node.state[..len]);
            for i in 0..len {
                for j in (i + 1)..len {
                    for &op in &OPS {
                        let c = eval_op(op, cur[i], cur[j]);
                        let cp = canon(c);
                        if cur[..len].contains(&cp) {
                            continue; // redundant: output already available
                        }
                        let mut ns = [0u16; 11];
                        ns[..len].copy_from_slice(&cur[..len]);
                        let nlen = insert_sorted(&mut ns, len, cp);
                        let h = hash_state(&ns[..nlen]);
                        if seen.insert(h) {
                            let gop = if c == cp { op } else { comp_op(op) };
                            let ni = nodes.len() as u32;
                            nodes.push(Node {
                                state: ns,
                                len: nlen as u8,
                                parent: idx as u32,
                                gate: Gate { op: gop, a: cur[i], b: cur[j] },
                            });
                            if earliest[cp as usize] == 255 {
                                earliest[cp as usize] = d + 1;
                                earliest[(cp ^ MASK) as usize] = d + 1;
                            }
                            if first_node[cp as usize] == u32::MAX {
                                first_node[cp as usize] = ni;
                            }
                        }
                    }
                }
            }
        }
        cur_start = cur_end;
        cur_end = nodes.len();
    }
    depth_start[4] = cur_start;
    Bfs4 { nodes, depth_start, earliest, first_node }
}

struct Sweep5 {
    e5: Vec<u8>,
    w5_node: Vec<u32>,
    w5_gate: Vec<Gate>,
}

fn sweep5(nodes: &[Node], earliest: &[u8]) -> Sweep5 {
    let mut e5 = earliest.to_vec();
    let mut w5_node = vec![u32::MAX; TABLES];
    let mut w5_gate = vec![Gate::default(); TABLES];
    for (idx, node) in nodes.iter().enumerate() {
        let len = node.len as usize;
        let s = &node.state[..len];
        for i in 0..len {
            for j in (i + 1)..len {
                for &op in &OPS {
                    let c = eval_op(op, s[i], s[j]);
                    let cp = canon(c);
                    if e5[cp as usize] > 5 {
                        e5[cp as usize] = 5;
                        e5[(cp ^ MASK) as usize] = 5;
                        let gop = if c == cp { op } else { comp_op(op) };
                        w5_node[cp as usize] = idx as u32;
                        w5_gate[cp as usize] = Gate { op: gop, a: s[i], b: s[j] };
                    }
                }
            }
        }
    }
    Sweep5 { e5, w5_node, w5_gate }
}

struct Sweep6 {
    seen6: Vec<bool>,
    w6_parent: Vec<u32>,
    w6_g5: Vec<Gate>,
    w6_g6: Vec<Gate>,
    states5: u64,
}

fn sweep6(nodes: &[Node], depth_start: &[usize; 5], e5: &[u8]) -> Sweep6 {
    let mut set = U128Set::new(25);
    let mut seen6 = vec![false; TABLES];
    let mut w6_parent = vec![u32::MAX; TABLES];
    let mut w6_g5 = vec![Gate::default(); TABLES];
    let mut w6_g6 = vec![Gate::default(); TABLES];

    for idx in depth_start[4]..nodes.len() {
        let node = nodes[idx];
        let len = node.len as usize; // 9 at depth 4
        let mut cur = [0u16; 11];
        cur[..len].copy_from_slice(&node.state[..len]);
        for i in 0..len {
            for j in (i + 1)..len {
                for &op5 in &OPS {
                    let c5 = eval_op(op5, cur[i], cur[j]);
                    let cp5 = canon(c5);
                    if cur[..len].contains(&cp5) {
                        continue;
                    }
                    let mut s5 = [0u16; 11];
                    s5[..len].copy_from_slice(&cur[..len]);
                    let _ = insert_sorted(&mut s5, len, cp5); // len + 1 == 10
                    if !set.insert(hash_state(&s5[..10])) {
                        continue;
                    }
                    let g5 = Gate {
                        op: if c5 == cp5 { op5 } else { comp_op(op5) },
                        a: cur[i],
                        b: cur[j],
                    };
                    for i2 in 0..10 {
                        let a2 = s5[i2];
                        for j2 in (i2 + 1)..10 {
                            let b2 = s5[j2];
                            for &op6 in &OPS {
                                let c6 = eval_op(op6, a2, b2);
                                let cp6 = canon(c6);
                                if seen6[cp6 as usize] {
                                    continue;
                                }
                                seen6[cp6 as usize] = true;
                                seen6[(cp6 ^ MASK) as usize] = true;
                                if e5[cp6 as usize] > 5 {
                                    let g6 = Gate {
                                        op: if c6 == cp6 { op6 } else { comp_op(op6) },
                                        a: a2,
                                        b: b2,
                                    };
                                    w6_parent[cp6 as usize] = idx as u32;
                                    w6_g5[cp6 as usize] = g5;
                                    w6_g6[cp6 as usize] = g6;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Sweep6 { seen6, w6_parent, w6_g5, w6_g6, states5: set.len as u64 }
}

// ---------------------------------------------------------------------------
// Witness evaluation / formatting
// ---------------------------------------------------------------------------

fn chain_gates(nodes: &[Node], mut idx: u32) -> Vec<Gate> {
    let mut g = Vec::new();
    while nodes[idx as usize].parent != u32::MAX {
        g.push(nodes[idx as usize].gate);
        idx = nodes[idx as usize].parent;
    }
    g.reverse();
    g
}

fn depth_of(r: u16, reps: &[u16], depths: &[usize]) -> usize {
    if r == 0 || is_var_rep(r) {
        return 0;
    }
    reps.iter()
        .enumerate()
        .filter(|(_, &v)| v == r)
        .map(|(m, _)| depths[m])
        .min()
        .unwrap_or_else(|| panic!("input 0x{:04x} is neither a leaf nor an earlier gate", r))
}

// Returns (output, depth, per-gate output reps).
fn eval_gates(gates: &[Gate]) -> (u16, usize, Vec<u16>) {
    let mut reps: Vec<u16> = Vec::new();
    let mut depths: Vec<usize> = Vec::new();
    for g in gates {
        let v = eval_op(g.op, g.a, g.b);
        let d = 1 + depth_of(g.a, &reps, &depths).max(depth_of(g.b, &reps, &depths));
        reps.push(v);
        depths.push(d);
    }
    let out = *reps.last().unwrap_or(&0);
    let dep = *depths.last().unwrap_or(&0);
    (out, dep, reps)
}

fn lit_name(r: u16, neg: bool, reps: &[u16]) -> String {
    let table = if neg { r ^ MASK } else { r };
    if table == 0 {
        return "0".to_string();
    }
    if table == MASK {
        return "1".to_string();
    }
    for i in 0..4 {
        if var_table(i) == table {
            return format!("x{}", i);
        }
    }
    for i in 0..4 {
        if (var_table(i) ^ MASK) == table {
            return format!("~x{}", i);
        }
    }
    for (m, &v) in reps.iter().enumerate() {
        if v == r {
            return if neg { format!("~g{}", m + 1) } else { format!("g{}", m + 1) };
        }
    }
    format!("0x{:04x}?", table)
}

fn format_gates(gates: &[Gate]) -> Vec<String> {
    let mut reps: Vec<u16> = Vec::new();
    let mut out = Vec::new();
    for (k, g) in gates.iter().enumerate() {
        let v = eval_op(g.op, g.a, g.b);
        let (pa, pb) = pols(g.op);
        let na = lit_name(g.a, pa, &reps);
        let nb = lit_name(g.b, pb, &reps);
        out.push(format!(
            "g{} {} {} {} -> 0x{:04x}",
            k + 1,
            OP_NAMES[g.op as usize],
            na,
            nb,
            v
        ));
        reps.push(v);
    }
    out
}

// A literal argument for re-evaluating the frozen fixture witness.
#[derive(Clone, Copy)]
#[allow(dead_code)]
enum Arg {
    C0,
    C1,
    V(usize, bool),
    G(usize, bool),
}

fn eval_arg(a: Arg, gv: &[u16]) -> u16 {
    match a {
        Arg::C0 => 0,
        Arg::C1 => MASK,
        Arg::V(i, n) => if n { var_table(i) ^ MASK } else { var_table(i) },
        Arg::G(k, n) => if n { gv[k - 1] ^ MASK } else { gv[k - 1] },
    }
}

fn eval_base(base: u8, a: Arg, b: Arg, gv: &[u16]) -> u16 {
    let x = eval_arg(a, gv);
    let y = eval_arg(b, gv);
    match base {
        0 => x & y,
        1 => x | y,
        _ => x ^ y,
    }
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------

fn main() {
    let t0 = Instant::now();
    let mut ok = true;

    println!("=== mcsp_search: exhaustive minimum-size search, 4-input MCSP ===");
    println!("Frozen model: u16 little-endian tables; 10 non-degenerate binary ops;");
    println!("0/1 and NOT free; fan-out free; canonical rep = min(t, t ^ 0xFFFF).");
    println!("FORMULA (tree) size and DAG (circuit) size are tracked separately.");
    println!();

    // ---- Part A: formula size ------------------------------------------------
    println!("[A] FORMULA (tree) size -- no gate sharing");
    let c3 = formula_counts3();
    println!("  n = 3 (256 functions), gate counts 0..4 (published leaf labels 1..5):");
    print!("    computed :");
    for &c in &c3 {
        print!(" {:>6}", c);
    }
    println!();
    print!("    published:");
    for &c in &EXPECT3 {
        print!(" {:>6}", c);
    }
    println!();
    let pass3 = c3 == EXPECT3;
    println!("    sum = {} (expected 256): {}", c3.iter().sum::<usize>(), if pass3 { "PASS" } else { "FAIL" });
    ok &= pass3;

    let oracle = formula_oracle4();
    let mut counts4 = vec![0usize; 8];
    for &d in &oracle.dist {
        if d != 255 {
            counts4[d as usize] += 1;
        }
    }
    println!("  n = 4 (65536 functions), gate counts 0..7 (published leaf labels 1..8):");
    print!("    computed :");
    for &c in &counts4 {
        print!(" {:>6}", c);
    }
    println!();
    print!("    published:");
    for &c in &EXPECT4 {
        print!(" {:>6}", c);
    }
    println!();
    let pass4 = counts4 == EXPECT4;
    println!("    sum = {} (expected 65536): {}", counts4.iter().sum::<usize>(), if pass4 { "PASS" } else { "FAIL" });
    ok &= pass4;

    let max_formula = (0..TABLES).map(|t| oracle.dist[t]).filter(|&d| d != 255).max().unwrap();
    println!("    max formula size = {} gates", max_formula);

    let fle = |k: u8| -> Vec<bool> {
        (0..TABLES)
            .map(|t| oracle.dist[t] != 255 && oracle.dist[t] <= k)
            .collect()
    };
    let fle4 = fle(4);
    let fle5 = fle(5);
    let fle6 = fle(6);
    let fle7 = fle(7);

    // ---- Part B: DAG size ----------------------------------------------------
    println!();
    println!("[B] DAG (circuit) size -- available-set search, sharing aware");
    let bfs = bfs4();
    println!(
        "  state BFS: {} states materialised through depth 4 ({:.2}s)",
        bfs.nodes.len(),
        t0.elapsed().as_secs_f64()
    );
    let dag4: Vec<bool> = bfs.earliest.iter().map(|&e| e <= 4).collect();
    let dag4_n = dag4.iter().filter(|&&b| b).count();
    let dag4_eq = dag4 == fle4;
    println!(
        "  DAG<=4 == formula<=4 (SET equality): {}   |DAG<=4| = {} (expected {})",
        if dag4_eq { "PASS" } else { "FAIL" },
        dag4_n,
        EXP_DAG4_CUM
    );
    ok &= dag4_eq && dag4_n == EXP_DAG4_CUM;

    let s5 = sweep5(&bfs.nodes, &bfs.earliest);
    let dag5: Vec<bool> = s5.e5.iter().map(|&e| e <= 5).collect();
    let dag5_n = dag5.iter().filter(|&&b| b).count();
    let dag5_eq = dag5 == fle5;
    println!(
        "  DAG<=5 == formula<=5 (SET equality): {}   |DAG<=5| = {} (expected {})",
        if dag5_eq { "PASS" } else { "FAIL" },
        dag5_n,
        EXP_DAG5_CUM
    );
    ok &= dag5_eq && dag5_n == EXP_DAG5_CUM;

    println!("  sweeping depth-5 states for sixth-gate outputs ...");
    let s6 = sweep6(&bfs.nodes, &bfs.depth_start, &s5.e5);
    println!("  depth-5 states (unique): {} ({:.2}s)", s6.states5, t0.elapsed().as_secs_f64());
    let dag6_new = (0..TABLES)
        .filter(|&t| s6.seen6[t] && !(s5.e5[t] <= 5))
        .count();
    let dag_le6 = (0..TABLES)
        .filter(|&t| s5.e5[t] <= 5 || s6.seen6[t])
        .count();
    let dag7_new = TABLES - dag_le6;
    println!(
        "  exactly 6 gates: {} (expected {})   exactly 7 gates: {} (expected {})",
        dag6_new, EXP_DAG6_NEW, dag7_new, EXP_DAG7_NEW
    );
    ok &= dag6_new == EXP_DAG6_NEW && dag7_new == EXP_DAG7_NEW;

    let f6_n = counts4[6]; // formula-size bucket at exactly 6 gates
    let f7_n = counts4[7]; // formula-size bucket at exactly 7 gates
    println!(
        "  first divergence window: formula 6 gates = {}, DAG 6 gates = {} (gap {})",
        f6_n,
        dag6_new,
        dag6_new as i64 - f6_n as i64
    );
    println!(
        "  formula 7 gates = {}, DAG 7 gates = {} (DAG <= formula, both exhaustive)",
        f7_n, dag7_new
    );

    // Divergence window: formula size 7 but DAG size 6.
    let mut window: Vec<u16> = (0..TABLES as u32)
        .filter(|&t| {
            let t = t as u16;
            t == canon(t) && oracle.dist[t as usize] == 7 && s6.seen6[t as usize] && !(s5.e5[t as usize] <= 5)
        })
        .map(|t| t as u16)
        .collect();
    window.sort_unstable();
    println!(
        "  divergence window (formula 7 / DAG 6): {} tables = {} canonical reps, 0x{:04x} .. 0x{:04x}",
        2 * window.len(),
        window.len(),
        window.first().copied().unwrap_or(0),
        window.last().copied().unwrap_or(0)
    );
    ok &= window.len() == 184; // 184 canonical reps = 368 tables (both polarities)

    // ---- Witness reconstruction -------------------------------------------
    let witness_for = |t: u16| -> Option<(Vec<Gate>, u16)> {
        let c = canon(t);
        if bfs.earliest[c as usize] <= 4 {
            return Some((chain_gates(&bfs.nodes, bfs.first_node[c as usize]), c));
        }
        if s5.e5[c as usize] == 5 {
            let mut g = chain_gates(&bfs.nodes, s5.w5_node[c as usize]);
            g.push(s5.w5_gate[c as usize]);
            return Some((g, c));
        }
        if s6.seen6[c as usize] {
            let mut g = chain_gates(&bfs.nodes, s6.w6_parent[c as usize]);
            g.push(s6.w6_g5[c as usize]);
            g.push(s6.w6_g6[c as usize]);
            return Some((g, c));
        }
        let mut g = Vec::new();
        let out = build_formula(c, &oracle, &mut g);
        Some((g, out))
    };

    // ---- Part C: targets ---------------------------------------------------
    println!();
    println!("[C] targets");

    // 0x377a: DAG 6 / formula 7.
    let w377a: u16 = 0x377a;
    let fixture = {
        let mut gv: Vec<u16> = Vec::new();
        gv.push(eval_base(0, Arg::V(3, true), Arg::V(2, true), &gv));
        gv.push(eval_base(0, Arg::G(1, true), Arg::V(1, true), &gv));
        gv.push(eval_base(2, Arg::G(1, false), Arg::V(0, true), &gv));
        gv.push(eval_base(1, Arg::V(3, true), Arg::V(2, true), &gv));
        gv.push(eval_base(0, Arg::G(4, false), Arg::G(3, false), &gv));
        gv.push(eval_base(1, Arg::G(5, false), Arg::G(2, false), &gv));
        gv
    };
    let fixture_expected = [0x000fu16, 0x3330, 0x555a, 0x0fff, 0x055a, 0x377a];
    let fixture_ok = fixture == fixture_expected;
    println!(
        "  0x377a frozen fixture: six gates evaluate to 0x{:04x} (expected 0x377a): {}",
        fixture[5],
        if fixture_ok { "PASS" } else { "FAIL" }
    );
    ok &= fixture_ok && fixture[5] == w377a;
    let w377a_tree = oracle.dist[w377a as usize];
    let w377a_dag = if bfs.earliest[w377a as usize] <= 4 {
        bfs.earliest[w377a as usize]
    } else if s5.e5[w377a as usize] == 5 {
        5
    } else if s6.seen6[w377a as usize] {
        6
    } else {
        7
    };
    let w377a_ok = w377a_tree == 7 && w377a_dag == 6 && !fle6[w377a as usize] && fle7[w377a as usize];
    println!(
        "  0x377a: min_tree = {}, min_dag = {}, not in formula<=6: {}, in formula<=7: {}: {}",
        w377a_tree,
        w377a_dag,
        !fle6[w377a as usize],
        fle7[w377a as usize],
        if w377a_ok { "PASS" } else { "FAIL" }
    );
    ok &= w377a_ok;
    // Independent check of the search's own 6-gate witness.
    let (w377a_search, _) = witness_for(w377a).expect("0x377a has a witness");
    let (w377a_out, _, _) = eval_gates(&w377a_search);
    println!(
        "  0x377a search witness: {} gates, evaluates to 0x{:04x}: {}",
        w377a_search.len(),
        w377a_out,
        if w377a_out == w377a && w377a_search.len() == 6 { "PASS" } else { "FAIL" }
    );
    ok &= w377a_out == w377a && w377a_search.len() == 6;

    // 0x6996: parity4, 3 gates, depth 2, formula size 3.
    let parity: u16 = (0..16u16)
        .filter(|r| r.count_ones() & 1 == 1)
        .fold(0u16, |acc, r| acc | (1u16 << r));
    let px = |i: usize| canon(var_table(i));
    let p_gates = [
        Gate { op: 8, a: px(0), b: px(1) },
        Gate { op: 8, a: px(2), b: px(3) },
        Gate { op: 8, a: eval_op(8, px(0), px(1)), b: eval_op(8, px(2), px(3)) },
    ];
    let (p_out, p_depth, _) = eval_gates(&p_gates);
    let p_tree = oracle.dist[parity as usize];
    let p_dag = bfs.earliest[parity as usize];
    println!(
        "  0x6996 parity4: table 0x{:04x}, gates = 3, depth = {}, min_tree = {}, min_dag = {}: {}",
        parity,
        p_depth,
        p_tree,
        p_dag,
        if p_out == parity && p_depth == 2 && p_tree == 3 && p_dag == 3 { "PASS" } else { "FAIL" }
    );
    ok &= p_out == parity && p_depth == 2 && p_tree == 3 && p_dag == 3;

    // 0x29D6: concatenation-hard (rank R = 19, first attained there).
    let hard: u16 = 0x29D6;
    let hard_tree = oracle.dist[hard as usize];
    let hard_dag = if bfs.earliest[hard as usize] <= 4 {
        bfs.earliest[hard as usize]
    } else if s5.e5[hard as usize] == 5 {
        5
    } else if s6.seen6[hard as usize] {
        6
    } else {
        7
    };
    let hard_wit = witness_for(hard);
    let hard_wit_ok = match &hard_wit {
        Some((g, _)) => {
            let (o, _, _) = eval_gates(g);
            o == hard && g.len() == hard_dag as usize
        }
        None => false,
    };
    println!(
        "  0x29D6 (rank R = 19): min_tree = {}, min_dag = {}, witness = {} gates: {}",
        hard_tree,
        hard_dag,
        hard_wit.as_ref().map(|(g, _)| g.len()).unwrap_or(0),
        if hard_wit_ok { "PASS" } else { "FAIL" }
    );
    ok &= hard_wit_ok;

    // ---- Markdown table rows ----------------------------------------------
    let dag_method = |d: u8| -> &'static str {
        match d {
            0..=4 => "exhaustive state BFS to depth 4",
            5 => "exhaustive 5th-gate sweep; DAG<=5 == formula<=5",
            6 => "exhaustive depth-5 sweep for 6th-gate outputs",
            _ => "not in DAG<=6 (exhaustive); formula tree of 7 gates",
        }
    };
    println!();
    println!("[D] results table rows (markdown)");
    println!(
        "| 0x377a | 4 | frozen 10-op basis | {} | {} | TBD | TBD | {} |",
        w377a_tree, w377a_dag, dag_method(w377a_dag)
    );
    println!(
        "| 0x6996 | 4 | frozen 10-op basis | {} | {} | TBD | TBD | {} |",
        p_tree, p_dag, dag_method(p_dag)
    );
    println!(
        "| 0x29D6 | 4 | frozen 10-op basis | {} | {} | TBD | TBD | {} |",
        hard_tree, hard_dag, dag_method(hard_dag)
    );
    if let (Some(&lo), Some(&hi)) = (window.first(), window.last()) {
        for t in [lo, hi] {
            let d = if s6.seen6[t as usize] { 6 } else { 7 };
            println!(
                "| 0x{:04x} | 4 | frozen 10-op basis | {} | {} | TBD | TBD | {} |",
                t, oracle.dist[t as usize], d, dag_method(d)
            );
        }
    }

    // ---- Witness file ------------------------------------------------------
    let mut file = String::new();
    file.push_str(
        "# witness_gates.txt -- machine-readable gate lists (mcsp_search.rs)\n\
         # Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only\n\
         #\n\
         # Format:  target <hex> n <n>\n\
         #          gN <OP> <argA> <argB> -> <hex output>\n\
         # Args are literals: 0, 1, x0..x3, ~x0..~x3, g1..gN (earlier gate\n\
         # outputs), ~g1..~gN (their negations).  A literal is the exact Boolean\n\
         # function of the 4 inputs: `x3` is the positive variable, `~x3` its\n\
         # negation, `gN` the exact output of gate N.\n\
         #\n\
         # OP is one of the ten non-degenerate binary ops, applied to the literal\n\
         # values of argA and argB:\n\
         #   AND  = a & b        GT   = a & ~b      LT  = ~a & b\n\
         #   NOR  = ~a & ~b      OR   = a | b       GE  = a | ~b\n\
         #   LE   = ~a | b       NAND = ~a | ~b     XOR = a ^ b\n\
         #   XNOR = a ^ ~b  ( = ~(a ^ b) )\n\
         # NOT is free and fan-out is unrestricted, so a gate list is a DAG\n\
         # witness: any earlier gate may be read by any number of later gates.\n\
         # The output of the last gate is exactly the target table (every\n\
         # target below is its own canonical representative, so no final NOT\n\
         # is needed; for a non-canonical target the free final NOT applies).\n\
         #\n",
    );

    // 0x377a: the frozen fixture witness, transcribed to this notation.
    let fg = {
        let x = |i: usize| canon(var_table(i));
        let mut v: Vec<Gate> = Vec::new();
        v.push(Gate { op: 0, a: x(3), b: x(2) });
        let g1 = eval_op(0, x(3), x(2));
        v.push(Gate { op: 2, a: g1, b: x(1) });
        v.push(Gate { op: 8, a: g1, b: x(0) });
        let g4 = eval_op(4, x(3), x(2));
        let g3 = eval_op(8, g1, x(0));
        v.push(Gate { op: 4, a: x(3), b: x(2) });
        let g5 = eval_op(0, g4, g3);
        let g2 = eval_op(2, g1, x(1));
        v.push(Gate { op: 0, a: g4, b: g3 });
        v.push(Gate { op: 4, a: g5, b: g2 });
        v
    };
    file.push_str("target 0x377a n 4\n");
    for line in format_gates(&fg) {
        file.push_str(&line);
        file.push('\n');
    }
    file.push_str("# min_tree 7, min_dag 6 (the frozen fixture witness; independently verified)\n\n");

    // 0x6996: parity4, 3 gates, depth 2.
    file.push_str("target 0x6996 n 4\n");
    for line in format_gates(&p_gates) {
        file.push_str(&line);
        file.push('\n');
    }
    file.push_str("# min_tree 3, min_dag 3, depth 2 (depth is measured separately from gate count)\n\n");

    // 0x29D6.
    if let Some((g, _)) = &hard_wit {
        file.push_str("target 0x29d6 n 4\n");
        for line in format_gates(g) {
            file.push_str(&line);
            file.push('\n');
        }
        file.push_str(&format!(
            "# min_tree {}, min_dag {}\n\n",
            hard_tree, hard_dag
        ));
    }

    // Divergence-window extremes.
    if let (Some(&lo), Some(&hi)) = (window.first(), window.last()) {
        for t in [lo, hi] {
            if t == w377a {
                continue;
            }
            if let Some((g, _)) = witness_for(t) {
                file.push_str(&format!("target 0x{:04x} n 4\n", t));
                for line in format_gates(&g) {
                    file.push_str(&line);
                    file.push('\n');
                }
                file.push_str(&format!(
                    "# min_tree {}, min_dag 6 (in the 368-function divergence window)\n\n",
                    oracle.dist[t as usize]
                ));
            }
        }
    }

    let written = std::fs::write("witness_gates.txt", &file).is_ok();
    println!();
    println!("[E] witness_gates.txt written: {}", if written { "PASS" } else { "FAIL" });
    ok &= written;

    println!();
    println!("elapsed: {:.2}s", t0.elapsed().as_secs_f64());
    println!("RESULT: {}", if ok { "ALL PASS" } else { "FAIL" });
    if !ok {
        std::process::exit(1);
    }
}
