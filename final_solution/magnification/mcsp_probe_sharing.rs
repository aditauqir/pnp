/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

mcsp_probe_sharing.rs -- gate-sharing regression test for 4-input MCSP.

This test distinguishes three notions that an earlier probe conflated:

  * DEPTH        - longest path through a circuit (parity4 has depth 2, but 3 gates);
  * FORMULA size - minimum number of gates in a TREE, i.e. NO gate sharing (Part A);
  * DAG size     - minimum number of gates in a CIRCUIT, i.e. gates may fan out and
                   read any earlier gate's output for free (Parts B and C).

Frozen model: 4 inputs, u16 truth tables (bit r = output on assignment r), the 10
non-degenerate binary Boolean functions, free constants 0/1, free NOT, unrestricted
fan-out, and canonical representatives min(t, t ^ 0xFFFF) for available wires.

Part A computes the formula-size oracle and checks the exact per-size distribution.
Part B runs an available-set search: it verifies that DAG<=5 == formula<=5, then finds
a 6-gate DAG whose formula size is 7 (the first place sharing strictly helps). Full
state dedup is kept only through depth 4 (about 5e5 states); depth 5 and 6 gate outputs
are swept lazily so the ~1.4e7 depth-5 states never have to be materialized.
Part C reconstructs and evaluates the witness DAG on all 16 assignments.
Part D checks parity4's depth (2) against its gate count (3).
Part E freezes the witness into mcsp_sharing_fixture.txt.
*/

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::time::{Duration, Instant};

const MASK: u16 = 0xFFFF;
const TABLES: usize = 65536;
const EXPECT: [usize; 8] = [10, 60, 456, 2474, 10624, 24184, 24640, 3088];
const TIME_LIMIT: Duration = Duration::from_secs(150);

// ---------------------------------------------------------------------------
// Frozen model helpers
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

// op 0..=3: AND with polarity bits ((op>>1)&1, op&1)
// op 4..=7: OR  with polarity bits (((op-4)>>1)&1, (op-4)&1)
// op 8..=9: XOR with polarity bits (0, op-8)  (op 9 is XNOR)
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
        8..=9 => x ^ y,
        _ => unreachable!("op index out of range"),
    }
}

// Complementary op (same inputs, negated output): (0,7) (1,6) (2,5) (3,4) (8,9).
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

fn cands(a: u16, b: u16) -> [u16; 10] {
    let mut out = [0u16; 10];
    for op in 0..10u8 {
        out[op as usize] = eval_op(op, a, b);
    }
    out
}

fn is_var_rep(r: u16) -> bool {
    (0..4).any(|i| canon(var_table(i)) == r)
}

// ---------------------------------------------------------------------------
// Part A -- formula-size oracle (single-table size-round Dijkstra)
// ---------------------------------------------------------------------------

fn part_a() -> (Vec<u8>, Vec<Vec<u16>>) {
    let mut dist = vec![255u8; TABLES];
    let mut levels: Vec<Vec<u16>> = Vec::new();

    let mut l0set = HashSet::new();
    l0set.insert(canon(0));
    for i in 0..4 {
        l0set.insert(canon(var_table(i)));
    }
    let mut l0: Vec<u16> = l0set.into_iter().collect();
    l0.sort_unstable();
    for &c in &l0 {
        dist[c as usize] = 0;
        dist[(c ^ MASK) as usize] = 0;
    }
    levels.push(l0);

    let mut k = 0usize;
    loop {
        let mut newset = HashSet::new();
        for i in 0..=k {
            let left = &levels[i];
            let right = &levels[k - i];
            for &a in left {
                for &b in right {
                    for c in cands(a, b) {
                        let cc = canon(c);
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
        let mut newv: Vec<u16> = newset.into_iter().collect();
        newv.sort_unstable();
        for &cc in &newv {
            dist[cc as usize] = (k + 1) as u8;
            dist[(cc ^ MASK) as usize] = (k + 1) as u8;
        }
        levels.push(newv);
        k += 1;
    }
    (dist, levels)
}

// ---------------------------------------------------------------------------
// Part B -- available-set search (sharing aware)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Gate {
    op: u8,  // 0..=9; polarity bits are encoded in op; output is the canonical rep
    a: u16,  // canonical rep of input 1
    b: u16,  // canonical rep of input 2
}

struct Node {
    state: Vec<u16>, // sorted canonical available reps
    parent: usize,   // index of parent node, usize::MAX for the root
    gate: Gate,      // the single gate that added this node's newest rep
    _depth: u8,      // number of gates on the path (also state size - 5)
}

// Insert a rep known NOT to be present into a sorted state, using a stack buffer.
fn with_added<'a>(state: &[u16], cp: u16, buf: &'a mut [u16; 16]) -> &'a mut [u16] {
    let mut k = 0usize;
    for &x in state {
        if x < cp {
            buf[k] = x;
            k += 1;
        }
    }
    buf[k] = cp;
    k += 1;
    for &x in state {
        if x > cp {
            buf[k] = x;
            k += 1;
        }
    }
    &mut buf[..k]
}

// 128-bit hash of a sorted available-set; collisions are negligible at this scale.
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

fn start_reps() -> Vec<u16> {
    let mut s = HashSet::new();
    s.insert(canon(0));
    for i in 0..4 {
        s.insert(canon(var_table(i)));
    }
    let mut v: Vec<u16> = s.into_iter().collect();
    v.sort_unstable();
    v
}

struct BfsResult {
    nodes: Vec<Node>,
    depth_starts: [usize; 6],
    dag_le4: Vec<bool>,
    dag_le5: Vec<bool>,
    bfs_complete: bool,
}

fn dag_bfs(distf: &[u8], _fle5: &[bool]) -> BfsResult {
    let start = start_reps();
    let mut nodes: Vec<Node> = Vec::new();
    nodes.push(Node {
        state: start.clone(),
        parent: usize::MAX,
        gate: Gate { op: 8, a: 0, b: 0 },
        _depth: 0,
    });

    let mut seen: HashSet<u128> = HashSet::new();
    seen.insert(hash_state(&start));

    let mut earliest = vec![255u8; TABLES];
    for &r in &start {
        earliest[r as usize] = 0;
        earliest[(r ^ MASK) as usize] = 0;
    }

    let mut depth_starts = [0usize; 6];
    depth_starts[0] = 0;
    let mut cur_start = 0usize;
    let mut cur_end = 1usize;
    let timer = Instant::now();
    let mut complete = true;

    // Dedup full states only through depth 4. Depth 5+ is handled lazily below,
    // which avoids materializing the ~1.4e7 distinct depth-5 available sets.
    for d in 0..4u8 {
        let mut idx = cur_start;
        while idx < cur_end {
            if (idx & 8191) == 0 && (timer.elapsed() > TIME_LIMIT || seen.len() > 5_000_000) {
                eprintln!("  [B] resource limit reached at depth {} ({} states); stopping dedup BFS", d, seen.len());
                complete = false;
                break;
            }
            let mut cur = [0u16; 16];
            let len = nodes[idx].state.len();
            cur[..len].copy_from_slice(&nodes[idx].state);
            let mut buf = [0u16; 16];

            for i in 0..len {
                for j in (i + 1)..len {
                    let a = cur[i];
                    let b = cur[j];
                    for op in 0..10u8 {
                        let c = eval_op(op, a, b);
                        let cp = canon(c);
                        if cur[..len].binary_search(&cp).is_ok() {
                            continue; // redundant: output already available
                        }
                        let ns = with_added(&cur[..len], cp, &mut buf);
                        let h = hash_state(ns);
                        if seen.insert(h) {
                            let gop = if c == cp { op } else { comp_op(op) };
                            nodes.push(Node {
                                state: ns.to_vec(),
                                parent: idx,
                                gate: Gate { op: gop, a, b },
                                _depth: d + 1,
                            });
                            earliest[cp as usize] = earliest[cp as usize].min(d + 1);
                            earliest[(cp ^ MASK) as usize] = earliest[(cp ^ MASK) as usize].min(d + 1);
                        }
                    }
                }
            }
            idx += 1;
        }
        cur_start = cur_end;
        cur_end = nodes.len();
        depth_starts[(d + 1) as usize] = cur_start;
        eprintln!(
            "  [B] depth {}: {} states (cumulative {}), {:.2}s",
            d + 1,
            cur_end - cur_start,
            seen.len(),
            timer.elapsed().as_secs_f64()
        );
        if !complete {
            depth_starts[5] = nodes.len();
            break;
        }
    }
    if complete {
        depth_starts[5] = nodes.len();
    }

    // DAG<=4 as a set of ALL functions (both polarities of every available rep).
    let dag_le4: Vec<bool> = earliest.iter().map(|&e| e <= 4).collect();

    // Exhaustively sweep all depth-4 (and shallower) states for 5th-gate outputs.
    // No depth-5 state dedup is needed to collect the union of outputs.
    let mut e5 = earliest.clone();
    for node in &nodes {
        let state = &node.state;
        let len = state.len();
        for i in 0..len {
            for j in (i + 1)..len {
                for op in 0..10u8 {
                    let cp = canon(eval_op(op, state[i], state[j]));
                    if state.binary_search(&cp).is_ok() {
                        continue;
                    }
                    if e5[cp as usize] > 5 {
                        e5[cp as usize] = 5;
                        e5[(cp ^ MASK) as usize] = 5;
                    }
                }
            }
        }
    }
    let dag_le5: Vec<bool> = e5.iter().map(|&e| e <= 5).collect();

    // Silence an unused-parameter warning while keeping the oracle available here.
    let _ = distf;

    BfsResult {
        nodes,
        depth_starts,
        dag_le4,
        dag_le5,
        bfs_complete: complete,
    }
}

// ---------------------------------------------------------------------------
// Witness search: lazy DFS-style sweep of (5th gate, 6th gate) from depth-4 sets
// ---------------------------------------------------------------------------

struct Witness {
    w: u16,
    gates: Vec<Gate>,
}

fn find_witness(distf: &[u8], bfs: &BfsResult) -> Option<Witness> {
    let timer = Instant::now();
    let mut checked = 0u64;
    let mut buf5 = [0u16; 16];
    let start = bfs.depth_starts[4];
    let mut idx = start;
    while idx < bfs.nodes.len() {
        if (idx & 1023) == 0 && timer.elapsed() > TIME_LIMIT {
            eprintln!("  [B2] witness search time limit reached after {} depth-4 sets", idx - start);
            return None;
        }
        let mut cur = [0u16; 16];
        let len = bfs.nodes[idx].state.len();
        cur[..len].copy_from_slice(&bfs.nodes[idx].state);

        for i in 0..len {
            for j in (i + 1)..len {
                let a = cur[i];
                let b = cur[j];
                for op5 in 0..10u8 {
                    let c5 = eval_op(op5, a, b);
                    let cp5 = canon(c5);
                    if cur[..len].binary_search(&cp5).is_ok() {
                        continue;
                    }
                    let s5 = with_added(&cur[..len], cp5, &mut buf5);
                    let len5 = len + 1;
                    let gop5 = if c5 == cp5 { op5 } else { comp_op(op5) };

                    for i2 in 0..len5 {
                        for j2 in (i2 + 1)..len5 {
                            let a2 = s5[i2];
                            let b2 = s5[j2];
                            for op6 in 0..10u8 {
                                let c6 = eval_op(op6, a2, b2);
                                let q = canon(c6);
                                if s5.binary_search(&q).is_ok() {
                                    continue;
                                }
                                checked += 1;
                                if distf[q as usize] != 7 {
                                    continue;
                                }
                                // q has formula size 7; DAG<=5 == formula<=5, so q
                                // is not reachable with 5 gates. This is a witness.
                                let gop6 = if c6 == q { op6 } else { comp_op(op6) };
                                let mut gates = Vec::with_capacity(6);
                                let mut p = idx;
                                while bfs.nodes[p].parent != usize::MAX {
                                    gates.push(bfs.nodes[p].gate);
                                    p = bfs.nodes[p].parent;
                                }
                                gates.reverse(); // 4 gates on the path (root has no gate)
                                gates.push(Gate { op: gop5, a, b });
                                gates.push(Gate { op: gop6, a: a2, b: b2 });
                                eprintln!(
                                    "  [B2] witness found after checking {} candidate 6th-gate outputs ({:.2}s)",
                                    checked,
                                    timer.elapsed().as_secs_f64()
                                );
                                return Some(Witness { w: q, gates });
                            }
                        }
                    }
                }
            }
        }
        idx += 1;
    }
    eprintln!("  [B2] no witness found (checked {} candidates)", checked);
    None
}

// ---------------------------------------------------------------------------
// Part C -- reconstruct / evaluate a DAG
// ---------------------------------------------------------------------------

fn rep_depth(r: u16, reps: &[u16], depths: &[usize]) -> usize {
    if r == 0 || is_var_rep(r) {
        return 0;
    }
    for (m, &v) in reps.iter().enumerate() {
        if v == r {
            return depths[m];
        }
    }
    panic!("input rep 0x{:04x} is neither a leaf nor an earlier gate", r);
}

// Returns (output table, per-gate output reps, per-gate depths, total gate count).
fn eval_dag(gates: &[Gate]) -> (u16, Vec<u16>, Vec<usize>, usize) {
    let mut reps: Vec<u16> = Vec::new();
    let mut depths: Vec<usize> = Vec::new();
    for g in gates {
        // Canonical reps ARE the wire tables: 0 is constant 0, a var rep may be
        // ~x_i, and a gate rep is that gate's canonical output. All polarities
        // relative to these reps are encoded in g.op.
        let v = eval_op(g.op, g.a, g.b);
        let d = 1 + rep_depth(g.a, &reps, &depths).max(rep_depth(g.b, &reps, &depths));
        reps.push(v);
        depths.push(d);
    }
    let out = *reps.last().expect("empty DAG");
    (out, reps, depths, gates.len())
}

fn input_name(r: u16, pol: bool, gate_reps: &[u16]) -> String {
    if r == 0 {
        return if pol { "1".to_string() } else { "0".to_string() };
    }
    for i in 0..4 {
        if canon(var_table(i)) == r {
            let table = if pol { r ^ MASK } else { r };
            return if table == var_table(i) {
                format!("x{}", i)
            } else {
                format!("~x{}", i)
            };
        }
    }
    for (m, &gr) in gate_reps.iter().enumerate() {
        if gr == r {
            return if pol {
                format!("~g{}", m + 1)
            } else {
                format!("g{}", m + 1)
            };
        }
    }
    format!("0x{:04x}?", r)
}

fn gate_line(k: usize, g: &Gate, gate_reps: &[u16]) -> String {
    let (pa, pb) = pols(g.op);
    let base = match g.op {
        0..=3 => "AND",
        4..=7 => "OR",
        _ => "XOR",
    };
    format!(
        "g{}: op{} {}({}, {}) -> 0x{:04x}",
        k,
        g.op,
        base,
        input_name(g.a, pa, gate_reps),
        input_name(g.b, pb, gate_reps),
        gate_reps[k - 1]
    )
}

// ---------------------------------------------------------------------------
// Main report
// ---------------------------------------------------------------------------

fn main() {
    println!("=== mcsp_probe_sharing: gate-sharing regression test, 4-input MCSP ===");
    println!("Frozen model: u16 little-endian tables (bit r = output on assignment r);");
    println!("  inputs x0..x3; 10 non-degenerate binary ops; 0/1 and NOT free; fan-out free;");
    println!("  canonical rep = min(t, t ^ 0xFFFF). Depth, formula size and DAG size are distinct.");

    // ---- Part A -----------------------------------------------------------
    let timer = Instant::now();
    let (distf, levels) = part_a();
    eprintln!("  [A] formula-size oracle done in {:.2}s ({} size classes)", timer.elapsed().as_secs_f64(), levels.len());

    let mut counts = vec![0usize; levels.len()];
    for t in 0..TABLES {
        let d = distf[t] as usize;
        if d < counts.len() {
            counts[d] += 1;
        }
    }
    println!();
    println!("[Part A] formula (tree) size distribution -- no gate sharing");
    println!("  size:    0     1     2     3      4      5      6     7");
    print!("  formula:");
    for &c in &counts {
        print!(" {:>6}", c);
    }
    println!();
    print!("  expected:");
    for &c in &EXPECT {
        print!(" {:>6}", c);
    }
    println!();
    let formula_pass = counts == EXPECT;
    println!(
        "  FORMULA DISTRIBUTION: {} (sum = {})",
        if formula_pass { "PASS" } else { "FAIL" },
        counts.iter().sum::<usize>()
    );

    let fle4: Vec<bool> = (0..TABLES).map(|t| distf[t] != 255 && distf[t] <= 4).collect();
    let fle5: Vec<bool> = (0..TABLES).map(|t| distf[t] != 255 && distf[t] <= 5).collect();
    let fle6: Vec<bool> = (0..TABLES).map(|t| distf[t] != 255 && distf[t] <= 6).collect();
    let fle7: Vec<bool> = (0..TABLES).map(|t| distf[t] != 255 && distf[t] <= 7).collect();

    // ---- Part B -----------------------------------------------------------
    println!();
    println!("[Part B] available-set search -- sharing aware (DAG size)");
    let bfs = dag_bfs(&distf, &fle5);
    let dag_le4_n = bfs.dag_le4.iter().filter(|&&v| v).count();
    let dag_le5_n = bfs.dag_le5.iter().filter(|&&v| v).count();
    let fle4_n = fle4.iter().filter(|&&v| v).count();
    let fle5_n = fle5.iter().filter(|&&v| v).count();
    println!("  DAG<=4 size = {} (the spec's quoted 13624 figure counts through size 4)", dag_le4_n);
    let set_equal4 = bfs.dag_le4 == fle4;
    println!(
        "  DAG<=4 == Fle4: {} (results through 4 gates agree, Fle4 size = {})",
        if set_equal4 { "PASS" } else { "FAIL" },
        fle4_n
    );
    println!("  DAG<=5 size = {}, Fle5 (formula<=5) size = {}", dag_le5_n, fle5_n);
    let set_equal = bfs.dag_le5 == fle5;
    println!(
        "  DAG<=5 == Fle5: {} (results through 5 gates agree, as required)",
        if set_equal { "PASS" } else { "FAIL" }
    );

    // ---- Part B2 ----------------------------------------------------------
    let witness = find_witness(&distf, &bfs);
    println!();
    println!("[Part B2] witness search (lazy DFS-style; the ~1.4e7 depth-5 states are not materialized)");
    match &witness {
        Some(_) => println!("  witnesses found: >= 1 (full 368 count not enumerated; DFS fallback)"),
        None => println!("  witnesses found: 0"),
    }

    // ---- Part C -----------------------------------------------------------
    let witness_pass = if let Some(wit) = &witness {
        let w = wit.w;
        let (out, reps, _depths, count) = eval_dag(&wit.gates);
        println!();
        println!("[Part C] verify the 6-gate witness DAG");
        println!("  witness table w = 0x{:04x}", w);
        for (k, g) in wit.gates.iter().enumerate() {
            println!("  {}", gate_line(k + 1, g, &reps));
        }
        let eval_ok = out == w;
        println!("  DAG evaluates to 0x{:04x} on all 16 assignments: {}", out, if eval_ok { "PASS" } else { "FAIL" });
        let a5 = !fle5[w as usize];
        let a6 = !fle6[w as usize];
        let a7 = fle7[w as usize];
        let a_df = distf[w as usize] == 7;
        println!("  w not in Fle5 (formula<=5): {}", if a5 { "PASS" } else { "FAIL" });
        println!("  w not in Fle6 (formula<=6):  {}", if a6 { "PASS" } else { "FAIL" });
        println!("  w in Fle7 (formula<=7):      {}", if a7 { "PASS" } else { "FAIL" });
        println!("  distF[w] == 7 (FORMULA size): {}", if a_df { "PASS" } else { "FAIL" });
        println!("  gate count == 6: {}", if count == 6 { "PASS" } else { "FAIL" });
        println!(
            "  => min_dag_size == 6 (DAG<=5 == Fle5, and w needs 6 gates), min_formula_size == 7"
        );
        eval_ok && a5 && a6 && a7 && a_df && count == 6
    } else {
        println!();
        println!("[Part C] no witness available -- FAIL");
        false
    };

    // ---- Part D -----------------------------------------------------------
    println!();
    println!("[Part D] parity4 depth/count check");
    let mut p4 = 0u16;
    for r in 0..16u16 {
        if r.count_ones() & 1 == 1 {
            p4 |= 1u16 << r;
        }
    }
    let x01 = canon(eval_op(8, canon(var_table(0)), canon(var_table(1))));
    let x23 = canon(eval_op(8, canon(var_table(2)), canon(var_table(3))));
    let p4_gates = [
        Gate { op: 8, a: canon(var_table(0)), b: canon(var_table(1)) },
        Gate { op: 8, a: canon(var_table(2)), b: canon(var_table(3)) },
        Gate { op: 8, a: x01, b: x23 },
    ];
    let (p4_out, _p4_reps, p4_depths, p4_count) = eval_dag(&p4_gates);
    let p4_final_depth = *p4_depths.last().expect("parity4 DAG is non-empty");
    let p4_df = distf[p4 as usize];
    let p4_ok = p4_out == p4 && p4_count == 3 && p4_final_depth == 2 && p4_df == 3;
    println!("  parity4 table = 0x{:04x} = ((x0^x1)^(x2^x3))", p4);
    println!("  gate count = {} (expected 3), depth = {} (expected 2)", p4_count, p4_final_depth);
    println!("  distF[parity4] = {} (expected 3); formula size == DAG size == 3", p4_df);
    println!("  PARITY4 DEPTH/COUNT: {}", if p4_ok { "PASS" } else { "FAIL" });

    // ---- Part E -----------------------------------------------------------
    println!();
    println!("[Part E] fixture");
    let exe = std::env::current_exe().ok();
    let dir = exe
        .as_ref()
        .and_then(|p| p.parent())
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| std::env::current_dir().unwrap_or_default());
    let fixture = dir.join("mcsp_sharing_fixture.txt");
    let mut text = String::new();
    text.push_str("reproduce: re-evaluate the 6 gates on 16 assignments; re-run Part A to confirm formula sizes.\n");
    if let Some(wit) = &witness {
        let w = wit.w;
        let (out, reps, _d, _c) = eval_dag(&wit.gates);
        text.push_str(&format!("target w = 0x{:04x}\n", w));
        for (k, g) in wit.gates.iter().enumerate() {
            text.push_str(&gate_line(k + 1, g, &reps));
            text.push('\n');
        }
        text.push_str(&format!("evaluated output = 0x{:04x}\n", out));
        text.push_str("assert min_dag_size == 6\n");
        text.push_str("assert min_formula_size == 7\n");
    } else {
        text.push_str("NO WITNESS FOUND -- regression test did not complete\n");
    }
    text.push_str("assert parity4: gate_count == 3, depth == 2, formula size == 3\n");
    text.push_str(&format!(
        "note: DAG<=5 == formula<=5 (size {}); depth is measured separately from gate count.\n",
        dag_le5_n
    ));
    let written = std::fs::write(&fixture, text).is_ok();
    println!("  fixture location: {}", fixture.display());
    println!("  fixture written: {}", if written { "PASS" } else { "FAIL" });

    println!();
    let all_pass = formula_pass && set_equal && set_equal4 && witness_pass && p4_ok && written && bfs.bfs_complete;
    println!(
        "RESULT: {} (formula distribution, DAG<=4==Fle4, DAG<=5==Fle5, witness, parity4, fixture)",
        if all_pass { "ALL PASS" } else { "FAIL" }
    );
    std::process::exit(if all_pass { 0 } else { 1 });
}
