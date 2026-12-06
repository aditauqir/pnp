// Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
//
// dag0x29d6.rs -- focused minimum-DAG search for the 4-input table 0x29d6.
//
// Frozen model (final_solution/magnification/probe_results.md):
//   * 4 inputs; a function is a 16-bit truth table, bit r = output on
//     assignment r (little endian: variable i is bit i of r).
//   * gates are the ten non-degenerate binary Boolean functions
//       {a&b, a&!b, !a&b, !a&!b, a|b, a|!b, !a|b, !a|!b, a^b, a^!b},
//     with free constants 0/1, free NOT, unrestricted fan-out.
//   * canonicalization: t and t ^ 0xFFFF are the same up to a global NOT;
//     the representative is min(t, t ^ 0xFFFF).
//   * size = number of binary gates.
//
// Part 1: formula-size oracle (size-class Dijkstra, trees / no sharing).
// Part 2: available-set DAG search (sharing aware): state = sorted set of
//         canonical tables available so far, starting from the five leaves
//         {0, x0, x1, x2, x3} (each rep standing for both polarities).  One step
//         adds one gate (a pair of available tables plus one of the ten ops),
//         canonicalizing the new wire; states are deduplicated; BFS by gate
//         count.  Stops as soon as the target is reached.
//
// Deterministic, std-only, #![forbid(unsafe_code)].

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::time::Instant;

const MASK: u16 = 0xFFFF;
const TABLES: usize = 1 << 16;
const TARGET: u16 = 0x29D6;

// ---------------------------------------------------------------------------
// The frozen gate basis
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
// op 8..=9: XOR with polarity bits (0, op-8)  (op 9 negates the second input)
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

fn op_name(op: u8) -> &'static str {
    match op {
        0 => "AND",
        1 => "AND(!b)",
        2 => "AND(!a)",
        3 => "AND(!a,!b)",
        4 => "OR",
        5 => "OR(!b)",
        6 => "OR(!a)",
        7 => "OR(!a,!b)",
        8 => "XOR",
        9 => "XOR(!b)",
        _ => "?",
    }
}

// ---------------------------------------------------------------------------
// Part 1 -- formula-size oracle (single-table size-class Dijkstra, no sharing)
// ---------------------------------------------------------------------------

fn formula_dist() -> Vec<u8> {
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
    dist
}

// ---------------------------------------------------------------------------
// Part 2 -- available-set DAG search (sharing aware)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Gate {
    op: u8,
    a: u16, // canonical rep of input 1
    b: u16, // canonical rep of input 2
}

// 128-bit hash of a sorted available-set; collisions are negligible here.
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

// Insert a rep known NOT to be present into a sorted state.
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

struct Node {
    state: Vec<u16>,
    parent: usize, // usize::MAX for the root
    gate: Gate,    // the gate that added this node's newest rep
    out_rep: u16,  // the canonical rep this node added (unused for the root)
    depth: u8,
}

struct DagResult {
    nodes: Vec<Node>,
    target_node: Option<usize>,
    max_depth: u8,
    complete: bool,
    // Highest depth whose expansion finished: all states at depth <= expanded_through+1
    // were generated and checked for the target. -1 means none.
    expanded_through: i32,
}

fn dag_bfs(max_depth: u8, node_cap: usize, time_limit_s: f64) -> DagResult {
    let start = start_reps();
    let mut nodes: Vec<Node> = Vec::new();
    nodes.push(Node {
        state: start.clone(),
        parent: usize::MAX,
        gate: Gate { op: 8, a: 0, b: 0 },
        out_rep: 0,
        depth: 0,
    });

    let mut seen: HashSet<u128> = HashSet::new();
    seen.insert(hash_state(&start));

    let timer = Instant::now();
    let mut cur_start = 0usize;
    let mut cur_end = 1usize;
    let mut target_node = None;
    let mut complete = true;
    let mut reached = 0u8;
    let mut expanded_through: i32 = -1;

    if start.contains(&TARGET) {
        target_node = Some(0);
    }

    'outer: for d in 0..max_depth {
        let mut idx = cur_start;
        while idx < cur_end {
            if (idx & 65535) == 0
                && (timer.elapsed().as_secs_f64() > time_limit_s || seen.len() > node_cap)
            {
                eprintln!(
                    "  [dag] cap reached at depth {} ({} states, {:.1}s)",
                    d,
                    seen.len(),
                    timer.elapsed().as_secs_f64()
                );
                complete = false;
                break 'outer;
            }
            let cur = nodes[idx].state.clone();
            let len = cur.len();
            let mut buf = [0u16; 16];
            for i in 0..len {
                for j in (i + 1)..len {
                    let a = cur[i];
                    let b = cur[j];
                    for op in 0..10u8 {
                        let c = eval_op(op, a, b);
                        let cp = canon(c);
                        if cur.binary_search(&cp).is_ok() {
                            continue;
                        }
                        let ns = with_added(&cur, cp, &mut buf);
                        let h = hash_state(ns);
                        if seen.insert(h) {
                            let gop = if c == cp { op } else { comp_op(op) };
                            let nidx = nodes.len();
                            let nsvec = ns.to_vec();
                            let hit = nsvec.contains(&TARGET);
                            nodes.push(Node {
                                state: nsvec,
                                parent: idx,
                                gate: Gate { op: gop, a, b },
                                out_rep: cp,
                                depth: d + 1,
                            });
                            if hit && target_node.is_none() {
                                target_node = Some(nidx);
                            }
                        }
                    }
                }
            }
            idx += 1;
        }
        expanded_through = d as i32;
        cur_start = cur_end;
        cur_end = nodes.len();
        reached = d + 1;
        eprintln!(
            "  [dag] depth {}: {} states (cumulative {}), {:.2}s{}",
            d + 1,
            cur_end - cur_start,
            seen.len(),
            timer.elapsed().as_secs_f64(),
            if target_node.is_some() { "  <-- target reached" } else { "" }
        );
        if target_node.is_some() {
            break;
        }
    }

    DagResult {
        nodes,
        target_node,
        max_depth: reached,
        complete,
        expanded_through,
    }
}

// ---------------------------------------------------------------------------
// Reconstruction: turn the parent chain into a gate list with wire names.
// ---------------------------------------------------------------------------

fn reconstruct(nodes: &[Node], target: usize) -> Vec<(String, Gate, [String; 2], u16)> {
    let mut chain: Vec<usize> = Vec::new();
    let mut p = target;
    while nodes[p].parent != usize::MAX {
        chain.push(p);
        p = nodes[p].parent;
    }
    chain.reverse();

    // The canonical rep of a variable may be the variable or its complement;
    // name it truthfully (NOT is free in the model).
    let mut name_of: std::collections::HashMap<u16, String> = std::collections::HashMap::new();
    name_of.insert(canon(0), "0".to_string());
    for i in 0..4 {
        let v = var_table(i);
        let r = canon(v);
        let nm = if r == v { format!("x{}", i) } else { format!("~x{}", i) };
        name_of.insert(r, nm);
    }

    let mut out = Vec::new();
    for (gate_no, &n) in chain.iter().enumerate() {
        let g = nodes[n].gate;
        let an = name_of.get(&g.a).cloned().unwrap_or_else(|| format!("?{:04x}", g.a));
        let bn = name_of.get(&g.b).cloned().unwrap_or_else(|| format!("?{:04x}", g.b));
        let gname = format!("g{}", gate_no + 1);
        name_of.insert(nodes[n].out_rep, gname.clone());
        out.push((gname, g, [an, bn], nodes[n].out_rep));
    }
    out
}

fn main() {
    let target = canon(TARGET);
    println!("target 0x{:04x}  canonical 0x{:04x}", TARGET, target);

    let dist = formula_dist();
    println!("formula (tree) size of target = {}", dist[target as usize]);

    let max_depth: u8 = std::env::var("DAG_MAX_DEPTH")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(8);
    let node_cap: usize = std::env::var("DAG_NODE_CAP")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20_000_000);
    let time_limit_s: f64 = std::env::var("DAG_TIME_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(120.0);

    println!("DAG BFS (max_depth={}, node_cap={}, time_limit={}s)", max_depth, node_cap, time_limit_s);
    let res = dag_bfs(max_depth, node_cap, time_limit_s);

    match res.target_node {
        Some(t) => {
            let chain = reconstruct(&res.nodes, t);
            println!();
            println!("MIN DAG (witness) = {} binary gates", chain.len());
            for (name, g, ins, rep) in &chain {
                println!(
                    "  {} = {} ({}, {})  -> 0x{:04x}",
                    name,
                    op_name(g.op),
                    ins[0],
                    ins[1],
                    rep
                );
            }
            let last = chain.last().unwrap().3;
            println!(
                "  self-check: output rep 0x{:04x} {} target 0x{:04x}",
                last,
                if last == target { "==" } else { "!=" },
                target
            );
            // Fan-out structure.
            let mut fanout: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
            for (_, _, ins, _) in &chain {
                for s in ins {
                    *fanout.entry(s.as_str()).or_insert(0) += 1;
                }
            }
            let mut fs: Vec<_> = fanout.into_iter().filter(|(_, v)| *v > 1).collect();
            fs.sort();
            if fs.is_empty() {
                println!("fan-out: all 1 (the witness is a tree)");
            } else {
                let s: Vec<String> = fs.iter().map(|(k, v)| format!("{}({})", k, v)).collect();
                println!("fan-out > 1: {}", s.join(", "));
            }
            // All states at depth <= expanded_through+1 were generated and checked,
            // so the target is absent through min(witness_depth-1, expanded_through+1).
            let lower = ((res.expanded_through + 2).max(0) as usize).min(chain.len());
            println!(
                "exhaustive lower bound: target absent through depth {} (BFS expanded through depth {}); proven lower bound {}",
                (res.expanded_through + 1).min(chain.len() as i32 - 1),
                res.expanded_through,
                lower
            );
            if lower == chain.len() {
                println!("min_dag = min_tree = {} (lower bound meets the witness)", chain.len());
                println!("RESULT min_dag = {}", chain.len());
            } else {
                println!("upper bound {}; proven lower bound {}", chain.len(), lower);
                println!("RESULT min_dag = {} (proven)", chain.len());
            }
        }
        None => {
            println!();
            println!(
                "NO WITNESS within depth {} (complete BFS={})",
                res.max_depth, res.complete
            );
            println!("RESULT min_dag > {}", res.max_depth.saturating_sub(1));
        }
    }
}
