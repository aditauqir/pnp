// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
//
// Probe for k-sheet permutation covers of the odd-charge K4 Tseitin system.
// Base edges: (0,1),(0,2),(0,3),(1,2),(1,3),(2,3); the only odd charge is at
// vertex 0. Edge 0 carries the k-cycle i -> i+1 mod k and every other edge is the
// identity, so the derived cover is connected. The base charge is copied to every
// sheet. The lifted parity system is then solvable exactly for even k, because
// summing all vertex equations cancels every edge twice and leaves k * (odd) = k
// mod 2. Build: rustc --edition=2021 -O -D warnings rh_lift_charge_probe.rs

const BASE_EDGES: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
const BASE_CHARGE: [bool; 4] = [true, false, false, false];

fn perm(edge: usize, sheet: usize, k: usize) -> usize {
    if edge == 0 { (sheet + 1) % k } else { sheet }
}

fn inverse_perm(edge: usize, target: usize, k: usize) -> usize {
    (0..k).find(|&j| perm(edge, j, k) == target).expect("permutation is bijective")
}

/// `single`: only sheet 0 at vertex 0 carries the charge. `copied`: every sheet does.
fn build(k: usize, single: bool) -> (usize, Vec<(Vec<usize>, bool)>) {
    let mut equations = Vec::new();
    for vertex in 0..4 {
        for sheet in 0..k {
            let mut vars = Vec::new();
            for (edge, &(lo, hi)) in BASE_EDGES.iter().enumerate() {
                if lo == vertex {
                    vars.push(edge * k + sheet);
                } else if hi == vertex {
                    vars.push(edge * k + inverse_perm(edge, sheet, k));
                }
            }
            let charge = if single { vertex == 0 && sheet == 0 } else { BASE_CHARGE[vertex] };
            equations.push((vars, charge));
        }
    }
    (6 * k, equations)
}

fn gf2_consistent(variable_count: usize, equations: &[(Vec<usize>, bool)]) -> bool {
    let mut rows: Vec<u64> = equations
        .iter()
        .map(|(vars, charge)| {
            let mut mask = 0u64;
            for &v in vars { mask |= 1 << v; }
            mask | (u64::from(*charge) << variable_count)
        })
        .collect(); // bit `variable_count` holds the right-hand side
    let mut rank = 0;
    for col in 0..variable_count {
        if let Some(pivot) = (rank..rows.len()).find(|&r| (rows[r] >> col) & 1 == 1) {
            rows.swap(rank, pivot);
            let pivot_row = rows[rank];
            for r in 0..rows.len() {
                if r != rank && (rows[r] >> col) & 1 == 1 { rows[r] ^= pivot_row; }
            }
            rank += 1;
        }
    }
    !rows.iter().any(|&row| row & ((1 << variable_count) - 1) == 0 && (row >> variable_count) & 1 == 1)
}

fn incidence_ok(variable_count: usize, equations: &[(Vec<usize>, bool)]) -> bool {
    let mut count = vec![0usize; variable_count];
    for (vars, _) in equations { for &v in vars { count[v] += 1; } }
    count.iter().all(|&c| c == 2)
}

fn connected(k: usize) -> bool {
    let mut adj = vec![Vec::new(); 4 * k];
    let id = |v: usize, s: usize| v * k + s;
    for edge in 0..6 {
        let (lo, hi) = BASE_EDGES[edge];
        for sheet in 0..k {
            let a = id(lo, sheet);
            let b = id(hi, perm(edge, sheet, k));
            adj[a].push(b);
            adj[b].push(a);
        }
    }
    let mut seen = vec![false; 4 * k];
    let mut stack = vec![0usize];
    seen[0] = true;
    while let Some(u) = stack.pop() {
        for &w in &adj[u] { if !seen[w] { seen[w] = true; stack.push(w); } }
    }
    seen.iter().all(|&s| s)
}

fn main() {
    println!("k\tmode\tvars\tincidence2\tconnected\tcharge_parity\tparity_system");
    let mut failures = 0;
    for k in 2..=9 {
        for &(mode, single) in &[("copied", false), ("single", true)] {
            let (n, equations) = build(k, single);
            let parity = equations.iter().filter(|(_, charge)| *charge).count() % 2;
            let consistent = gf2_consistent(n, &equations);
            let predicted = if single { false } else { k % 2 == 0 };
            if consistent != predicted { failures += 1; }
            println!(
                "{k}\t{mode}\t{n}\t{}\t{}\t{parity}\t{}",
                incidence_ok(n, &equations),
                connected(k),
                if consistent { "SAT" } else { "UNSAT" }
            );
        }
    }
    println!(
        "prediction check: copied lift is SAT exactly for even k; single-sheet charge is always UNSAT; \
         mismatches = {failures}"
    );
}
