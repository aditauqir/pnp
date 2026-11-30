// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
// Small exhaustive check for the graph-cover example in rh_method_transfer.md.

type Clause = Vec<i8>;

fn parity_cnf(edges: &[(usize, usize)], rhs: &[u8]) -> Vec<Clause> {
    let mut clauses = Vec::new();
    for (vertex, &target) in rhs.iter().enumerate() {
        let incident: Vec<usize> = edges
            .iter()
            .enumerate()
            .filter_map(|(edge, &(a, b))| {
                if a == vertex || b == vertex {
                    Some(edge)
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(incident.len(), 3);

        // One three-literal clause excludes each of the four wrong patterns.
        for pattern in 0u8..8 {
            if (pattern.count_ones() as u8) & 1 == target {
                continue;
            }
            let clause = incident
                .iter()
                .enumerate()
                .map(|(position, &edge)| {
                    let bit = (pattern >> position) & 1;
                    if bit == 0 {
                        (edge as i8) + 1
                    } else {
                        -((edge as i8) + 1)
                    }
                })
                .collect();
            clauses.push(clause);
        }
    }
    clauses
}

fn find_model(variable_count: usize, clauses: &[Clause]) -> Option<Vec<u8>> {
    assert!(variable_count < 64);
    for mask in 0u64..(1u64 << variable_count) {
        let model: Vec<u8> = (0..variable_count)
            .map(|index| ((mask >> index) & 1) as u8)
            .collect();
        let satisfies = clauses.iter().all(|clause| {
            clause.iter().any(|literal| {
                let index = literal.unsigned_abs() as usize - 1;
                if *literal > 0 {
                    model[index] == 1
                } else {
                    model[index] == 0
                }
            })
        });
        if satisfies {
            return Some(model);
        }
    }
    None
}

fn main() {
    // K4, with one odd vertex charge. Every edge appears at both endpoints.
    let base_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let base_rhs = [1, 0, 0, 0];
    let base_cnf = parity_cnf(&base_edges, &base_rhs);
    assert_eq!(base_cnf.len(), 16);
    assert!(find_model(6, &base_cnf).is_none());

    // Connected two-sheet cover, switching sheets on edge (0,1).
    let mut lifted_edges = Vec::new();
    for &(a, b) in &base_edges {
        let switch = usize::from((a, b) == (0, 1));
        for sheet in 0..2 {
            lifted_edges.push((2 * a + sheet, 2 * b + (sheet ^ switch)));
        }
    }
    let lifted_rhs: Vec<u8> = base_rhs
        .iter()
        .flat_map(|&charge| [charge, charge])
        .collect();
    let lifted_cnf = parity_cnf(&lifted_edges, &lifted_rhs);
    assert_eq!(lifted_cnf.len(), 32);
    let model = find_model(12, &lifted_cnf).expect("the lifted system should be satisfiable");
    let mask: u64 = model
        .iter()
        .enumerate()
        .fold(0, |bits, (index, &value)| bits | ((value as u64) << index));
    assert_eq!(mask, 70);

    println!("base K4: 6 variables, 16 clauses, UNSAT");
    println!("connected 2-cover: 12 variables, 32 clauses, SAT");
    println!("lifted witness mask: {mask}");
}
