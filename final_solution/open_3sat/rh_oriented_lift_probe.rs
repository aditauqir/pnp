// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
//
// Small probe of a closer divisibility analogue to the RH lift argument.
// It uses oriented graph-incidence equations over Z/(2^s), not Boolean XOR.
// Build: rustc --edition=2021 -D warnings -O \
//   final_solution/open_3sat/rh_oriented_lift_probe.rs -o probes/bin/rh_oriented_lift_probe

#[derive(Clone, Copy, Debug)]
struct Edge {
    from: usize,
    to: usize,
}

fn vertex(base_vertex: usize, sheet: usize, sheets: usize) -> usize {
    base_vertex * sheets + sheet
}

fn cover(sheets: usize) -> (usize, Vec<Edge>) {
    assert!(sheets > 0);
    let base_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let mut edges = Vec::with_capacity(base_edges.len() * sheets);
    for (edge_id, (from, to)) in base_edges.into_iter().enumerate() {
        for sheet in 0..sheets {
            let target_sheet = if edge_id == 0 {
                (sheet + 1) % sheets
            } else {
                sheet
            };
            edges.push(Edge {
                from: vertex(from, sheet, sheets),
                to: vertex(to, target_sheet, sheets),
            });
        }
    }
    (4 * sheets, edges)
}

fn charges(vertices: usize, sheets: usize, copied: bool) -> Vec<u64> {
    let mut result = vec![0; vertices];
    let charged_sheets = if copied { 0..sheets } else { 0..1 };
    for sheet in charged_sheets {
        result[vertex(0, sheet, sheets)] = 1;
    }
    result
}

fn is_connected(vertices: usize, edges: &[Edge]) -> bool {
    let mut adjacency = vec![Vec::new(); vertices];
    for edge in edges {
        adjacency[edge.from].push(edge.to);
        adjacency[edge.to].push(edge.from);
    }
    let mut seen = vec![false; vertices];
    let mut stack = vec![0];
    seen[0] = true;
    while let Some(current) = stack.pop() {
        for &next in &adjacency[current] {
            if !seen[next] {
                seen[next] = true;
                stack.push(next);
            }
        }
    }
    seen.into_iter().all(|visited| visited)
}

/// Solve the oriented incidence equations over Z/modulus by a spanning tree.
/// An edge contributes +x at `from` and -x at `to`.
fn solve_incidence(vertices: usize, edges: &[Edge], rhs: &[u64], modulus: u64) -> Option<Vec<u64>> {
    assert_eq!(rhs.len(), vertices);
    assert!(modulus > 1);
    if rhs.iter().sum::<u64>() % modulus != 0 {
        return None;
    }

    let mut adjacency = vec![Vec::new(); vertices];
    for (edge_id, edge) in edges.iter().enumerate() {
        adjacency[edge.from].push((edge.to, edge_id));
        adjacency[edge.to].push((edge.from, edge_id));
    }

    let root = 0;
    let mut parent = vec![None; vertices];
    parent[root] = Some((root, usize::MAX));
    let mut order = vec![root];
    let mut cursor = 0;
    while cursor < order.len() {
        let current = order[cursor];
        cursor += 1;
        for &(next, edge_id) in &adjacency[current] {
            if parent[next].is_none() {
                parent[next] = Some((current, edge_id));
                order.push(next);
            }
        }
    }
    if order.len() != vertices {
        return None;
    }

    let mut subtree_charge = rhs.to_vec();
    let mut values = vec![0; edges.len()];
    for &child in order.iter().skip(1).rev() {
        let (parent_vertex, edge_id) = parent[child].expect("visited non-root has parent");
        let child_charge = subtree_charge[child] % modulus;
        let edge = edges[edge_id];
        // Summing equations in this subtree leaves only its parent edge.
        values[edge_id] = if edge.from == child {
            child_charge
        } else {
            (modulus - child_charge) % modulus
        };
        subtree_charge[parent_vertex] =
            (subtree_charge[parent_vertex] + subtree_charge[child]) % modulus;
    }
    if verify(vertices, edges, rhs, modulus, &values) {
        Some(values)
    } else {
        None
    }
}

fn verify(vertices: usize, edges: &[Edge], rhs: &[u64], modulus: u64, values: &[u64]) -> bool {
    if values.len() != edges.len() {
        return false;
    }
    let mut lhs = vec![0; vertices];
    for (edge, &value) in edges.iter().zip(values) {
        let value = value % modulus;
        lhs[edge.from] = (lhs[edge.from] + value) % modulus;
        lhs[edge.to] = (lhs[edge.to] + modulus - value) % modulus;
    }
    lhs.iter()
        .zip(rhs)
        .all(|(&actual, &wanted)| actual == wanted % modulus)
}

fn main() {
    println!("s\tmodulus\tfirst_copied_sat_sheets\tvariables_at_first_sat");
    for bits in 1..=6 {
        let modulus = 1_u64 << bits;
        let first_sat = (1..=modulus as usize)
            .find(|&sheets| {
                let (vertices, edges) = cover(sheets);
                let rhs = charges(vertices, sheets, true);
                solve_incidence(vertices, &edges, &rhs, modulus).is_some()
            })
            .expect("the modulus-sheet cover must satisfy the total-charge condition");
        assert_eq!(first_sat as u64, modulus);

        for sheets in 1..=modulus as usize {
            let (vertices, edges) = cover(sheets);
            assert!(is_connected(vertices, &edges), "cover must be connected");

            let copied = charges(vertices, sheets, true);
            let copied_model = solve_incidence(vertices, &edges, &copied, modulus);
            assert_eq!(copied_model.is_some(), sheets as u64 % modulus == 0);
            if let Some(model) = copied_model {
                assert!(verify(vertices, &edges, &copied, modulus, &model));
            }

            let single = charges(vertices, sheets, false);
            assert!(solve_incidence(vertices, &edges, &single, modulus).is_none());
        }

        println!("{bits}\t{modulus}\t{first_sat}\t{}", 6 * first_sat);
    }
}
