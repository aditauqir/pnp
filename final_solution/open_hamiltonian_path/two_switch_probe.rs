/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

type Edge = (usize, usize);

fn has_edge(edges: &[Edge], left: usize, right: usize) -> bool {
    edges
        .iter()
        .any(|&(a, b)| (a == left && b == right) || (a == right && b == left))
}

fn can_merge_by_two_switch(
    graph: &[Edge],
    first_cycle: &[Edge],
    second_cycle: &[Edge],
) -> bool {
    first_cycle.iter().any(|&(a, b)| {
        second_cycle.iter().any(|&(c, d)| {
            (has_edge(graph, a, c) && has_edge(graph, b, d))
                || (has_edge(graph, a, d) && has_edge(graph, b, c))
        })
    })
}

fn valid_path(graph: &[Edge], vertex_count: usize, path: &[usize]) -> bool {
    path.len() == vertex_count
        && path.iter().copied().collect::<std::collections::HashSet<_>>().len()
            == vertex_count
        && path.windows(2).all(|pair| has_edge(graph, pair[0], pair[1]))
}

fn hamiltonian_path_dp(vertex_count: usize, graph: &[Edge]) -> bool {
    let mut neighbors = vec![0_u64; vertex_count];
    for &(left, right) in graph {
        neighbors[left] |= 1_u64 << right;
        neighbors[right] |= 1_u64 << left;
    }
    let mut reachable = vec![0_u64; 1_usize << vertex_count];
    for vertex in 0..vertex_count {
        reachable[1_usize << vertex] = 1_u64 << vertex;
    }
    for mask in 1..reachable.len() {
        let mut ends = reachable[mask];
        while ends != 0 {
            let end = ends.trailing_zeros() as usize;
            ends &= ends - 1;
            let mut nexts = neighbors[end] & !(mask as u64);
            while nexts != 0 {
                let next = nexts.trailing_zeros() as usize;
                nexts &= nexts - 1;
                reachable[mask | (1_usize << next)] |= 1_u64 << next;
            }
        }
    }
    reachable.last().copied().unwrap_or(0) != 0
}

fn connected(vertex_count: usize, graph: &[Edge]) -> bool {
    let mut neighbors = vec![Vec::new(); vertex_count];
    for &(left, right) in graph {
        neighbors[left].push(right);
        neighbors[right].push(left);
    }
    let mut seen = vec![false; vertex_count];
    let mut queue = vec![0];
    seen[0] = true;
    let mut cursor = 0;
    while cursor < queue.len() {
        let vertex = queue[cursor];
        cursor += 1;
        for &next in &neighbors[vertex] {
            if !seen[next] {
                seen[next] = true;
                queue.push(next);
            }
        }
    }
    seen.into_iter().all(|value| value)
}

fn main() {
    // The factor has two natural 5-cycles. The graph adds two cross edges and
    // two chords, giving the displayed Hamilton path but no legal 2-switch.
    let graph = vec![
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 6), (6, 7), (7, 8), (8, 9), (9, 5),
        (1, 4), (6, 9), (0, 5), (2, 7),
    ];
    let factor_a = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)];
    let factor_b = [(5, 6), (6, 7), (7, 8), (8, 9), (9, 5)];
    let path = [0, 5, 6, 9, 8, 7, 2, 3, 4, 1];
    assert!(valid_path(&graph, 10, &path));
    assert!(hamiltonian_path_dp(10, &graph));
    assert!(!can_merge_by_two_switch(&graph, &factor_a, &factor_b));

    let target_cycle_edges: Vec<Edge> = path
        .windows(2)
        .map(|pair| (pair[0], pair[1]))
        .chain(std::iter::once((*path.last().unwrap(), path[0])))
        .collect();
    let initial_factor: Vec<Edge> = factor_a.into_iter().chain(factor_b).collect();
    let removed = initial_factor
        .iter()
        .filter(|&&edge| !has_edge(&target_cycle_edges, edge.0, edge.1))
        .count();
    let added = target_cycle_edges
        .iter()
        .filter(|&&edge| !has_edge(&initial_factor, edge.0, edge.1))
        .count();
    assert_eq!((removed, added), (4, 4));

    let mut disconnected = vec![(0, 1), (1, 2), (2, 0)];
    disconnected.extend([(3, 4), (4, 5), (5, 3)]);
    assert!(!hamiltonian_path_dp(6, &disconnected));

    let mut connected_no_path = vec![(0, 1), (1, 2), (2, 0)];
    for (base, attachment) in [(3, 0), (6, 1), (9, 2)] {
        connected_no_path.extend([
            (base, base + 1),
            (base + 1, base + 2),
            (base + 2, base),
            (attachment, base),
        ]);
    }
    assert!(connected(12, &connected_no_path));
    assert!(!hamiltonian_path_dp(12, &connected_no_path));

    println!("known Hamilton path: YES");
    println!("initial factor cycles: 2");
    println!("direct 2-edge cycle merge: none");
    println!("a working exchange changes 4 edges in and 4 out");
    println!("disconnected and connected no-path examples: both rejected by baseline");
}
