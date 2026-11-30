/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

type Edge = (usize, usize);

fn component_count(vertex_count: usize, edges: &[Edge], removed: Option<usize>) -> usize {
    let mut seen = vec![false; vertex_count];
    if let Some(vertex) = removed {
        seen[vertex] = true;
    }
    let mut components = 0;
    for start in 0..vertex_count {
        if seen[start] {
            continue;
        }
        components += 1;
        seen[start] = true;
        let mut queue = vec![start];
        let mut cursor = 0;
        while cursor < queue.len() {
            let current = queue[cursor];
            cursor += 1;
            for &(left, right) in edges {
                let next = if left == current {
                    Some(right)
                } else if right == current {
                    Some(left)
                } else {
                    None
                };
                if let Some(next) = next {
                    if !seen[next] {
                        seen[next] = true;
                        queue.push(next);
                    }
                }
            }
        }
    }
    components
}

fn passes_single_cut_condition(vertex_count: usize, edges: &[Edge]) -> bool {
    component_count(vertex_count, edges, None) <= 1
        && (0..vertex_count).all(|vertex| {
            component_count(vertex_count, edges, Some(vertex)) <= 2
        })
}

fn has_hamiltonian_path(vertex_count: usize, edges: &[Edge]) -> bool {
    let mut neighbors = vec![0_u64; vertex_count];
    for &(left, right) in edges {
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

fn triangle_edges(base: usize) -> Vec<Edge> {
    vec![(base, base + 1), (base + 1, base + 2), (base + 2, base)]
}

fn main() {
    let path = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)];
    assert!(passes_single_cut_condition(6, &path));
    assert!(has_hamiltonian_path(6, &path));

    let k_two_four: Vec<Edge> = (0..2)
        .flat_map(|left| (2..6).map(move |right| (left, right)))
        .collect();
    assert!(passes_single_cut_condition(6, &k_two_four));
    assert!(!has_hamiltonian_path(6, &k_two_four));

    let mut disconnected = triangle_edges(0);
    disconnected.extend(triangle_edges(3));
    assert!(!passes_single_cut_condition(6, &disconnected));

    let mut connected_no_path = triangle_edges(0);
    for (base, attachment) in [(3, 0), (6, 1), (9, 2)] {
        connected_no_path.extend([
            (base, base + 1),
            (base + 1, base + 2),
            (base + 2, base),
            (attachment, base),
        ]);
    }
    assert!(passes_single_cut_condition(12, &connected_no_path));
    assert!(!has_hamiltonian_path(12, &connected_no_path));

    println!("P6 YES: passes single-vertex cut condition");
    println!("K2,4 NO: passes it too (2-connected counterexample)");
    println!("disconnected triangles: rejected");
    println!("connected triangle-star NO: passes it too");
}
