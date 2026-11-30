/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

type Edge = (usize, usize);

fn component_count(vertex_count: usize, edges: &[Edge], removed: usize) -> usize {
    let mut seen = removed;
    let mut count = 0;
    for start in 0..vertex_count {
        if removed & (1_usize << start) != 0 || seen & (1_usize << start) != 0 {
            continue;
        }
        count += 1;
        seen |= 1_usize << start;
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
                    let bit = 1_usize << next;
                    if seen & bit == 0 {
                        seen |= bit;
                        queue.push(next);
                    }
                }
            }
        }
    }
    count
}

fn first_cut_violation(vertex_count: usize, edges: &[Edge]) -> Option<(usize, usize, usize)> {
    (0..(1_usize << vertex_count)).find_map(|removed| {
        let components = component_count(vertex_count, edges, removed);
        let bound = removed.count_ones() as usize + 1;
        (components > bound).then_some((removed, components, bound))
    })
}

fn triangle_edges(base: usize) -> Vec<Edge> {
    vec![(base, base + 1), (base + 1, base + 2), (base + 2, base)]
}

fn main() {
    let path = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)];
    let k_two_four: Vec<Edge> = (0..2)
        .flat_map(|left| (2..6).map(move |right| (left, right)))
        .collect();
    let mut disconnected = triangle_edges(0);
    disconnected.extend(triangle_edges(3));
    let mut connected_star = triangle_edges(0);
    for (base, attachment) in [(3, 0), (6, 1), (9, 2)] {
        connected_star.extend(triangle_edges(base));
        connected_star.push((attachment, base));
    }

    let path_violation = first_cut_violation(6, &path);
    let k24_violation = first_cut_violation(6, &k_two_four);
    let disconnected_violation = first_cut_violation(6, &disconnected);
    let star_violation = first_cut_violation(12, &connected_star);
    assert!(path_violation.is_none());
    assert_eq!(k24_violation, Some((3, 4, 3)));
    assert_eq!(disconnected_violation, Some((0, 2, 1)));
    assert!(star_violation.is_none());

    println!("P6 YES: no cut-bound violation");
    println!("K2,4 NO: cut mask 3 leaves 4 components, bound is 3");
    println!("two triangles NO: empty cut leaves 2 components, bound is 1");
    println!("connected triangle-star NO: passes all 2^12 cut checks");
}
