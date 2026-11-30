/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

type Edge = (usize, usize);

fn add_dummy(vertex_count: usize, edges: &[Edge]) -> (usize, Vec<Edge>) {
    let mut result = edges.to_vec();
    let dummy = vertex_count;
    result.extend((0..vertex_count).map(|vertex| (dummy, vertex)));
    (vertex_count + 1, result)
}

fn has_edge(matrix: &[Vec<bool>], left: usize, right: usize) -> bool {
    matrix[left][right]
}

fn closure(vertex_count: usize, edges: &[Edge]) -> (Vec<Vec<bool>>, usize) {
    let mut matrix = vec![vec![false; vertex_count]; vertex_count];
    for &(left, right) in edges {
        matrix[left][right] = true;
        matrix[right][left] = true;
    }

    let mut additions = 0;
    loop {
        let degrees: Vec<usize> = (0..vertex_count)
            .map(|vertex| matrix[vertex].iter().filter(|&&is_edge| is_edge).count())
            .collect();
        let mut new_edges = Vec::new();
        for left in 0..vertex_count {
            for right in left + 1..vertex_count {
                if !has_edge(&matrix, left, right)
                    && degrees[left] + degrees[right] >= vertex_count
                {
                    new_edges.push((left, right));
                }
            }
        }
        if new_edges.is_empty() {
            return (matrix, additions);
        }
        for (left, right) in new_edges {
            matrix[left][right] = true;
            matrix[right][left] = true;
            additions += 1;
        }
    }
}

fn complete(matrix: &[Vec<bool>]) -> bool {
    (0..matrix.len()).all(|left| {
        (0..matrix.len()).all(|right| left == right || matrix[left][right])
    })
}

fn triangle_edges(base: usize) -> Vec<Edge> {
    vec![(base, base + 1), (base + 1, base + 2), (base + 2, base)]
}

fn main() {
    // YES input: six-vertex path; its augmented graph still has missing edges
    // whose degree sums are below the closure threshold.
    let path_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)];
    let (path_n, path_augmented) = add_dummy(6, &path_edges);
    let (path_closed, path_added) = closure(path_n, &path_augmented);
    assert!(!complete(&path_closed));
    println!(
        "yes path P6: closure added {path_added}, complete={}",
        complete(&path_closed)
    );

    // NO input: disconnected triangles.
    let mut disconnected = triangle_edges(0);
    disconnected.extend(triangle_edges(3));
    let (disconnected_n, disconnected_augmented) = add_dummy(6, &disconnected);
    let (disconnected_closed, disconnected_added) =
        closure(disconnected_n, &disconnected_augmented);
    assert!(!complete(&disconnected_closed));
    println!(
        "no-path two triangles: closure added {disconnected_added}, complete={}",
        complete(&disconnected_closed)
    );

    // NO input: connected central triangle with three bridge-attached leaves.
    let mut connected = triangle_edges(0);
    for (base, attachment) in [(3, 0), (6, 1), (9, 2)] {
        connected.extend(triangle_edges(base));
        connected.push((attachment, base));
    }
    let (connected_n, connected_augmented) = add_dummy(12, &connected);
    let (connected_closed, connected_added) = closure(connected_n, &connected_augmented);
    assert!(!complete(&connected_closed));
    println!(
        "connected no-path triangle star: closure added {connected_added}, complete={}",
        complete(&connected_closed)
    );
}
