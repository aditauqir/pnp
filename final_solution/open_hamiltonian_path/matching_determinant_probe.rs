/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

// A small falsification probe for the cycle-cover/matching shortcut.
// It uses two disjoint triangles: every vertex has a selected in-edge and
// out-edge, and the adjacency determinant is nonzero, but the graph is split.

const PRIME: u64 = 101;

fn pow_mod(mut base: u64, mut exponent: u64) -> u64 {
    let mut result = 1;
    while exponent != 0 {
        if exponent & 1 != 0 {
            result = result * base % PRIME;
        }
        base = base * base % PRIME;
        exponent >>= 1;
    }
    result
}

fn determinant_mod(mut matrix: Vec<Vec<u64>>) -> u64 {
    let size = matrix.len();
    assert!(matrix.iter().all(|row| row.len() == size));
    let mut determinant = 1;

    for column in 0..size {
        let Some(pivot_row) = (column..size).find(|&row| matrix[row][column] != 0) else {
            return 0;
        };
        if pivot_row != column {
            matrix.swap(pivot_row, column);
            determinant = (PRIME - determinant) % PRIME;
        }

        let pivot = matrix[column][column];
        determinant = determinant * pivot % PRIME;
        let inverse = pow_mod(pivot, PRIME - 2);
        for row in column + 1..size {
            let factor = matrix[row][column] * inverse % PRIME;
            for col in column..size {
                let subtract = factor * matrix[column][col] % PRIME;
                matrix[row][col] = (matrix[row][col] + PRIME - subtract) % PRIME;
            }
        }
    }
    determinant
}

fn adjacency(vertex_count: usize, edges: &[(usize, usize)]) -> Vec<u64> {
    let mut neighbors = vec![0_u64; vertex_count];
    for &(left, right) in edges {
        neighbors[left] |= 1_u64 << right;
        neighbors[right] |= 1_u64 << left;
    }
    neighbors
}

fn cycle_cover_valid(
    vertex_count: usize,
    edges: &[(usize, usize)],
    arcs: &[(usize, usize)],
) -> bool {
    let mut indegree = vec![0_u8; vertex_count];
    let mut outdegree = vec![0_u8; vertex_count];
    for &(from, to) in arcs {
        let present = edges
            .iter()
            .any(|&(left, right)| (left == from && right == to) || (left == to && right == from));
        if !present {
            return false;
        }
        outdegree[from] += 1;
        indegree[to] += 1;
    }
    indegree.iter().all(|&degree| degree == 1)
        && outdegree.iter().all(|&degree| degree == 1)
}

fn connected(vertex_count: usize, edges: &[(usize, usize)]) -> bool {
    if vertex_count == 0 {
        return true;
    }
    let neighbors = adjacency(vertex_count, edges);
    let mut seen = 1_u64;
    let mut frontier = 1_u64;
    while frontier != 0 {
        let vertex = frontier.trailing_zeros() as usize;
        frontier &= frontier - 1;
        let fresh = neighbors[vertex] & !seen;
        seen |= fresh;
        frontier |= fresh;
    }
    seen.count_ones() as usize == vertex_count
}

fn has_hamiltonian_path(neighbors: &[u64]) -> bool {
    let vertex_count = neighbors.len();
    let state_count = 1_usize << vertex_count;
    let mut ends = vec![0_u64; state_count];
    for vertex in 0..vertex_count {
        ends[1_usize << vertex] = 1_u64 << vertex;
    }
    for mask in 1..state_count {
        let mut current_ends = ends[mask];
        while current_ends != 0 {
            let last = current_ends.trailing_zeros() as usize;
            current_ends &= current_ends - 1;
            let mut nexts = neighbors[last] & !(mask as u64);
            while nexts != 0 {
                let next = nexts.trailing_zeros() as usize;
                nexts &= nexts - 1;
                ends[mask | (1_usize << next)] |= 1_u64 << next;
            }
        }
    }
    ends[state_count - 1] != 0
}

fn determinant_example() {
    let vertex_count = 6;
    let edges = [
        (0, 1), (1, 2), (2, 0), // first triangle
        (3, 4), (4, 5), (5, 3), // second triangle
    ];
    let selected_arcs = [
        (0, 1), (1, 2), (2, 0), // cycle one
        (3, 4), (4, 5), (5, 3), // cycle two
    ];
    assert!(cycle_cover_valid(vertex_count, &edges, &selected_arcs));

    let mut adjacency = vec![vec![0_u64; vertex_count]; vertex_count];
    for &(left, right) in &edges {
        adjacency[left][right] = 1;
        adjacency[right][left] = 1;
    }
    let determinant = determinant_mod(adjacency);

    // The two connected components are explicit: no edge crosses {0,1,2}.
    assert!(!edges
        .iter()
        .any(|&(left, right)| (left < 3) != (right < 3)));

    println!("selected cycle cover: PASS (two separate 3-cycles)");
    println!("adjacency determinant mod {PRIME}: {determinant}");
    println!("graph connected: NO");
    println!("Hamiltonian path: NO (a path cannot cross components)");
}

fn connected_example() {
    // A central triangle with three triangle leaves, each joined by one bridge.
    let mut edges = vec![(0, 1), (1, 2), (2, 0)];
    let mut arcs = vec![(0, 1), (1, 2), (2, 0)];
    for (base, attachment) in [(3, 0), (6, 1), (9, 2)] {
        edges.extend([(base, base + 1), (base + 1, base + 2), (base + 2, base)]);
        arcs.extend([(base, base + 1), (base + 1, base + 2), (base + 2, base)]);
        edges.push((attachment, base));
    }
    assert!(connected(12, &edges));
    assert!(cycle_cover_valid(12, &edges, &arcs));
    assert!(!has_hamiltonian_path(&adjacency(12, &edges)));
    println!("connected graph with four separate triangle cycles: cycle cover PASS");
    println!("Hamiltonian path by exact subset check: NO");
}

fn main() {
    determinant_example();
    connected_example();
}
