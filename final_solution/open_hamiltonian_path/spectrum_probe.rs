/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

type Edge = (usize, usize);

fn adjacency(vertex_count: usize, edges: &[Edge]) -> Vec<Vec<i128>> {
    let mut matrix = vec![vec![0_i128; vertex_count]; vertex_count];
    for &(left, right) in edges {
        matrix[left][right] = 1;
        matrix[right][left] = 1;
    }
    matrix
}

fn multiply(left: &[Vec<i128>], right: &[Vec<i128>]) -> Vec<Vec<i128>> {
    let size = left.len();
    let mut product = vec![vec![0_i128; size]; size];
    for row in 0..size {
        for middle in 0..size {
            if left[row][middle] == 0 {
                continue;
            }
            for column in 0..size {
                product[row][column] += left[row][middle] * right[middle][column];
            }
        }
    }
    product
}

fn characteristic_coefficients(matrix: &[Vec<i128>]) -> Vec<i128> {
    let size = matrix.len();
    let mut powers = matrix.to_vec();
    let mut traces = vec![0_i128; size + 1];
    for exponent in 1..=size {
        traces[exponent] = (0..size).map(|i| powers[i][i]).sum();
        if exponent < size {
            powers = multiply(&powers, matrix);
        }
    }

    // Newton identities recover the characteristic polynomial from traces.
    let mut elementary = vec![0_i128; size + 1];
    elementary[0] = 1;
    for degree in 1..=size {
        let mut sum = 0_i128;
        for exponent in 1..=degree {
            let term = elementary[degree - exponent] * traces[exponent];
            if exponent % 2 == 1 {
                sum += term;
            } else {
                sum -= term;
            }
        }
        assert_eq!(sum % degree as i128, 0);
        elementary[degree] = sum / degree as i128;
    }
    (0..=size)
        .map(|degree| {
            if degree % 2 == 0 {
                elementary[degree]
            } else {
                -elementary[degree]
            }
        })
        .collect()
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

fn valid_path(vertex_count: usize, edges: &[Edge], path: &[usize]) -> bool {
    path.len() == vertex_count
        && path.iter().copied().collect::<std::collections::HashSet<_>>().len()
            == vertex_count
        && path.windows(2).all(|pair| {
            edges
                .iter()
                .any(|&(left, right)| (left == pair[0] && right == pair[1])
                    || (left == pair[1] && right == pair[0]))
        })
}

fn main() {
    // Exact adjacency-spectrum collision found by exhaustive six-vertex search.
    let no_path = [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3),
    ];
    let yes_path = [
        (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3),
    ];
    let witness = [4, 1, 3, 2, 0, 5];

    let no_coefficients = characteristic_coefficients(&adjacency(6, &no_path));
    let yes_coefficients = characteristic_coefficients(&adjacency(6, &yes_path));
    assert_eq!(no_coefficients, yes_coefficients);
    assert!(!has_hamiltonian_path(6, &no_path));
    assert!(valid_path(6, &yes_path, &witness));
    assert!(has_hamiltonian_path(6, &yes_path));

    println!("same exact characteristic polynomial: {no_coefficients:?}");
    println!("first graph Hamiltonian path: NO");
    println!("second graph Hamiltonian path: YES, witness {witness:?}");
}
