/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Exact balanced meet-in-the-middle TSP. A cycle is cut into two paths from
city 0, and their complementary vertex sets are joined by one edge.
*/

use std::collections::HashMap;
use std::io::{self, Read};

type Layer = HashMap<(u64, usize), u128>;

fn parse(input: &str) -> Result<(usize, u128, Vec<u64>), String> {
    let mut words = input.split_whitespace();
    let n = words
        .next()
        .ok_or("missing vertex count")?
        .parse::<usize>()
        .map_err(|_| "bad vertex count")?;
    let bound = words
        .next()
        .ok_or("missing cost bound")?
        .parse::<u128>()
        .map_err(|_| "bad cost bound")?;
    if !(3..=63).contains(&n) {
        return Err("meet_in_middle.rs supports 3 to 63 cities".into());
    }
    let count = n.checked_mul(n).ok_or("matrix size overflow")?;
    let mut costs = Vec::with_capacity(count);
    for _ in 0..count {
        costs.push(
            words
                .next()
                .ok_or("missing matrix entry")?
                .parse::<u64>()
                .map_err(|_| "edge costs must be nonnegative 64-bit integers")?,
        );
    }
    if words.next().is_some() {
        return Err("extra input after the matrix".into());
    }
    for i in 0..n {
        for j in 0..n {
            if costs[i * n + j] != costs[j * n + i] {
                return Err("the TSP cost matrix must be symmetric".into());
            }
        }
    }
    Ok((n, bound, costs))
}

#[inline]
fn edge(costs: &[u64], n: usize, from_nonroot: usize, to_nonroot: usize) -> u64 {
    costs[(from_nonroot + 1) * n + (to_nonroot + 1)]
}

fn next_layer(previous: &Layer, n: usize, nonroot: usize, size: usize, costs: &[u64]) -> Layer {
    let mut current = Layer::new();
    let mask_limit = 1u64 << nonroot;
    for mask in 1..mask_limit {
        if mask.count_ones() as usize != size {
            continue;
        }
        let mut last_bits = mask;
        while last_bits != 0 {
            let last = last_bits.trailing_zeros() as usize;
            last_bits &= last_bits - 1;
            let previous_mask = mask ^ (1u64 << last);
            let mut predecessor_bits = previous_mask;
            let mut best = u128::MAX;
            while predecessor_bits != 0 {
                let predecessor = predecessor_bits.trailing_zeros() as usize;
                predecessor_bits &= predecessor_bits - 1;
                if let Some(&prefix) = previous.get(&(previous_mask, predecessor)) {
                    let candidate = prefix + edge(costs, n, predecessor, last) as u128;
                    best = best.min(candidate);
                }
            }
            if best != u128::MAX {
                current.insert((mask, last), best);
            }
        }
    }
    current
}

fn solve(n: usize, costs: &[u64]) -> u128 {
    let nonroot = n - 1;
    let left_size = nonroot / 2;
    let right_size = nonroot - left_size;
    let largest_layer = right_size;

    let mut layer = Layer::with_capacity(nonroot);
    for city in 0..nonroot {
        layer.insert(
            (1u64 << city, city),
            costs[city + 1] as u128,
        );
    }

    let mut left_paths = if left_size == 1 {
        Some(layer.clone())
    } else {
        None
    };
    let mut right_paths = if right_size == 1 {
        Some(layer.clone())
    } else {
        None
    };

    for size in 2..=largest_layer {
        let next = next_layer(&layer, n, nonroot, size, costs);
        if size == left_size {
            left_paths = Some(next.clone());
        }
        if size == right_size {
            right_paths = Some(next.clone());
        }
        layer = next;
    }

    let left_paths = left_paths.expect("left path layer was computed");
    let right_paths = right_paths.expect("right path layer was computed");
    let all_nonroot = (1u64 << nonroot) - 1;
    let mut optimum = u128::MAX;

    for (&(left_mask, left_end), &left_cost) in &left_paths {
        let right_mask = all_nonroot ^ left_mask;
        let mut right_bits = right_mask;
        while right_bits != 0 {
            let right_end = right_bits.trailing_zeros() as usize;
            right_bits &= right_bits - 1;
            if let Some(&right_cost) = right_paths.get(&(right_mask, right_end)) {
                let candidate = left_cost
                    + edge(costs, n, left_end, right_end) as u128
                    + right_cost;
                optimum = optimum.min(candidate);
            }
        }
    }

    assert_ne!(optimum, u128::MAX, "a complete graph has a Hamiltonian cycle");
    optimum
}

fn main() -> Result<(), String> {
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|error| format!("could not read stdin: {error}"))?;
    let (n, bound, costs) = parse(&input)?;
    let optimum = solve(n, &costs);
    if optimum <= bound {
        println!("YES cost={optimum}");
    } else {
        println!("NO optimum={optimum}");
    }
    Ok(())
}
