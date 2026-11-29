/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Exact Held-Karp subset dynamic program for decision TSP.
This baseline is exponential and does not prove P = NP.
*/

use std::env;
use std::fs;
use std::io::{self, Read};

const MAX_VERTICES: usize = 63;
const MAX_DP_BYTES: usize = 512 * 1024 * 1024;
const INF: u128 = u128::MAX;

#[derive(Debug)]
struct Answer {
    cost: u128,
    tour: Vec<usize>,
}

fn parse_input(input: &str) -> Result<(usize, u128, Vec<u64>), String> {
    let mut words = input.split_whitespace();
    let n: usize = words
        .next()
        .ok_or("missing vertex count")?
        .parse()
        .map_err(|_| "vertex count must be an integer")?;
    let bound: u128 = words
        .next()
        .ok_or("missing cost bound")?
        .parse()
        .map_err(|_| "cost bound must be a nonnegative integer")?;

    if n == 0 {
        return Err("the input must contain at least one vertex".into());
    }
    if n > MAX_VERTICES {
        return Err(format!(
            "this bit-mask build supports at most {MAX_VERTICES} vertices"
        ));
    }

    let edge_count = n.checked_mul(n).ok_or("matrix size overflow")?;
    let mut weights = Vec::with_capacity(edge_count);
    for _ in 0..edge_count {
        let token = words.next().ok_or("missing matrix entry")?;
        weights.push(
            token
                .parse::<u64>()
                .map_err(|_| "edge costs must be nonnegative 64-bit integers")?,
        );
    }
    for from in 0..n {
        for to in 0..n {
            if weights[from * n + to] != weights[to * n + from] {
                return Err("the TSP cost matrix must be symmetric".into());
            }
        }
    }
    if words.next().is_some() {
        return Err("extra input after the cost matrix".into());
    }

    Ok((n, bound, weights))
}

fn weight(weights: &[u64], n: usize, from: usize, to: usize) -> u64 {
    weights[from * n + to]
}

/// Return the cheapest cycle starting and ending at vertex 0, if it is within
/// `bound`. The returned tour lists each vertex once; the closing edge to 0 is
/// implicit. The matrix is directed and every off-diagonal edge is available.
fn held_karp(n: usize, bound: u128, weights: &[u64]) -> Result<Option<Answer>, String> {
    if n == 1 {
        return Ok(Some(Answer {
            cost: 0,
            tour: vec![0],
        }));
    }

    let other_count = n - 1;
    let mask_count = 1usize
        .checked_shl(other_count as u32)
        .ok_or("subset count overflow")?;
    let entry_count = mask_count
        .checked_mul(other_count)
        .ok_or("DP table size overflow")?;
    let bytes = entry_count
        .checked_mul(std::mem::size_of::<u128>() + std::mem::size_of::<u8>())
        .ok_or("DP byte count overflow")?;
    if bytes > MAX_DP_BYTES {
        return Err(format!(
            "DP table needs {bytes} bytes; this build caps it at {MAX_DP_BYTES} bytes"
        ));
    }

    let mut dp = Vec::new();
    dp.try_reserve_exact(entry_count)
        .map_err(|_| "could not reserve the DP cost table")?;
    dp.resize(entry_count, INF);
    let mut parent = Vec::new();
    parent
        .try_reserve_exact(entry_count)
        .map_err(|_| "could not reserve the DP parent table")?;
    parent.resize(entry_count, u8::MAX);

    let slot = |mask: usize, last: usize| mask * other_count + last;

    // Base: the path 0 -> (last + 1) visits a one-vertex subset.
    for last in 0..other_count {
        let mask = 1usize << last;
        dp[slot(mask, last)] = weight(weights, n, 0, last + 1) as u128;
    }

    // Recurrence: append `last` to a best path over the smaller subset.
    for mask in 1usize..mask_count {
        for last in 0..other_count {
            let last_bit = 1usize << last;
            if mask & last_bit == 0 || mask == last_bit {
                continue;
            }
            let previous_mask = mask ^ last_bit;
            let mut best = INF;
            let mut best_previous = u8::MAX;
            for previous in 0..other_count {
                if previous_mask & (1usize << previous) == 0 {
                    continue;
                }
                let prefix = dp[slot(previous_mask, previous)];
                if prefix == INF {
                    continue;
                }
                let candidate = prefix + weight(weights, n, previous + 1, last + 1) as u128;
                if candidate < best {
                    best = candidate;
                    best_previous = previous as u8;
                }
            }
            dp[slot(mask, last)] = best;
            parent[slot(mask, last)] = best_previous;
        }
    }

    let full = mask_count - 1;
    let mut best_cost = INF;
    let mut best_last = None;
    for last in 0..other_count {
        let path_cost = dp[slot(full, last)];
        if path_cost == INF {
            continue;
        }
        let cycle_cost = path_cost + weight(weights, n, last + 1, 0) as u128;
        if cycle_cost < best_cost {
            best_cost = cycle_cost;
            best_last = Some(last);
        }
    }

    let Some(mut last) = best_last.filter(|_| best_cost <= bound) else {
        return Ok(None);
    };

    let mut mask = full;
    let mut reversed = Vec::with_capacity(other_count);
    loop {
        reversed.push(last + 1);
        let previous_mask = mask ^ (1usize << last);
        if previous_mask == 0 {
            break;
        }
        let previous = parent[slot(mask, last)];
        if previous == u8::MAX {
            return Err("internal error: missing DP predecessor".into());
        }
        mask = previous_mask;
        last = previous as usize;
    }
    reversed.reverse();
    let mut tour = Vec::with_capacity(n);
    tour.push(0);
    tour.extend(reversed);

    Ok(Some(Answer {
        cost: best_cost,
        tour,
    }))
}

fn read_input() -> Result<String, String> {
    if let Some(path) = env::args().nth(1) {
        fs::read_to_string(path).map_err(|error| format!("could not read input file: {error}"))
    } else {
        let mut input = String::new();
        io::stdin()
            .read_to_string(&mut input)
            .map_err(|error| format!("could not read stdin: {error}"))?;
        Ok(input)
    }
}

fn run() -> Result<(), String> {
    let input = read_input()?;
    let (n, bound, weights) = parse_input(&input)?;
    match held_karp(n, bound, &weights)? {
        None => println!("NO"),
        Some(answer) => {
            println!("YES");
            println!("cost={}", answer.cost);
            let closed: Vec<String> = answer
                .tour
                .iter()
                .chain(answer.tour.first())
                .map(|vertex| vertex.to_string())
                .collect();
            println!("tour={}", closed.join("->"));
        }
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("error: {error}");
        std::process::exit(2);
    }
}
