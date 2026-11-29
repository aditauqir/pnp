/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process;

// One u64 stores all possible last vertices for a subset. Keep the default
// memory cap explicit because the number of subsets doubles for every vertex.
const MAX_STATE_BYTES: usize = 256 * 1024 * 1024;

fn adjacency(vertex_count: usize, edges: &[(usize, usize)]) -> Result<Vec<u64>, String> {
    if vertex_count > 63 {
        return Err("this bit-mask implementation supports at most 63 vertices".into());
    }

    let mut neighbors = vec![0_u64; vertex_count];
    for &(left, right) in edges {
        if left >= vertex_count || right >= vertex_count {
            return Err(format!(
                "edge ({left}, {right}) uses a vertex outside 0..{vertex_count}"
            ));
        }
        if left != right {
            neighbors[left] |= 1_u64 << right;
            neighbors[right] |= 1_u64 << left;
        }
    }
    Ok(neighbors)
}

/// Check a proposed ordering of every graph vertex.
pub fn verify_path(
    vertex_count: usize,
    edges: &[(usize, usize)],
    path: &[usize],
) -> Result<bool, String> {
    let neighbors = adjacency(vertex_count, edges)?;
    if vertex_count == 0 || path.len() != vertex_count {
        return Ok(false);
    }

    let mut seen = 0_u64;
    for &vertex in path {
        if vertex >= vertex_count {
            return Ok(false);
        }
        let bit = 1_u64 << vertex;
        if seen & bit != 0 {
            return Ok(false);
        }
        seen |= bit;
    }

    Ok(path
        .windows(2)
        .all(|pair| neighbors[pair[0]] & (1_u64 << pair[1]) != 0))
}

/// Return one Hamiltonian path, or `None` if none exists.
///
/// The recurrence stores `reachable[mask]` as a bit set of vertices that can
/// be the final vertex of a path visiting exactly `mask`. It is exact and
/// exponential: O(n^2 2^n) bit operations and O(2^n) machine words.
pub fn solve(
    vertex_count: usize,
    edges: &[(usize, usize)],
) -> Result<Option<Vec<usize>>, String> {
    let neighbors = adjacency(vertex_count, edges)?;
    if vertex_count == 0 {
        return Ok(None);
    }

    let mask_count = 1_usize
        .checked_shl(vertex_count as u32)
        .ok_or_else(|| "subset table size overflows this machine".to_string())?;
    let bytes = mask_count
        .checked_mul(std::mem::size_of::<u64>())
        .ok_or_else(|| "subset table byte size overflows this machine".to_string())?;
    if bytes > MAX_STATE_BYTES {
        return Err(format!(
            "exact subset search needs {bytes} bytes; limit is {MAX_STATE_BYTES} bytes"
        ));
    }

    let mut reachable = Vec::new();
    reachable
        .try_reserve_exact(mask_count)
        .map_err(|error| format!("could not allocate subset table: {error}"))?;
    reachable.resize(mask_count, 0_u64);

    for vertex in 0..vertex_count {
        reachable[1_usize << vertex] = 1_u64 << vertex;
    }

    for mask in 1..mask_count {
        let mut ends = reachable[mask];
        while ends != 0 {
            let end = ends.trailing_zeros() as usize;
            ends &= ends - 1;

            let candidates = neighbors[end] & !(mask as u64);
            let mut next_vertices = candidates;
            while next_vertices != 0 {
                let next = next_vertices.trailing_zeros() as usize;
                next_vertices &= next_vertices - 1;
                reachable[mask | (1_usize << next)] |= 1_u64 << next;
            }
        }
    }

    let full_mask = mask_count - 1;
    let endpoints = reachable[full_mask];
    if endpoints == 0 {
        return Ok(None);
    }

    let mut mask = full_mask;
    let mut end = endpoints.trailing_zeros() as usize;
    let mut reversed = Vec::with_capacity(vertex_count);
    loop {
        reversed.push(end);
        let end_bit = 1_usize << end;
        if mask == end_bit {
            break;
        }

        let previous_mask = mask ^ end_bit;
        let previous_ends = reachable[previous_mask] & neighbors[end];
        if previous_ends == 0 {
            return Err("internal subset recurrence invariant failed".into());
        }
        end = previous_ends.trailing_zeros() as usize;
        mask = previous_mask;
    }
    reversed.reverse();
    debug_assert!(verify_path(vertex_count, edges, &reversed).unwrap_or(false));
    Ok(Some(reversed))
}

fn parse_graph(input: &str) -> Result<(usize, Vec<(usize, usize)>), String> {
    let mut words = input.split_whitespace();
    let vertex_count = words
        .next()
        .ok_or_else(|| "missing vertex count".to_string())?
        .parse::<usize>()
        .map_err(|_| "invalid vertex count".to_string())?;
    let edge_count = words
        .next()
        .ok_or_else(|| "missing edge count".to_string())?
        .parse::<usize>()
        .map_err(|_| "invalid edge count".to_string())?;

    let mut edges = Vec::new();
    edges
        .try_reserve_exact(edge_count)
        .map_err(|error| format!("could not allocate edge list: {error}"))?;
    for index in 0..edge_count {
        let left = words
            .next()
            .ok_or_else(|| format!("missing first endpoint for edge {}", index + 1))?
            .parse::<usize>()
            .map_err(|_| format!("invalid first endpoint for edge {}", index + 1))?;
        let right = words
            .next()
            .ok_or_else(|| format!("missing second endpoint for edge {}", index + 1))?
            .parse::<usize>()
            .map_err(|_| format!("invalid second endpoint for edge {}", index + 1))?;
        edges.push((left, right));
    }
    if words.next().is_some() {
        return Err("extra data after the declared edges".into());
    }
    Ok((vertex_count, edges))
}

fn run() -> Result<(), String> {
    let path = env::args()
        .nth(1)
        .ok_or_else(|| "usage: hamiltonian-path <input.graph>".to_string())?;
    let input = fs::read_to_string(&path).map_err(|error| format!("{path}: {error}"))?;
    let (vertex_count, edges) = parse_graph(&input)?;
    match solve(vertex_count, &edges)? {
        None => println!("NO"),
        Some(path) => {
            println!("YES");
            println!(
                "{}",
                path.iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            );
        }
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("error: {error}");
        process::exit(2);
    }
}
