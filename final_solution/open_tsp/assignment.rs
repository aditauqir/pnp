/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Polynomial assignment relaxation for TSP. It is a filter only, not a solver.
*/

use std::collections::HashSet;
use std::io::{self, Read};

const INF: i128 = 1_i128 << 120;

fn hungarian(cost: &[u64], n: usize, forbidden: &[bool]) -> Result<(u128, Vec<usize>), String> {
    // 1-indexed Hungarian algorithm for minimum-cost assignment.
    let mut row_potential = vec![0_i128; n + 1];
    let mut col_potential = vec![0_i128; n + 1];
    let mut matched_row = vec![0usize; n + 1];
    let mut previous_col = vec![0usize; n + 1];

    for row in 1..=n {
        matched_row[0] = row;
        let mut current_col = 0usize;
        let mut min_slack = vec![INF; n + 1];
        let mut used = vec![false; n + 1];
        loop {
            used[current_col] = true;
            let current_row = matched_row[current_col];
            let mut delta = INF;
            let mut next_col = 0usize;
            for col in 1..=n {
                if used[col] {
                    continue;
                }
                let edge_index = (current_row - 1) * n + (col - 1);
                if current_row != col && !forbidden[edge_index] {
                    let raw = cost[edge_index] as i128;
                    let slack = raw - row_potential[current_row] - col_potential[col];
                    if slack < min_slack[col] {
                        min_slack[col] = slack;
                        previous_col[col] = current_col;
                    }
                }
                if min_slack[col] < delta {
                    delta = min_slack[col];
                    next_col = col;
                }
            }
            if delta == INF {
                return Err("no cycle cover exists".into());
            }
            for col in 0..=n {
                if used[col] {
                    row_potential[matched_row[col]] += delta;
                    col_potential[col] -= delta;
                } else {
                    min_slack[col] -= delta;
                }
            }
            current_col = next_col;
            if matched_row[current_col] == 0 {
                break;
            }
        }
        loop {
            let prior_col = previous_col[current_col];
            matched_row[current_col] = matched_row[prior_col];
            current_col = prior_col;
            if current_col == 0 {
                break;
            }
        }
    }

    let mut successor = vec![usize::MAX; n];
    for col in 1..=n {
        successor[matched_row[col] - 1] = col - 1;
    }
    let total = successor
        .iter()
        .enumerate()
        .map(|(from, &to)| cost[from * n + to] as u128)
        .sum();
    Ok((total, successor))
}

fn one_cycle(successor: &[usize]) -> bool {
    if successor.is_empty() {
        return false;
    }
    let mut visited = vec![false; successor.len()];
    let mut city = 0usize;
    for _ in 0..successor.len() {
        if visited[city] {
            return false;
        }
        visited[city] = true;
        city = successor[city];
    }
    city == 0 && visited.into_iter().all(|seen| seen)
}

fn first_proper_cycle(successor: &[usize]) -> Option<Vec<(usize, usize)>> {
    let n = successor.len();
    let mut visited = vec![false; n];
    for start in 0..n {
        if visited[start] {
            continue;
        }
        let mut members = Vec::new();
        let mut city = start;
        while !visited[city] {
            visited[city] = true;
            members.push(city);
            city = successor[city];
        }
        if city != start {
            return None;
        }
        if members.len() < n {
            return Some(
                members
                    .into_iter()
                    .map(|from| (from, successor[from]))
                    .collect(),
            );
        }
    }
    None
}

fn tour_from_successor(successor: &[usize]) -> Vec<usize> {
    let mut tour = vec![0];
    let mut city = successor[0];
    while city != 0 {
        tour.push(city);
        city = successor[city];
    }
    tour
}

/// Exact branch-and-bound over forbidden arcs. Each node solves a minimum
/// assignment. If its cover has a proper cycle, every Hamiltonian tour must
/// omit at least one arc of that cycle, so recurse once per such omission.
fn exact_search(
    costs: &[u64],
    n: usize,
    bound: u128,
    forbidden: &mut [bool],
    seen: &mut HashSet<Vec<bool>>,
) -> Result<Option<(u128, Vec<usize>)>, String> {
    if !seen.insert(forbidden.to_vec()) {
        return Ok(None);
    }
    let (cover_cost, successor) = match hungarian(costs, n, forbidden) {
        Ok(answer) => answer,
        Err(error) if error == "no cycle cover exists" => return Ok(None),
        Err(error) => return Err(error),
    };
    if cover_cost > bound {
        return Ok(None);
    }
    if one_cycle(&successor) {
        return Ok(Some((cover_cost, tour_from_successor(&successor))));
    }

    let cycle = first_proper_cycle(&successor)
        .ok_or("internal error: assignment is not a collection of cycles")?;
    for (from, to) in cycle {
        let edge = from * n + to;
        forbidden[edge] = true;
        let result = exact_search(costs, n, bound, forbidden, seen);
        forbidden[edge] = false;
        let found = result?;
        if found.is_some() {
            return Ok(found);
        }
    }
    Ok(None)
}

fn main() -> Result<(), String> {
    let exact_mode = std::env::args().nth(1).as_deref() == Some("--exact");
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|error| format!("could not read stdin: {error}"))?;
    let mut tokens = input.split_whitespace();
    let n: usize = tokens
        .next()
        .ok_or("missing vertex count")?
        .parse()
        .map_err(|_| "bad vertex count")?;
    let bound: u128 = tokens
        .next()
        .ok_or("missing cost bound")?
        .parse()
        .map_err(|_| "bad cost bound")?;
    if n < 2 {
        return Err("the assignment filter is defined for at least two vertices".into());
    }
    let entries = n.checked_mul(n).ok_or("matrix size overflow")?;
    let mut costs = Vec::with_capacity(entries);
    for _ in 0..entries {
        costs.push(
            tokens
                .next()
                .ok_or("missing matrix entry")?
                .parse::<u64>()
                .map_err(|_| "costs must be nonnegative 64-bit integers")?,
        );
    }
    if tokens.next().is_some() {
        return Err("extra input after the matrix".into());
    }
    for from in 0..n {
        for to in 0..n {
            if costs[from * n + to] != costs[to * n + from] {
                return Err("the TSP cost matrix must be symmetric".into());
            }
        }
    }

    let mut forbidden = vec![false; entries];
    if exact_mode {
        let answer = exact_search(&costs, n, bound, &mut forbidden, &mut HashSet::new())?;
        match answer {
            None => println!("NO"),
            Some((cost, tour)) => {
                let closed: Vec<String> = tour
                    .iter()
                    .chain(tour.first())
                    .map(|vertex| vertex.to_string())
                    .collect();
                println!("YES: cost={cost}");
                println!("tour={}", closed.join("->"));
            }
        }
        return Ok(());
    }

    let (minimum_cover_cost, successor) = hungarian(&costs, n, &forbidden)?;
    if minimum_cover_cost > bound {
        println!(
            "NO: every TSP tour is a cycle cover, so its cost is at least {minimum_cover_cost}"
        );
    } else if one_cycle(&successor) {
        let mut tour = vec![0];
        let mut city = successor[0];
        while city != 0 {
            tour.push(city);
            city = successor[city];
        }
        let closed: Vec<String> = tour
            .iter()
            .chain(tour.first())
            .map(|vertex| vertex.to_string())
            .collect();
        println!("YES: cycle cover is one tour, cost={minimum_cover_cost}");
        println!("tour={}", closed.join("->"));
    } else {
        println!("UNKNOWN: the minimum cycle cover has multiple cycles");
    }
    Ok(())
}
