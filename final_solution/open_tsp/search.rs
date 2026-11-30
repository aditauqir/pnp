/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Exact decision TSP by Dijkstra or A* over (visited_mask, last_city).
The A* estimate is the row-minimum assignment relaxation. States are reopened
when a cheaper g-value appears, so correctness does not need heuristic
consistency.
*/

use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap};
use std::io::{self, Read};

const INF: i128 = 1_i128 << 120;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct QueueItem {
    f: u128,
    g: u128,
    mask: u64,
    last: usize,
    is_goal: bool,
}

impl Ord for QueueItem {
    fn cmp(&self, other: &Self) -> Ordering {
        // BinaryHeap is a max-heap: reverse f, then favor deeper states on ties.
        other
            .f
            .cmp(&self.f)
            .then_with(|| self.is_goal.cmp(&other.is_goal))
            .then_with(|| self.mask.count_ones().cmp(&other.mask.count_ones()))
            .then_with(|| other.g.cmp(&self.g))
            .then_with(|| other.last.cmp(&self.last))
    }
}

impl PartialOrd for QueueItem {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Mode {
    Dijkstra,
    AStar,
    AStarAssignment,
    AStarMst,
    AStarMax,
}

#[derive(Debug)]
struct SearchResult {
    cost: Option<u128>,
    expanded: u128,
    enqueued: u128,
}

fn parse(input: &str) -> Result<(usize, u128, Vec<u64>), String> {
    let mut tokens = input.split_whitespace();
    let n = tokens
        .next()
        .ok_or("missing vertex count")?
        .parse::<usize>()
        .map_err(|_| "bad vertex count")?;
    let bound = tokens
        .next()
        .ok_or("missing cost bound")?
        .parse::<u128>()
        .map_err(|_| "bad cost bound")?;
    if !(2..=63).contains(&n) {
        return Err("search.rs supports 2 to 63 cities".into());
    }
    let entry_count = n.checked_mul(n).ok_or("matrix size overflow")?;
    let mut costs = Vec::with_capacity(entry_count);
    for _ in 0..entry_count {
        costs.push(
            tokens
                .next()
                .ok_or("missing matrix entry")?
                .parse::<u64>()
                .map_err(|_| "edge costs must be nonnegative 64-bit integers")?,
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
    Ok((n, bound, costs))
}

#[inline]
fn cost(costs: &[u64], n: usize, from: usize, to: usize) -> u64 {
    costs[from * n + to]
}

/// Row-only assignment bound for completion from `last`.
/// Sources are `{last} ∪ remaining`; targets are `remaining ∪ {0}`.
/// Each source independently takes its cheapest non-self target. This drops
/// destination uniqueness, so every legal completion costs at least this sum.
fn row_minimum_bound(mask: u64, last: usize, n: usize, full: u64, costs: &[u64]) -> u128 {
    let remaining_mask = full & !mask;
    let mut remaining = Vec::new();
    for city in 0..n {
        if remaining_mask & (1u64 << city) != 0 {
            remaining.push(city);
        }
    }

    let mut targets = remaining.clone();
    targets.push(0);
    let mut total = 0u128;

    let source_min = |source: usize| -> u64 {
        targets
            .iter()
            .copied()
            .filter(|&target| target != source)
            .map(|target| cost(costs, n, source, target))
            .min()
            .unwrap_or(0)
    };

    total += source_min(last) as u128;
    for source in remaining {
        total += source_min(source) as u128;
    }
    total
}

/// Minimum perfect assignment cost for the residual sources to residual
/// targets. This keeps destination uniqueness but permits disconnected
/// cycle covers, so it remains a lower bound on a single completion path.
fn minimum_assignment(cost: &[u64], forbidden: &[bool], n: usize) -> Result<u128, String> {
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
                if !forbidden[edge_index] {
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
                return Err("residual assignment has no perfect matching".into());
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

    let mut total = 0u128;
    for col in 1..=n {
        let row = matched_row[col];
        if row == 0 {
            return Err("residual assignment left a target unmatched".into());
        }
        let edge = (row - 1) * n + (col - 1);
        total += cost[edge] as u128;
    }
    Ok(total)
}

fn full_assignment_bound(mask: u64, last: usize, n: usize, full: u64, costs: &[u64]) -> u128 {
    let remaining_mask = full & !mask;
    let mut remaining = Vec::new();
    for city in 0..n {
        if remaining_mask & (1u64 << city) != 0 {
            remaining.push(city);
        }
    }
    let mut sources = vec![last];
    sources.extend(remaining.iter().copied());
    let mut targets = remaining;
    targets.push(0);

    let size = sources.len();
    let mut residual_cost = Vec::with_capacity(size * size);
    let mut forbidden = Vec::with_capacity(size * size);
    for &source in &sources {
        for &target in &targets {
            residual_cost.push(cost(costs, n, source, target));
            forbidden.push(source == target);
        }
    }
    minimum_assignment(&residual_cost, &forbidden, size)
        .expect("complete symmetric residual TSP has an assignment")
}

/// Prim minimum-spanning-tree weight on the remaining cities.
fn mst_weight(vertices: &[usize], n: usize, costs: &[u64]) -> u128 {
    if vertices.len() <= 1 {
        return 0;
    }
    let mut inside = vec![false; vertices.len()];
    inside[0] = true;
    let mut used = 1usize;
    let mut total = 0u128;
    while used < vertices.len() {
        let mut best_edge = (u64::MAX, usize::MAX);
        for from in 0..vertices.len() {
            if !inside[from] {
                continue;
            }
            for to in 0..vertices.len() {
                if inside[to] {
                    continue;
                }
                let weight = cost(costs, n, vertices[from], vertices[to]);
                if weight < best_edge.0 {
                    best_edge = (weight, to);
                }
            }
        }
        assert!(best_edge.1 != usize::MAX, "input is a complete graph");
        inside[best_edge.1] = true;
        used += 1;
        total += best_edge.0 as u128;
    }
    total
}

/// MST plus cheapest connectors from `last` and back to city 0.
fn mst_completion_bound(mask: u64, last: usize, n: usize, full: u64, costs: &[u64]) -> u128 {
    let remaining_mask = full & !mask;
    let remaining: Vec<usize> = (0..n)
        .filter(|&city| remaining_mask & (1u64 << city) != 0)
        .collect();
    if remaining.is_empty() {
        return cost(costs, n, last, 0) as u128;
    }
    let from_last = remaining
        .iter()
        .map(|&city| cost(costs, n, last, city))
        .min()
        .unwrap() as u128;
    let to_start = remaining
        .iter()
        .map(|&city| cost(costs, n, city, 0))
        .min()
        .unwrap() as u128;
    mst_weight(&remaining, n, costs) + from_last + to_start
}

fn solve(n: usize, bound: u128, costs: &[u64], mode: Mode) -> SearchResult {
    let full = (1u64 << n) - 1;
    let initial_mask = 1u64;
    let heuristic = |mask: u64, last: usize| -> u128 {
        match mode {
            Mode::Dijkstra => 0,
            Mode::AStar => row_minimum_bound(mask, last, n, full, costs),
            Mode::AStarAssignment => full_assignment_bound(mask, last, n, full, costs),
            Mode::AStarMst => mst_completion_bound(mask, last, n, full, costs),
            Mode::AStarMax => full_assignment_bound(mask, last, n, full, costs)
                .max(mst_completion_bound(mask, last, n, full, costs)),
        }
    };

    let mut best = HashMap::<(u64, usize), u128>::new();
    let mut open = BinaryHeap::new();
    let initial_h = heuristic(initial_mask, 0);
    if initial_h > bound {
        return SearchResult {
            cost: None,
            expanded: 0,
            enqueued: 0,
        };
    }
    best.insert((initial_mask, 0), 0);
    open.push(QueueItem {
        f: initial_h,
        g: 0,
        mask: initial_mask,
        last: 0,
        is_goal: false,
    });

    let mut expanded = 0u128;
    let mut enqueued = 1u128;

    while let Some(item) = open.pop() {
        if item.f > bound {
            break;
        }
        if item.is_goal {
            return SearchResult {
                cost: Some(item.g),
                expanded,
                enqueued,
            };
        }
        if best.get(&(item.mask, item.last)) != Some(&item.g) {
            continue;
        }
        expanded += 1;

        if item.mask == full {
            let tour_cost = item.g + cost(costs, n, item.last, 0) as u128;
            if tour_cost <= bound {
                open.push(QueueItem {
                    f: tour_cost,
                    g: tour_cost,
                    mask: 0,
                    last: 0,
                    is_goal: true,
                });
                enqueued += 1;
            }
            continue;
        }

        for next in 0..n {
            let bit = 1u64 << next;
            if item.mask & bit != 0 {
                continue;
            }
            let next_mask = item.mask | bit;
            let next_g = item.g + cost(costs, n, item.last, next) as u128;
            let next_f = next_g + heuristic(next_mask, next);
            if next_f > bound {
                continue;
            }
            let key = (next_mask, next);
            if best.get(&key).is_some_and(|&old| old <= next_g) {
                continue;
            }
            // Reopen a state whenever a lower g is found. The row-minimum
            // estimate is admissible but is not assumed to be consistent.
            best.insert(key, next_g);
            open.push(QueueItem {
                f: next_f,
                g: next_g,
                mask: next_mask,
                last: next,
                is_goal: false,
            });
            enqueued += 1;
        }
    }
    SearchResult {
        cost: None,
        expanded,
        enqueued,
    }
}

fn main() -> Result<(), String> {
    let mode = match std::env::args().nth(1).as_deref() {
        Some("--dijkstra") => Mode::Dijkstra,
        Some("--astar") | None => Mode::AStar,
        Some("--astar-assignment") => Mode::AStarAssignment,
        Some("--astar-mst") => Mode::AStarMst,
        Some("--astar-max") => Mode::AStarMax,
        Some(other) => {
            return Err(format!(
                "unknown mode: {other}; use --dijkstra, --astar, --astar-assignment, --astar-mst, or --astar-max"
            ));
        }
    };
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|error| format!("could not read stdin: {error}"))?;
    let (n, bound, costs) = parse(&input)?;
    let result = solve(n, bound, &costs, mode);
    match result.cost {
        None => println!("NO expanded={} enqueued={}", result.expanded, result.enqueued),
        Some(cost) => println!(
            "YES cost={cost} expanded={} enqueued={}",
            result.expanded, result.enqueued
        ),
    }
    Ok(())
}
