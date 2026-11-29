/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

//! Exact CLIQUE decision search with a greedy-coloring upper bound.
//!
//! The color bound can cut branches that the basic candidate-count bound
//! cannot. It does not give a polynomial worst-case search tree.

#[path = "reduction.rs"]
pub mod reduction;
#[allow(dead_code)]
#[path = "../solution.rs"]
mod sat;

use reduction::CliqueInstance;
use std::env;
use std::fs;
use std::process;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SearchStats {
    pub visited_nodes: u64,
    pub coloring_calls: u64,
    pub pruned_by_color: u64,
}

fn adjacency(instance: &CliqueInstance) -> Result<Vec<Vec<bool>>, String> {
    let count = instance.vertices.len();
    let mut graph = vec![vec![false; count]; count];
    for &(left, right) in &instance.edges {
        if left >= count || right >= count || left >= right {
            return Err(format!("invalid edge ({left}, {right})"));
        }
        graph[left][right] = true;
        graph[right][left] = true;
    }
    Ok(graph)
}

/// Check a proposed clique against a symmetric adjacency matrix.
pub fn verify_clique(graph: &[Vec<bool>], target: usize, chosen: &[usize]) -> bool {
    graph.iter().all(|row| row.len() == graph.len())
        && chosen.len() == target
        && chosen.iter().all(|&vertex| vertex < graph.len())
        && (0..chosen.len()).all(|left| {
            (left + 1..chosen.len()).all(|right| {
                chosen[left] != chosen[right]
                    && graph[chosen[left]][chosen[right]]
                    && graph[chosen[right]][chosen[left]]
            })
        })
}

/// Color candidates with greedy independent color classes.
///
/// Each returned class is independent. Vertices are ordered by class, and
/// `bounds[i]` is the number of classes used through `order[i]`. Therefore
/// every clique in the prefix `order[..=i]` has at most `bounds[i]` vertices.
fn color_order(graph: &[Vec<bool>], candidates: &[usize]) -> (Vec<usize>, Vec<usize>) {
    let mut remaining = candidates.to_vec();
    let mut order = Vec::with_capacity(candidates.len());
    let mut bounds = Vec::with_capacity(candidates.len());
    let mut color_count = 0;

    while !remaining.is_empty() {
        color_count += 1;
        let mut this_class: Vec<usize> = Vec::new();
        let mut next_remaining = Vec::new();

        for vertex in remaining {
            if this_class.iter().all(|&other| !graph[vertex][other]) {
                this_class.push(vertex);
            } else {
                next_remaining.push(vertex);
            }
        }

        for vertex in this_class {
            order.push(vertex);
            bounds.push(color_count);
        }
        remaining = next_remaining;
    }

    (order, bounds)
}

fn expand(
    graph: &[Vec<bool>],
    target: usize,
    order: &[usize],
    bounds: &[usize],
    chosen: &mut Vec<usize>,
    stats: &mut SearchStats,
) -> bool {
    debug_assert_eq!(order.len(), bounds.len());

    for position in (0..order.len()).rev() {
        stats.visited_nodes = stats.visited_nodes.saturating_add(1);
        if chosen.len() + bounds[position] < target {
            stats.pruned_by_color = stats.pruned_by_color.saturating_add(1);
            return false;
        }

        let vertex = order[position];
        chosen.push(vertex);
        if chosen.len() == target {
            return true;
        }

        let next: Vec<usize> = order[..position]
            .iter()
            .copied()
            .filter(|&other| graph[vertex][other])
            .collect();
        if !next.is_empty() {
            stats.coloring_calls = stats.coloring_calls.saturating_add(1);
            let (next_order, next_bounds) = color_order(graph, &next);
            if expand(graph, target, &next_order, &next_bounds, chosen, stats) {
                return true;
            }
        }
        chosen.pop();
    }
    false
}

/// Decide whether the graph represented by `instance` has a clique of the
/// requested size. A witness is returned when one is found.
pub fn find_clique_colored(
    instance: &CliqueInstance,
) -> Result<(Option<Vec<usize>>, SearchStats), String> {
    let graph = adjacency(instance)?;
    let mut stats = SearchStats::default();
    if instance.target_size == 0 {
        return Ok((Some(Vec::new()), stats));
    }
    if instance.target_size > graph.len() {
        return Ok((None, stats));
    }

    let candidates: Vec<usize> = (0..graph.len()).collect();
    stats.coloring_calls = 1;
    let (order, bounds) = color_order(&graph, &candidates);
    let mut chosen = Vec::with_capacity(instance.target_size);
    if !expand(
        &graph,
        instance.target_size,
        &order,
        &bounds,
        &mut chosen,
        &mut stats,
    ) {
        return Ok((None, stats));
    }
    if !verify_clique(&graph, instance.target_size, &chosen) {
        return Err("search returned an invalid clique".to_string());
    }
    Ok((Some(chosen), stats))
}

fn print_witness(vertices: &[reduction::Vertex], indices: &[usize]) {
    print!("clique:");
    for &index in indices {
        let vertex = &vertices[index];
        print!(
            " (clause {}, literal {})",
            vertex.clause + 1,
            vertex.literal
        );
    }
    println!();
}

fn run() -> Result<(), String> {
    let path = env::args()
        .nth(1)
        .ok_or_else(|| "usage: clique-color-search <input-3cnf.cnf>".to_string())?;
    let input = fs::read_to_string(&path).map_err(|error| format!("{path}: {error}"))?;
    let (variable_count, clauses) = sat::parse_dimacs(&input)?;
    let instance = reduction::reduce_3sat_to_clique(variable_count, &clauses)?;
    let (witness, stats) = find_clique_colored(&instance)?;

    match witness {
        Some(indices) => {
            println!("YES");
            print_witness(&instance.vertices, &indices);
        }
        None => println!("NO"),
    }
    println!(
        "vertices: {}, edges: {}, target: {}, search nodes: {}, coloring calls: {}, color prunes: {}",
        instance.vertices.len(),
        instance.edges.len(),
        instance.target_size,
        stats.visited_nodes,
        stats.coloring_calls,
        stats.pruned_by_color
    );
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("error: {error}");
        process::exit(2);
    }
}
