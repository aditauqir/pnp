/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

#[path = "reduction.rs"]
pub mod reduction;
#[allow(dead_code)]
#[path = "../solution.rs"]
mod sat;

pub use reduction::{CliqueInstance, Vertex};
use std::env;
use std::fs;
use std::process;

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

fn search(
    graph: &[Vec<bool>],
    target: usize,
    candidates: &[usize],
    chosen: &mut Vec<usize>,
    visited_nodes: &mut u64,
) -> bool {
    *visited_nodes = visited_nodes.saturating_add(1);
    if chosen.len() == target {
        return true;
    }
    if chosen.len() + candidates.len() < target {
        return false;
    }

    for (position, &vertex) in candidates.iter().enumerate() {
        if chosen.len() + candidates.len() - position < target {
            break;
        }
        let next: Vec<usize> = candidates[position + 1..]
            .iter()
            .copied()
            .filter(|&other| graph[vertex][other])
            .collect();
        chosen.push(vertex);
        if search(graph, target, &next, chosen, visited_nodes) {
            return true;
        }
        chosen.pop();
    }
    false
}

pub fn find_clique(instance: &CliqueInstance) -> Result<(Option<Vec<usize>>, u64), String> {
    let graph = adjacency(instance)?;
    let mut visited_nodes = 0;
    let mut chosen = Vec::with_capacity(instance.target_size.min(graph.len()));
    let candidates: Vec<usize> = (0..graph.len()).collect();
    let found = search(
        &graph,
        instance.target_size,
        &candidates,
        &mut chosen,
        &mut visited_nodes,
    );
    if !found {
        return Ok((None, visited_nodes));
    }
    if !verify_clique(&graph, instance.target_size, &chosen) {
        return Err("search returned an invalid clique".to_string());
    }
    Ok((Some(chosen), visited_nodes))
}

fn print_witness(vertices: &[Vertex], indices: &[usize]) {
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
        .ok_or_else(|| "usage: clique-search <input-3cnf.cnf>".to_string())?;
    let input = fs::read_to_string(&path).map_err(|error| format!("{path}: {error}"))?;
    let (variable_count, clauses) = sat::parse_dimacs(&input)?;
    let instance = reduction::reduce_3sat_to_clique(variable_count, &clauses)?;
    let (witness, visited_nodes) = find_clique(&instance)?;

    match witness {
        Some(indices) => {
            println!("YES");
            print_witness(&instance.vertices, &indices);
        }
        None => println!("NO"),
    }
    println!(
        "vertices: {}, edges: {}, target: {}, search nodes: {visited_nodes}",
        instance.vertices.len(),
        instance.edges.len(),
        instance.target_size
    );
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("error: {error}");
        process::exit(2);
    }
}
