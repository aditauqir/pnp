// SPDX-License-Identifier: AGPL-3.0-only
//
// This program is licensed under the GNU Affero General Public License,
// version 3 only. The license text is in the pnp repository's LICENSE file.
// It is an experimental benchmark, not a proof of a complexity lower bound.

use std::collections::BTreeSet;
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
struct Literal {
    variable: usize,
    positive: bool,
}

type Clause = Vec<Literal>;

#[derive(Clone)]
struct XorShift64(u64);

impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }
}

fn shuffle<T>(values: &mut [T], rng: &mut XorShift64) {
    for i in (1..values.len()).rev() {
        let j = rng.below(i + 1);
        values.swap(i, j);
    }
}

fn graph_is_connected(vertex_count: usize, edges: &[(usize, usize)]) -> bool {
    let mut seen = vec![false; vertex_count];
    let mut stack = vec![0];
    seen[0] = true;

    while let Some(vertex) = stack.pop() {
        for &(a, b) in edges {
            let neighbor = if a == vertex {
                Some(b)
            } else if b == vertex {
                Some(a)
            } else {
                None
            };
            if let Some(neighbor) = neighbor {
                if !seen[neighbor] {
                    seen[neighbor] = true;
                    stack.push(neighbor);
                }
            }
        }
    }
    seen.into_iter().all(|visited| visited)
}

/// Make the first connected simple 3-regular graph found by the specified
/// configuration-model shuffle. `base_seed` and attempt order fix the result.
fn random_cubic_graph(vertex_count: usize, base_seed: u64) -> Vec<(usize, usize)> {
    for attempt in 0..10_000_u64 {
        let seed = base_seed.wrapping_add(attempt.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut rng = XorShift64(seed.max(1));
        let mut stubs: Vec<usize> = (0..vertex_count)
            .flat_map(|vertex| [vertex, vertex, vertex])
            .collect();
        shuffle(&mut stubs, &mut rng);

        let mut edges = Vec::with_capacity(3 * vertex_count / 2);
        let mut seen_edges = BTreeSet::new();
        let mut valid = true;
        for pair in stubs.chunks_exact(2) {
            let edge = (pair[0].min(pair[1]), pair[0].max(pair[1]));
            if edge.0 == edge.1 || !seen_edges.insert(edge) {
                valid = false;
                break;
            }
            edges.push(edge);
        }

        if valid && graph_is_connected(vertex_count, &edges) {
            return edges;
        }
    }
    panic!("could not generate a connected simple cubic graph");
}

/// Encode a Tseitin parity contradiction. The graph has one variable per edge.
/// Vertex 0 has charge 1; every other vertex has charge 0, so total charge is
/// odd. Each degree-3 XOR equation is represented by its four 3-clauses.
fn tseitin_formula(total_variables: usize, graph_seed: u64) -> (usize, Vec<Clause>) {
    let edge_variable_count = (total_variables / 3) * 3;
    let vertex_count = 2 * edge_variable_count / 3;
    assert!(vertex_count >= 4 && vertex_count % 2 == 0);

    let edges = random_cubic_graph(vertex_count, graph_seed);
    assert_eq!(edges.len(), edge_variable_count);
    let mut incident_edges = vec![Vec::new(); vertex_count];
    for (edge_id, &(left, right)) in edges.iter().enumerate() {
        incident_edges[left].push(edge_id);
        incident_edges[right].push(edge_id);
    }
    assert!(incident_edges.iter().all(|incident| incident.len() == 3));

    let mut clauses = Vec::with_capacity(4 * vertex_count);
    for vertex in 0..vertex_count {
        let charge = u8::from(vertex == 0);
        for forbidden in 0_u8..8 {
            let parity = ((forbidden >> 0) & 1) ^ ((forbidden >> 1) & 1) ^ ((forbidden >> 2) & 1);
            if parity == charge {
                continue;
            }
            let clause = (0..3)
                .map(|position| {
                    let bit_is_one = ((forbidden >> position) & 1) == 1;
                    Literal {
                        variable: incident_edges[vertex][position],
                        positive: !bit_is_one,
                    }
                })
                .collect();
            clauses.push(clause);
        }
    }
    (edge_variable_count, clauses)
}

#[derive(Clone, Copy)]
enum TieBreak {
    LowestId,
    HighestId,
    SeededRandom,
    SignBalance,
}

impl TieBreak {
    fn name(self) -> &'static str {
        match self {
            Self::LowestId => "lowest-id",
            Self::HighestId => "highest-id",
            Self::SeededRandom => "seeded-random",
            Self::SignBalance => "sign-balance",
        }
    }
}

/// Return Some(true) for SAT, Some(false) for UNSAT, and None if capped.
/// One node is counted per recursive call. The solver only does unit
/// propagation, then branches on a max-occurrence variable; it has no learning.
fn dpll(
    clauses: &[Clause],
    variable_count: usize,
    tie_break: TieBreak,
    random_seed: u64,
    node_cap: u64,
) -> (Option<bool>, u64) {
    fn search(
        clauses: &[Clause],
        assignment: &mut [i8],
        tie_break: TieBreak,
        rng: &mut XorShift64,
        node_count: &mut u64,
        node_cap: u64,
    ) -> Option<bool> {
        *node_count += 1;
        if *node_count > node_cap {
            return None;
        }

        loop {
            let mut unit = None;
            for clause in clauses {
                let mut satisfied = false;
                let mut unknown = Vec::new();
                for literal in clause {
                    let value = assignment[literal.variable];
                    if value < 0 {
                        unknown.push(*literal);
                    } else if (value == 1) == literal.positive {
                        satisfied = true;
                        break;
                    }
                }
                if satisfied {
                    continue;
                }
                if unknown.is_empty() {
                    return Some(false);
                }
                if unknown.len() == 1 {
                    unit = Some(unknown[0]);
                    break;
                }
            }
            if let Some(literal) = unit {
                assignment[literal.variable] = if literal.positive { 1 } else { 0 };
            } else {
                break;
            }
        }

        let mut occurrences = vec![0_usize; assignment.len()];
        let mut positive = vec![0_usize; assignment.len()];
        let mut negative = vec![0_usize; assignment.len()];
        for clause in clauses {
            let already_satisfied = clause.iter().any(|literal| {
                let value = assignment[literal.variable];
                value >= 0 && (value == 1) == literal.positive
            });
            if !already_satisfied {
                for literal in clause {
                    if assignment[literal.variable] < 0 {
                        occurrences[literal.variable] += 1;
                        if literal.positive {
                            positive[literal.variable] += 1;
                        } else {
                            negative[literal.variable] += 1;
                        }
                    }
                }
            }
        }
        let Some(maximum) = occurrences.iter().copied().max() else {
            return Some(true);
        };
        if maximum == 0 {
            return Some(true);
        }
        let candidates: Vec<usize> = occurrences
            .iter()
            .enumerate()
            .filter_map(|(variable, &count)| (count == maximum).then_some(variable))
            .collect();
        let variable = match tie_break {
            TieBreak::LowestId => candidates[0],
            TieBreak::HighestId => *candidates.last().unwrap(),
            TieBreak::SeededRandom => candidates[rng.below(candidates.len())],
            TieBreak::SignBalance => *candidates
                .iter()
                .max_by_key(|&&v| positive[v].abs_diff(negative[v]))
                .unwrap(),
        };

        let mut false_branch = assignment.to_vec();
        false_branch[variable] = 0;
        match search(
            clauses,
            &mut false_branch,
            tie_break,
            rng,
            node_count,
            node_cap,
        ) {
            Some(true) => return Some(true),
            None => return None,
            Some(false) => {}
        }
        assignment[variable] = 1;
        search(clauses, assignment, tie_break, rng, node_count, node_cap)
    }

    let mut assignment = vec![-1_i8; variable_count];
    let mut rng = XorShift64(random_seed.max(1));
    let mut node_count = 0;
    let result = search(
        clauses,
        &mut assignment,
        tie_break,
        &mut rng,
        &mut node_count,
        node_cap,
    );
    (result, node_count)
}

fn main() {
    const SEED_MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;
    const RANDOM_TIE_SEED: u64 = 7781;
    const NODE_CAP: u64 = 5_000_000;
    let tie_breaks = [
        TieBreak::LowestId,
        TieBreak::HighestId,
        TieBreak::SeededRandom,
        TieBreak::SignBalance,
    ];

    for total_variables in [16, 24, 32, 40] {
        let mut samples = Vec::new();
        let mut hardest: Option<(u64, Vec<Clause>, usize, u64)> = None;
        for graph_seed_index in 1..=12_u64 {
            let graph_seed = graph_seed_index.wrapping_mul(SEED_MULTIPLIER);
            let (active_variables, clauses) = tseitin_formula(total_variables, graph_seed);
            let (sat, nodes) = dpll(
                &clauses,
                total_variables,
                TieBreak::LowestId,
                RANDOM_TIE_SEED,
                NODE_CAP,
            );
            assert_eq!(sat, Some(false), "formula should be UNSAT and below cap");
            samples.push((nodes, graph_seed_index));
            if hardest.as_ref().map_or(true, |(best, ..)| nodes > *best) {
                hardest = Some((nodes, clauses, active_variables, graph_seed_index));
            }
        }
        samples.sort_by_key(|&(nodes, _)| nodes);
        let (max_first, clauses, active_variables, winning_seed) = hardest.unwrap();
        let median = samples[samples.len() / 2].0;
        println!(
            "n={total_variables}, active_edge_vars={active_variables}, clauses={}, first-tie samples min/median/max={}/{}/{} (winning graph seed index={winning_seed}, seed={})",
            clauses.len(),
            samples[0].0,
            median,
            max_first,
            winning_seed.wrapping_mul(SEED_MULTIPLIER)
        );

        for tie_break in tie_breaks {
            let start = Instant::now();
            let (sat, nodes) = dpll(
                &clauses,
                total_variables,
                tie_break,
                RANDOM_TIE_SEED,
                NODE_CAP,
            );
            assert_eq!(sat, Some(false), "formula should be UNSAT and below cap");
            println!(
                "  {:<13} nodes={nodes}, elapsed_ms={}",
                tie_break.name(),
                start.elapsed().as_millis()
            );
        }
    }
}
