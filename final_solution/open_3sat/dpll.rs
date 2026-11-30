/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "../solution.rs"]
mod sat;
#[path = "symmetry_prepass.rs"]
mod symmetry_prepass;
#[path = "xor_prepass.rs"]
mod xor_prepass;

pub use sat::{Clause, parse_dimacs};
use std::env;
use std::fs;
use std::process;

#[derive(Clone, Copy, Debug, Default)]
pub struct SearchStats {
    pub nodes: u64,
    pub decisions: u64,
    pub forced_assignments: u64,
}

#[derive(Debug)]
pub struct SolveOutcome {
    pub model: Option<Vec<bool>>,
    pub stats: SearchStats,
}

fn validate_cnf(variable_count: usize, clauses: &[Clause]) -> Result<(), String> {
    for (clause_index, clause) in clauses.iter().enumerate() {
        for &literal in clause {
            let variable = usize::try_from(literal.unsigned_abs())
                .map_err(|_| format!("literal {literal} is too large"))?;
            if literal == 0 || variable > variable_count {
                return Err(format!(
                    "literal {literal} in clause {} is outside the declared variable range",
                    clause_index + 1
                ));
            }
        }
    }
    Ok(())
}

fn literal_value(literal: i64, assignment: &[Option<bool>]) -> Option<bool> {
    assignment[literal.unsigned_abs() as usize - 1].map(|value| value == (literal > 0))
}

fn assign(literal: i64, assignment: &mut [Option<bool>]) -> bool {
    let variable = literal.unsigned_abs() as usize - 1;
    let value = literal > 0;
    match assignment[variable] {
        Some(existing) => existing == value,
        None => {
            assignment[variable] = Some(value);
            true
        }
    }
}

// Repeatedly apply unit clauses, then set literals that occur in only one
// polarity among the clauses which are not yet satisfied.
fn propagate(clauses: &[Clause], assignment: &mut [Option<bool>], stats: &mut SearchStats) -> bool {
    loop {
        let mut changed = false;
        let mut polarities = vec![0_u8; assignment.len()];

        for clause in clauses {
            let mut satisfied = false;
            let mut open = 0;
            let mut last_open = 0;
            for &literal in clause {
                match literal_value(literal, assignment) {
                    Some(true) => {
                        satisfied = true;
                        break;
                    }
                    Some(false) => {}
                    None => {
                        open += 1;
                        last_open = literal;
                    }
                }
            }
            if satisfied {
                continue;
            }
            if open == 0 {
                return false;
            }
            if open == 1 {
                if !assign(last_open, assignment) {
                    return false;
                }
                stats.forced_assignments = stats.forced_assignments.saturating_add(1);
                changed = true;
            } else {
                for &literal in clause {
                    let variable = literal.unsigned_abs() as usize - 1;
                    if assignment[variable].is_none() {
                        polarities[variable] |= if literal > 0 { 1 } else { 2 };
                    }
                }
            }
        }

        if changed {
            continue;
        }

        for (variable, polarity) in polarities.into_iter().enumerate() {
            if assignment[variable].is_none() && (polarity == 1 || polarity == 2) {
                assignment[variable] = Some(polarity == 1);
                stats.forced_assignments = stats.forced_assignments.saturating_add(1);
                changed = true;
            }
        }
        if !changed {
            return true;
        }
    }
}

// Pick the variable with the largest Jeroslow-Wang score. Ties use the
// smallest variable index, and the larger polarity score is tried first.
fn choose_branch(clauses: &[Clause], assignment: &[Option<bool>]) -> Option<(usize, bool)> {
    let mut scores = vec![[0.0_f64; 2]; assignment.len()];
    for clause in clauses {
        if clause
            .iter()
            .any(|&literal| literal_value(literal, assignment) == Some(true))
        {
            continue;
        }
        let open = clause
            .iter()
            .filter(|&&literal| literal_value(literal, assignment).is_none())
            .count();
        if open == 0 {
            continue;
        }
        // Keep a nonzero weight for very wide clauses; the score only guides
        // branch order, so this cap does not affect the search result.
        let weight = 2.0_f64.powi(-(open.min(64) as i32));
        for &literal in clause {
            let variable = literal.unsigned_abs() as usize - 1;
            if assignment[variable].is_none() {
                scores[variable][usize::from(literal > 0)] += weight;
            }
        }
    }

    let mut best: Option<(usize, f64, bool)> = None;
    for (variable, [negative, positive]) in scores.into_iter().enumerate() {
        let score = negative + positive;
        if score == 0.0 {
            continue;
        }
        if best.is_none_or(|(_, best_score, _)| score > best_score) {
            best = Some((variable, score, positive >= negative));
        }
    }
    best.map(|(variable, _, phase)| (variable, phase))
}

fn search(
    clauses: &[Clause],
    mut assignment: Vec<Option<bool>>,
    stats: &mut SearchStats,
) -> Option<Vec<bool>> {
    stats.nodes = stats.nodes.saturating_add(1);
    if !propagate(clauses, &mut assignment, stats) {
        return None;
    }

    let Some((variable, preferred_phase)) = choose_branch(clauses, &assignment) else {
        return Some(
            assignment
                .into_iter()
                .map(|value| value.unwrap_or(false))
                .collect(),
        );
    };

    stats.decisions = stats.decisions.saturating_add(1);
    for phase in [preferred_phase, !preferred_phase] {
        let mut child = assignment.clone();
        child[variable] = Some(phase);
        if let Some(model) = search(clauses, child, stats) {
            return Some(model);
        }
    }
    None
}

pub fn solve(variable_count: usize, clauses: &[Clause]) -> Result<SolveOutcome, String> {
    validate_cnf(variable_count, clauses)?;
    let xor_cnf = xor_prepass::Cnf {
        variable_count,
        clauses: clauses
            .iter()
            .map(|clause| {
                clause
                    .iter()
                    .map(|&literal| xor_prepass::Literal {
                        variable: literal.unsigned_abs() as usize - 1,
                        positive: literal > 0,
                    })
                    .collect()
            })
            .collect(),
    };
    match xor_prepass::solve_xor_cnf_with_model(&xor_cnf) {
        xor_prepass::XorSolveOutcome::Unsupported => {}
        xor_prepass::XorSolveOutcome::Unsat => {
            return Ok(SolveOutcome {
                model: None,
                stats: SearchStats::default(),
            });
        }
        xor_prepass::XorSolveOutcome::Sat(sparse) => {
            if sparse.active_variables.len() != sparse.values.len() {
                return Err("XOR prepass returned a malformed sparse model".to_string());
            }
            let mut model = Vec::new();
            model
                .try_reserve_exact(variable_count)
                .map_err(|error| format!("could not allocate assignment: {error}"))?;
            model.resize(variable_count, false);
            for (variable, value) in sparse.active_variables.into_iter().zip(sparse.values) {
                if variable >= variable_count {
                    return Err("XOR prepass returned an invalid variable".to_string());
                }
                model[variable] = value;
            }
            if !sat::assignment_satisfies(variable_count, clauses, &model)? {
                return Err("XOR prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(model),
                stats: SearchStats::default(),
            });
        }
    }

    match symmetry_prepass::decide(variable_count, clauses)? {
        symmetry_prepass::Outcome::Sat { model: sparse, .. } => {
            let mut model = Vec::new();
            model
                .try_reserve_exact(variable_count)
                .map_err(|error| format!("could not allocate assignment: {error}"))?;
            model.resize(variable_count, false);
            for (variable, value) in sparse {
                let index = variable
                    .checked_sub(1)
                    .ok_or_else(|| "symmetry prepass returned variable zero".to_string())?;
                if index >= variable_count {
                    return Err("symmetry prepass returned an invalid variable".to_string());
                }
                model[index] = value;
            }
            if !sat::assignment_satisfies(variable_count, clauses, &model)? {
                return Err("symmetry prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(model),
                stats: SearchStats::default(),
            });
        }
        symmetry_prepass::Outcome::Unsat { .. } => {
            return Ok(SolveOutcome {
                model: None,
                stats: SearchStats::default(),
            });
        }
        symmetry_prepass::Outcome::Unsupported { .. } => {}
    }

    let mut stats = SearchStats::default();
    let mut initial = Vec::new();
    initial
        .try_reserve_exact(variable_count)
        .map_err(|error| format!("could not allocate assignment: {error}"))?;
    initial.resize(variable_count, None);
    let model = search(clauses, initial, &mut stats);
    if let Some(ref assignment) = model {
        if !sat::assignment_satisfies(variable_count, clauses, assignment)? {
            return Err("solver produced an invalid assignment".to_string());
        }
    }
    Ok(SolveOutcome { model, stats })
}

fn run() -> Result<(), String> {
    let path = env::args()
        .nth(1)
        .ok_or_else(|| "usage: sat-dpll <input.cnf>".to_string())?;
    let input = fs::read_to_string(&path).map_err(|error| format!("{path}: {error}"))?;
    let (variable_count, clauses) = parse_dimacs(&input)?;
    let outcome = solve(variable_count, &clauses)?;

    match outcome.model {
        None => println!("UNSAT"),
        Some(model) => {
            println!("SAT");
            print!("v");
            for (index, value) in model.iter().enumerate() {
                let variable = index as i64 + 1;
                print!(" {}", if *value { variable } else { -variable });
            }
            println!(" 0");
        }
    }
    println!(
        "nodes: {}, decisions: {}, forced assignments: {}",
        outcome.stats.nodes, outcome.stats.decisions, outcome.stats.forced_assignments
    );
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("error: {error}");
        process::exit(2);
    }
}
