/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

#[path = "recursive_horn.rs"]
mod recursive_horn;
#[path = "renamable_horn.rs"]
mod renamable_horn;
#[allow(dead_code)]
#[path = "../solution.rs"]
mod sat;
#[path = "small_backdoor.rs"]
mod small_backdoor;
#[path = "strong_horn_backdoor.rs"]
mod strong_horn_backdoor;
#[path = "symmetry_prepass.rs"]
mod symmetry_prepass;
#[path = "xor_prepass.rs"]
mod xor_prepass;

pub use sat::{Clause, parse_dimacs};
use std::collections::{BTreeMap, BTreeSet};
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
    pub model: Option<Vec<(usize, bool)>>,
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

fn compact_cnf(
    variable_count: usize,
    clauses: &[Clause],
) -> Result<(Vec<usize>, Vec<Clause>), String> {
    validate_cnf(variable_count, clauses)?;
    let active: Vec<usize> = clauses
        .iter()
        .flat_map(|clause| clause.iter())
        .map(|literal| {
            usize::try_from(literal.unsigned_abs())
                .map_err(|_| format!("literal {literal} is too large"))
        })
        .collect::<Result<BTreeSet<_>, _>>()?
        .into_iter()
        .collect();
    let positions: BTreeMap<usize, usize> = active
        .iter()
        .enumerate()
        .map(|(position, &variable)| (variable, position + 1))
        .collect();
    let compact_clauses = clauses
        .iter()
        .map(|clause| {
            clause
                .iter()
                .map(|&literal| {
                    let original = usize::try_from(literal.unsigned_abs())
                        .map_err(|_| format!("literal {literal} is too large"))?;
                    let compact = i64::try_from(positions[&original])
                        .map_err(|_| "too many active variables to compact".to_string())?;
                    Ok(if literal > 0 { compact } else { -compact })
                })
                .collect::<Result<Vec<_>, String>>()
        })
        .collect::<Result<Vec<_>, String>>()?;
    Ok((active, compact_clauses))
}

fn lift_model(
    active_variables: &[usize],
    compact_model: Vec<bool>,
) -> Result<Vec<(usize, bool)>, String> {
    if active_variables.len() != compact_model.len() {
        return Err("solver returned a malformed compact model".to_string());
    }
    Ok(active_variables
        .iter()
        .copied()
        .zip(compact_model)
        .collect())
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

enum ResidualSymmetry {
    Unsupported,
    Unsat,
    Sat(Vec<bool>),
}

fn try_residual_symmetry(
    clauses: &[Clause],
    assignment: &[Option<bool>],
) -> Result<ResidualSymmetry, String> {
    let mut residual = Vec::new();
    for clause in clauses {
        let mut open = Vec::new();
        let mut satisfied = false;
        for &literal in clause {
            let variable = usize::try_from(literal.unsigned_abs())
                .map_err(|_| format!("literal {literal} is too large"))?
                .checked_sub(1)
                .ok_or_else(|| "literal zero in compact formula".to_string())?;
            let value = assignment
                .get(variable)
                .ok_or_else(|| "literal outside compact assignment".to_string())?;
            match value {
                Some(value) if *value == (literal > 0) => {
                    satisfied = true;
                    break;
                }
                Some(_) => {}
                None => open.push(literal),
            }
        }
        if !satisfied {
            residual.push(open);
        }
    }

    match symmetry_prepass::decide(assignment.len(), &residual)? {
        symmetry_prepass::Outcome::Unsupported { .. } => Ok(ResidualSymmetry::Unsupported),
        symmetry_prepass::Outcome::Unsat { .. } => Ok(ResidualSymmetry::Unsat),
        symmetry_prepass::Outcome::Sat { model, .. } => {
            let mut complete: Vec<bool> = assignment
                .iter()
                .map(|value| value.unwrap_or(false))
                .collect();
            for (variable, value) in model {
                let index = variable
                    .checked_sub(1)
                    .ok_or_else(|| "residual prepass returned variable zero".to_string())?;
                if index >= assignment.len() || assignment[index].is_some() {
                    return Err("residual prepass returned an invalid variable".to_string());
                }
                complete[index] = value;
            }
            if !sat::assignment_satisfies(assignment.len(), clauses, &complete)? {
                return Err("residual prepass produced an invalid model".to_string());
            }
            Ok(ResidualSymmetry::Sat(complete))
        }
    }
}

fn search(
    clauses: &[Clause],
    mut assignment: Vec<Option<bool>>,
    try_symmetry: bool,
    stats: &mut SearchStats,
) -> Result<Option<Vec<bool>>, String> {
    stats.nodes = stats.nodes.saturating_add(1);
    if !propagate(clauses, &mut assignment, stats) {
        return Ok(None);
    }

    let Some((variable, preferred_phase)) = choose_branch(clauses, &assignment) else {
        return Ok(Some(
            assignment
                .into_iter()
                .map(|value| value.unwrap_or(false))
                .collect(),
        ));
    };

    if try_symmetry {
        match try_residual_symmetry(clauses, &assignment)? {
            ResidualSymmetry::Unsupported => {}
            ResidualSymmetry::Unsat => return Ok(None),
            ResidualSymmetry::Sat(model) => return Ok(Some(model)),
        }
    }

    stats.decisions = stats.decisions.saturating_add(1);
    for phase in [preferred_phase, !preferred_phase] {
        let mut child = assignment.clone();
        child[variable] = Some(phase);
        if let Some(model) = search(clauses, child, true, stats)? {
            return Ok(Some(model));
        }
    }
    Ok(None)
}

pub fn solve(variable_count: usize, clauses: &[Clause]) -> Result<SolveOutcome, String> {
    let (active_variables, compact_clauses) = compact_cnf(variable_count, clauses)?;
    let compact_variable_count = active_variables.len();
    let xor_cnf = xor_prepass::Cnf {
        variable_count: compact_variable_count,
        clauses: compact_clauses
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
            let mut compact_model = vec![false; compact_variable_count];
            for (variable, value) in sparse.active_variables.into_iter().zip(sparse.values) {
                if variable >= compact_variable_count {
                    return Err("XOR prepass returned an invalid variable".to_string());
                }
                compact_model[variable] = value;
            }
            if !sat::assignment_satisfies(compact_variable_count, &compact_clauses, &compact_model)?
            {
                return Err("XOR prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(lift_model(&active_variables, compact_model)?),
                stats: SearchStats::default(),
            });
        }
    }

    match symmetry_prepass::decide(compact_variable_count, &compact_clauses)? {
        symmetry_prepass::Outcome::Sat { model: sparse, .. } => {
            let mut compact_model = vec![false; compact_variable_count];
            for (variable, value) in sparse {
                let index = variable
                    .checked_sub(1)
                    .ok_or_else(|| "symmetry prepass returned variable zero".to_string())?;
                if index >= compact_variable_count {
                    return Err("symmetry prepass returned an invalid variable".to_string());
                }
                compact_model[index] = value;
            }
            if !sat::assignment_satisfies(compact_variable_count, &compact_clauses, &compact_model)?
            {
                return Err("symmetry prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(lift_model(&active_variables, compact_model)?),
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

    // Renamable-Horn clauses reduce their sign choices to 2-SAT, then use
    // forward chaining. A failed class check continues to the next route.
    match renamable_horn::decide(compact_variable_count, &compact_clauses)? {
        renamable_horn::Outcome::Unsupported => {}
        renamable_horn::Outcome::Unsat => {
            return Ok(SolveOutcome {
                model: None,
                stats: SearchStats::default(),
            });
        }
        renamable_horn::Outcome::Sat(compact_model) => {
            if !sat::assignment_satisfies(compact_variable_count, &compact_clauses, &compact_model)?
            {
                return Err("renamable-Horn prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(lift_model(&active_variables, compact_model)?),
                stats: SearchStats::default(),
            });
        }
    }

    // Restricted exact fast path: if no capped strong 2-CNF backdoor is
    // found, `Unsupported` falls through to the existing exact DPLL search.
    match small_backdoor::decide(compact_variable_count, &compact_clauses)? {
        small_backdoor::Outcome::Unsupported => {}
        small_backdoor::Outcome::Unsat => {
            return Ok(SolveOutcome {
                model: None,
                stats: SearchStats::default(),
            });
        }
        small_backdoor::Outcome::Sat(compact_model) => {
            if !sat::assignment_satisfies(compact_variable_count, &compact_clauses, &compact_model)?
            {
                return Err("2-SAT backdoor prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(lift_model(&active_variables, compact_model)?),
                stats: SearchStats::default(),
            });
        }
    }

    // Another restricted exact path: assignments to a small strong Horn core
    // leave Horn formulas, which are solved by forward chaining.
    match strong_horn_backdoor::decide(compact_variable_count, &compact_clauses)? {
        strong_horn_backdoor::Outcome::Unsupported => {}
        strong_horn_backdoor::Outcome::Unsat => {
            return Ok(SolveOutcome {
                model: None,
                stats: SearchStats::default(),
            });
        }
        strong_horn_backdoor::Outcome::Sat(compact_model) => {
            if !sat::assignment_satisfies(compact_variable_count, &compact_clauses, &compact_model)?
            {
                return Err("Horn backdoor prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(lift_model(&active_variables, compact_model)?),
                stats: SearchStats::default(),
            });
        }
    }

    // A second Horn route branches only to logarithmic depth and solves
    // disconnected residual components independently.
    match recursive_horn::decide(compact_variable_count, &compact_clauses)? {
        recursive_horn::Outcome::Unsupported => {}
        recursive_horn::Outcome::Unsat => {
            return Ok(SolveOutcome {
                model: None,
                stats: SearchStats::default(),
            });
        }
        recursive_horn::Outcome::Sat(compact_model) => {
            if !sat::assignment_satisfies(compact_variable_count, &compact_clauses, &compact_model)?
            {
                return Err("recursive Horn prepass produced an invalid assignment".to_string());
            }
            return Ok(SolveOutcome {
                model: Some(lift_model(&active_variables, compact_model)?),
                stats: SearchStats::default(),
            });
        }
    }

    let mut stats = SearchStats::default();
    let initial = vec![None; compact_variable_count];
    let compact_model = search(&compact_clauses, initial, false, &mut stats)?;
    if let Some(ref assignment) = compact_model {
        if !sat::assignment_satisfies(compact_variable_count, &compact_clauses, assignment)? {
            return Err("solver produced an invalid assignment".to_string());
        }
    }
    let model = compact_model
        .map(|assignment| lift_model(&active_variables, assignment))
        .transpose()?;
    Ok(SolveOutcome { model, stats })
}

fn validate_original_model(
    variable_count: usize,
    clauses: &[Clause],
    model: &[(usize, bool)],
) -> Result<(), String> {
    let mut values = BTreeMap::new();
    for &(variable, value) in model {
        if variable == 0 || variable > variable_count || values.insert(variable, value).is_some() {
            return Err("solver returned an invalid variable in its model".to_string());
        }
    }
    for (clause_index, clause) in clauses.iter().enumerate() {
        let satisfied = clause.iter().any(|&literal| {
            let variable = literal.unsigned_abs() as usize;
            values
                .get(&variable)
                .is_some_and(|&value| value == (literal > 0))
        });
        if !satisfied {
            return Err(format!(
                "solver returned a model that fails original clause {}",
                clause_index + 1
            ));
        }
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let path = env::args()
        .nth(1)
        .ok_or_else(|| "usage: sat-dpll <input.cnf>".to_string())?;
    let input = fs::read_to_string(&path).map_err(|error| format!("{path}: {error}"))?;
    let (variable_count, clauses) = parse_dimacs(&input)?;
    let outcome = solve(variable_count, &clauses)?;
    if let Some(model) = &outcome.model {
        validate_original_model(variable_count, &clauses, model)?;
    }

    match outcome.model {
        None => println!("UNSAT"),
        Some(model) => {
            println!("SAT");
            print!("v");
            for (variable, value) in model {
                if value {
                    print!(" {variable}");
                } else {
                    print!(" -{variable}");
                }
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
