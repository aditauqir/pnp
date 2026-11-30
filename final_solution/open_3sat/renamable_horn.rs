/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use crate::{small_backdoor, strong_horn_backdoor};

pub enum Outcome {
    Unsupported,
    Unsat,
    Sat(Vec<bool>),
}

fn find_renaming(variable_count: usize, clauses: &[Vec<i64>]) -> Option<Vec<bool>> {
    let mut constraints = Vec::new();
    for clause in clauses {
        for left in 0..clause.len() {
            for right in left + 1..clause.len() {
                // A pair cannot both stay positive after variable flips.
                constraints.push(vec![clause[left], clause[right]]);
            }
        }
    }
    small_backdoor::solve_two_cnf(variable_count, &constraints)
}

fn is_horn(clauses: &[Vec<i64>]) -> bool {
    clauses
        .iter()
        .all(|clause| clause.iter().filter(|&&literal| literal > 0).count() <= 1)
}

fn solve_component(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Outcome, String> {
    let Some(flips) = find_renaming(variable_count, clauses) else {
        return Ok(Outcome::Unsupported);
    };
    let renamed: Vec<Vec<i64>> = clauses
        .iter()
        .map(|clause| {
            clause
                .iter()
                .map(|&literal| {
                    let variable = literal.unsigned_abs() as usize - 1;
                    if flips[variable] { -literal } else { literal }
                })
                .collect()
        })
        .collect();
    if !is_horn(&renamed) {
        return Ok(Outcome::Unsupported);
    }
    let Some(renamed_model) = strong_horn_backdoor::solve_horn(variable_count, &renamed) else {
        return Ok(Outcome::Unsat);
    };
    let model: Vec<bool> = renamed_model
        .into_iter()
        .zip(flips)
        .map(|(value, flipped)| if flipped { !value } else { value })
        .collect();
    if !strong_horn_backdoor::satisfies(variable_count, clauses, &model) {
        return Err("renamable-Horn component returned an invalid model".to_string());
    }
    Ok(Outcome::Sat(model))
}

/// Solve each component that becomes Horn after flipping variable signs.
/// Pairwise clause constraints form a 2-SAT instance for the flips.
pub fn decide(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Outcome, String> {
    let Some(normalized) = strong_horn_backdoor::normalize(variable_count, clauses)? else {
        return Ok(Outcome::Unsupported);
    };
    if normalized.iter().any(Vec::is_empty) {
        return Ok(Outcome::Unsat);
    }
    let mut input_variables = BTreeSet::new();
    for &literal in clauses.iter().flatten() {
        let variable = usize::try_from(literal.unsigned_abs())
            .map_err(|_| format!("literal {literal} is too large"))?;
        input_variables.insert(variable - 1);
    }
    if input_variables.len() != variable_count {
        return Ok(Outcome::Unsupported);
    }
    if normalized.is_empty() {
        return Ok(Outcome::Sat(vec![false; variable_count]));
    }

    let components = small_backdoor::split_components(variable_count, &normalized);
    let mut combined = vec![false; variable_count];
    let mut unsupported = false;
    for (variables, component) in components {
        let local = small_backdoor::localize_component(&variables, &component)?;
        match solve_component(variables.len(), &local)? {
            Outcome::Unsupported => unsupported = true,
            Outcome::Unsat => return Ok(Outcome::Unsat),
            Outcome::Sat(model) => {
                if model.len() != variables.len() {
                    return Err("renamable-Horn component returned a malformed model".to_string());
                }
                for (local_index, &global_index) in variables.iter().enumerate() {
                    combined[global_index] = model[local_index];
                }
            }
        }
    }
    if unsupported {
        return Ok(Outcome::Unsupported);
    }
    if !strong_horn_backdoor::satisfies(variable_count, &normalized, &combined) {
        return Err("componentwise renamable-Horn route returned an invalid model".to_string());
    }
    Ok(Outcome::Sat(combined))
}
