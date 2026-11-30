/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::strong_horn_backdoor;

pub enum Outcome {
    Unsupported,
    Unsat,
    Sat(Vec<bool>),
}

fn input_measure(variable_count: usize, clauses: &[Vec<i64>]) -> usize {
    let literals = clauses
        .iter()
        .fold(0_usize, |sum, clause| sum.saturating_add(clause.len()));
    variable_count
        .saturating_add(clauses.len())
        .saturating_add(literals)
        .saturating_add(3)
        .max(1)
}

fn floor_log2(value: usize) -> usize {
    (usize::BITS - 1 - value.leading_zeros()) as usize
}

fn find_root(parent: &mut [usize], value: usize) -> usize {
    let mut root = value;
    while parent[root] != root {
        root = parent[root];
    }
    let mut current = value;
    while parent[current] != current {
        let next = parent[current];
        parent[current] = root;
        current = next;
    }
    root
}

fn join(parent: &mut [usize], sizes: &mut [usize], left: usize, right: usize) {
    let mut left_root = find_root(parent, left);
    let mut right_root = find_root(parent, right);
    if left_root == right_root {
        return;
    }
    if sizes[left_root] < sizes[right_root] {
        std::mem::swap(&mut left_root, &mut right_root);
    }
    parent[right_root] = left_root;
    sizes[left_root] = sizes[left_root].saturating_add(sizes[right_root]);
}

fn split_components(
    variable_count: usize,
    clauses: &[Vec<i64>],
) -> Vec<(Vec<usize>, Vec<Vec<i64>>)> {
    let mut parent: Vec<usize> = (0..variable_count).collect();
    let mut sizes = vec![1; variable_count];
    for clause in clauses {
        let variables: Vec<usize> = clause
            .iter()
            .map(|literal| literal.unsigned_abs() as usize - 1)
            .collect();
        if let Some((&first, rest)) = variables.split_first() {
            for &variable in rest {
                join(&mut parent, &mut sizes, first, variable);
            }
        }
    }

    let mut groups: BTreeMap<usize, (BTreeSet<usize>, Vec<Vec<i64>>)> = BTreeMap::new();
    for clause in clauses {
        let Some(&first) = clause.first() else {
            continue;
        };
        let first_variable = first.unsigned_abs() as usize - 1;
        let root = find_root(&mut parent, first_variable);
        let entry = groups.entry(root).or_default();
        entry.1.push(clause.clone());
        for &literal in clause {
            entry.0.insert(literal.unsigned_abs() as usize - 1);
        }
    }

    groups
        .into_values()
        .map(|(variables, clauses)| (variables.into_iter().collect(), clauses))
        .collect()
}

fn restrict(clauses: &[Vec<i64>], assignment: &[Option<bool>]) -> Option<Vec<Vec<i64>>> {
    let mut residuals = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let mut residual = Vec::with_capacity(clause.len());
        let mut satisfied = false;
        for &literal in clause {
            let variable = literal.unsigned_abs() as usize - 1;
            if let Some(value) = assignment[variable] {
                if value == (literal > 0) {
                    satisfied = true;
                    break;
                }
            } else {
                residual.push(literal);
            }
        }
        if satisfied {
            continue;
        }
        if residual.is_empty() {
            return None;
        }
        residuals.push(residual);
    }
    Some(residuals)
}

fn is_horn(clauses: &[Vec<i64>]) -> bool {
    clauses
        .iter()
        .all(|clause| clause.iter().filter(|&&literal| literal > 0).count() <= 1)
}

fn default_model(assignment: &[Option<bool>]) -> Vec<bool> {
    assignment
        .iter()
        .map(|value| value.unwrap_or(false))
        .collect()
}

fn propagate_units_and_pures(
    variable_count: usize,
    clauses: &[Vec<i64>],
    assignment: &mut [Option<bool>],
) -> bool {
    loop {
        let mut unit = None;
        let mut polarities = vec![0_u8; variable_count];
        for clause in clauses {
            let mut satisfied = false;
            let mut open = Vec::new();
            for &literal in clause {
                let variable = literal.unsigned_abs() as usize - 1;
                match assignment[variable] {
                    Some(value) if value == (literal > 0) => {
                        satisfied = true;
                        break;
                    }
                    Some(_) => {}
                    None => open.push(literal),
                }
            }
            if satisfied {
                continue;
            }
            if open.is_empty() {
                return false;
            }
            if open.len() == 1 {
                unit = Some(open[0]);
                break;
            }
            for literal in open {
                let variable = literal.unsigned_abs() as usize - 1;
                polarities[variable] |= if literal > 0 { 1 } else { 2 };
            }
        }

        if let Some(literal) = unit {
            let variable = literal.unsigned_abs() as usize - 1;
            assignment[variable] = Some(literal > 0);
            continue;
        }

        let mut changed = false;
        for (variable, polarity) in polarities.into_iter().enumerate() {
            if assignment[variable].is_none() && (polarity == 1 || polarity == 2) {
                assignment[variable] = Some(polarity == 1);
                changed = true;
            }
        }
        if !changed {
            return true;
        }
    }
}

fn search(
    variable_count: usize,
    clauses: &[Vec<i64>],
    assignment: Vec<Option<bool>>,
    remaining_depth: usize,
) -> Result<Outcome, String> {
    let Some(clauses) = strong_horn_backdoor::normalize(variable_count, clauses)? else {
        return Ok(Outcome::Unsupported);
    };
    if clauses.iter().any(Vec::is_empty) {
        return Ok(Outcome::Unsat);
    }
    let mut assignment = assignment;
    if !propagate_units_and_pures(variable_count, &clauses, &mut assignment) {
        return Ok(Outcome::Unsat);
    }
    let Some(clauses) = restrict(&clauses, &assignment) else {
        return Ok(Outcome::Unsat);
    };
    if clauses.is_empty() {
        return Ok(Outcome::Sat(default_model(&assignment)));
    }

    if is_horn(&clauses) {
        let Some(mut model) = strong_horn_backdoor::solve_horn(variable_count, &clauses) else {
            return Ok(Outcome::Unsat);
        };
        for (variable, value) in assignment.iter().enumerate() {
            if let Some(value) = value {
                model[variable] = *value;
            }
        }
        if !strong_horn_backdoor::satisfies(variable_count, &clauses, &model) {
            return Err("recursive Horn route produced an invalid model".to_string());
        }
        return Ok(Outcome::Sat(model));
    }

    let components = split_components(variable_count, &clauses);
    if components.len() > 1 {
        let mut combined = default_model(&assignment);
        let mut unsupported = false;
        for (variables, component) in components {
            match search(
                variable_count,
                &component,
                assignment.clone(),
                remaining_depth,
            )? {
                Outcome::Unsupported => unsupported = true,
                Outcome::Unsat => return Ok(Outcome::Unsat),
                Outcome::Sat(model) => {
                    for variable in variables {
                        combined[variable] = model[variable];
                    }
                }
            }
        }
        return if unsupported {
            Ok(Outcome::Unsupported)
        } else {
            Ok(Outcome::Sat(combined))
        };
    }

    if remaining_depth == 0 {
        return Ok(Outcome::Unsupported);
    }
    let Some(variable) = clauses.iter().find_map(|clause| {
        let positive_count = clause.iter().filter(|&&literal| literal > 0).count();
        (positive_count > 1)
            .then(|| clause.iter().find(|&&literal| literal > 0))
            .flatten()
            .map(|literal| literal.unsigned_abs() as usize - 1)
    }) else {
        return Err("non-Horn formula had no positive branch variable".to_string());
    };

    let mut saw_unsupported = false;
    for value in [false, true] {
        let mut child_assignment = assignment.clone();
        child_assignment[variable] = Some(value);
        let Some(child_clauses) = restrict(&clauses, &child_assignment) else {
            continue;
        };
        match search(
            variable_count,
            &child_clauses,
            child_assignment,
            remaining_depth - 1,
        )? {
            Outcome::Sat(model) => return Ok(Outcome::Sat(model)),
            Outcome::Unsat => {}
            Outcome::Unsupported => saw_unsupported = true,
        }
    }
    if saw_unsupported {
        Ok(Outcome::Unsupported)
    } else {
        Ok(Outcome::Unsat)
    }
}

/// Decide formulas whose chosen componentwise Horn branching depth is at most
/// `floor(log2(input_measure))`. Other formulas return `Unsupported`.
pub fn decide(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Outcome, String> {
    let measure = input_measure(variable_count, clauses);
    let Some(clauses) = strong_horn_backdoor::normalize(variable_count, clauses)? else {
        return Ok(Outcome::Unsupported);
    };
    if clauses.iter().any(Vec::is_empty) {
        return Ok(Outcome::Unsat);
    }
    search(
        variable_count,
        &clauses,
        vec![None; variable_count],
        floor_log2(measure),
    )
}
