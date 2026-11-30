/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

// Exact fast path for 3-CNF formulas with a small strong Horn backdoor.
// If no core fits the logarithmic cap, return Unsupported for DPLL fallback.

pub enum Outcome {
    Unsupported,
    Unsat,
    Sat(Vec<bool>),
}

pub(crate) fn normalize(
    variable_count: usize,
    clauses: &[Vec<i64>],
) -> Result<Option<Vec<Vec<i64>>>, String> {
    let mut normalized = Vec::with_capacity(clauses.len());
    let mut wide = false;
    for (clause_index, clause) in clauses.iter().enumerate() {
        for &literal in clause {
            let variable = usize::try_from(literal.unsigned_abs())
                .map_err(|_| format!("literal {literal} is too large"))?;
            if literal == 0 || variable == 0 || variable > variable_count {
                return Err(format!(
                    "literal {literal} in clause {} is outside the compact variable range",
                    clause_index + 1
                ));
            }
        }
        let mut clean = Vec::with_capacity(clause.len());
        let mut tautology = false;
        for &literal in clause {
            let opposite = literal
                .checked_neg()
                .ok_or_else(|| format!("literal {literal} cannot be negated"))?;
            if clean.contains(&opposite) {
                tautology = true;
                break;
            }
            if !clean.contains(&literal) {
                clean.push(literal);
            }
        }
        if !tautology {
            wide |= clean.len() > 3;
            normalized.push(clean);
        }
    }
    Ok((!wide).then_some(normalized))
}

fn input_measure(variable_count: usize, clauses: &[Vec<i64>]) -> usize {
    let literals = clauses
        .iter()
        .fold(0_usize, |sum, clause| sum.saturating_add(clause.len()));
    variable_count
        .saturating_add(clauses.len())
        .saturating_add(literals)
        .saturating_add(1)
}

fn floor_log2(value: usize) -> usize {
    (usize::BITS - 1 - value.leading_zeros()) as usize
}

fn positive_variables(clause: &[i64]) -> Vec<usize> {
    clause
        .iter()
        .filter(|&&literal| literal > 0)
        .map(|&literal| literal as usize - 1)
        .collect()
}

fn first_deficient_clause(clauses: &[Vec<i64>], core: &[usize]) -> Option<(Vec<usize>, usize)> {
    clauses.iter().find_map(|clause| {
        let positives = positive_variables(clause);
        if positives.len() < 2 {
            return None;
        }
        // To make a clause Horn under every core assignment, the core must
        // contain all but one of its positive variables.
        let required = positives.len() - 1;
        let already_selected = positives
            .iter()
            .filter(|variable| core.contains(variable))
            .count();
        (already_selected < required).then(|| (positives, required - already_selected))
    })
}

fn choose_subsets(
    items: &[usize],
    needed: usize,
    start: usize,
    current: &mut Vec<usize>,
    output: &mut Vec<Vec<usize>>,
) {
    if needed == 0 {
        output.push(current.clone());
        return;
    }
    if items.len().saturating_sub(start) < needed {
        return;
    }
    for index in start..=items.len() - needed {
        current.push(items[index]);
        choose_subsets(items, needed - 1, index + 1, current, output);
        current.pop();
    }
}

fn find_core_rec(clauses: &[Vec<i64>], core: &mut Vec<usize>, cap: usize) -> bool {
    let Some((positives, needed)) = first_deficient_clause(clauses, core) else {
        return true;
    };
    if core.len().saturating_add(needed) > cap {
        return false;
    }
    let candidates: Vec<usize> = positives
        .into_iter()
        .filter(|variable| !core.contains(variable))
        .collect();
    let mut choices = Vec::new();
    choose_subsets(&candidates, needed, 0, &mut Vec::new(), &mut choices);
    for choice in choices {
        let old_len = core.len();
        core.extend(choice);
        if find_core_rec(clauses, core, cap) {
            return true;
        }
        core.truncate(old_len);
    }
    false
}

fn find_core(clauses: &[Vec<i64>], cap: usize) -> Option<Vec<usize>> {
    let mut core = Vec::new();
    find_core_rec(clauses, &mut core, cap).then_some(core)
}

fn is_strong_horn_core(clauses: &[Vec<i64>], core: &[usize]) -> bool {
    clauses.iter().all(|clause| {
        let positives = positive_variables(clause);
        positives.len() <= 1
            || positives
                .iter()
                .filter(|variable| core.contains(variable))
                .count()
                >= positives.len() - 1
    })
}

fn restrict(
    clauses: &[Vec<i64>],
    core_values: &[Option<bool>],
) -> Result<Option<Vec<Vec<i64>>>, ()> {
    let mut residuals = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let mut residual = Vec::with_capacity(clause.len());
        let mut satisfied = false;
        for &literal in clause {
            let variable = literal.unsigned_abs() as usize - 1;
            if let Some(value) = core_values[variable] {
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
            return Ok(None);
        }
        if residual.iter().filter(|&&literal| literal > 0).count() > 1 {
            return Err(());
        }
        residuals.push(residual);
    }
    Ok(Some(residuals))
}

pub(crate) fn satisfies(variable_count: usize, clauses: &[Vec<i64>], assignment: &[bool]) -> bool {
    assignment.len() == variable_count
        && clauses.iter().all(|clause| {
            clause
                .iter()
                .any(|&literal| assignment[literal.unsigned_abs() as usize - 1] == (literal > 0))
        })
}

pub(crate) fn solve_horn(variable_count: usize, clauses: &[Vec<i64>]) -> Option<Vec<bool>> {
    if clauses.iter().any(|clause| {
        clause.is_empty() || clause.iter().filter(|&&literal| literal > 0).count() > 1
    }) {
        return None;
    }

    let mut assignment = vec![false; variable_count];
    loop {
        let mut changed = false;
        for clause in clauses {
            let head = clause
                .iter()
                .find(|&&literal| literal > 0)
                .map(|&literal| literal as usize - 1);
            let body_true = clause
                .iter()
                .filter(|&&literal| literal < 0)
                .all(|&literal| assignment[literal.unsigned_abs() as usize - 1]);
            if body_true {
                match head {
                    Some(variable) if !assignment[variable] => {
                        assignment[variable] = true;
                        changed = true;
                    }
                    Some(_) => {}
                    None => return None,
                }
            }
        }
        if !changed {
            break;
        }
    }
    satisfies(variable_count, clauses, &assignment).then_some(assignment)
}

/// Decide a 3-CNF formula with a strong Horn backdoor of size at most
/// `floor(log2(L + 2))`. `Unsupported` means no such core was found in the cap.
pub fn decide(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Outcome, String> {
    let measure = input_measure(variable_count, clauses)
        .saturating_add(2)
        .max(1);
    let Some(clauses) = normalize(variable_count, clauses)? else {
        return Ok(Outcome::Unsupported);
    };
    if clauses.iter().any(Vec::is_empty) {
        return Ok(Outcome::Unsat);
    }

    let cap = floor_log2(measure);
    let Some(core) = find_core(&clauses, cap) else {
        return Ok(Outcome::Unsupported);
    };
    if !is_strong_horn_core(&clauses, &core) {
        return Ok(Outcome::Unsupported);
    }

    let Some(assignment_count) = 1_usize.checked_shl(core.len() as u32) else {
        return Ok(Outcome::Unsupported);
    };
    for mask in 0..assignment_count {
        let mut core_values = vec![None; variable_count];
        for (index, &variable) in core.iter().enumerate() {
            core_values[variable] = Some((mask >> index) & 1 != 0);
        }
        let residual = match restrict(&clauses, &core_values) {
            Err(()) => return Ok(Outcome::Unsupported),
            Ok(None) => continue,
            Ok(Some(residual)) => residual,
        };
        if let Some(mut model) = solve_horn(variable_count, &residual) {
            for &variable in &core {
                model[variable] = core_values[variable].expect("core variable has a value");
            }
            if !satisfies(variable_count, &clauses, &model) {
                return Err("Horn backdoor prepass produced an invalid model".to_string());
            }
            return Ok(Outcome::Sat(model));
        }
    }
    Ok(Outcome::Unsat)
}
