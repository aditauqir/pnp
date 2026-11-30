/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

// This is a known restricted strong-backdoor method, not a complete SAT
// algorithm. It handles 3-CNF formulas with a strong 2-CNF backdoor within
// the logarithmic cap; otherwise it returns Unsupported for exact fallback.
pub enum Outcome {
    Unsupported,
    Unsat,
    Sat(Vec<bool>),
}

fn normalize(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Option<Vec<Vec<i64>>>, String> {
    let mut normalized = Vec::with_capacity(clauses.len());
    let mut unsupported_width = false;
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
            if clean.len() > 3 {
                unsupported_width = true;
            }
            normalized.push(clean);
        }
    }
    Ok((!unsupported_width).then_some(normalized))
}

fn input_measure(variable_count: usize, clauses: &[Vec<i64>]) -> usize {
    let literal_count = clauses
        .iter()
        .fold(0_usize, |total, clause| total.saturating_add(clause.len()));
    variable_count
        .saturating_add(clauses.len())
        .saturating_add(literal_count)
        .saturating_add(1)
}

fn floor_log2(value: usize) -> usize {
    (usize::BITS - 1 - value.leading_zeros()) as usize
}

fn first_unhit_three<'a>(clauses: &'a [Vec<i64>], core: &[usize]) -> Option<&'a Vec<i64>> {
    clauses.iter().find(|clause| {
        clause.len() == 3
            && !clause
                .iter()
                .any(|literal| core.contains(&(literal.unsigned_abs() as usize - 1)))
    })
}

fn find_core_rec(clauses: &[Vec<i64>], core: &mut Vec<usize>, cap: usize) -> bool {
    let Some(clause) = first_unhit_three(clauses, core) else {
        return true;
    };
    if core.len() == cap {
        return false;
    }

    for &literal in clause {
        core.push(literal.unsigned_abs() as usize - 1);
        if find_core_rec(clauses, core, cap) {
            return true;
        }
        core.pop();
    }
    false
}

fn find_core(clauses: &[Vec<i64>], cap: usize) -> Option<Vec<usize>> {
    let mut core = Vec::new();
    find_core_rec(clauses, &mut core, cap).then_some(core)
}

fn is_strong_core(clauses: &[Vec<i64>], core: &[usize]) -> bool {
    let selected: BTreeSet<usize> = core.iter().copied().collect();
    selected.len() == core.len()
        && clauses.iter().all(|clause| {
            clause
                .iter()
                .filter(|literal| !selected.contains(&(literal.unsigned_abs() as usize - 1)))
                .count()
                <= 2
        })
}

fn restrict(
    clauses: &[Vec<i64>],
    core_values: &[Option<bool>],
) -> Result<Option<Vec<Vec<i64>>>, ()> {
    let mut restricted = Vec::with_capacity(clauses.len());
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
        if residual.len() > 2 {
            return Err(());
        }
        if residual.is_empty() {
            return Ok(None);
        }
        restricted.push(residual);
    }
    Ok(Some(restricted))
}

fn node(literal: i64) -> usize {
    let variable = literal.unsigned_abs() as usize - 1;
    2 * variable + usize::from(literal < 0)
}

fn add_implication(graph: &mut [Vec<usize>], reverse: &mut [Vec<usize>], from: usize, to: usize) {
    graph[from].push(to);
    reverse[to].push(from);
}

fn finish_order(graph: &[Vec<usize>]) -> Vec<usize> {
    let mut seen = vec![false; graph.len()];
    let mut order = Vec::with_capacity(graph.len());
    for start in 0..graph.len() {
        if seen[start] {
            continue;
        }
        seen[start] = true;
        let mut stack = vec![(start, 0_usize)];
        while let Some((vertex, next_edge)) = stack.last_mut() {
            if *next_edge < graph[*vertex].len() {
                let neighbor = graph[*vertex][*next_edge];
                *next_edge += 1;
                if !seen[neighbor] {
                    seen[neighbor] = true;
                    stack.push((neighbor, 0));
                }
            } else {
                order.push(*vertex);
                stack.pop();
            }
        }
    }
    order
}

fn assign_components(order: &[usize], reverse: &[Vec<usize>]) -> Vec<usize> {
    let mut components = vec![usize::MAX; reverse.len()];
    let mut component = 0;
    for &start in order.iter().rev() {
        if components[start] != usize::MAX {
            continue;
        }
        components[start] = component;
        let mut stack = vec![start];
        while let Some(vertex) = stack.pop() {
            for &neighbor in &reverse[vertex] {
                if components[neighbor] == usize::MAX {
                    components[neighbor] = component;
                    stack.push(neighbor);
                }
            }
        }
        component += 1;
    }
    components
}

pub(crate) fn solve_two_cnf(variable_count: usize, clauses: &[Vec<i64>]) -> Option<Vec<bool>> {
    let mut graph = vec![Vec::new(); variable_count.saturating_mul(2)];
    let mut reverse = graph.clone();
    for clause in clauses {
        if clause.is_empty() || clause.len() > 2 {
            return None;
        }
        let first = node(clause[0]);
        let second = node(*clause.get(1).unwrap_or(&clause[0]));
        add_implication(&mut graph, &mut reverse, first ^ 1, second);
        add_implication(&mut graph, &mut reverse, second ^ 1, first);
    }
    let components = assign_components(&finish_order(&graph), &reverse);
    if (0..variable_count).any(|variable| components[2 * variable] == components[2 * variable + 1])
    {
        return None;
    }
    Some(
        (0..variable_count)
            .map(|variable| components[2 * variable] > components[2 * variable + 1])
            .collect(),
    )
}

fn satisfies(variable_count: usize, clauses: &[Vec<i64>], assignment: &[bool]) -> bool {
    assignment.len() == variable_count
        && clauses.iter().all(|clause| {
            clause.iter().any(|&literal| {
                let variable = literal.unsigned_abs() as usize - 1;
                assignment[variable] == (literal > 0)
            })
        })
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

pub(crate) fn split_components(
    variable_count: usize,
    clauses: &[Vec<i64>],
) -> Vec<(Vec<usize>, Vec<Vec<i64>>)> {
    let mut parent: Vec<usize> = (0..variable_count).collect();
    let mut sizes = vec![1; variable_count];
    for clause in clauses {
        let mut variables = clause
            .iter()
            .map(|literal| literal.unsigned_abs() as usize - 1);
        if let Some(first) = variables.next() {
            for variable in variables {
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

pub(crate) fn localize_component(
    variables: &[usize],
    clauses: &[Vec<i64>],
) -> Result<Vec<Vec<i64>>, String> {
    let positions: BTreeMap<usize, i64> = variables
        .iter()
        .enumerate()
        .map(|(index, &variable)| {
            i64::try_from(index + 1)
                .map(|local| (variable, local))
                .map_err(|_| "too many variables in one component".to_string())
        })
        .collect::<Result<_, _>>()?;
    clauses
        .iter()
        .map(|clause| {
            clause
                .iter()
                .map(|&literal| {
                    let global = usize::try_from(literal.unsigned_abs())
                        .map_err(|_| format!("literal {literal} is too large"))?
                        - 1;
                    let local = *positions
                        .get(&global)
                        .ok_or_else(|| "component map missed a variable".to_string())?;
                    Ok(if literal > 0 { local } else { -local })
                })
                .collect::<Result<Vec<_>, String>>()
        })
        .collect()
}

/// Decide 3-CNF formulas with a strong 2-CNF backdoor of size at most
/// `floor(log2(L + 2))`, where `L` is variables plus clauses plus literal
/// occurrences plus one. Variables must be compact in the input range; the
/// DPLL caller compacts them before calling this function. Independent
/// components each get their own cap. `Unsupported` means some component did
/// not fit the cap or the input is outside the supported format.
pub fn decide(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Outcome, String> {
    let size = input_measure(variable_count, clauses)
        .saturating_add(2)
        .max(1);
    let Some(normalized) = normalize(variable_count, clauses)? else {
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

    let components = split_components(variable_count, &normalized);
    if components.len() > 1 {
        let mut combined = vec![false; variable_count];
        let mut unsupported = false;
        for (variables, component) in components {
            let local_clauses = localize_component(&variables, &component)?;
            match decide(variables.len(), &local_clauses)? {
                Outcome::Unsupported => unsupported = true,
                Outcome::Unsat => return Ok(Outcome::Unsat),
                Outcome::Sat(model) => {
                    if model.len() != variables.len() {
                        return Err("component returned a malformed model".to_string());
                    }
                    for (local, &global) in variables.iter().enumerate() {
                        combined[global] = model[local];
                    }
                }
            }
        }
        if unsupported {
            return Ok(Outcome::Unsupported);
        }
        if !satisfies(variable_count, &normalized, &combined) {
            return Err("componentwise 2-SAT route produced an invalid model".to_string());
        }
        return Ok(Outcome::Sat(combined));
    }

    let cap = floor_log2(size);
    let Some(core) = find_core(&normalized, cap) else {
        return Ok(Outcome::Unsupported);
    };
    if !is_strong_core(&normalized, &core) {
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
        let residual = match restrict(&normalized, &core_values) {
            Err(()) => return Ok(Outcome::Unsupported),
            Ok(None) => continue,
            Ok(Some(residual)) => residual,
        };
        if let Some(mut model) = solve_two_cnf(variable_count, &residual) {
            for &variable in &core {
                model[variable] = core_values[variable].unwrap();
            }
            if !satisfies(variable_count, &normalized, &model) {
                return Err("2-SAT backdoor prepass produced an invalid model".to_string());
            }
            return Ok(Outcome::Sat(model));
        }
    }
    Ok(Outcome::Unsat)
}
