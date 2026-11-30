/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Literal {
    pub variable: usize,
    pub positive: bool,
}

pub type Clause = Vec<Literal>;

#[derive(Debug)]
pub struct Cnf {
    pub variable_count: usize,
    pub clauses: Vec<Clause>,
}

/// A clause is handled only when it excludes one assignment to three
/// distinct variables. Return that assignment in sorted-variable order.
fn forbidden_pattern(clause: &Clause, variable_count: usize) -> Option<(Vec<usize>, u8)> {
    if clause.len() != 3 {
        return None;
    }
    let mut variables: Vec<usize> = clause.iter().map(|literal| literal.variable).collect();
    if variables.iter().any(|&variable| variable >= variable_count) {
        return None;
    }
    variables.sort_unstable();
    variables.dedup();
    if variables.len() != 3 {
        return None;
    }

    let mut pattern = 0_u8;
    for literal in clause {
        let position = variables.iter().position(|&v| v == literal.variable)?;
        if !literal.positive {
            pattern |= 1 << position;
        }
    }
    Some((variables, pattern))
}

/// Extract every complete four-clause parity group found in the formula.
/// Clauses that do not form a whole group stay available for later checking.
fn extract_xor_system(cnf: &Cnf) -> Option<(Vec<(Vec<usize>, bool)>, Vec<bool>)> {
    let mut groups = BTreeMap::<Vec<usize>, [Vec<usize>; 8]>::new();
    for (clause_index, clause) in cnf.clauses.iter().enumerate() {
        if clause
            .iter()
            .any(|literal| literal.variable >= cnf.variable_count)
        {
            return None;
        }
        if let Some((variables, pattern)) = forbidden_pattern(clause, cnf.variable_count) {
            groups
                .entry(variables)
                .or_insert_with(|| std::array::from_fn(|_| Vec::new()))[pattern as usize]
                .push(clause_index);
        }
    }

    let mut equations = Vec::new();
    let mut consumed = vec![false; cnf.clauses.len()];
    for (variables, patterns) in groups {
        for forbidden_parity in 0_u32..=1 {
            let pattern_ids: Vec<usize> = (0_usize..8)
                .filter(|&pattern| pattern.count_ones() % 2 == forbidden_parity)
                .collect();
            if pattern_ids
                .iter()
                .all(|&pattern| !patterns[pattern].is_empty())
            {
                for pattern in pattern_ids {
                    for &clause_index in &patterns[pattern] {
                        consumed[clause_index] = true;
                    }
                }
                equations.push((variables, forbidden_parity == 0));
                break;
            }
        }
    }
    Some((equations, consumed))
}

struct ReducedSystem {
    rows: Vec<Vec<u8>>,
    pivot_columns: Vec<usize>,
    free_columns: Vec<usize>,
    variable_count: usize,
}

/// Reduce a binary linear system. None means that its equations conflict.
fn reduce_system(
    variable_count: usize,
    equations: &[(Vec<usize>, bool)],
) -> Result<ReducedSystem, ()> {
    let mut rows: Vec<Vec<u8>> = equations
        .iter()
        .map(|(variables, rhs)| {
            let mut row = vec![0_u8; variable_count + 1];
            for &variable in variables {
                row[variable] ^= 1;
            }
            row[variable_count] = u8::from(*rhs);
            row
        })
        .collect();

    let mut pivot_row = 0;
    let mut pivot_columns = Vec::new();
    for column in 0..variable_count {
        let Some(found) = (pivot_row..rows.len()).find(|&row| rows[row][column] != 0) else {
            continue;
        };
        rows.swap(pivot_row, found);
        for row in 0..rows.len() {
            if row != pivot_row && rows[row][column] != 0 {
                for entry in column..=variable_count {
                    rows[row][entry] ^= rows[pivot_row][entry];
                }
            }
        }
        pivot_columns.push(column);
        pivot_row += 1;
    }

    if rows.iter().any(|row| {
        row[..variable_count].iter().all(|&entry| entry == 0) && row[variable_count] != 0
    }) {
        return Err(());
    }
    let mut is_pivot = vec![false; variable_count];
    for &column in &pivot_columns {
        is_pivot[column] = true;
    }
    let free_columns = (0..variable_count)
        .filter(|&column| !is_pivot[column])
        .collect();
    Ok(ReducedSystem {
        rows,
        pivot_columns,
        free_columns,
        variable_count,
    })
}

fn assignment_from_free(system: &ReducedSystem, free_values: &[bool]) -> Vec<bool> {
    let mut assignment = vec![false; system.variable_count];
    for (index, &column) in system.free_columns.iter().enumerate() {
        assignment[column] = free_values[index];
    }
    for (row_index, &column) in system.pivot_columns.iter().enumerate() {
        let row = &system.rows[row_index];
        let mut value = row[system.variable_count] != 0;
        for &free_column in &system.free_columns {
            value ^= row[free_column] != 0 && assignment[free_column];
        }
        assignment[column] = value;
    }
    assignment
}

fn formula_satisfied(clauses: &[Clause], assignment: &[bool]) -> bool {
    clauses.iter().all(|clause| {
        clause
            .iter()
            .any(|literal| assignment[literal.variable] == literal.positive)
    })
}

fn increment_binary(bits: &mut [bool]) -> bool {
    for bit in bits {
        if !*bit {
            *bit = true;
            return true;
        }
        *bit = false;
    }
    false
}

/// Try exact parity elimination, then enumerate a small affine solution set.
/// Some(answer) is returned only after an exact check; None means a caller
/// must use another exact SAT method.
pub fn solve_xor_cnf(cnf: &Cnf) -> Option<bool> {
    let (equations, consumed) = extract_xor_system(cnf)?;
    let active: BTreeSet<usize> = cnf
        .clauses
        .iter()
        .flat_map(|clause| clause.iter().map(|literal| literal.variable))
        .collect();
    let compact_index: BTreeMap<usize, usize> = active
        .iter()
        .copied()
        .enumerate()
        .map(|(compact, original)| (original, compact))
        .collect();
    let compact_equations: Vec<(Vec<usize>, bool)> = equations
        .iter()
        .map(|(variables, rhs)| {
            (
                variables
                    .iter()
                    .map(|variable| compact_index[variable])
                    .collect(),
                *rhs,
            )
        })
        .collect();
    let compact_clauses: Vec<Clause> = cnf
        .clauses
        .iter()
        .map(|clause| {
            clause
                .iter()
                .map(|literal| Literal {
                    variable: compact_index[&literal.variable],
                    positive: literal.positive,
                })
                .collect()
        })
        .collect();
    let system = match reduce_system(active.len(), &compact_equations) {
        Ok(system) => system,
        Err(()) => return Some(false),
    };

    if consumed.iter().all(|&is_consumed| is_consumed) {
        return Some(true);
    }

    let literal_count: usize = cnf.clauses.iter().map(Vec::len).sum();
    let input_measure = cnf
        .clauses
        .len()
        .saturating_add(literal_count)
        .saturating_add(active.len())
        .saturating_add(1);
    let log_measure = usize::BITS as usize - 1 - input_measure.leading_zeros() as usize;
    if system.free_columns.len() > log_measure {
        return None;
    }

    let mut free_values = vec![false; system.free_columns.len()];
    loop {
        let assignment = assignment_from_free(&system, &free_values);
        if formula_satisfied(&compact_clauses, &assignment) {
            return Some(true);
        }
        if !increment_binary(&mut free_values) {
            return Some(false);
        }
    }
}
