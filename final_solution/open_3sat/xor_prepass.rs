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

/// Recognize a whole CNF made from complete parity-clause groups.
/// Each group must contain exactly the four assignments of one wrong parity.
/// Returning None means callers must use another exact method.
fn extract_complete_xor_system(cnf: &Cnf) -> Option<Vec<(Vec<usize>, bool)>> {
    let mut groups = BTreeMap::<Vec<usize>, u8>::new();
    let mut clause_count = 0_usize;
    for clause in &cnf.clauses {
        let (variables, pattern) = forbidden_pattern(clause, cnf.variable_count)?;
        let patterns = groups.entry(variables).or_insert(0);
        let bit = 1_u8 << pattern;
        if *patterns & bit != 0 {
            return None;
        }
        *patterns |= bit;
        clause_count += 1;
    }

    if groups
        .values()
        .map(|bits| bits.count_ones() as usize)
        .sum::<usize>()
        != clause_count
    {
        return None;
    }

    let mut equations = Vec::with_capacity(groups.len());
    for (variables, patterns) in groups {
        if patterns.count_ones() != 4 {
            return None;
        }
        let first = (0_u8..8).find(|pattern| patterns & (1 << pattern) != 0)?;
        let forbidden_parity = first.count_ones() % 2;
        for pattern in 0_u8..8 {
            let present = patterns & (1 << pattern) != 0;
            let expected = pattern.count_ones() % 2 == forbidden_parity;
            if present != expected {
                return None;
            }
        }
        equations.push((variables, forbidden_parity == 0));
    }
    Some(equations)
}

/// Test consistency of a system over GF(2) by Gauss-Jordan elimination.
fn consistent(variable_count: usize, equations: &[(Vec<usize>, bool)]) -> bool {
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
        pivot_row += 1;
    }

    rows.iter().all(|row| {
        row[..variable_count].iter().any(|&entry| entry != 0) || row[variable_count] == 0
    })
}

/// Return Some(true/false) when every clause is in a complete XOR group.
/// Return None for all other formulas; no SAT answer is guessed in that case.
pub fn solve_xor_cnf(cnf: &Cnf) -> Option<bool> {
    let equations = extract_complete_xor_system(cnf)?;
    let active: BTreeSet<usize> = equations
        .iter()
        .flat_map(|(variables, _)| variables.iter().copied())
        .collect();
    let compact_index: BTreeMap<usize, usize> = active
        .iter()
        .copied()
        .enumerate()
        .map(|(compact, original)| (original, compact))
        .collect();
    let compact_equations: Vec<(Vec<usize>, bool)> = equations
        .into_iter()
        .map(|(variables, rhs)| {
            (
                variables
                    .iter()
                    .map(|variable| compact_index[variable])
                    .collect(),
                rhs,
            )
        })
        .collect();
    Some(consistent(active.len(), &compact_equations))
}
