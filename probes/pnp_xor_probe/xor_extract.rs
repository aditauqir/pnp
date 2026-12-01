// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
// External research probe. It tests exact XOR-CNF recognition and elimination.
use std::collections::{BTreeMap, BTreeSet};

type Edge = (usize, usize);

#[derive(Clone, Copy, Debug)]
struct Literal {
    variable: usize,
    positive: bool,
}

type Clause = Vec<Literal>;

#[derive(Debug)]
struct Cnf {
    variable_count: usize,
    clauses: Vec<Clause>,
}

fn mobius_ladder(vertex_count: usize, odd_charge: bool) -> Cnf {
    assert!(vertex_count >= 6 && vertex_count.is_multiple_of(2));
    let mut edges = BTreeSet::<Edge>::new();
    for vertex in 0..vertex_count {
        let next = (vertex + 1) % vertex_count;
        edges.insert((vertex.min(next), vertex.max(next)));
    }
    for vertex in 0..vertex_count / 2 {
        edges.insert((vertex, vertex + vertex_count / 2));
    }
    assert_eq!(edges.len(), 3 * vertex_count / 2);

    let edge_ids: BTreeMap<Edge, usize> = edges
        .iter()
        .copied()
        .enumerate()
        .map(|(id, edge)| (edge, id))
        .collect();
    let mut incident = vec![Vec::new(); vertex_count];
    for &(left, right) in &edges {
        incident[left].push(edge_ids[&(left, right)]);
        incident[right].push(edge_ids[&(left, right)]);
    }
    assert!(incident.iter().all(|vars| vars.len() == 3));

    let mut clauses = Vec::new();
    for (vertex, variables) in incident.iter().enumerate() {
        let rhs = odd_charge && vertex == 0;
        for forbidden in 0_u8..8 {
            let parity = ((forbidden >> 0) ^ (forbidden >> 1) ^ (forbidden >> 2)) & 1 != 0;
            if parity == rhs {
                continue;
            }
            clauses.push(
                variables
                    .iter()
                    .enumerate()
                    .map(|(position, &variable)| Literal {
                        variable,
                        positive: ((forbidden >> position) & 1) == 0,
                    })
                    .collect(),
            );
        }
    }
    Cnf {
        variable_count: edges.len(),
        clauses,
    }
}

/// Recognize clauses that exclude one assignment to three distinct variables.
/// Return the assignment that falsifies a clause, in sorted-variable order.
fn forbidden_pattern(clause: &Clause, variable_count: usize) -> Option<(Vec<usize>, u8)> {
    if clause.len() != 3 {
        return None;
    }
    let mut variables: Vec<usize> = clause.iter().map(|lit| lit.variable).collect();
    if variables.iter().any(|&v| v >= variable_count) {
        return None;
    }
    variables.sort_unstable();
    variables.dedup();
    if variables.len() != 3 {
        return None;
    }
    let mut pattern = 0_u8;
    for lit in clause {
        let position = variables.iter().position(|&v| v == lit.variable)?;
        let value_when_false = !lit.positive;
        if value_when_false {
            pattern |= 1 << position;
        }
    }
    Some((variables, pattern))
}

/// If all clauses form complete parity-forbidding groups, return the XOR rows.
/// Otherwise return None, so a caller can safely use an exact general solver.
fn extract_complete_xor_system(cnf: &Cnf) -> Option<Vec<(Vec<usize>, bool)>> {
    let mut groups = BTreeMap::<Vec<usize>, u8>::new();
    for clause in &cnf.clauses {
        let (variables, pattern) = forbidden_pattern(clause, cnf.variable_count)?;
        let patterns = groups.entry(variables).or_insert(0);
        let bit = 1_u8 << pattern;
        if *patterns & bit != 0 {
            return None;
        }
        *patterns |= bit;
    }

    if groups.values().map(|patterns| patterns.count_ones() as usize).sum::<usize>()
        != cnf.clauses.len()
    {
        return None;
    }

    let mut equations = Vec::with_capacity(groups.len());
    for (variables, patterns) in groups {
        if patterns.count_ones() != 4 {
            return None;
        }
        let forbidden_parity = (0_u8..8)
            .find(|pattern| patterns & (1 << pattern) != 0)?
            .count_ones()
            % 2;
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

/// Solve a binary linear system by Gauss-Jordan elimination.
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

/// Some(answer) only when the whole CNF was recognized as XOR groups.
fn solve_xor_cnf(cnf: &Cnf) -> Option<bool> {
    let equations = extract_complete_xor_system(cnf)?;
    Some(consistent(cnf.variable_count, &equations))
}

fn main() {
    for vertex_count in [8, 12, 24, 48, 96, 192] {
        let unsat = mobius_ladder(vertex_count, true);
        let sat = mobius_ladder(vertex_count, false);
        assert_eq!(unsat.clauses.len(), 4 * vertex_count);
        assert_eq!(sat.clauses.len(), 4 * vertex_count);
        assert_eq!(solve_xor_cnf(&unsat), Some(false));
        assert_eq!(solve_xor_cnf(&sat), Some(true));
        println!(
            "vertices={vertex_count}, xor_variables={}, clauses={}, odd charge=UNSAT, zero charge=SAT",
            unsat.variable_count,
            unsat.clauses.len()
        );
    }

    let ordinary_clause = Cnf {
        variable_count: 3,
        clauses: vec![vec![
            Literal { variable: 0, positive: true },
            Literal { variable: 1, positive: true },
            Literal { variable: 2, positive: true },
        ]],
    };
    assert_eq!(solve_xor_cnf(&ordinary_clause), None);
    println!("ordinary 3-clause: not classified as an XOR-only instance");
}
