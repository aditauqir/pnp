/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Literal {
    pub variable: usize,
    pub positive: bool,
}

pub type Clause = Vec<Literal>;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LocalEquation {
    /// The sorted variable scope. The low `coefficients` bits select variables.
    pub variables: Vec<usize>,
    pub coefficients: u8,
    pub rhs: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClosureResult {
    /// A set of at most three-variable clauses has no satisfying assignment.
    Unsatisfiable,
    /// These equations are consequences; keep the input clauses as well.
    Equations(Vec<LocalEquation>),
    /// An input clause mentions more than three distinct variables.
    Unsupported,
}

fn scope(clause: &Clause) -> Vec<usize> {
    let mut variables: Vec<_> = clause.iter().map(|literal| literal.variable).collect();
    variables.sort_unstable();
    variables.dedup();
    variables
}

fn clause_value(clause: &Clause, variables: &[usize], assignment: usize) -> bool {
    clause.iter().any(|literal| {
        let index = variables
            .binary_search(&literal.variable)
            .expect("the local clause scope must contain each literal");
        let value = assignment & (1 << index) != 0;
        value == literal.positive
    })
}

fn relation(clauses: &[Clause], variables: &[usize]) -> Vec<usize> {
    (0..(1 << variables.len()))
        .filter(|&assignment| {
            clauses
                .iter()
                .filter(|clause| {
                    clause
                        .iter()
                        .all(|literal| variables.binary_search(&literal.variable).is_ok())
                })
                .all(|clause| clause_value(clause, variables, assignment))
        })
        .collect()
}

fn parity(assignment: usize, coefficients: u8, width: usize) -> bool {
    (0..width).fold(false, |value, index| {
        value ^ (coefficients & (1 << index) != 0 && assignment & (1 << index) != 0)
    })
}

fn local_equations(variables: &[usize], models: &[usize]) -> Vec<LocalEquation> {
    (1..(1 << variables.len()))
        .flat_map(|coefficients| {
            [false, true].into_iter().filter_map(move |rhs| {
                models
                    .iter()
                    .all(|&assignment| parity(assignment, coefficients as u8, variables.len()) == rhs)
                    .then(|| LocalEquation {
                        variables: variables.to_vec(),
                        coefficients: coefficients as u8,
                        rhs,
                    })
            })
        })
        .collect()
}

fn all_scopes(variables: &[usize]) -> Vec<Vec<usize>> {
    let mut scopes = Vec::new();
    for &a in variables {
        scopes.push(vec![a]);
    }
    for i in 0..variables.len() {
        for j in (i + 1)..variables.len() {
            scopes.push(vec![variables[i], variables[j]]);
        }
    }
    for i in 0..variables.len() {
        for j in (i + 1)..variables.len() {
            for k in (j + 1)..variables.len() {
                scopes.push(vec![variables[i], variables[j], variables[k]]);
            }
        }
    }
    scopes
}

/// Add every affine equation implied by clauses supported on each variable
/// set of size at most three. Original clauses must stay in the formula: the
/// affine hull can be larger than the exact local relation.
pub fn extract_local_affine_closure(clauses: &[Clause]) -> ClosureResult {
    if clauses.iter().any(Vec::is_empty) {
        return ClosureResult::Unsatisfiable;
    }
    if clauses.iter().any(|clause| scope(clause).len() > 3) {
        return ClosureResult::Unsupported;
    }
    let active: BTreeSet<_> = clauses
        .iter()
        .flat_map(|clause| clause.iter().map(|literal| literal.variable))
        .collect();
    let active: Vec<_> = active.into_iter().collect();
    let mut equations = BTreeSet::new();
    for variables in all_scopes(&active) {
        let models = relation(clauses, &variables);
        if models.is_empty() {
            return ClosureResult::Unsatisfiable;
        }
        equations.extend(local_equations(&variables, &models));
    }
    ClosureResult::Equations(equations.into_iter().collect())
}

/// Check one emitted equation against a local truth-table assignment.
pub fn equation_holds(equation: &LocalEquation, assignment: usize) -> bool {
    parity(assignment, equation.coefficients, equation.variables.len()) == equation.rhs
}

#[cfg(test)]
mod tests {
    use super::*;

    fn forbidden_clause(mask: usize) -> Clause {
        (0..3)
            .map(|variable| Literal {
                variable,
                positive: mask & (1 << variable) == 0,
            })
            .collect()
    }

    fn project(model: usize, variables: &[usize]) -> usize {
        variables.iter().enumerate().fold(0, |local, (i, variable)| {
            local | (((model >> variable) & 1) << i)
        })
    }

    #[test]
    fn every_three_bit_relation_has_sound_extracted_equations() {
        for forbidden_mask in 0_usize..(1 << 8) {
            let clauses: Vec<_> = (0..8)
                .filter(|assignment| forbidden_mask & (1 << assignment) != 0)
                .map(forbidden_clause)
                .collect();
            let models: Vec<_> = (0..8)
                .filter(|assignment| forbidden_mask & (1 << assignment) == 0)
                .collect();
            match extract_local_affine_closure(&clauses) {
                ClosureResult::Unsatisfiable => assert!(models.is_empty()),
                ClosureResult::Equations(equations) => {
                    for model in models {
                        for equation in &equations {
                            assert!(equation_holds(equation, project(model, &equation.variables)));
                        }
                    }
                }
                ClosureResult::Unsupported => panic!("three-bit CNF was rejected"),
            }
        }
    }

    #[test]
    fn mixed_forbidden_parities_give_two_unit_equations() {
        let clauses: Vec<_> = (2..8).map(forbidden_clause).collect();
        let ClosureResult::Equations(equations) = extract_local_affine_closure(&clauses) else {
            panic!("formula should have two models");
        };
        assert!(equations.contains(&LocalEquation {
            variables: vec![0, 1, 2], coefficients: 0b010, rhs: false,
        }));
        assert!(equations.contains(&LocalEquation {
            variables: vec![0, 1, 2], coefficients: 0b100, rhs: false,
        }));
    }
}
