/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Literal {
    variable: usize,
    positive: bool,
}

type Clause = Vec<Literal>;
type Formula = BTreeSet<Clause>;

#[derive(Debug)]
pub enum Outcome {
    Sat {
        model: Vec<(usize, bool)>,
        class_sizes: Vec<usize>,
        representatives: usize,
    },
    Unsat {
        class_sizes: Vec<usize>,
        representatives: usize,
    },
    Unsupported {
        class_sizes: Vec<usize>,
        representative_cap: usize,
    },
}

fn normalize_clause(clause: &[i64], variable_count: usize) -> Result<Option<Clause>, String> {
    let mut result = Vec::with_capacity(clause.len());
    for &literal in clause {
        if literal == 0 {
            return Err("zero cannot appear inside a clause".to_string());
        }
        let variable = usize::try_from(literal.unsigned_abs())
            .map_err(|_| format!("literal {literal} is too large"))?;
        if variable > variable_count {
            return Err(format!(
                "variable {variable} exceeds declared count {variable_count}"
            ));
        }
        result.push(Literal {
            variable,
            positive: literal > 0,
        });
    }
    result.sort_unstable();
    result.dedup();
    if result
        .windows(2)
        .any(|pair| pair[0].variable == pair[1].variable && pair[0].positive != pair[1].positive)
    {
        return Ok(None);
    }
    Ok(Some(result))
}

fn normalize_formula(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Formula, String> {
    let mut formula = BTreeSet::new();
    for clause in clauses {
        if let Some(normalized) = normalize_clause(clause, variable_count)? {
            formula.insert(normalized);
        }
    }
    Ok(formula)
}

fn transposed_clause(clause: &Clause, left: usize, right: usize) -> Clause {
    let mut result: Clause = clause
        .iter()
        .map(|literal| Literal {
            variable: if literal.variable == left {
                right
            } else if literal.variable == right {
                left
            } else {
                literal.variable
            },
            positive: literal.positive,
        })
        .collect();
    result.sort_unstable();
    result
}

fn swap_preserves_formula(formula: &Formula, left: usize, right: usize) -> bool {
    formula
        .iter()
        .all(|clause| formula.contains(&transposed_clause(clause, left, right)))
}

struct UnionFind {
    parent: Vec<usize>,
    size: Vec<usize>,
}

impl UnionFind {
    fn new(length: usize) -> Self {
        Self {
            parent: (0..length).collect(),
            size: vec![1; length],
        }
    }

    fn root(&mut self, value: usize) -> usize {
        if self.parent[value] != value {
            self.parent[value] = self.root(self.parent[value]);
        }
        self.parent[value]
    }

    fn join(&mut self, left: usize, right: usize) {
        let mut left_root = self.root(left);
        let mut right_root = self.root(right);
        if left_root == right_root {
            return;
        }
        if self.size[left_root] < self.size[right_root] {
            std::mem::swap(&mut left_root, &mut right_root);
        }
        self.parent[right_root] = left_root;
        self.size[left_root] += self.size[right_root];
    }
}

fn find_classes(formula: &Formula) -> (Vec<usize>, Vec<Vec<usize>>) {
    let active: Vec<usize> = formula
        .iter()
        .flat_map(|clause| clause.iter().map(|literal| literal.variable))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut sets = UnionFind::new(active.len());
    for left in 0..active.len() {
        for right in (left + 1)..active.len() {
            if swap_preserves_formula(formula, active[left], active[right]) {
                sets.join(left, right);
            }
        }
    }

    let mut by_root = BTreeMap::<usize, Vec<usize>>::new();
    for position in 0..active.len() {
        let root = sets.root(position);
        by_root.entry(root).or_default().push(position);
    }
    let mut classes: Vec<Vec<usize>> = by_root.into_values().collect();
    classes.sort_by_key(|class| active[class[0]]);
    (active, classes)
}

fn representative_cap(formula: &Formula) -> Option<usize> {
    let literals = formula.iter().map(Vec::len).sum::<usize>();
    let measure = formula
        .len()
        .saturating_add(literals)
        .saturating_add(1)
        .max(1);
    measure.checked_pow(3)
}

fn satisfies(formula: &[Vec<(usize, bool)>], assignment: &[bool]) -> bool {
    formula.iter().all(|clause| {
        clause
            .iter()
            .any(|&(variable, positive)| assignment[variable] == positive)
    })
}

/// Decide CNF by exact orbits under independently permutable variable classes.
/// Returns `Unsupported` when the representative count exceeds a cubic input cap.
pub fn decide(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Outcome, String> {
    let formula = normalize_formula(variable_count, clauses)?;
    let (active, classes) = find_classes(&formula);
    let class_sizes: Vec<usize> = classes.iter().map(Vec::len).collect();
    let Some(cap) = representative_cap(&formula) else {
        return Ok(Outcome::Unsupported {
            class_sizes,
            representative_cap: usize::MAX,
        });
    };

    let mut representatives = 1_usize;
    for class in &classes {
        let Some(next) = representatives.checked_mul(class.len() + 1) else {
            return Ok(Outcome::Unsupported {
                class_sizes,
                representative_cap: cap,
            });
        };
        if next > cap {
            return Ok(Outcome::Unsupported {
                class_sizes,
                representative_cap: cap,
            });
        }
        representatives = next;
    }

    let positions: BTreeMap<usize, usize> = active
        .iter()
        .enumerate()
        .map(|(position, &variable)| (variable, position))
        .collect();
    let local_formula: Vec<Vec<(usize, bool)>> = formula
        .iter()
        .map(|clause| {
            clause
                .iter()
                .map(|literal| (positions[&literal.variable], literal.positive))
                .collect()
        })
        .collect();

    let mut assignment = vec![false; active.len()];
    let mut counts = vec![0_usize; classes.len()];
    for _ in 0..representatives {
        for (class_index, class) in classes.iter().enumerate() {
            for (offset, &variable) in class.iter().enumerate() {
                assignment[variable] = offset < counts[class_index];
            }
        }
        if satisfies(&local_formula, &assignment) {
            let model = active
                .iter()
                .enumerate()
                .map(|(position, &variable)| (variable, assignment[position]))
                .collect();
            return Ok(Outcome::Sat {
                model,
                class_sizes,
                representatives,
            });
        }

        let mut carried = true;
        for class_index in (0..classes.len()).rev() {
            if counts[class_index] < classes[class_index].len() {
                counts[class_index] += 1;
                carried = false;
                break;
            }
            counts[class_index] = 0;
        }
        if carried {
            break;
        }
    }
    Ok(Outcome::Unsat {
        class_sizes,
        representatives,
    })
}
