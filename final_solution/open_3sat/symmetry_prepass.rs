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
#[allow(dead_code)]
pub enum Outcome {
    Sat {
        model: Vec<(usize, bool)>,
        class_sizes: Vec<usize>,
        states: usize,
    },
    Unsat {
        class_sizes: Vec<usize>,
        states: usize,
    },
    Unsupported {
        class_sizes: Vec<usize>,
        state_cap: usize,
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

fn swap_preserves_formula(
    formula: &Formula,
    clauses_by_variable: &BTreeMap<usize, Vec<&Clause>>,
    left: usize,
    right: usize,
) -> bool {
    let left_clauses = clauses_by_variable
        .get(&left)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let right_clauses = clauses_by_variable
        .get(&right)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    left_clauses
        .iter()
        .chain(right_clauses)
        .all(|&clause| formula.contains(&transposed_clause(clause, left, right)))
}

fn complemented_clause(clause: &Clause, variables: &BTreeSet<usize>) -> Clause {
    let mut result: Clause = clause
        .iter()
        .map(|literal| Literal {
            variable: literal.variable,
            positive: if variables.contains(&literal.variable) {
                !literal.positive
            } else {
                literal.positive
            },
        })
        .collect();
    result.sort_unstable();
    result
}

fn class_complement_preserves_formula(formula: &Formula, variables: &BTreeSet<usize>) -> bool {
    formula
        .iter()
        .all(|clause| formula.contains(&complemented_clause(clause, variables)))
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

fn canonical_colors(signatures: &[Vec<usize>]) -> Vec<usize> {
    let mut distinct: Vec<Vec<usize>> = signatures.to_vec();
    distinct.sort_unstable();
    distinct.dedup();
    let ids: BTreeMap<Vec<usize>, usize> = distinct
        .into_iter()
        .enumerate()
        .map(|(id, signature)| (signature, id))
        .collect();
    signatures.iter().map(|signature| ids[signature]).collect()
}

// Refine the signed variable-clause incidence graph. Any variable swap that
// preserves the formula must keep the same final color, so other pairs can be
// skipped before the exact transposition check.
fn incidence_refinement_colors(active: &[usize], formula: &Formula) -> Vec<usize> {
    let variable_positions: BTreeMap<usize, usize> = active
        .iter()
        .copied()
        .enumerate()
        .map(|(position, variable)| (variable, position))
        .collect();
    let node_count = active.len().saturating_add(formula.len());
    let mut neighbors = vec![Vec::<(usize, usize)>::new(); node_count];
    for (clause_position, clause) in formula.iter().enumerate() {
        let clause_node = active.len() + clause_position;
        for literal in clause {
            let variable_node = variable_positions[&literal.variable];
            let sign = usize::from(literal.positive);
            neighbors[variable_node].push((sign, clause_node));
            neighbors[clause_node].push((sign, variable_node));
        }
    }

    let mut initial = Vec::with_capacity(node_count);
    initial.extend((0..active.len()).map(|_| vec![0, 0]));
    initial.extend(formula.iter().map(|clause| vec![1, clause.len()]));
    let mut colors = canonical_colors(&initial);
    let mut color_count = colors.iter().copied().max().map_or(0, |color| color + 1);

    for _ in 0..node_count {
        let signatures: Vec<Vec<usize>> = neighbors
            .iter()
            .enumerate()
            .map(|(node, adjacent)| {
                let mut adjacent_colors: Vec<(usize, usize)> = adjacent
                    .iter()
                    .map(|&(sign, neighbor)| (sign, colors[neighbor]))
                    .collect();
                adjacent_colors.sort_unstable();
                let mut signature = Vec::with_capacity(2 + 2 * adjacent_colors.len());
                signature.push(colors[node]);
                signature.push(adjacent_colors.len());
                for (sign, neighbor_color) in adjacent_colors {
                    signature.push(sign);
                    signature.push(neighbor_color);
                }
                signature
            })
            .collect();
        let refined = canonical_colors(&signatures);
        let refined_count = refined.iter().copied().max().map_or(0, |color| color + 1);
        if refined_count == color_count {
            return refined;
        }
        colors = refined;
        color_count = refined_count;
    }
    colors
}

fn find_classes(formula: &Formula) -> (Vec<usize>, Vec<Vec<usize>>) {
    let active: Vec<usize> = formula
        .iter()
        .flat_map(|clause| clause.iter().map(|literal| literal.variable))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let mut sets = UnionFind::new(active.len());
    let mut clauses_by_variable = BTreeMap::<usize, Vec<&Clause>>::new();
    for clause in formula {
        for literal in clause {
            clauses_by_variable
                .entry(literal.variable)
                .or_default()
                .push(clause);
        }
    }
    let colors = incidence_refinement_colors(&active, formula);
    for left in 0..active.len() {
        for right in (left + 1)..active.len() {
            if colors[left] == colors[right]
                && swap_preserves_formula(
                    formula,
                    &clauses_by_variable,
                    active[left],
                    active[right],
                )
            {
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ClassFlip {
    None,
    Global,
    Even,
    Full,
}

fn find_class_flips(
    formula: &Formula,
    active: &[usize],
    classes: &[Vec<usize>],
) -> Vec<ClassFlip> {
    classes
        .iter()
        .map(|class| {
            let variables: BTreeSet<usize> =
                class.iter().map(|&position| active[position]).collect();
            let global = class_complement_preserves_formula(formula, &variables);
            let single = class.first().is_some_and(|&position| {
                class_complement_preserves_formula(
                    formula,
                    &BTreeSet::from([active[position]]),
                )
            });
            let pair = class.len() >= 2
                && class_complement_preserves_formula(
                    formula,
                    &BTreeSet::from([active[class[0]], active[class[1]]]),
                );

            if single || (pair && global && class.len() % 2 == 1) {
                ClassFlip::Full
            } else if pair {
                ClassFlip::Even
            } else if global {
                ClassFlip::Global
            } else {
                ClassFlip::None
            }
        })
        .collect()
}

fn class_count_domains(classes: &[Vec<usize>], flips: &[ClassFlip]) -> Vec<usize> {
    classes
        .iter()
        .zip(flips)
        .map(|(class, &flip)| match flip {
            ClassFlip::None => class.len() + 1,
            ClassFlip::Global => class.len() / 2 + 1,
            ClassFlip::Even if class.len() >= 2 => 2,
            ClassFlip::Even => class.len() + 1,
            ClassFlip::Full => 1,
        })
        .collect()
}

fn canonical_clause_shape(
    mut shape: Vec<(usize, bool)>,
    flips: &[ClassFlip],
    classes: &[Vec<usize>],
) -> Vec<(usize, bool)> {
    shape.sort_unstable();
    let class_indices: BTreeSet<usize> = shape.iter().map(|(class, _)| *class).collect();
    for class in class_indices {
        match flips[class] {
            ClassFlip::None => {}
            ClassFlip::Global => {
                let mut flipped = shape.clone();
                for (shape_class, positive) in &mut flipped {
                    if *shape_class == class {
                        *positive = !*positive;
                    }
                }
                flipped.sort_unstable();
                if flipped < shape {
                    shape = flipped;
                }
            }
            ClassFlip::Even => {
                let occurrences = shape.iter().filter(|(shape_class, _)| *shape_class == class).count();
                let class_size = classes[class].len();
                let negative_count = if occurrences == class_size {
                    shape
                        .iter()
                        .filter(|(shape_class, positive)| *shape_class == class && !*positive)
                        .count()
                        % 2
                } else {
                    0
                };
                let mut needs_negative = negative_count == 1;
                for (shape_class, positive) in &mut shape {
                    if *shape_class == class {
                        *positive = !needs_negative;
                        needs_negative = false;
                    }
                }
            }
            ClassFlip::Full => {
                for (shape_class, positive) in &mut shape {
                    if *shape_class == class {
                        *positive = true;
                    }
                }
            }
        }
    }
    shape.sort_unstable();
    shape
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

#[derive(Clone)]
struct CountFactor {
    scope: Vec<usize>,
    values: BTreeMap<Vec<usize>, bool>,
}

fn count_table_size(scope: &[usize], domains: &[usize], cap: usize) -> Option<usize> {
    scope.iter().try_fold(1_usize, |size, &class| {
        let next = size.checked_mul(domains[class])?;
        (next <= cap).then_some(next)
    })
}

fn advance_counts(counts: &mut [usize], scope: &[usize], domains: &[usize]) -> bool {
    for position in (0..counts.len()).rev() {
        let domain = domains[scope[position]];
        if counts[position] + 1 < domain {
            counts[position] += 1;
            return true;
        }
        counts[position] = 0;
    }
    false
}

/// Build one exact count factor for each class-local signed-symmetry orbit of clauses.
fn build_count_factors(
    formula: &Formula,
    active: &[usize],
    classes: &[Vec<usize>],
    flips: &[ClassFlip],
    cap: usize,
) -> Option<Vec<CountFactor>> {
    let positions: BTreeMap<usize, usize> = active
        .iter()
        .enumerate()
        .map(|(position, &variable)| (variable, position))
        .collect();
    let mut class_of_position = vec![0; active.len()];
    for (class_index, class) in classes.iter().enumerate() {
        for &position in class {
            class_of_position[position] = class_index;
        }
    }

    let mut clause_orbits = BTreeMap::<Vec<(usize, bool)>, Vec<&Clause>>::new();
    for clause in formula {
        let shape: Vec<(usize, bool)> = clause
            .iter()
            .map(|literal| {
                (
                    class_of_position[positions[&literal.variable]],
                    literal.positive,
                )
            })
            .collect();
        let shape = canonical_clause_shape(shape, flips, classes);
        clause_orbits.entry(shape).or_default().push(clause);
    }

    let domains = class_count_domains(classes, flips);
    let mut factors = Vec::with_capacity(clause_orbits.len());
    for (shape, orbit_clauses) in clause_orbits {
        let mut scope: Vec<usize> = shape.iter().map(|(class, _)| *class).collect();
        scope.sort_unstable();
        scope.dedup();
        let Some(table_size) = count_table_size(&scope, &domains, cap) else {
            return None;
        };
        let mut values = BTreeMap::new();
        let mut counts = vec![0; scope.len()];
        loop {
            let mut assignment = vec![false; active.len()];
            for (scope_position, &class_index) in scope.iter().enumerate() {
                for (offset, &variable_position) in classes[class_index].iter().enumerate() {
                    assignment[variable_position] = offset < counts[scope_position];
                }
            }
            let clauses_hold = orbit_clauses.iter().all(|clause| {
                clause
                    .iter()
                    .any(|literal| assignment[positions[&literal.variable]] == literal.positive)
            });
            values.insert(counts.clone(), clauses_hold);
            if !advance_counts(&mut counts, &scope, &domains) {
                break;
            }
        }
        debug_assert_eq!(values.len(), table_size);
        factors.push(CountFactor { scope, values });
    }
    Some(factors)
}

fn factor_value(factor: &CountFactor, assignment: &BTreeMap<usize, usize>) -> bool {
    let key: Vec<usize> = factor.scope.iter().map(|class| assignment[class]).collect();
    factor.values.get(&key).copied().unwrap_or(false)
}

fn factor_state_count(factors: &[CountFactor]) -> usize {
    factors.iter().fold(0_usize, |total, factor| {
        total.saturating_add(factor.values.len())
    })
}

fn best_count_variable(
    factors: &[CountFactor],
    remaining: &[bool],
    domains: &[usize],
    cap: usize,
) -> Option<usize> {
    remaining
        .iter()
        .enumerate()
        .filter_map(|(class, &is_remaining)| {
            if !is_remaining {
                return None;
            }
            let mut scope = BTreeSet::new();
            for factor in factors
                .iter()
                .filter(|factor| factor.scope.contains(&class))
            {
                scope.extend(factor.scope.iter().copied());
            }
            scope.insert(class);
            let scope: Vec<usize> = scope.into_iter().collect();
            let size = count_table_size(&scope, domains, cap).unwrap_or(usize::MAX);
            Some((size, scope.len(), class))
        })
        .min()
        .map(|(_, _, class)| class)
}

/// Exact Boolean variable elimination over class true-counts.
/// None means the largest intermediate table would exceed the polynomial cap.
fn run_count_elimination(
    initial: &[CountFactor],
    domains: &[usize],
    fixed: &[Option<usize>],
    cap: usize,
) -> Option<bool> {
    let mut factors = initial.to_vec();
    for (class, value) in fixed.iter().enumerate() {
        let Some(value) = value else { continue };
        if *value >= domains[class] {
            return Some(false);
        }
        let values = (0..domains[class])
            .map(|candidate| (vec![candidate], candidate == *value))
            .collect();
        factors.push(CountFactor {
            scope: vec![class],
            values,
        });
    }

    let mut remaining = vec![true; domains.len()];
    while remaining.iter().any(|&value| value) {
        let class = best_count_variable(&factors, &remaining, domains, cap)?;
        let selected: Vec<CountFactor> = factors
            .iter()
            .filter(|factor| factor.scope.contains(&class))
            .cloned()
            .collect();
        remaining[class] = false;
        if selected.is_empty() {
            continue;
        }

        let mut union = BTreeSet::new();
        for factor in &selected {
            union.extend(factor.scope.iter().copied());
        }
        let union: Vec<usize> = union.into_iter().collect();
        let _ = count_table_size(&union, domains, cap)?;
        let output_scope: Vec<usize> = union
            .iter()
            .copied()
            .filter(|&item| item != class)
            .collect();
        let output_size = count_table_size(&output_scope, domains, cap)?;
        let mut output_values = BTreeMap::new();
        let mut output_counts = vec![0; output_scope.len()];
        loop {
            output_values.insert(output_counts.clone(), false);
            if !advance_counts(&mut output_counts, &output_scope, domains) {
                break;
            }
        }

        let mut union_counts = vec![0; union.len()];
        loop {
            let assignment: BTreeMap<usize, usize> = union
                .iter()
                .copied()
                .zip(union_counts.iter().copied())
                .collect();
            if selected
                .iter()
                .all(|factor| factor_value(factor, &assignment))
            {
                let key: Vec<usize> = output_scope.iter().map(|item| assignment[item]).collect();
                output_values.insert(key, true);
            }
            if !advance_counts(&mut union_counts, &union, domains) {
                break;
            }
        }
        debug_assert_eq!(output_values.len(), output_size);
        factors.retain(|factor| !factor.scope.contains(&class));
        factors.push(CountFactor {
            scope: output_scope,
            values: output_values,
        });
    }

    Some(factors.iter().all(|factor| {
        factor.scope.is_empty() && factor.values.get(&Vec::new()).copied().unwrap_or(false)
    }))
}

fn quotient_decide(
    formula: &Formula,
    active: &[usize],
    classes: &[Vec<usize>],
    flips: &[ClassFlip],
    input_measure: usize,
) -> Option<Outcome> {
    let cap = input_measure.checked_pow(4)?;
    let factors = build_count_factors(formula, active, classes, flips, cap)?;
    let domains = class_count_domains(classes, flips);
    let mut fixed = vec![None; classes.len()];
    match run_count_elimination(&factors, &domains, &fixed, cap)? {
        false => {
            return Some(Outcome::Unsat {
                class_sizes: classes.iter().map(Vec::len).collect(),
                states: factor_state_count(&factors),
            });
        }
        true => {}
    }

    for class in 0..classes.len() {
        let mut chosen = None;
        for count in 0..domains[class] {
            fixed[class] = Some(count);
            if run_count_elimination(&factors, &domains, &fixed, cap)? {
                chosen = Some(count);
                break;
            }
        }
        let Some(count) = chosen else {
            return Some(Outcome::Unsat {
                class_sizes: classes.iter().map(Vec::len).collect(),
                states: factor_state_count(&factors),
            });
        };
        fixed[class] = Some(count);
    }

    let mut values = vec![false; active.len()];
    for (class_index, class) in classes.iter().enumerate() {
        let count = fixed[class_index].unwrap_or(0);
        for (offset, &position) in class.iter().enumerate() {
            values[position] = offset < count;
        }
    }
    let model = active
        .iter()
        .enumerate()
        .map(|(position, &variable)| (variable, values[position]))
        .collect();
    Some(Outcome::Sat {
        model,
        class_sizes: classes.iter().map(Vec::len).collect(),
        states: factor_state_count(&factors),
    })
}

fn satisfies(formula: &[Vec<(usize, bool)>], assignment: &[bool]) -> bool {
    formula.iter().all(|clause| {
        clause
            .iter()
            .any(|&(variable, positive)| assignment[variable] == positive)
    })
}

/// Decide CNF by exact orbits under verified class-local signed symmetries.
/// Falls back to count-factor elimination when direct orbit enumeration is too large.
pub fn decide(variable_count: usize, clauses: &[Vec<i64>]) -> Result<Outcome, String> {
    let formula = normalize_formula(variable_count, clauses)?;
    let (active, classes) = find_classes(&formula);
    let flips = find_class_flips(&formula, &active, &classes);
    let domains = class_count_domains(&classes, &flips);
    let class_sizes: Vec<usize> = classes.iter().map(Vec::len).collect();
    let Some(cap) = representative_cap(&formula) else {
        return Ok(Outcome::Unsupported {
            class_sizes,
            state_cap: usize::MAX,
        });
    };

    let mut representatives = 1_usize;
    let mut exceeds_orbit_cap = false;
    for &domain in &domains {
        let Some(next) = representatives.checked_mul(domain) else {
            exceeds_orbit_cap = true;
            break;
        };
        if next > cap {
            exceeds_orbit_cap = true;
            break;
        }
        representatives = next;
    }

    if exceeds_orbit_cap {
        let literal_count: usize = formula.iter().map(Vec::len).sum();
        let input_measure = formula
            .len()
            .saturating_add(literal_count)
            .saturating_add(active.len())
            .saturating_add(1);
        if let Some(outcome) =
            quotient_decide(&formula, &active, &classes, &flips, input_measure)
        {
            return Ok(outcome);
        }
        return Ok(Outcome::Unsupported {
            class_sizes,
            state_cap: cap,
        });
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
                states: representatives,
            });
        }

        let mut carried = true;
        for class_index in (0..classes.len()).rev() {
            if counts[class_index] + 1 < domains[class_index] {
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
        states: representatives,
    })
}
