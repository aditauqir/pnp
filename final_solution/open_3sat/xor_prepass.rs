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

/// Return the assignment excluded by a 2- or 3-literal clause on distinct
/// variables, in sorted-variable order.
fn forbidden_pattern(
    clause: &Clause,
    variable_count: usize,
    arity: usize,
) -> Option<(Vec<usize>, u8)> {
    if !(2..=3).contains(&arity) || clause.len() != arity {
        return None;
    }
    let mut variables: Vec<usize> = clause.iter().map(|literal| literal.variable).collect();
    if variables.iter().any(|&variable| variable >= variable_count) {
        return None;
    }
    variables.sort_unstable();
    variables.dedup();
    if variables.len() != arity {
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

/// Extract unit equations and every complete 2- or 3-variable parity group.
/// Clauses that do not form a whole group stay available for later checking.
fn extract_xor_system(cnf: &Cnf) -> Option<(Vec<(Vec<usize>, bool)>, Vec<bool>)> {
    let mut pair_groups = BTreeMap::<Vec<usize>, [Vec<usize>; 4]>::new();
    let mut groups = BTreeMap::<Vec<usize>, [Vec<usize>; 8]>::new();
    let mut equations = Vec::new();
    let mut consumed = vec![false; cnf.clauses.len()];
    for (clause_index, clause) in cnf.clauses.iter().enumerate() {
        if clause
            .iter()
            .any(|literal| literal.variable >= cnf.variable_count)
        {
            return None;
        }
        match clause.len() {
            1 => {
                let literal = clause[0];
                equations.push((vec![literal.variable], literal.positive));
                consumed[clause_index] = true;
            }
            2 => {
                if let Some((variables, pattern)) = forbidden_pattern(clause, cnf.variable_count, 2)
                {
                    pair_groups
                        .entry(variables)
                        .or_insert_with(|| std::array::from_fn(|_| Vec::new()))
                        [pattern as usize]
                        .push(clause_index);
                }
            }
            3 => {
                if let Some((variables, pattern)) = forbidden_pattern(clause, cnf.variable_count, 3)
                {
                    groups
                        .entry(variables)
                        .or_insert_with(|| std::array::from_fn(|_| Vec::new()))
                        [pattern as usize]
                        .push(clause_index);
                }
            }
            _ => {}
        }
    }

    for (variables, patterns) in pair_groups {
        for forbidden_parity in 0_u32..=1 {
            let pattern_ids: Vec<usize> = (0_usize..4)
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
                equations.push((variables.clone(), forbidden_parity == 0));
            }
        }
    }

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
                equations.push((variables.clone(), forbidden_parity == 0));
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

#[derive(Clone)]
struct AffineForm {
    coefficients: Vec<bool>,
    constant: bool,
}

fn affine_forms(system: &ReducedSystem) -> Vec<AffineForm> {
    let dimension = system.free_columns.len();
    let mut forms = vec![
        AffineForm {
            coefficients: vec![false; dimension],
            constant: false,
        };
        system.variable_count
    ];
    for (index, &column) in system.free_columns.iter().enumerate() {
        forms[column].coefficients[index] = true;
    }
    for (row_index, &column) in system.pivot_columns.iter().enumerate() {
        let row = &system.rows[row_index];
        forms[column].constant = row[system.variable_count] != 0;
        for (index, &free_column) in system.free_columns.iter().enumerate() {
            forms[column].coefficients[index] = row[free_column] != 0;
        }
    }
    forms
}

struct CoordinateBasis {
    pivots: Vec<Option<(Vec<bool>, Vec<bool>)>>,
    selected_rows: Vec<Vec<bool>>,
    offsets: Vec<bool>,
}

impl CoordinateBasis {
    fn new(dimension: usize) -> Self {
        Self {
            pivots: vec![None; dimension],
            selected_rows: Vec::new(),
            offsets: Vec::new(),
        }
    }

    fn reduce(&self, row: &[bool]) -> (Vec<bool>, Vec<bool>) {
        let mut remainder = row.to_vec();
        let mut coordinates = vec![false; self.pivots.len()];
        for pivot in 0..self.pivots.len() {
            if !remainder[pivot] {
                continue;
            }
            if let Some((basis_row, basis_coordinates)) = &self.pivots[pivot] {
                for index in 0..remainder.len() {
                    remainder[index] ^= basis_row[index];
                    coordinates[index] ^= basis_coordinates[index];
                }
            }
        }
        (remainder, coordinates)
    }

    fn insert(&mut self, row: &[bool], offset: bool) -> Option<usize> {
        let (remainder, mut coordinates) = self.reduce(row);
        let pivot = remainder.iter().position(|&bit| bit)?;
        let index = self.selected_rows.len();
        coordinates[index] ^= true;
        self.pivots[pivot] = Some((remainder, coordinates));
        self.selected_rows.push(row.to_vec());
        self.offsets.push(offset);
        Some(index)
    }

    fn express(&self, row: &[bool]) -> Option<Vec<bool>> {
        let (remainder, coordinates) = self.reduce(row);
        remainder.iter().all(|&bit| !bit).then_some(coordinates)
    }

    fn full(&self) -> bool {
        self.selected_rows.len() == self.pivots.len()
    }
}

fn choose_coordinate_basis(
    forms: &[AffineForm],
    clauses: &[Clause],
    consumed: &[bool],
) -> Option<CoordinateBasis> {
    let dimension = forms.first()?.coefficients.len();
    let mut basis = CoordinateBasis::new(dimension);
    for (clause_index, clause) in clauses.iter().enumerate() {
        if consumed[clause_index] {
            continue;
        }
        for literal in clause {
            let form = &forms[literal.variable];
            basis.insert(&form.coefficients, form.constant);
        }
        if basis.full() {
            break;
        }
    }
    for free_index in 0..dimension {
        if basis.full() {
            break;
        }
        let mut unit = vec![false; dimension];
        unit[free_index] = true;
        basis.insert(&unit, false);
    }
    basis.full().then_some(basis)
}

fn coordinate_form(form: &AffineForm, basis: &CoordinateBasis) -> Option<AffineForm> {
    let coefficients = basis.express(&form.coefficients)?;
    let constant = coefficients
        .iter()
        .zip(&basis.offsets)
        .fold(form.constant, |value, (&uses_coordinate, &offset)| {
            value ^ (uses_coordinate && offset)
        });
    Some(AffineForm {
        coefficients,
        constant,
    })
}

fn invert_matrix(rows: &[Vec<bool>]) -> Option<Vec<Vec<bool>>> {
    let dimension = rows.len();
    let mut augmented = Vec::with_capacity(dimension);
    for (row_index, row) in rows.iter().enumerate() {
        if row.len() != dimension {
            return None;
        }
        let mut augmented_row = row.clone();
        augmented_row.extend((0..dimension).map(|column| row_index == column));
        augmented.push(augmented_row);
    }
    for column in 0..dimension {
        let pivot = (column..dimension).find(|&row| augmented[row][column])?;
        augmented.swap(column, pivot);
        for row in 0..dimension {
            if row != column && augmented[row][column] {
                for entry in column..(2 * dimension) {
                    augmented[row][entry] ^= augmented[column][entry];
                }
            }
        }
    }
    Some(
        augmented
            .into_iter()
            .map(|row| row[dimension..].to_vec())
            .collect(),
    )
}

fn strongly_connected_components(graph: &[Vec<usize>], reverse: &[Vec<usize>]) -> Vec<usize> {
    let mut seen = vec![false; graph.len()];
    let mut order = Vec::with_capacity(graph.len());
    for start in 0..graph.len() {
        if seen[start] {
            continue;
        }
        seen[start] = true;
        let mut stack = vec![(start, 0_usize)];
        while let Some((vertex, next_index)) = stack.last_mut() {
            if *next_index < graph[*vertex].len() {
                let next = graph[*vertex][*next_index];
                *next_index += 1;
                if !seen[next] {
                    seen[next] = true;
                    stack.push((next, 0));
                }
            } else {
                let (finished, _) = stack.pop().expect("the DFS stack is nonempty");
                order.push(finished);
            }
        }
    }

    seen.fill(false);
    let mut components = vec![0; graph.len()];
    let mut component = 0;
    for &start in order.iter().rev() {
        if seen[start] {
            continue;
        }
        seen[start] = true;
        let mut stack = vec![start];
        while let Some(vertex) = stack.pop() {
            components[vertex] = component;
            for &next in &reverse[vertex] {
                if !seen[next] {
                    seen[next] = true;
                    stack.push(next);
                }
            }
        }
        component += 1;
    }
    components
}

fn solve_two_cnf(clauses: &[Clause], variable_count: usize) -> Option<Option<Vec<bool>>> {
    let mut graph = vec![Vec::new(); variable_count.saturating_mul(2)];
    let mut reverse = vec![Vec::new(); variable_count.saturating_mul(2)];
    for clause in clauses {
        if clause.is_empty() {
            return Some(None);
        }
        let node = |literal: Literal| 2 * literal.variable + usize::from(!literal.positive);
        let first = node(clause[0]);
        let second = node(*clause.get(1).unwrap_or(&clause[0]));
        for (from, to) in [(first ^ 1, second), (second ^ 1, first)] {
            graph[from].push(to);
            reverse[to].push(from);
        }
    }
    let components = strongly_connected_components(&graph, &reverse);
    if (0..variable_count).any(|variable| components[2 * variable] == components[2 * variable + 1])
    {
        return Some(None);
    }
    let assignment = (0..variable_count)
        .map(|variable| components[2 * variable] > components[2 * variable + 1])
        .collect();
    Some(Some(assignment))
}

fn solve_affine_two_cnf(
    system: &ReducedSystem,
    clauses: &[Clause],
    consumed: &[bool],
) -> Option<Result<Vec<bool>, ()>> {
    if system.pivot_columns.is_empty()
        && clauses
            .iter()
            .zip(consumed)
            .any(|(clause, &is_consumed)| !is_consumed && clause.len() > 2)
    {
        return None;
    }
    let forms = affine_forms(system);
    let basis = choose_coordinate_basis(&forms, clauses, consumed)?;
    let mut transformed = Vec::new();
    for (clause_index, clause) in clauses.iter().enumerate() {
        if consumed[clause_index] {
            continue;
        }
        let mut output_clause = Vec::new();
        let mut already_true = false;
        let mut unsupported = false;
        for literal in clause {
            let form = coordinate_form(&forms[literal.variable], &basis)?;
            let support = form.coefficients.iter().filter(|&&bit| bit).count();
            if support == 0 {
                if form.constant == literal.positive {
                    already_true = true;
                    break;
                }
            } else if support == 1 {
                let variable = form.coefficients.iter().position(|&bit| bit)?;
                output_clause.push(Literal {
                    variable,
                    positive: literal.positive ^ form.constant,
                });
            } else {
                unsupported = true;
            }
        }
        if already_true {
            continue;
        }
        if unsupported || clause.len() > 2 {
            return None;
        }
        transformed.push(output_clause);
    }

    let coordinate_values = match solve_two_cnf(&transformed, basis.offsets.len())? {
        None => return Some(Err(())),
        Some(values) => values,
    };
    let inverse = invert_matrix(&basis.selected_rows)?;
    let shifted: Vec<bool> = coordinate_values
        .iter()
        .zip(&basis.offsets)
        .map(|(&value, &offset)| value ^ offset)
        .collect();
    let free_values: Vec<bool> = inverse
        .iter()
        .map(|row| {
            row.iter()
                .zip(&shifted)
                .fold(false, |value, (&uses_coordinate, &coordinate)| {
                    value ^ (uses_coordinate && coordinate)
                })
        })
        .collect();
    let assignment = assignment_from_free(system, &free_values);
    formula_satisfied(clauses, &assignment).then_some(Ok(assignment))
}

#[derive(Clone)]
struct BoolFactor {
    scope: Vec<usize>,
    values: Vec<bool>,
}

struct EliminationRecord {
    variable: usize,
    scope: Vec<usize>,
    choices: Vec<Option<bool>>,
}

#[derive(Clone, Copy)]
enum FactorSolveError {
    Unsupported,
    Unsat,
}

fn factor_index(scope: &[usize], assignment: &[bool]) -> usize {
    scope.iter().enumerate().fold(0, |index, (bit, &variable)| {
        index | (usize::from(assignment[variable]) << bit)
    })
}

fn make_affine_clause_factor(
    clause: &Clause,
    forms: &[AffineForm],
    basis: &CoordinateBasis,
) -> Option<BoolFactor> {
    let mut literals = Vec::with_capacity(clause.len());
    let mut scope = BTreeSet::new();
    for literal in clause {
        let form = coordinate_form(&forms[literal.variable], basis)?;
        for (coordinate, &uses_coordinate) in form.coefficients.iter().enumerate() {
            if uses_coordinate {
                scope.insert(coordinate);
            }
        }
        literals.push((form, literal.positive));
    }
    let scope: Vec<usize> = scope.into_iter().collect();
    let table_size = 1_usize.checked_shl(u32::try_from(scope.len()).ok()?)?;
    let mut values = Vec::with_capacity(table_size);
    for row in 0..table_size {
        let mut assignment = vec![false; basis.offsets.len()];
        for (bit, &variable) in scope.iter().enumerate() {
            assignment[variable] = row & (1 << bit) != 0;
        }
        values.push(literals.iter().any(|(form, positive)| {
            let value = form
                .coefficients
                .iter()
                .zip(&assignment)
                .fold(form.constant, |value, (&uses_coordinate, &bit)| {
                    value ^ (uses_coordinate && bit)
                });
            value == *positive
        }));
    }
    Some(BoolFactor { scope, values })
}

/// Return a deterministic min-fill elimination order and its induced width.
/// This is a sufficient width finder, not a treewidth approximation guarantee.
fn min_fill_order(graph: &[BTreeSet<usize>]) -> (Vec<usize>, usize) {
    let mut graph = graph.to_vec();
    let mut active = vec![true; graph.len()];
    let mut order = Vec::with_capacity(graph.len());
    let mut width = 0;
    for _ in 0..graph.len() {
        let mut best: Option<(usize, usize, usize)> = None;
        for vertex in 0..graph.len() {
            if !active[vertex] {
                continue;
            }
            let neighbors: Vec<usize> = graph[vertex]
                .iter()
                .copied()
                .filter(|&neighbor| active[neighbor])
                .collect();
            let mut fill = 0;
            for left in 0..neighbors.len() {
                for right in (left + 1)..neighbors.len() {
                    if !graph[neighbors[left]].contains(&neighbors[right]) {
                        fill += 1;
                    }
                }
            }
            let score = (fill, neighbors.len(), vertex);
            if best.is_none_or(|current| score < current) {
                best = Some(score);
            }
        }
        let (_, _, vertex) = best.expect("an active vertex remains");
        let neighbors: Vec<usize> = graph[vertex]
            .iter()
            .copied()
            .filter(|&neighbor| active[neighbor])
            .collect();
        width = width.max(neighbors.len());
        for left in 0..neighbors.len() {
            for right in (left + 1)..neighbors.len() {
                graph[neighbors[left]].insert(neighbors[right]);
                graph[neighbors[right]].insert(neighbors[left]);
            }
        }
        active[vertex] = false;
        order.push(vertex);
    }
    (order, width)
}

fn solve_factor_elimination(
    factors: Vec<BoolFactor>,
    variable_count: usize,
    order: &[usize],
) -> Result<Vec<bool>, FactorSolveError> {
    let mut factors = factors;
    let mut records = Vec::with_capacity(order.len());
    for &variable in order {
        let bucket: Vec<BoolFactor> = factors
            .iter()
            .filter(|factor| factor.scope.binary_search(&variable).is_ok())
            .cloned()
            .collect();
        let scope: Vec<usize> = bucket
            .iter()
            .flat_map(|factor| factor.scope.iter().copied())
            .filter(|&other| other != variable)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let table_size = 1_usize
            .checked_shl(u32::try_from(scope.len()).map_err(|_| FactorSolveError::Unsupported)?)
            .ok_or(FactorSolveError::Unsupported)?;
        let mut assignment = vec![false; variable_count];
        let mut values = Vec::with_capacity(table_size);
        let mut choices = Vec::with_capacity(table_size);
        for row in 0..table_size {
            for (bit, &other) in scope.iter().enumerate() {
                assignment[other] = row & (1 << bit) != 0;
            }
            let feasible = |value: bool, assignment: &mut [bool]| {
                assignment[variable] = value;
                bucket
                    .iter()
                    .all(|factor| factor.values[factor_index(&factor.scope, assignment)])
            };
            let choice = if feasible(false, &mut assignment) {
                Some(false)
            } else if feasible(true, &mut assignment) {
                Some(true)
            } else {
                None
            };
            values.push(choice.is_some());
            choices.push(choice);
        }
        factors.retain(|factor| factor.scope.binary_search(&variable).is_err());
        factors.push(BoolFactor {
            scope: scope.clone(),
            values,
        });
        records.push(EliminationRecord {
            variable,
            scope,
            choices,
        });
    }

    if factors.iter().any(|factor| !factor.values[0]) {
        return Err(FactorSolveError::Unsat);
    }
    let mut assignment = vec![false; variable_count];
    for record in records.iter().rev() {
        let row = factor_index(&record.scope, &assignment);
        assignment[record.variable] = record.choices[row].ok_or(FactorSolveError::Unsat)?;
    }
    Ok(assignment)
}

/// Solve residual affine clauses when deterministic min-fill finds a
/// logarithmic-width primal graph. None means the width gate was not met.
fn solve_affine_treewidth(
    system: &ReducedSystem,
    clauses: &[Clause],
    consumed: &[bool],
    input_measure: usize,
) -> Option<Result<Vec<bool>, ()>> {
    let forms = affine_forms(system);
    let basis = choose_coordinate_basis(&forms, clauses, consumed)?;
    let mut residual_clauses = Vec::new();
    let mut clause_scopes = Vec::new();
    for (clause_index, clause) in clauses.iter().enumerate() {
        if !consumed[clause_index] {
            let mut scope = BTreeSet::new();
            for literal in clause {
                let form = coordinate_form(&forms[literal.variable], &basis)?;
                for (coordinate, &uses_coordinate) in form.coefficients.iter().enumerate() {
                    if uses_coordinate {
                        scope.insert(coordinate);
                    }
                }
            }
            residual_clauses.push(clause);
            clause_scopes.push(scope.into_iter().collect::<Vec<_>>());
        }
    }

    let dimension = basis.offsets.len();
    let mut graph = vec![BTreeSet::new(); dimension];
    for scope in &clause_scopes {
        for left in 0..scope.len() {
            for right in (left + 1)..scope.len() {
                graph[scope[left]].insert(scope[right]);
                graph[scope[right]].insert(scope[left]);
            }
        }
    }
    let (order, width) = min_fill_order(&graph);
    let width_limit = usize::BITS as usize - 1 - input_measure.leading_zeros() as usize;
    if width > width_limit {
        return None;
    }

    let clause_factors = residual_clauses
        .into_iter()
        .map(|clause| make_affine_clause_factor(clause, &forms, &basis))
        .collect::<Option<Vec<_>>>()?;

    let coordinate_values = match solve_factor_elimination(clause_factors, dimension, &order) {
        Ok(values) => values,
        Err(FactorSolveError::Unsat) => return Some(Err(())),
        Err(FactorSolveError::Unsupported) => return None,
    };
    let inverse = invert_matrix(&basis.selected_rows)?;
    let shifted: Vec<bool> = coordinate_values
        .iter()
        .zip(&basis.offsets)
        .map(|(&value, &offset)| value ^ offset)
        .collect();
    let free_values: Vec<bool> = inverse
        .iter()
        .map(|row| {
            row.iter()
                .zip(&shifted)
                .fold(false, |value, (&uses_coordinate, &coordinate)| {
                    value ^ (uses_coordinate && coordinate)
                })
        })
        .collect();
    let assignment = assignment_from_free(system, &free_values);
    formula_satisfied(clauses, &assignment).then_some(Ok(assignment))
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SparseModel {
    pub active_variables: Vec<usize>,
    pub values: Vec<bool>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum XorSolveOutcome {
    Unsupported,
    Unsat,
    Sat(SparseModel),
}

/// Try exact affine elimination, then enumerate a small remaining solution
/// set. SAT results include values for every variable used by a clause.
pub fn solve_xor_cnf_with_model(cnf: &Cnf) -> XorSolveOutcome {
    let Some((equations, consumed)) = extract_xor_system(cnf) else {
        return XorSolveOutcome::Unsupported;
    };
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
    let active_variables: Vec<usize> = active.iter().copied().collect();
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
        Err(()) => return XorSolveOutcome::Unsat,
    };

    if consumed.iter().all(|&is_consumed| is_consumed) {
        let assignment = assignment_from_free(&system, &vec![false; system.free_columns.len()]);
        if formula_satisfied(&compact_clauses, &assignment) {
            return XorSolveOutcome::Sat(SparseModel {
                active_variables,
                values: assignment,
            });
        }
        return XorSolveOutcome::Unsupported;
    }

    match solve_affine_two_cnf(&system, &compact_clauses, &consumed) {
        Some(Err(())) => return XorSolveOutcome::Unsat,
        Some(Ok(assignment)) => {
            return XorSolveOutcome::Sat(SparseModel {
                active_variables,
                values: assignment,
            });
        }
        None => {}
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
        match solve_affine_treewidth(&system, &compact_clauses, &consumed, input_measure) {
            Some(Err(())) => return XorSolveOutcome::Unsat,
            Some(Ok(assignment)) => {
                return XorSolveOutcome::Sat(SparseModel {
                    active_variables,
                    values: assignment,
                });
            }
            None => {}
        }
        return XorSolveOutcome::Unsupported;
    }

    let mut free_values = vec![false; system.free_columns.len()];
    loop {
        let assignment = assignment_from_free(&system, &free_values);
        if formula_satisfied(&compact_clauses, &assignment) {
            return XorSolveOutcome::Sat(SparseModel {
                active_variables,
                values: assignment,
            });
        }
        if !increment_binary(&mut free_values) {
            return XorSolveOutcome::Unsat;
        }
    }
}

/// Decision-only wrapper. None means another exact SAT method must continue.
#[allow(dead_code)]
pub fn solve_xor_cnf(cnf: &Cnf) -> Option<bool> {
    match solve_xor_cnf_with_model(cnf) {
        XorSolveOutcome::Unsupported => None,
        XorSolveOutcome::Unsat => Some(false),
        XorSolveOutcome::Sat(_) => Some(true),
    }
}
