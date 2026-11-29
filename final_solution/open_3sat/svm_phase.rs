/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

//! A small SVM-guided SAT experiment on planted formulas.
//!
//! The classifier guesses variable phases from occurrence and short-clause
//! scores. Each guess is checked; exhaustive search remains the exact fallback.
//! The generated data is synthetic and gives training labels by construction.

type Clause = Vec<i64>;
type Formula = Vec<Clause>;
type Features = [f64; 4];

#[derive(Clone)]
struct Sample {
    features: Features,
    positive: bool,
}

struct LinearSvm {
    weights: Features,
    bias: f64,
}

#[derive(Clone, Copy)]
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() as usize) % bound
    }

    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / ((1_u64 << 53) as f64)
    }
}

fn formula_features(variable_count: usize, formula: &Formula) -> Vec<Features> {
    let mut result = vec![[0.0; 4]; variable_count];
    let scale = formula.len().max(1) as f64;
    for clause in formula {
        let short_clause_weight = 2.0_f64.powi(-(clause.len() as i32));
        for &literal in clause {
            let variable = literal.unsigned_abs() as usize - 1;
            let (count_feature, score_feature) = if literal > 0 { (0, 2) } else { (1, 3) };
            result[variable][count_feature] += 1.0 / scale;
            result[variable][score_feature] += short_clause_weight / scale;
        }
    }
    result
}

impl LinearSvm {
    fn train(samples: &[Sample], rng: &mut Rng) -> Self {
        let mut weights = [0.0; 4];
        let mut bias = 0.0;
        let mut order: Vec<usize> = (0..samples.len()).collect();
        let regularization = 0.01;

        for epoch in 0..180 {
            for index in (1..order.len()).rev() {
                let swap_index = rng.below(index + 1);
                order.swap(index, swap_index);
            }
            let rate = 0.08 / ((epoch + 1) as f64).sqrt();
            for &sample_index in &order {
                let sample = &samples[sample_index];
                let label = if sample.positive { 1.0 } else { -1.0 };
                for weight in &mut weights {
                    *weight *= 1.0 - rate * regularization;
                }
                let margin = weights
                    .iter()
                    .zip(sample.features)
                    .map(|(weight, feature)| weight * feature)
                    .sum::<f64>()
                    + bias;
                if label * margin < 1.0 {
                    for (weight, feature) in weights.iter_mut().zip(sample.features) {
                        *weight += rate * label * feature;
                    }
                    bias += rate * label;
                }
            }
        }
        Self { weights, bias }
    }

    fn predicts_positive(&self, features: Features) -> bool {
        self.weights
            .iter()
            .zip(features)
            .map(|(weight, feature)| weight * feature)
            .sum::<f64>()
            + self.bias
            >= 0.0
    }
}

fn make_planted_formula(
    rng: &mut Rng,
    variable_count: usize,
    clause_count: usize,
    phase_bias: f64,
) -> (Formula, Vec<bool>) {
    let planted: Vec<bool> = (0..variable_count).map(|_| rng.below(2) == 1).collect();
    let mut formula = Vec::with_capacity(clause_count);

    for _ in 0..clause_count {
        let mut variables: Vec<usize> = (0..variable_count).collect();
        for index in 0..3 {
            let swap_index = index + rng.below(variable_count - index);
            variables.swap(index, swap_index);
        }
        let mut clause: Clause = variables[..3]
            .iter()
            .map(|&variable| {
                let satisfies_planted = rng.unit() < phase_bias;
                let is_positive = satisfies_planted == planted[variable];
                let number = variable as i64 + 1;
                if is_positive { number } else { -number }
            })
            .collect();

        if !clause_satisfied(&clause, &planted) {
            let index = rng.below(clause.len());
            let variable = clause[index].unsigned_abs() as usize - 1;
            let number = variable as i64 + 1;
            clause[index] = if planted[variable] { number } else { -number };
        }
        formula.push(clause);
    }
    (formula, planted)
}

fn clause_satisfied(clause: &Clause, assignment: &[bool]) -> bool {
    clause
        .iter()
        .any(|&literal| assignment[literal.unsigned_abs() as usize - 1] == (literal > 0))
}

fn formula_satisfied(formula: &Formula, assignment: &[bool]) -> bool {
    formula
        .iter()
        .all(|clause| clause_satisfied(clause, assignment))
}

fn model_assignment(model: &LinearSvm, features: &[Features]) -> Vec<bool> {
    features
        .iter()
        .map(|&item| model.predicts_positive(item))
        .collect()
}

fn majority_assignment(features: &[Features]) -> Vec<bool> {
    features.iter().map(|item| item[0] >= item[1]).collect()
}

fn exact_checks(formula: &Formula, variable_count: usize, candidate: Option<&[bool]>) -> usize {
    let mut checks = 0;
    if let Some(guess) = candidate {
        checks += 1;
        if formula_satisfied(formula, guess) {
            return checks;
        }
    }

    for mask in 0..(1usize << variable_count) {
        let assignment: Vec<bool> = (0..variable_count)
            .map(|index| mask & (1 << index) != 0)
            .collect();
        if candidate == Some(assignment.as_slice()) {
            continue;
        }
        checks += 1;
        if formula_satisfied(formula, &assignment) {
            return checks;
        }
    }
    checks
}

struct Results {
    variables: usize,
    svm_hits: usize,
    majority_hits: usize,
    svm_solutions: usize,
    majority_solutions: usize,
    svm_checks: usize,
    majority_checks: usize,
    plain_checks: usize,
}

fn evaluate_distribution(
    model: &LinearSvm,
    rng: &mut Rng,
    phase_bias: f64,
    cases: usize,
) -> Results {
    const VARIABLES: usize = 12;
    const CLAUSES: usize = 48;
    let mut result = Results {
        variables: 0,
        svm_hits: 0,
        majority_hits: 0,
        svm_solutions: 0,
        majority_solutions: 0,
        svm_checks: 0,
        majority_checks: 0,
        plain_checks: 0,
    };

    for _ in 0..cases {
        let (formula, planted) = make_planted_formula(rng, VARIABLES, CLAUSES, phase_bias);
        let features = formula_features(VARIABLES, &formula);
        let svm_guess = model_assignment(model, &features);
        let majority_guess = majority_assignment(&features);
        result.variables += VARIABLES;
        result.svm_hits += svm_guess
            .iter()
            .zip(&planted)
            .filter(|(guess, answer)| guess == answer)
            .count();
        result.majority_hits += majority_guess
            .iter()
            .zip(&planted)
            .filter(|(guess, answer)| guess == answer)
            .count();
        result.svm_solutions += usize::from(formula_satisfied(&formula, &svm_guess));
        result.majority_solutions += usize::from(formula_satisfied(&formula, &majority_guess));
        result.svm_checks += exact_checks(&formula, VARIABLES, Some(&svm_guess));
        result.majority_checks += exact_checks(&formula, VARIABLES, Some(&majority_guess));
        result.plain_checks += exact_checks(&formula, VARIABLES, None);
    }
    result
}

fn train_samples(rng: &mut Rng, cases: usize) -> Vec<Sample> {
    const VARIABLES: usize = 12;
    const CLAUSES: usize = 48;
    let mut samples = Vec::with_capacity(cases * VARIABLES);
    for _ in 0..cases {
        let (formula, planted) = make_planted_formula(rng, VARIABLES, CLAUSES, 0.75);
        for (features, positive) in formula_features(VARIABLES, &formula)
            .into_iter()
            .zip(planted)
        {
            samples.push(Sample { features, positive });
        }
    }
    samples
}

fn main() {
    let mut rng = Rng(0x504e_505f_5341_54);
    let samples = train_samples(&mut rng, 400);
    let model = LinearSvm::train(&samples, &mut rng);
    for (name, bias) in [("same", 0.75), ("shifted", 0.50)] {
        let results = evaluate_distribution(&model, &mut rng, bias, 100);
        println!(
            "{name}: phase accuracy SVM={:.1}%, count={:.1}%; candidate SAT SVM={}/100, count={}/100; average assignment checks: SVM={}, count={}, plain={}",
            100.0 * results.svm_hits as f64 / results.variables as f64,
            100.0 * results.majority_hits as f64 / results.variables as f64,
            results.svm_solutions,
            results.majority_solutions,
            results.svm_checks / 100,
            results.majority_checks / 100,
            results.plain_checks / 100,
        );
    }
    let contradiction = vec![vec![1], vec![-1]];
    let guess = vec![false; 12];
    let checks = exact_checks(&contradiction, 12, Some(&guess));
    assert_eq!(checks, 1 << 12);
    println!("unit contradiction: exact fallback covered all 4096 assignments");
    println!(
        "All generated formulas are satisfiable by construction; exact fallback still checks every assignment when guesses fail."
    );
}
