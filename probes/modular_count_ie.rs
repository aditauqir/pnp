// SPDX-License-Identifier: AGPL-3.0-only
// Adi (Noor Tauqir): finite check for the inclusion-exclusion residue route.

use std::collections::HashMap;

#[derive(Clone, Debug)]
struct Clause(Vec<(usize, bool)>); // true means a positive literal

fn sat_count(formula: &[Clause], n: usize) -> u128 {
    (0..(1u128 << n))
        .filter(|&mask| {
            formula.iter().all(|clause| {
                clause
                    .0
                    .iter()
                    .any(|&(v, positive)| (((mask >> v) & 1) != 0) == positive)
            })
        })
        .count() as u128
}

fn grouped_coefficients(formula: &[Clause], n: usize) -> HashMap<Vec<i8>, i128> {
    let mut coefficients = HashMap::new();
    for subset in 0usize..(1usize << formula.len()) {
        let mut forced = vec![-1i8; n];
        let mut consistent = true;
        for (ci, clause) in formula.iter().enumerate() {
            if ((subset >> ci) & 1) == 0 {
                continue;
            }
            for &(v, positive) in &clause.0 {
                let value = if positive { 0 } else { 1 }; // falsify the literal
                if forced[v] != -1 && forced[v] != value {
                    consistent = false;
                    break;
                }
                forced[v] = value;
            }
            if !consistent {
                break;
            }
        }
        if consistent {
            let sign = if subset.count_ones() % 2 == 0 {
                1i128
            } else {
                -1i128
            };
            *coefficients.entry(forced).or_default() += sign;
        }
    }
    coefficients
}

fn ie_count(formula: &[Clause], n: usize) -> i128 {
    grouped_coefficients(formula, n)
        .into_iter()
        .map(|(state, coefficient)| {
            let free = state.iter().filter(|&&v| v == -1).count();
            coefficient * (1i128 << free)
        })
        .sum()
}

fn pow_mod(mut base: u128, mut exponent: usize, modulus: u128) -> u128 {
    let mut result = 1u128;
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = (result * base) % modulus;
        }
        base = (base * base) % modulus;
        exponent >>= 1;
    }
    result
}

fn degree_weighted_residue(formula: &[Clause], n: usize) -> u128 {
    let modulus = (1u128 << n) + 1;
    let inv_two = (modulus + 1) / 2;
    let weighted: u128 = grouped_coefficients(formula, n)
        .into_iter()
        .map(|(state, coefficient)| {
            let fixed = state.iter().filter(|&&v| v != -1).count();
            let coefficient_mod = coefficient.rem_euclid(modulus as i128) as u128;
            (coefficient_mod * pow_mod(inv_two, fixed, modulus)) % modulus
        })
        .fold(0, |sum, term| (sum + term) % modulus);
    (modulus - weighted) % modulus
}

fn check(formula: &[Clause], n: usize) {
    let direct = sat_count(formula, n);
    let ie = ie_count(formula, n);
    assert_eq!(ie, direct as i128, "exact inclusion-exclusion mismatch");
    let residue = degree_weighted_residue(formula, n);
    assert_eq!(residue, direct, "modular residue mismatch");
    assert_eq!(residue == 0, direct == 0, "zero test mismatch");
}

fn all_3_clauses_on_three_vars() -> Vec<Clause> {
    let mut clauses = Vec::new();
    for signs in 0..8 {
        clauses.push(Clause(
            (0..3).map(|v| (v, ((signs >> v) & 1) != 0)).collect(),
        ));
    }
    clauses
}

fn formula_from_mask(clauses: &[Clause], mask: usize) -> Vec<Clause> {
    clauses
        .iter()
        .enumerate()
        .filter_map(|(i, c)| (((mask >> i) & 1) != 0).then(|| c.clone()))
        .collect()
}

fn three_clause_block_family(k: usize) -> Vec<Clause> {
    let mut formula = Vec::new();
    for i in 0..k {
        let x = 3 * i;
        let a = x + 1;
        let b = x + 2;
        formula.push(Clause(vec![(x, true), (a, true), (b, true)]));
        formula.push(Clause(vec![(x, false), (a, true), (b, true)]));
    }
    formula
}

fn next(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state
}

fn main() {
    for k in 1..=5 {
        let n = 3 * k;
        let formula = three_clause_block_family(k);
        let coefficients = grouped_coefficients(&formula, n);
        assert_eq!(coefficients.len(), 3usize.pow(k as u32));
        assert!(coefficients.values().all(|&c| c.abs() == 1));
        assert_eq!(sat_count(&formula, n), 6u128.pow(k as u32));
        assert_eq!(degree_weighted_residue(&formula, n), 6u128.pow(k as u32));
        println!(
            "block family: k={k}, vars={n}, clauses={}, support={}, #SAT={}",
            formula.len(),
            coefficients.len(),
            6u128.pow(k as u32)
        );
    }

    let base = all_3_clauses_on_three_vars();
    for mask in 0..(1usize << base.len()) {
        check(&formula_from_mask(&base, mask), 3);
    }

    let mut state = 0x6a09_e667_f3bc_c909u64;
    for trial in 0..200 {
        let n = 3 + (next(&mut state) as usize % 4);
        let m = 1 + (next(&mut state) as usize % 10);
        let mut formula = Vec::new();
        for _ in 0..m {
            let v0 = next(&mut state) as usize % n;
            let v1 = loop {
                let v = next(&mut state) as usize % n;
                if v != v0 {
                    break v;
                }
            };
            let v2 = loop {
                let v = next(&mut state) as usize % n;
                if v != v0 && v != v1 {
                    break v;
                }
            };
            let vars = [v0, v1, v2];
            let clause = vars
                .iter()
                .copied()
                .map(|v| (v, next(&mut state) & 1 != 0))
                .collect();
            formula.push(Clause(clause));
        }
        check(&formula, n);
        if trial == 199 {
            println!(
                "random formula check: n={n}, m={}, exact count and residue agree",
                formula.len()
            );
        }
    }

    println!("all 256 three-variable 3-CNF clause subsets and 200 generated formulas passed");
    println!("This checks the identity on small inputs; it does not give a polynomial algorithm.");
}
