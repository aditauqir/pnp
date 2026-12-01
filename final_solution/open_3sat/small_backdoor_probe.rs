/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 *
 * Run with rustc from outside the repository. This checks the fast path and
 * its DPLL integration on fixed and small exhaustive cases; it is not a SAT
 * completeness or polynomial-time proof.
 */
#![allow(dead_code)]
#![forbid(unsafe_code)]

#[path = "dpll.rs"]
mod dpll;
#[path = "small_backdoor.rs"]
mod small_backdoor;
#[path = "symmetry_prepass.rs"]
mod symmetry_prepass;
#[path = "xor_prepass.rs"]
mod xor_prepass;

use dpll::Clause;

fn family(n: usize, force_t: bool) -> (usize, Vec<Clause>) {
    let a = 1_i64;
    let b = 2_i64;
    let t = 3_i64;
    let c = 4_i64;
    let xs: Vec<i64> = (0..n).map(|index| 5 + index as i64).collect();
    let zs: Vec<i64> = (0..n).map(|index| 5 + n as i64 + index as i64).collect();
    let mut clauses = vec![vec![a, b], vec![a, -b]];
    if force_t {
        clauses.push(vec![t, c]);
        clauses.push(vec![t, -c]);
    }
    for index in 0..n {
        clauses.push(vec![-xs[index], zs[index]]);
        clauses.push(vec![xs[index], -zs[index]]);
    }
    for left in 0..n {
        for right in left + 1..n {
            clauses.push(vec![xs[left], xs[right]]);
        }
    }
    for &x in &xs {
        clauses.push(vec![t, -a, x]);
        clauses.push(vec![-t, -a, -x]);
    }
    (2 * n + 4, clauses)
}

fn satisfies(clauses: &[Clause], assignment: &[bool]) -> bool {
    clauses.iter().all(|clause| {
        clause
            .iter()
            .any(|&literal| assignment[literal.unsigned_abs() as usize - 1] == (literal > 0))
    })
}

fn brute_force(clauses: &[Clause], variable_count: usize) -> bool {
    (0..(1_usize << variable_count)).any(|mask| {
        clauses.iter().all(|clause| {
            clause.iter().any(|&literal| {
                ((mask >> (literal.unsigned_abs() as usize - 1)) & 1 != 0) == (literal > 0)
            })
        })
    })
}

fn literal(variable: usize, positive: bool) -> i64 {
    let value = variable as i64 + 1;
    if positive {
        value
    } else {
        -value
    }
}

fn random_backdoor_checks() {
    let mut seed = 0x82a2_b175_229d_6a5b_u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for _ in 0..500 {
        let variable_count = 6;
        let mut clauses = Vec::new();
        for _ in 0..18 {
            let left = (next() as usize) % variable_count;
            let mut right = (next() as usize) % variable_count;
            while right == left {
                right = (next() as usize) % variable_count;
            }
            clauses.push(vec![
                literal(left, next() & 1 != 0),
                literal(right, next() & 1 != 0),
            ]);
        }
        for _ in 0..10 {
            let left = 1 + (next() as usize) % (variable_count - 1);
            let mut right = 1 + (next() as usize) % (variable_count - 1);
            while right == left {
                right = 1 + (next() as usize) % (variable_count - 1);
            }
            clauses.push(vec![
                literal(0, next() & 1 != 0),
                literal(left, next() & 1 != 0),
                literal(right, next() & 1 != 0),
            ]);
        }
        let result = match small_backdoor::decide(variable_count, &clauses).unwrap() {
            small_backdoor::Outcome::Unsupported => panic!("shared-core backdoor was missed"),
            small_backdoor::Outcome::Unsat => false,
            small_backdoor::Outcome::Sat(model) => {
                assert!(satisfies(&clauses, &model));
                true
            }
        };
        assert_eq!(result, brute_force(&clauses, variable_count));
    }
}

fn main() {
    let (variable_count, sat_clauses) = family(64, false);
    let (same_count, unsat_clauses) = family(64, true);
    assert_eq!(variable_count, same_count);

    for (clauses, expected) in [(&sat_clauses, true), (&unsat_clauses, false)] {
        let compact: Vec<Vec<i64>> = clauses.clone();
        let xor_cnf = xor_prepass::Cnf {
            variable_count,
            clauses: compact
                .iter()
                .map(|clause| {
                    clause
                        .iter()
                        .map(|&value| xor_prepass::Literal {
                            variable: value.unsigned_abs() as usize - 1,
                            positive: value > 0,
                        })
                        .collect()
                })
                .collect(),
        };
        assert!(matches!(
            xor_prepass::solve_xor_cnf_with_model(&xor_cnf),
            xor_prepass::XorSolveOutcome::Unsupported
        ));
        assert!(matches!(
            symmetry_prepass::decide(variable_count, clauses).unwrap(),
            symmetry_prepass::Outcome::Unsupported { .. }
        ));

        let backdoor = small_backdoor::decide(variable_count, clauses).unwrap();
        match backdoor {
            small_backdoor::Outcome::Unsupported => panic!("one-variable core was missed"),
            small_backdoor::Outcome::Unsat => assert!(!expected),
            small_backdoor::Outcome::Sat(model) => {
                assert!(expected);
                assert!(satisfies(clauses, &model));
            }
        }

        let integrated = dpll::solve(variable_count, clauses).unwrap();
        assert_eq!(integrated.model.is_some(), expected);
        if let Some(model) = integrated.model {
            let assignment: Vec<bool> = (1..=variable_count)
                .map(|variable| {
                    model
                        .iter()
                        .find(|(id, _)| *id == variable)
                        .map(|(_, value)| *value)
                        .unwrap_or(false)
                })
                .collect();
            assert!(satisfies(clauses, &assignment));
        }
        assert_eq!(integrated.stats.nodes, 0);
    }

    let formula = vec![vec![1, 1], vec![1, -1, 2, 3], vec![-1, 2], vec![-2, 3]];
    assert!(matches!(
        small_backdoor::decide(3, &formula).unwrap(),
        small_backdoor::Outcome::Sat(_)
    ));
    assert!(matches!(
        small_backdoor::decide(0, &[Vec::new()]).unwrap(),
        small_backdoor::Outcome::Unsat
    ));
    assert!(matches!(
        small_backdoor::decide(4, &[vec![1, 2, 3, 4]]).unwrap(),
        small_backdoor::Outcome::Unsupported
    ));

    let variable_count = 12;
    let mut no_small_core = Vec::new();
    for first in 1..=variable_count {
        for second in first + 1..=variable_count {
            for third in second + 1..=variable_count {
                no_small_core.push(vec![first as i64, second as i64, third as i64]);
            }
        }
    }
    assert!(brute_force(&no_small_core, variable_count));
    assert!(matches!(
        small_backdoor::decide(variable_count, &no_small_core).unwrap(),
        small_backdoor::Outcome::Unsupported
    ));

    random_backdoor_checks();
    println!("affine SAT/UNSAT pair: 132 vars; prepasses Xor+symmetry unsupported; one-variable backdoor exact");
    println!("duplicate/taut/unit/binary/empty and wide-CNF cases checked; no-core case returns Unsupported");
    println!("500 random six-variable shared-core formulas matched brute force; integrated SAT models checked");
}
