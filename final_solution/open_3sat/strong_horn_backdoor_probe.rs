/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 *
 * Rust probe for the capped strong Horn-backdoor prepass. It compares small
 * random cases with exhaustive search and checks a family missed by the
 * existing strong 2-CNF backdoor search.
 */
#![allow(dead_code)]
#![forbid(unsafe_code)]

#[path = "small_backdoor.rs"]
mod small_backdoor;
#[path = "strong_horn_backdoor.rs"]
mod strong_horn_backdoor;

fn satisfies(clauses: &[Vec<i64>], assignment: &[bool]) -> bool {
    clauses.iter().all(|clause| {
        clause
            .iter()
            .any(|&literal| assignment[literal.unsigned_abs() as usize - 1] == (literal > 0))
    })
}

fn brute_force(variable_count: usize, clauses: &[Vec<i64>]) -> bool {
    (0..(1_usize << variable_count)).any(|mask| {
        let assignment: Vec<bool> = (0..variable_count)
            .map(|variable| (mask >> variable) & 1 != 0)
            .collect();
        satisfies(clauses, &assignment)
    })
}

fn disjoint_horn_family(groups: usize, force_conflict: bool) -> (usize, Vec<Vec<i64>>) {
    let mut clauses = Vec::new();
    for group in 0..groups {
        let first = (3 * group + 1) as i64;
        let second = (3 * group + 2) as i64;
        let head = (3 * group + 3) as i64;
        clauses.push(vec![-first, -second, head]);
        if force_conflict {
            clauses.push(vec![first]);
            clauses.push(vec![second]);
            clauses.push(vec![-head]);
        }
    }
    let x = (3 * groups + 1) as i64;
    let y = (3 * groups + 2) as i64;
    let z = (3 * groups + 3) as i64;
    clauses.push(vec![x, y, z]);
    if force_conflict {
        clauses.extend([vec![-x], vec![-y], vec![-z]]);
    }
    (3 * groups + 3, clauses)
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
    let mut seed = 0x2ed4_6e17_38a9_5c01_u64;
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
            let mut variables = vec![
                (next() as usize) % variable_count,
                (next() as usize) % variable_count,
                (next() as usize) % variable_count,
            ];
            variables.sort_unstable();
            variables.dedup();
            let mut clause = Vec::new();
            let positive_at = (next() as usize) % variables.len();
            for (index, &variable) in variables.iter().enumerate() {
                clause.push(literal(variable, index == positive_at));
            }
            clauses.push(clause);
        }
        clauses.push(vec![1, 2, literal(2 + (next() as usize % 4), false)]);
        if next() & 1 == 0 {
            clauses.push(vec![1, 2, literal(2 + (next() as usize % 4), true)]);
        }
        if next() & 1 != 0 {
            clauses.push(vec![1]);
            clauses.push(vec![-2]);
        }

        let expected = brute_force(variable_count, &clauses);
        match strong_horn_backdoor::decide(variable_count, &clauses).unwrap() {
            strong_horn_backdoor::Outcome::Unsupported => {
                panic!("the known two-variable Horn core was missed")
            }
            strong_horn_backdoor::Outcome::Unsat => assert!(!expected),
            strong_horn_backdoor::Outcome::Sat(model) => {
                assert!(expected);
                assert!(satisfies(&clauses, &model));
            }
        }
    }
}

fn main() {
    for force_conflict in [false, true] {
        let (variable_count, clauses) = disjoint_horn_family(32, force_conflict);
        assert!(matches!(
            small_backdoor::decide(variable_count, &clauses).unwrap(),
            small_backdoor::Outcome::Unsupported
        ));
        match strong_horn_backdoor::decide(variable_count, &clauses).unwrap() {
            strong_horn_backdoor::Outcome::Unsupported => panic!("small Horn core was missed"),
            strong_horn_backdoor::Outcome::Unsat => assert!(force_conflict),
            strong_horn_backdoor::Outcome::Sat(model) => {
                assert!(!force_conflict);
                assert!(satisfies(&clauses, &model));
            }
        }
    }

    assert!(matches!(
        strong_horn_backdoor::decide(4, &[vec![1, 2, 3, 4]]).unwrap(),
        strong_horn_backdoor::Outcome::Unsupported
    ));
    assert!(matches!(
        strong_horn_backdoor::decide(3, &[Vec::new()]).unwrap(),
        strong_horn_backdoor::Outcome::Unsat
    ));
    random_backdoor_checks();
    println!(
        "32 disjoint Horn triples: SAT and UNSAT cases solved; 2-CNF backdoor returned Unsupported"
    );
    println!("500 random six-variable formulas with a size-two Horn core matched brute force");
    println!("wide CNF returns Unsupported; empty clause returns UNSAT");
}
