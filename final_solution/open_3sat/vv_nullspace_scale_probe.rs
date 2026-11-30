// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};

fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut value = *state;
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

fn nullspace_basis(variable_count: usize, equations: &[u128]) -> Vec<u128> {
    let mut rows = equations.to_vec();
    let mut pivots = Vec::new();
    let mut pivot_row = 0;

    for column in 0..variable_count {
        let bit = 1u128 << column;
        let Some(found) = (pivot_row..rows.len()).find(|&row| rows[row] & bit != 0) else {
            continue;
        };
        rows.swap(pivot_row, found);
        let pivot = rows[pivot_row];
        for row in 0..rows.len() {
            if row != pivot_row && rows[row] & bit != 0 {
                rows[row] ^= pivot;
            }
        }
        pivots.push(column);
        pivot_row += 1;
    }

    let pivot_set: std::collections::BTreeSet<usize> = pivots.iter().copied().collect();
    let mut basis = Vec::new();
    for free in 0..variable_count {
        if pivot_set.contains(&free) {
            continue;
        }
        let mut vector = 1u128 << free;
        for (row, &pivot) in pivots.iter().enumerate() {
            if rows[row] & (1u128 << free) != 0 {
                vector |= 1u128 << pivot;
            }
        }
        basis.push(vector);
    }
    basis
}

fn unique_base_model(pairs: usize, basis: &[u128]) -> Option<u128> {
    if basis.len() > 24 {
        return None;
    }
    let mut only: Option<u128> = None;
    for code in 0..(1u64 << basis.len()) {
        let mut assignment = 0u128;
        for (bit, &vector) in basis.iter().enumerate() {
            if code & (1u64 << bit) != 0 {
                assignment ^= vector;
            }
        }
        let satisfies_base = (0..pairs).all(|pair| assignment & (0b11u128 << (2 * pair)) != 0);
        if satisfies_base {
            if only.is_some() {
                return None;
            }
            only = Some(assignment);
        }
    }
    only
}

fn xor_gate(clauses: &mut Vec<Vec<i64>>, a: i64, b: i64, z: i64) {
    clauses.push(vec![-a, -b, -z]);
    clauses.push(vec![a, b, -z]);
    clauses.push(vec![a, -b, z]);
    clauses.push(vec![-a, b, z]);
}

fn encode_rows(
    clauses: &mut Vec<Vec<i64>>,
    variable_count: &mut usize,
    rows: &[u128],
    input_variables: usize,
) -> Vec<(i64, i64, i64)> {
    let mut gates = Vec::new();
    for &row in rows {
        let selected: Vec<usize> = (0..input_variables)
            .filter(|&index| row & (1u128 << index) != 0)
            .collect();
        let Some((&first, rest)) = selected.split_first() else {
            continue;
        };
        let mut accumulator = (first + 1) as i64;
        for &index in rest {
            *variable_count += 1;
            let output = *variable_count as i64;
            let input = (index + 1) as i64;
            xor_gate(clauses, accumulator, input, output);
            gates.push((accumulator, input, output));
            accumulator = output;
        }
        clauses.push(vec![-accumulator]);
    }
    gates
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        return Err("usage: probe <pair-count 2..48> <output.cnf>".into());
    }
    let pairs: usize = args[1].parse()?;
    assert!((2..=48).contains(&pairs));
    let input_variables = 2 * pairs;
    let base_models = 3u128.pow(pairs as u32);
    let mut row_count = 0;
    while (1u128 << row_count) < base_models {
        row_count += 1;
    }
    let variable_mask = if input_variables == 128 {
        u128::MAX
    } else {
        (1u128 << input_variables) - 1
    };

    // Search over the parity kernel, whose dimension is much smaller than k's
    // full 3^k base-model set. This generator is still exponential in nullity.
    let mut seed = 0xa409_3822_299f_31d0u64 ^ pairs as u64;
    let mut chosen_rows = Vec::new();
    let mut chosen_model = 0u128;
    let mut nullity = 0usize;
    for _ in 0..128 {
        let rows: Vec<u128> = (0..row_count)
            .map(|_| {
                let low = next(&mut seed) as u128;
                let high = next(&mut seed) as u128;
                (low | (high << 64)) & variable_mask
            })
            .collect();
        let basis = nullspace_basis(input_variables, &rows);
        if let Some(model) = unique_base_model(pairs, &basis) {
            chosen_rows = rows;
            chosen_model = model;
            nullity = basis.len();
            break;
        }
    }
    assert!(
        !chosen_rows.is_empty(),
        "no isolating matrix found in 128 tries"
    );

    let base_clauses: Vec<Vec<i64>> = (0..pairs)
        .map(|pair| vec![(2 * pair + 1) as i64, (2 * pair + 2) as i64])
        .collect();
    let mut clauses = base_clauses;
    let mut variable_count = input_variables;
    let gates = encode_rows(
        &mut clauses,
        &mut variable_count,
        &chosen_rows,
        input_variables,
    );

    let mut assignment = vec![false; variable_count + 1];
    for (index, value) in assignment
        .iter_mut()
        .enumerate()
        .take(input_variables + 1)
        .skip(1)
    {
        *value = chosen_model & (1u128 << (index - 1)) != 0;
    }
    for &(a, b, output) in &gates {
        assignment[output as usize] = assignment[a as usize] ^ assignment[b as usize];
    }
    let literal_value = |literal: i64| assignment[literal.unsigned_abs() as usize] == (literal > 0);
    assert!(clauses
        .iter()
        .all(|clause| clause.iter().any(|&lit| literal_value(lit))));

    let output = &args[2];
    let mut cnf = BufWriter::new(File::create(output)?);
    writeln!(cnf, "p cnf {variable_count} {}", clauses.len())?;
    for clause in &clauses {
        for literal in clause {
            write!(cnf, "{literal} ")?;
        }
        writeln!(cnf, "0")?;
    }
    let mut model_file = BufWriter::new(File::create(format!("{output}.model"))?);
    write!(model_file, "v")?;
    for variable in 1..=variable_count {
        let literal = if assignment[variable] {
            variable as i64
        } else {
            -(variable as i64)
        };
        write!(model_file, " {literal}")?;
    }
    writeln!(model_file, " 0")?;

    println!(
        "pairs={pairs} base_models={base_models} rows={row_count} nullity={nullity} kernel_candidates={} vars={variable_count} clauses={} survivors=1",
        1usize << nullity,
        clauses.len()
    );
    Ok(())
}
