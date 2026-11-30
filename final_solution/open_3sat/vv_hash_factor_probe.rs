// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)

use std::collections::BTreeSet;
use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};

fn next(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state
}

fn xor_gate(clauses: &mut Vec<Vec<i64>>, a: i64, b: i64, z: i64) {
    clauses.push(vec![-a, -b, -z]);
    clauses.push(vec![a, b, -z]);
    clauses.push(vec![a, -b, z]);
    clauses.push(vec![-a, b, z]);
}

fn add_parity_rows(
    clauses: &mut Vec<Vec<i64>>,
    variable_count: &mut usize,
    rows: &[Vec<bool>],
) -> Vec<(i64, i64, i64)> {
    let mut gates = Vec::new();
    for row in rows {
        let selected: Vec<usize> = row
            .iter()
            .enumerate()
            .filter_map(|(i, &include)| include.then_some(i))
            .collect();
        let Some((&first, rest)) = selected.split_first() else {
            continue;
        };
        let mut acc = (first + 1) as i64;
        for &i in rest {
            *variable_count += 1;
            let output = *variable_count as i64;
            xor_gate(clauses, acc, (i + 1) as i64, output);
            gates.push((acc, (i + 1) as i64, output));
            acc = output;
        }
        clauses.push(vec![-acc]);
    }
    gates
}

fn min_fill_width(variables: usize, clauses: &[Vec<i64>]) -> usize {
    let mut graph = vec![BTreeSet::new(); variables];
    for clause in clauses {
        let scope: BTreeSet<usize> = clause
            .iter()
            .map(|lit| lit.unsigned_abs() as usize - 1)
            .collect();
        let members: Vec<usize> = scope.into_iter().collect();
        for i in 0..members.len() {
            for j in i + 1..members.len() {
                graph[members[i]].insert(members[j]);
                graph[members[j]].insert(members[i]);
            }
        }
    }
    let mut active = vec![true; variables];
    let mut width = 0;
    for _ in 0..variables {
        let mut best = None;
        for vertex in 0..variables {
            if !active[vertex] {
                continue;
            }
            let neighbors: Vec<usize> = graph[vertex]
                .iter()
                .copied()
                .filter(|&u| active[u])
                .collect();
            let mut fill = 0;
            for i in 0..neighbors.len() {
                for j in i + 1..neighbors.len() {
                    if !graph[neighbors[i]].contains(&neighbors[j]) {
                        fill += 1;
                    }
                }
            }
            let score = (fill, neighbors.len(), vertex);
            if best.as_ref().is_none_or(|(old, _)| score < *old) {
                best = Some((score, neighbors));
            }
        }
        let ((_, degree, vertex), neighbors) = best.unwrap();
        width = width.max(degree);
        for i in 0..neighbors.len() {
            for j in i + 1..neighbors.len() {
                graph[neighbors[i]].insert(neighbors[j]);
                graph[neighbors[j]].insert(neighbors[i]);
            }
        }
        for &neighbor in &neighbors {
            graph[neighbor].remove(&vertex);
        }
        active[vertex] = false;
    }
    width
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        return Err("usage: probe <pair-count> <output.cnf>".into());
    }
    let pairs: usize = args[1].parse()?;
    assert!((2..=16).contains(&pairs));
    let vars = 2 * pairs;
    let models = 3usize.pow(pairs as u32);
    let mut rows = 0;
    while (1usize << rows) < models {
        rows += 1;
    }

    // This is a benchmark generator, not a SAT algorithm. It enumerates the
    // small base family to find a matrix that leaves exactly one model.
    let mut seed = 0x243f_6a88_85a3_08d3u64 ^ pairs as u64;
    let mut chosen = Vec::new();
    let mut chosen_model = Vec::new();
    for _ in 0..128 {
        let matrix: Vec<Vec<bool>> = (0..rows)
            .map(|_| (0..vars).map(|_| next(&mut seed) >> 63 != 0).collect())
            .collect();
        let mut count = 0;
        let mut only_model = Vec::new();
        for code in 0..models {
            let mut digits = code;
            let mut assignment = vec![false; vars];
            for pair in 0..pairs {
                match digits % 3 {
                    0 => {
                        assignment[2 * pair] = false;
                        assignment[2 * pair + 1] = true;
                    }
                    1 => {
                        assignment[2 * pair] = true;
                        assignment[2 * pair + 1] = false;
                    }
                    _ => {
                        assignment[2 * pair] = true;
                        assignment[2 * pair + 1] = true;
                    }
                }
                digits /= 3;
            }
            let survives = matrix.iter().all(|row| {
                !row.iter()
                    .zip(&assignment)
                    .fold(false, |parity, (a, b)| parity ^ (*a && *b))
            });
            if survives {
                count += 1;
                only_model = assignment;
                if count > 1 {
                    break;
                }
            }
        }
        if count == 1 {
            chosen = matrix;
            chosen_model = only_model;
            break;
        }
    }
    assert_eq!(chosen.len(), rows, "did not find an isolating hash");

    let base_clauses: Vec<Vec<i64>> = (0..pairs)
        .map(|pair| vec![(2 * pair + 1) as i64, (2 * pair + 2) as i64])
        .collect();
    let base_width = min_fill_width(vars, &base_clauses);
    let mut clauses = base_clauses.clone();
    let mut variable_count = vars;
    let gate_outputs = add_parity_rows(&mut clauses, &mut variable_count, &chosen);
    let dense_width = min_fill_width(variable_count, &clauses);

    let mut sparse_seed = 0x1319_8a2e_0370_7344u64 ^ pairs as u64;
    let sparse_rows: Vec<Vec<bool>> = (0..rows)
        .map(|_| {
            let mut row = vec![false; vars];
            let mut included = 0;
            while included < 3 {
                let index = (next(&mut sparse_seed) >> 32) as usize % vars;
                if !row[index] {
                    row[index] = true;
                    included += 1;
                }
            }
            row
        })
        .collect();
    let mut sparse_clauses = base_clauses.clone();
    let mut sparse_variable_count = vars;
    add_parity_rows(
        &mut sparse_clauses,
        &mut sparse_variable_count,
        &sparse_rows,
    );
    let sparse_width = min_fill_width(sparse_variable_count, &sparse_clauses);

    // Rebuild the auxiliary model by evaluating every XOR chain.
    let mut model = vec![false; variable_count + 1];
    for (i, &value) in chosen_model.iter().enumerate() {
        model[i + 1] = value;
    }
    for &(a, b, z) in &gate_outputs {
        model[z as usize] = model[a as usize] ^ model[b as usize];
    }
    let lit_value = |lit: i64| model[lit.unsigned_abs() as usize] == (lit > 0);
    assert!(clauses
        .iter()
        .all(|clause| clause.iter().any(|&lit| lit_value(lit))));

    let path = &args[2];
    let mut out = BufWriter::new(File::create(path)?);
    writeln!(out, "p cnf {variable_count} {}", clauses.len())?;
    for clause in &clauses {
        for lit in clause {
            write!(out, "{lit} ")?;
        }
        writeln!(out, "0")?;
    }
    let mut model_file = BufWriter::new(File::create(format!("{path}.model"))?);
    write!(model_file, "v")?;
    for v in 1..=variable_count {
        let lit = if model[v] { v as i64 } else { -(v as i64) };
        write!(model_file, " {lit}")?;
    }
    writeln!(model_file, " 0")?;
    eprintln!(
        "pairs={pairs} vars={variable_count} clauses={} hash_rows={rows} base_solutions={models} survivors=1 minfill_width(base/dense/sparse3)={base_width}/{dense_width}/{sparse_width}",
        clauses.len()
    );
    Ok(())
}
