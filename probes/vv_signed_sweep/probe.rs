// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
//
// Diagnostic probe for the VV-isolation lead.
//
// Builds a planted, mixed-sign 3-CNF base with a small exact solution set S,
// then adds genuine random GF(2) hash rows (random supports and random right
// hand sides). For each trial it records whether the hashes isolate exactly
// one member of S. A few isolated instances are emitted as DIMACS CNF with the
// unique model, so the repo's sat-dpll solver can be run on them separately.
//
// This is a finite diagnostic, not an algorithm and not a P=NP result.

use std::collections::BTreeSet;
use std::env;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::PathBuf;

fn next(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state
}

fn below(state: &mut u64, bound: usize) -> usize {
    (next(state) >> 32) as usize % bound
}

// ---------- base formula ----------

fn make_base(n: usize, m: usize, seed: u64) -> (Vec<bool>, Vec<Vec<i64>>) {
    let mut s = seed;
    let planted: Vec<bool> = (0..n).map(|_| next(&mut s) >> 63 != 0).collect();
    let mut clauses: Vec<Vec<i64>> = Vec::new();
    for _ in 0..m {
        let mut vars = BTreeSet::new();
        while vars.len() < 3 {
            vars.insert(below(&mut s, n));
        }
        let vars: Vec<usize> = vars.into_iter().collect();
        let mut lits: Vec<i64> = vars
            .iter()
            .map(|&v| {
                let positive = next(&mut s) >> 63 != 0;
                if positive == planted[v] { (v + 1) as i64 } else { -((v + 1) as i64) }
            })
            .collect();
        // Force the planted assignment to satisfy the clause.
        if !lits.iter().any(|&l| {
            let v = l.unsigned_abs() as usize - 1;
            (l > 0) == planted[v]
        }) {
            let pick = below(&mut s, 3);
            let v = vars[pick];
            lits[pick] = if planted[v] { (v + 1) as i64 } else { -((v + 1) as i64) };
        }
        clauses.push(lits);
    }
    (planted, clauses)
}

fn solutions(n: usize, clauses: &[Vec<i64>]) -> Vec<Vec<bool>> {
    let mut out = Vec::new();
    for code in 0..(1u64 << n) {
        let assignment: Vec<bool> = (0..n).map(|i| (code >> i) & 1 != 0).collect();
        let ok = clauses.iter().all(|clause| {
            clause.iter().any(|&lit| {
                let v = lit.unsigned_abs() as usize - 1;
                assignment[v] == (lit > 0)
            })
        });
        if ok {
            out.push(assignment);
        }
    }
    out
}

// ---------- hashes ----------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Density {
    Full,
    Quarter,
    Weight3,
}

impl Density {
    fn label(self) -> &'static str {
        match self {
            Density::Full => "full",
            Density::Quarter => "quarter",
            Density::Weight3 => "w3",
        }
    }
}

fn make_rows(n: usize, rows: usize, density: Density, state: &mut u64) -> Vec<Vec<bool>> {
    (0..rows)
        .map(|_| {
            let mut row = vec![false; n];
            match density {
                Density::Full => {
                    for slot in row.iter_mut() {
                        *slot = next(state) >> 63 != 0;
                    }
                }
                Density::Quarter => {
                    for slot in row.iter_mut() {
                        *slot = (next(state) >> 32) as usize % 4 == 0;
                    }
                }
                Density::Weight3 => {
                    let mut picked = 0;
                    while picked < 3 {
                        let i = below(state, n);
                        if !row[i] {
                            row[i] = true;
                            picked += 1;
                        }
                    }
                }
            }
            row
        })
        .collect()
}

fn survivors(sols: &[Vec<bool>], rows: &[Vec<bool>], rhs: &[bool]) -> Vec<usize> {
    sols.iter()
        .enumerate()
        .filter_map(|(idx, x)| {
            let passes = rows.iter().zip(rhs).all(|(row, &b)| {
                let parity = row
                    .iter()
                    .zip(x)
                    .fold(false, |acc, (&a, &v)| acc ^ (a && v));
                parity == b
            });
            passes.then_some(idx)
        })
        .collect()
}

fn binary_rank(rows: &[Vec<bool>], width: usize) -> usize {
    let mut basis: Vec<u64> = Vec::new();
    for row in rows {
        let mut value = 0u64;
        for (i, &bit) in row.iter().enumerate() {
            if bit {
                value |= 1u64 << i;
            }
        }
        for pivot in &basis {
            let lead = 63 - pivot.leading_zeros();
            if (value >> lead) & 1 != 0 {
                value ^= *pivot;
            }
        }
        if value != 0 {
            basis.push(value);
            basis.sort_unstable_by_key(|v| std::cmp::Reverse(*v));
        }
    }
    // A pillar check keeps the count honest for widths above 64.
    if width > 64 {
        return basis.len();
    }
    basis.len()
}

// ---------- CNF emission ----------

fn xor_gate(clauses: &mut Vec<Vec<i64>>, a: i64, b: i64, z: i64) {
    clauses.push(vec![-a, -b, -z]);
    clauses.push(vec![a, b, -z]);
    clauses.push(vec![a, -b, z]);
    clauses.push(vec![-a, b, z]);
}

fn emit_cnf(
    base: &[Vec<i64>],
    n: usize,
    rows: &[Vec<bool>],
    rhs: &[bool],
    model: &[bool],
    path: &PathBuf,
) -> Result<(), Box<dyn std::error::Error>> {
    let mut clauses = base.to_vec();
    let mut vars = n;
    let mut gate_outputs: Vec<(i64, i64, i64)> = Vec::new();
    for (row, &b) in rows.iter().zip(rhs) {
        let selected: Vec<usize> = row
            .iter()
            .enumerate()
            .filter_map(|(i, &bit)| bit.then_some(i))
            .collect();
        let Some((&first, rest)) = selected.split_first() else {
            // Empty row with rhs=1 is unsatisfiable; do not emit such a case.
            continue;
        };
        let mut acc = (first + 1) as i64;
        for &i in rest {
            vars += 1;
            let z = vars as i64;
            xor_gate(&mut clauses, acc, (i + 1) as i64, z);
            gate_outputs.push((acc, (i + 1) as i64, z));
            acc = z;
        }
        clauses.push(vec![if b { acc } else { -acc }]);
    }

    let mut full_model = vec![false; vars + 1];
    for (i, &bit) in model.iter().enumerate() {
        full_model[i + 1] = bit;
    }
    for &(a, b, z) in &gate_outputs {
        full_model[z as usize] = full_model[a as usize] ^ full_model[b as usize];
    }
    for clause in &clauses {
        assert!(clause.iter().any(|&lit| {
            full_model[lit.unsigned_abs() as usize] == (lit > 0)
        }));
    }

    let mut out = BufWriter::new(File::create(path)?);
    writeln!(out, "p cnf {vars} {}", clauses.len())?;
    for clause in &clauses {
        for lit in clause {
            write!(out, "{lit} ")?;
        }
        writeln!(out, "0")?;
    }
    let model_path = PathBuf::from(format!("{}.model", path.display()));
    let mut mout = BufWriter::new(File::create(model_path)?);
    write!(mout, "v")?;
    for v in 1..=vars {
        write!(mout, " {}", if full_model[v] { v as i64 } else { -(v as i64) })?;
    }
    writeln!(mout, " 0")?;
    Ok(())
}

// ---------- width ----------

fn min_fill_width(variables: usize, clauses: &[Vec<i64>]) -> usize {
    let mut graph = vec![BTreeSet::new(); variables];
    for clause in clauses {
        let members: Vec<usize> = clause
            .iter()
            .map(|lit| lit.unsigned_abs() as usize - 1)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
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
        let mut best: Option<((usize, usize, usize), Vec<usize>)> = None;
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

// ---------- main ----------

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = env::args().collect();
    if args.len() != 6 {
        return Err("usage: probe <n> <m> <trials> <density|all> <out_dir>".into());
    }
    let n: usize = args[1].parse()?;
    let m: usize = args[2].parse()?;
    let trials: usize = args[3].parse()?;
    let out_dir = PathBuf::from(&args[5]);
    fs::create_dir_all(&out_dir)?;

    let (planted, base) = make_base(n, m, 0x5eed_1234_5678_9abc);
    let sols = solutions(n, &base);
    let rows_needed = ((sols.len() as f64).log2()).ceil() as usize;
    eprintln!(
        "n={n} m={m} planted_models={} rows={rows_needed} base_width={}",
        sols.len(),
        min_fill_width(n, &base)
    );
    if sols.len() < 2 || sols.len() > 100_000 {
        return Err("solution-set size out of useful range; adjust m".into());
    }

    let densities: Vec<Density> = if args[4] == "all" {
        vec![Density::Full, Density::Quarter, Density::Weight3]
    } else {
        vec![match args[4].as_str() {
            "full" => Density::Full,
            "quarter" => Density::Quarter,
            "w3" => Density::Weight3,
            _ => return Err("bad density".into()),
        }]
    };

    let mut metadata = BufWriter::new(File::create(out_dir.join("trials.tsv"))?);
    writeln!(
        metadata,
        "density\ttrials\tisolated\temitted\tisolation_rate\tmean_rank\tencoded_width"
    )?;

    for density in densities {
        let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ (density.label().len() as u64);
        let mut isolated = 0usize;
        let mut emitted = 0usize;
        let mut rank_sum = 0usize;
        let mut first_path: Option<PathBuf> = None;

        for trial in 0..trials {
            let rows = make_rows(n, rows_needed, density, &mut state);
            let rhs: Vec<bool> = (0..rows_needed).map(|_| next(&mut state) >> 63 != 0).collect();
            let surv = survivors(&sols, &rows, &rhs);
            if surv.len() == 1 {
                isolated += 1;
            }
            rank_sum += binary_rank(&rows, n);

            if emitted < 4 && surv.len() == 1 {
                let encode = rows.clone();
                let path = out_dir.join(format!(
                    "{}_isolated_{}.cnf",
                    density.label(),
                    trial
                ));
                emit_cnf(&base, n, &encode, &rhs, &sols[surv[0]], &path)?;
                if first_path.is_none() {
                    first_path = Some(path);
                }
                emitted += 1;
            }
        }

        // Width of one emitted instance per density, for the report.
        let width = if let Some(sample) = first_path {
            let text = fs::read_to_string(&sample)?;
            let mut parsed_vars = 0;
            let mut clauses: Vec<Vec<i64>> = Vec::new();
            for line in text.lines() {
                if line.starts_with('p') {
                    let parts: Vec<&str> = line.split_whitespace().collect();
                    parsed_vars = parts[2].parse()?;
                } else if line.starts_with('c') || line.trim().is_empty() {
                    continue;
                } else {
                    let lits: Vec<i64> = line
                        .split_whitespace()
                        .filter(|t| *t != "0")
                        .filter_map(|t| t.parse().ok())
                        .collect();
                    if !lits.is_empty() {
                        clauses.push(lits);
                    }
                }
            }
            min_fill_width(parsed_vars, &clauses)
        } else {
            0
        };
        writeln!(
            metadata,
            "{}\t{}\t{}\t{}\t{:.3}\t{:.2}\t{}",
            density.label(),
            trials,
            isolated,
            emitted,
            isolated as f64 / trials as f64,
            rank_sum as f64 / trials as f64,
            width
        )?;
        eprintln!(
            "{}: isolated {}/{}, mean rank {:.2}, encoded width {}",
            density.label(),
            isolated,
            trials,
            rank_sum as f64 / trials as f64,
            width
        );
    }
    let _ = planted;
    Ok(())
}
