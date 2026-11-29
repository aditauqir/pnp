/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */
#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process;

pub type Clause = Vec<i64>;
pub type Cnf = Vec<Clause>;

fn validate_cnf(variable_count: usize, clauses: &[Clause]) -> Result<(), String> {
    for (clause_index, clause) in clauses.iter().enumerate() {
        for &literal in clause {
            let variable = usize::try_from(literal.unsigned_abs())
                .map_err(|_| format!("literal {literal} is too large"))?;
            if literal == 0 || variable > variable_count {
                return Err(format!(
                    "literal {literal} in clause {} is outside the declared variable range",
                    clause_index + 1
                ));
            }
        }
    }
    Ok(())
}

pub fn parse_dimacs(input: &str) -> Result<(usize, Cnf), String> {
    let mut header: Option<(usize, usize)> = None;
    let mut clauses = Vec::new();
    let mut pending = Vec::new();

    for (line_index, raw_line) in input.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }

        let fields: Vec<&str> = line.split_whitespace().collect();
        if fields.first() == Some(&"p") {
            if header.is_some() {
                return Err(format!("second problem header at line {}", line_index + 1));
            }
            if fields.len() != 4 || fields[1] != "cnf" {
                return Err(format!("invalid CNF header at line {}", line_index + 1));
            }
            let variables = fields[2]
                .parse::<usize>()
                .map_err(|_| format!("invalid variable count at line {}", line_index + 1))?;
            let clause_count = fields[3]
                .parse::<usize>()
                .map_err(|_| format!("invalid clause count at line {}", line_index + 1))?;
            header = Some((variables, clause_count));
            continue;
        }

        if header.is_none() {
            return Err(format!(
                "clause data before header at line {}",
                line_index + 1
            ));
        }
        for field in fields {
            let literal = field
                .parse::<i64>()
                .map_err(|_| format!("invalid literal at line {}: {field}", line_index + 1))?;
            if literal == 0 {
                clauses.push(std::mem::take(&mut pending));
            } else {
                pending.push(literal);
            }
        }
    }

    let (variable_count, declared_clauses) =
        header.ok_or_else(|| "missing DIMACS problem header".to_string())?;
    if !pending.is_empty() {
        return Err("last clause is missing its terminating zero".to_string());
    }
    if clauses.len() != declared_clauses {
        return Err(format!(
            "header declares {declared_clauses} clauses, but file has {}",
            clauses.len()
        ));
    }
    validate_cnf(variable_count, &clauses)?;
    Ok((variable_count, clauses))
}

fn evaluate(variable_count: usize, clauses: &[Clause], assignment: &[bool]) -> bool {
    debug_assert_eq!(assignment.len(), variable_count);
    clauses.iter().all(|clause| {
        clause.iter().any(|&literal| {
            let value = assignment[literal.unsigned_abs() as usize - 1];
            value == (literal > 0)
        })
    })
}

pub fn assignment_satisfies(
    variable_count: usize,
    clauses: &[Clause],
    assignment: &[bool],
) -> Result<bool, String> {
    validate_cnf(variable_count, clauses)?;
    if assignment.len() != variable_count {
        return Err("assignment length must equal the variable count".to_string());
    }
    Ok(evaluate(variable_count, clauses, assignment))
}

fn search(
    variable_count: usize,
    clauses: &[Clause],
    mut assignment: Vec<bool>,
) -> Option<Vec<bool>> {
    loop {
        if evaluate(variable_count, clauses, &assignment) {
            return Some(assignment);
        }

        let mut bit = 0;
        while bit < variable_count && assignment[bit] {
            assignment[bit] = false;
            bit += 1;
        }
        if bit == variable_count {
            return None;
        }
        assignment[bit] = true;
    }
}

pub fn solve(variable_count: usize, clauses: &[Clause]) -> Result<Option<Vec<bool>>, String> {
    validate_cnf(variable_count, clauses)?;
    let mut assignment = Vec::new();
    assignment
        .try_reserve_exact(variable_count)
        .map_err(|error| format!("could not allocate assignment: {error}"))?;
    assignment.resize(variable_count, false);
    Ok(search(variable_count, clauses, assignment))
}

fn run() -> Result<(), String> {
    let path = env::args()
        .nth(1)
        .ok_or_else(|| "usage: sat-baseline <input.cnf>".to_string())?;
    let input = fs::read_to_string(&path).map_err(|error| format!("{path}: {error}"))?;
    let (variable_count, clauses) = parse_dimacs(&input)?;

    match solve(variable_count, &clauses)? {
        None => println!("UNSAT"),
        Some(model) => {
            println!("SAT");
            print!("v");
            for (index, value) in model.iter().enumerate() {
                let variable = index as i64 + 1;
                print!(" {}", if *value { variable } else { -variable });
            }
            println!(" 0");
        }
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("error: {error}");
        process::exit(2);
    }
}
