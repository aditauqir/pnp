// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
//
// Build a 3-CNF with clauses of at most three literals for N = p*q using a shift-add multiplier.
// Fixed prime pairs make the 4/16/32/64-bit benchmark ladder repeatable.
// p < q removes the factor-order duplicate on each balanced semiprime.
#![forbid(unsafe_code)]

use std::env;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::PathBuf;

type Lit = i64;

#[derive(Clone, Copy)]
enum GateKind {
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy)]
struct Gate {
    kind: GateKind,
    left: Lit,
    right: Lit,
    output: Lit,
}

#[derive(Default)]
struct Encoder {
    variable_count: usize,
    clauses: Vec<Vec<Lit>>,
    gates: Vec<Gate>,
    truth: Lit,
}

impl Encoder {
    fn new() -> Self {
        let mut encoder = Self::default();
        encoder.truth = encoder.new_var();
        encoder.add_clause(vec![encoder.truth]);
        encoder
    }

    fn new_var(&mut self) -> Lit {
        self.variable_count += 1;
        Lit::try_from(self.variable_count).expect("DIMACS variable id fits i64")
    }

    fn false_lit(&self) -> Lit {
        -self.truth
    }

    fn add_clause(&mut self, clause: Vec<Lit>) {
        assert!(!clause.is_empty());
        assert!(clause.iter().all(|&literal| literal != 0));
        assert!(clause
            .iter()
            .all(|&literal| usize::try_from(literal.unsigned_abs()).unwrap() <= self.variable_count));
        assert!(clause.len() <= 3, "generated clause is wider than 3-CNF");
        self.clauses.push(clause);
    }

    fn and(&mut self, left: Lit, right: Lit) -> Lit {
        let output = self.new_var();
        self.gates.push(Gate {
            kind: GateKind::And,
            left,
            right,
            output,
        });
        self.add_clause(vec![-left, -right, output]);
        self.add_clause(vec![left, -output]);
        self.add_clause(vec![right, -output]);
        output
    }

    fn or(&mut self, left: Lit, right: Lit) -> Lit {
        let output = self.new_var();
        self.gates.push(Gate {
            kind: GateKind::Or,
            left,
            right,
            output,
        });
        self.add_clause(vec![left, right, -output]);
        self.add_clause(vec![-left, output]);
        self.add_clause(vec![-right, output]);
        output
    }

    fn xor(&mut self, left: Lit, right: Lit) -> Lit {
        let output = self.new_var();
        self.gates.push(Gate {
            kind: GateKind::Xor,
            left,
            right,
            output,
        });
        self.add_clause(vec![-left, -right, -output]);
        self.add_clause(vec![-left, right, output]);
        self.add_clause(vec![left, -right, output]);
        self.add_clause(vec![left, right, -output]);
        output
    }

    fn full_adder(&mut self, left: Lit, right: Lit, carry_in: Lit) -> (Lit, Lit) {
        let pair_xor = self.xor(left, right);
        let sum = self.xor(pair_xor, carry_in);
        let both_inputs = self.and(left, right);
        let xor_and_carry = self.and(pair_xor, carry_in);
        let carry_out = self.or(both_inputs, xor_and_carry);
        (sum, carry_out)
    }

    fn assert_any(&mut self, literals: &[Lit]) {
        assert!(!literals.is_empty());
        let mut output = literals[0];
        for &literal in &literals[1..] {
            output = self.or(output, literal);
        }
        self.add_clause(vec![output]);
    }

    fn less_than(&mut self, left: &[Lit], right: &[Lit]) -> Lit {
        assert_eq!(left.len(), right.len());
        let mut less = self.false_lit();
        // Low bits are processed first; each more significant bit overrides
        // the comparison unless the two bits are equal.
        for (&left_bit, &right_bit) in left.iter().zip(right) {
            let different = self.xor(left_bit, right_bit);
            let left_zero_right_one = self.and(-left_bit, right_bit);
            let keep_lower_result = self.and(-different, less);
            less = self.or(left_zero_right_one, keep_lower_result);
        }
        less
    }

    fn encode_product(
        bits: usize,
        p: u64,
        q: u64,
        output: &mut impl Write,
    ) -> std::io::Result<(usize, usize, Vec<bool>)> {
        let mut encoder = Self::new();
        let p_bits: Vec<Lit> = (0..bits).map(|_| encoder.new_var()).collect();
        let q_bits: Vec<Lit> = (0..bits).map(|_| encoder.new_var()).collect();

        // These clauses say each factor is at least two.
        encoder.assert_any(&p_bits[1..]);
        encoder.assert_any(&q_bits[1..]);

        // Keep one order of the factor pair so a semiprime has one witness.
        let ordered = encoder.less_than(&p_bits, &q_bits);
        encoder.add_clause(vec![ordered]);

        let false_lit = encoder.false_lit();
        let mut rows = Vec::with_capacity(bits);
        for (shift, &q_bit) in q_bits.iter().enumerate() {
            let mut row = vec![false_lit; 2 * bits];
            for (column, &p_bit) in p_bits.iter().enumerate() {
                row[shift + column] = encoder.and(p_bit, q_bit);
            }
            rows.push(row);
        }

        let mut product = rows[0].clone();
        for row in rows.iter().skip(1) {
            let mut next_product = Vec::with_capacity(2 * bits);
            let mut carry = false_lit;
            for (&left, &right) in product.iter().zip(row) {
                let (sum, next_carry) = encoder.full_adder(left, right, carry);
                next_product.push(sum);
                carry = next_carry;
            }
            // p*q is strictly less than 2^(2b), so this carry must be false.
            encoder.add_clause(vec![-carry]);
            product = next_product;
        }

        let number = u128::from(p) * u128::from(q);
        for (bit, literal) in product.into_iter().enumerate() {
            encoder.add_clause(vec![if (number >> bit) & 1 == 1 {
                literal
            } else {
                -literal
            }]);
        }

        let variables = encoder.variable_count;
        let clause_count = encoder.clauses.len();
        writeln!(output, "p cnf {variables} {clause_count}")?;
        for clause in &encoder.clauses {
            for literal in clause {
                write!(output, "{literal} ")?;
            }
            writeln!(output, "0")?;
        }

        // Build the planted extension only as an encoding check. It is not
        // read by the SAT solver; all gate outputs are functionally forced.
        let mut model = vec![false; variables + 1];
        model[encoder.truth as usize] = true;
        for (bit, &literal) in p_bits.iter().enumerate() {
            model[literal as usize] = (p >> bit) & 1 == 1;
        }
        for (bit, &literal) in q_bits.iter().enumerate() {
            model[literal as usize] = (q >> bit) & 1 == 1;
        }
        for gate in &encoder.gates {
            let left = Self::literal_value(gate.left, &model);
            let right = Self::literal_value(gate.right, &model);
            let result = match gate.kind {
                GateKind::And => left && right,
                GateKind::Or => left || right,
                GateKind::Xor => left ^ right,
            };
            model[gate.output as usize] = result;
        }
        assert!(encoder.clauses.iter().all(|clause| clause
            .iter()
            .any(|&literal| Self::literal_value(literal, &model))));
        Ok((variables, clause_count, model))
    }

    fn literal_value(literal: Lit, assignment: &[bool]) -> bool {
        let value = assignment[literal.unsigned_abs() as usize];
        value == (literal > 0)
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let arguments: Vec<String> = env::args().collect();
    if arguments.len() != 3 {
        return Err("usage: rsa_factor_cnf <factor-bits> <output.cnf>".into());
    }
    let bits: usize = arguments[1].parse()?;
    let (p, q) = match bits {
        4 => (11, 13),
        16 => (32_771, 32_779),
        32 => (2_147_483_659, 2_147_483_693),
        64 => (9_223_372_036_854_775_837, 9_223_372_036_854_775_907),
        _ => return Err("factor bit width must be 4, 16, 32, or 64".into()),
    };
    let output_path = PathBuf::from(&arguments[2]);

    assert_ne!(p, q);
    assert!(p < q);
    let number = u128::from(p) * u128::from(q);

    let output_file = File::create(&output_path)?;
    let mut writer = BufWriter::new(output_file);
    let (variables, clauses, planted_model) = Encoder::encode_product(bits, p, q, &mut writer)?;
    writer.flush()?;

    let mut metadata_path = output_path.as_os_str().to_os_string();
    metadata_path.push(".meta");
    let mut metadata = BufWriter::new(File::create(PathBuf::from(metadata_path))?);
    writeln!(metadata, "bits={bits}")?;
    writeln!(metadata, "p={p}")?;
    writeln!(metadata, "q={q}")?;
    writeln!(metadata, "N={number}")?;
    writeln!(metadata, "ordered_witness=true")?;
    metadata.flush()?;

    let mut model_path = output_path.as_os_str().to_os_string();
    model_path.push(".model");
    let mut model_file = BufWriter::new(File::create(PathBuf::from(model_path))?);
    write!(model_file, "v")?;
    for variable in 1..=variables {
        let literal = if planted_model[variable] {
            variable as i64
        } else {
            -(variable as i64)
        };
        write!(model_file, " {literal}")?;
    }
    writeln!(model_file, " 0")?;
    model_file.flush()?;

    eprintln!(
        "b={bits} p={p} q={q} N={number} clauses={clauses} variables={variables} output={}",
        output_path.display()
    );
    Ok(())
}
