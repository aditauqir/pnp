// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
// GNU Affero General Public License v3.0. See the repository LICENSE.

#![forbid(unsafe_code)]

#[path = "coordinate_fixing.rs"]
mod coordinate_fixing;

use coordinate_fixing::sample_subset_from_bits;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cnf {
    pub variables: usize,
    pub clauses: Vec<Vec<i64>>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Pair(pub usize, pub usize);

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HashRow {
    pub pair: Pair,
    pub support: Vec<usize>,
    pub coefficients: Vec<bool>,
    pub constant: bool,
}

pub trait BitSource {
    /// Return the next independent fair bit used by the filter.
    fn bit(&mut self) -> Result<bool, String>;
}

fn below(rng: &mut impl BitSource, bound: usize) -> Result<usize, String> {
    if bound == 0 {
        return Err("cannot sample below zero".into());
    }
    if bound == 1 {
        return Ok(0);
    }
    let width = usize::BITS - (bound - 1).leading_zeros();
    let mut value = 0u128;
    for _ in 0..width {
        value = (value << 1) | u128::from(rng.bit()?);
    }
    Ok((value % bound as u128) as usize)
}

fn bits(rng: &mut impl BitSource, count: usize) -> Result<Vec<bool>, String> {
    (0..count).map(|_| rng.bit()).collect()
}

impl Cnf {
    fn compact(self) -> Result<Self, String> {
        for clause in &self.clauses {
            if clause.len() > 3 {
                return Err("input is not a 3-CNF".into());
            }
            for literal in clause {
                let variable =
                    usize::try_from(literal.unsigned_abs()).map_err(|e| e.to_string())?;
                if *literal == 0 || variable > self.variables {
                    return Err("literal is outside the declared variable range".into());
                }
            }
        }
        let active: BTreeSet<usize> = self
            .clauses
            .iter()
            .flatten()
            .map(|lit| lit.unsigned_abs() as usize)
            .collect();
        let map: BTreeMap<usize, usize> = active
            .iter()
            .enumerate()
            .map(|(new, old)| (*old, new))
            .collect();
        let clauses = self
            .clauses
            .into_iter()
            .map(|clause| {
                clause
                    .into_iter()
                    .map(|lit| {
                        let old = usize::try_from(lit.unsigned_abs()).map_err(|e| e.to_string())?;
                        let new = map
                            .get(&old)
                            .copied()
                            .ok_or_else(|| "literal missing from compaction map".to_owned())?
                            + 1;
                        let new = i64::try_from(new).map_err(|e| e.to_string())?;
                        Ok(if lit > 0 { new } else { -new })
                    })
                    .collect::<Result<Vec<i64>, String>>()
            })
            .collect::<Result<Vec<Vec<i64>>, String>>()?;
        Ok(Self {
            variables: active.len(),
            clauses,
        })
    }

    fn pairs(&self) -> Vec<Pair> {
        let mut seen = BTreeSet::new();
        let mut pairs = Vec::new();
        for clause in &self.clauses {
            let vars: BTreeSet<usize> = clause
                .iter()
                .map(|lit| lit.unsigned_abs() as usize - 1)
                .collect();
            let vars: Vec<_> = vars.into_iter().collect();
            for i in 0..vars.len() {
                for j in i + 1..vars.len() {
                    let pair = Pair(vars[i], vars[j]);
                    if seen.insert(pair) {
                        pairs.push(pair);
                    }
                }
            }
        }
        pairs
    }
}

impl HashRow {
    pub fn keeps(&self, assignment: &[bool]) -> bool {
        let mut value = self.constant;
        for (&variable, &coefficient) in self.support.iter().zip(&self.coefficients) {
            value ^= coefficient && assignment[variable];
        }
        !(value ^ (assignment[self.pair.0] && assignment[self.pair.1]))
    }

    pub fn clauses(
        &self,
        original_variables: usize,
        next_variable: usize,
    ) -> Result<(usize, Vec<Vec<i64>>), String> {
        if next_variable < original_variables
            || self.pair.0 == self.pair.1
            || self.pair.0 >= original_variables
            || self.pair.1 >= original_variables
        {
            return Err("bad mask pair or variable count".into());
        }
        let width = self.support.len();
        if self.coefficients.len() != width || self.support.iter().any(|v| *v >= original_variables)
        {
            return Err("bad row support or coefficients".into());
        }
        let mut out = Vec::new();
        let mut next = next_variable;
        let mut fresh = || -> Result<i64, String> {
            next = next.checked_add(1).ok_or("variable count overflow")?;
            i64::try_from(next).map_err(|e| e.to_string())
        };

        let left = i64::try_from(self.pair.0 + 1).map_err(|e| e.to_string())?;
        let right = i64::try_from(self.pair.1 + 1).map_err(|e| e.to_string())?;
        let product = fresh()?;
        out.push(vec![-left, -right, product]);
        out.push(vec![left, -product]);
        out.push(vec![right, -product]);

        let mut terms = vec![product];
        for (&variable, &coefficient) in self.support.iter().zip(&self.coefficients) {
            if coefficient {
                terms.push(i64::try_from(variable + 1).map_err(|e| e.to_string())?);
            }
        }
        let mut parity = terms[0];
        for &term in terms.iter().skip(1) {
            let output = fresh()?;
            out.push(vec![parity, term, -output]);
            out.push(vec![-parity, -term, -output]);
            out.push(vec![parity, -term, output]);
            out.push(vec![-parity, term, output]);
            parity = output;
        }
        out.push(vec![if self.constant { parity } else { -parity }]);
        Ok((next, out))
    }
}

fn ceil_log2(value: usize) -> usize {
    if value <= 1 {
        0
    } else {
        (usize::BITS - (value - 1).leading_zeros()) as usize
    }
}

fn ceil_sqrt(value: usize) -> usize {
    let mut root = 1usize;
    while root < value / root || root * root < value {
        root += 1;
    }
    root
}

fn filter_parameters(n: usize, rng: &mut impl BitSource) -> Result<(usize, usize, usize), String> {
    let ell = ceil_log2(n);
    let t = 8usize.max(ceil_sqrt(ell));
    let twice_t = t.checked_mul(2).ok_or("parameter overflow")?;
    let draws = 4usize
        .checked_mul(t)
        .and_then(|v| v.checked_mul(ceil_log2(twice_t)))
        .ok_or("support draw count overflow")?;
    let z = 1 + below(rng, n)?;
    let numerator = 4usize
        .checked_mul(z)
        .and_then(|v| v.checked_add(t - 1))
        .ok_or("row count overflow")?;
    let extra = numerator / t;
    let rows = z
        .checked_add(extra)
        .and_then(|v| v.checked_add(2))
        .ok_or("row count overflow")?;
    Ok((t, draws, rows))
}

/// Build one randomized row-mask filter output for a nontrivial 3-CNF.
///
/// This constructs the filtered formula. It does not decide that formula.
pub fn generate_filter(cnf: &Cnf, rng: &mut impl BitSource) -> Result<Cnf, String> {
    let cnf = cnf.clone().compact()?;
    let n = cnf.variables;
    if n < 4 {
        return Err("small input is handled by the direct base case".into());
    }
    let pairs = cnf.pairs();
    if pairs.len() < 2 {
        return Err("input reduces to 1-SAT or 2-SAT; use the direct route".into());
    }

    let (t, draws, row_count) = filter_parameters(n, rng)?;
    let other_count = n - 2;
    let mut rows = Vec::with_capacity(row_count);
    for _ in 0..row_count {
        let pair = pairs[below(rng, pairs.len())?];
        let other: Vec<usize> = (0..n).filter(|v| *v != pair.0 && *v != pair.1).collect();
        let mut support = BTreeSet::from([pair.0, pair.1]);
        if draws >= other_count {
            support.extend(other.iter().copied());
        } else {
            for _ in 0..draws {
                support.insert(other[below(rng, other_count)?]);
            }
        }
        let support: Vec<_> = support.into_iter().collect();
        let coefficients = bits(rng, support.len())?;
        rows.push(HashRow {
            pair,
            support,
            coefficients,
            constant: rng.bit()?,
        });
    }

    let d_max = 2usize
        .checked_mul(n / t)
        .ok_or("coordinate bound overflow")?;
    let d = below(
        rng,
        d_max.checked_add(1).ok_or("coordinate bound overflow")?,
    )?;
    let rank_bits = bits(rng, n)?;
    let (_, subset) =
        sample_subset_from_bits(n, d, &rank_bits).ok_or("could not unrank coordinate subset")?;
    let fixed_values = bits(rng, d)?;

    let mut clauses = cnf.clauses;
    let mut variables = n;
    for row in &rows {
        let (next, row_clauses) = row.clauses(n, variables)?;
        variables = next;
        clauses.extend(row_clauses);
    }
    for (&variable, &value) in subset.iter().zip(&fixed_values) {
        let literal = (variable + 1) as i64;
        clauses.push(vec![if value { literal } else { -literal }]);
    }
    Ok(Cnf { variables, clauses })
}
