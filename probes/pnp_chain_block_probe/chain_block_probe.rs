// SPDX-License-Identifier: AGPL-3.0-only
//
// This program is licensed under the GNU Affero General Public License,
// version 3 only. The license text is in the pnp repository's LICENSE file.
// It probes a restricted chain-block counting route, not a general SAT solver.

use std::fmt::Write;

#[derive(Clone, Copy, Debug)]
struct Literal {
    variable: usize,
    positive: bool,
}

type Clause = Vec<Literal>;

#[derive(Clone)]
struct BigNat(Vec<u32>); // little-endian base 2^32

impl BigNat {
    fn zero() -> Self {
        Self(vec![])
    }

    fn one() -> Self {
        Self(vec![1])
    }

    fn from_u128(mut value: u128) -> Self {
        let mut limbs = Vec::new();
        while value != 0 {
            limbs.push(value as u32);
            value >>= 32;
        }
        Self(limbs)
    }

    fn normalize(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn add_assign(&mut self, other: &Self) {
        let length = self.0.len().max(other.0.len());
        self.0.resize(length, 0);
        let mut carry = 0_u64;
        for i in 0..length {
            let left = self.0[i] as u64;
            let right = other.0.get(i).copied().unwrap_or(0) as u64;
            let sum = left + right + carry;
            self.0[i] = sum as u32;
            carry = sum >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    fn multiplied(&self, other: &Self) -> Self {
        if self.0.is_empty() || other.0.is_empty() {
            return Self::zero();
        }
        let mut result = vec![0_u32; self.0.len() + other.0.len() + 1];
        for (i, &left) in self.0.iter().enumerate() {
            let mut carry = 0_u64;
            for (j, &right) in other.0.iter().enumerate() {
                let index = i + j;
                let value = result[index] as u64 + left as u64 * right as u64 + carry;
                result[index] = value as u32;
                carry = value >> 32;
            }
            let mut index = i + other.0.len();
            while carry != 0 {
                let value = result[index] as u64 + carry;
                result[index] = value as u32;
                carry = value >> 32;
                index += 1;
            }
        }
        let mut answer = Self(result);
        answer.normalize();
        answer
    }

    fn pow(mut base: Self, mut exponent: usize) -> Self {
        let mut result = Self::one();
        while exponent != 0 {
            if exponent & 1 == 1 {
                result = result.multiplied(&base);
            }
            exponent >>= 1;
            if exponent != 0 {
                base = base.multiplied(&base);
            }
        }
        result
    }

    fn bit_length(&self) -> usize {
        match self.0.last() {
            None => 0,
            Some(&high) => (self.0.len() - 1) * 32 + (32 - high.leading_zeros() as usize),
        }
    }

    fn hex(&self) -> String {
        let Some((&high, rest)) = self.0.split_last() else {
            return "0".to_owned();
        };
        let mut output = format!("{high:x}");
        for limb in rest.iter().rev() {
            write!(output, "{limb:08x}").unwrap();
        }
        output
    }

    fn modulo(&self, modulus: u64) -> u64 {
        let mut value = 0_u128;
        for &limb in self.0.iter().rev() {
            value = (value * (1_u128 << 32) + limb as u128) % modulus as u128;
        }
        value as u64
    }
}

fn binomial_2(n: usize) -> u128 {
    (n as u128) * (n.saturating_sub(1) as u128) / 2
}

fn pow_mod(mut base: u128, mut exponent: usize, modulus: u128) -> u128 {
    let mut result = 1_u128;
    base %= modulus;
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = result * base % modulus;
        }
        base = base * base % modulus;
        exponent >>= 1;
    }
    result
}

fn symmetric_formula_mod(core_size: usize, g0: u128, g1: u128, modulus: u128) -> u128 {
    let g0 = g0 % modulus;
    let g1 = g1 % modulus;
    let term0 = pow_mod(g0, core_size, modulus);
    let term1 = (core_size as u128) * g1 % modulus * pow_mod(g0, core_size - 1, modulus) % modulus;
    let term2 = binomial_2(core_size) % modulus * g1 % modulus * g1 % modulus
        * pow_mod(g0, core_size - 2, modulus)
        % modulus;
    (term0 + term1 + term2) % modulus
}

fn chain_count_dp(core_value: bool, length: usize) -> u128 {
    assert!(length >= 1);

    // After each clause retain only p_i, the one variable shared with the
    // next clause. C_0 = !core | p_0 | q_0.
    let mut current = [0_u128; 2];
    for p0 in 0..2 {
        for q0 in 0..2 {
            if !core_value || p0 == 1 || q0 == 1 {
                current[p0] += 1;
            }
        }
    }

    // C_t = !p_(t-1) | p_t | q_t. Sum out q_t and forget p_(t-1).
    for _t in 1..length {
        let mut next = [0_u128; 2];
        for previous_p in 0..2 {
            for new_p in 0..2 {
                for new_q in 0..2 {
                    if previous_p == 0 || new_p == 1 || new_q == 1 {
                        next[new_p] += current[previous_p];
                    }
                }
            }
        }
        current = next;
    }
    IntoIterator::into_iter(current).sum()
}

fn center_clauses(core_size: usize) -> Vec<Clause> {
    let mut clauses = Vec::new();
    for a in 0..core_size {
        for b in a + 1..core_size {
            for c in b + 1..core_size {
                // The center is the complete all-negative 3-CNF: at most two
                // core variables may be true.
                clauses.push(vec![
                    Literal {
                        variable: a,
                        positive: false,
                    },
                    Literal {
                        variable: b,
                        positive: false,
                    },
                    Literal {
                        variable: c,
                        positive: false,
                    },
                ]);
            }
        }
    }
    clauses
}

fn build_formula(chain_lengths: &[usize]) -> (usize, Vec<Clause>) {
    let core_size = chain_lengths.len();
    assert!(core_size >= 3 && chain_lengths.iter().all(|&length| length >= 1));
    let mut clauses = center_clauses(core_size);
    let mut next_variable = core_size;

    for (chain, &chain_length) in chain_lengths.iter().enumerate() {
        let base = next_variable;
        next_variable += 2 * chain_length;
        let p = |i: usize| base + i;
        let q = |i: usize| base + chain_length + i;

        // First chain clause touches only its corresponding core variable.
        clauses.push(vec![
            Literal {
                variable: chain,
                positive: false,
            },
            Literal {
                variable: p(0),
                positive: true,
            },
            Literal {
                variable: q(0),
                positive: true,
            },
        ]);
        for i in 1..chain_length {
            clauses.push(vec![
                Literal {
                    variable: p(i - 1),
                    positive: false,
                },
                Literal {
                    variable: p(i),
                    positive: true,
                },
                Literal {
                    variable: q(i),
                    positive: true,
                },
            ]);
        }
    }
    (next_variable, clauses)
}

fn formula_multiset(clauses: &[Clause]) -> std::collections::BTreeMap<Vec<(usize, bool)>, usize> {
    let mut multiset = std::collections::BTreeMap::new();
    for clause in clauses {
        let mut normalized: Vec<(usize, bool)> = clause
            .iter()
            .map(|literal| (literal.variable, literal.positive))
            .collect();
        normalized.sort_unstable();
        *multiset.entry(normalized).or_insert(0) += 1;
    }
    multiset
}

fn preserves_formula(clauses: &[Clause], permutation: &[usize]) -> bool {
    let mut transformed = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let mut mapped: Vec<(usize, bool)> = clause
            .iter()
            .map(|literal| (permutation[literal.variable], literal.positive))
            .collect();
        mapped.sort_unstable();
        transformed.push(mapped);
    }
    let mut multiset = std::collections::BTreeMap::new();
    for clause in transformed {
        *multiset.entry(clause).or_insert(0) += 1;
    }
    multiset == formula_multiset(clauses)
}

fn check_synchronized_swap(core_size: usize, chain_length: usize, clauses: &[Clause]) {
    let variable_count = core_size * (1 + 2 * chain_length);
    let mut pure_core = (0..variable_count).collect::<Vec<_>>();
    pure_core.swap(0, 1);

    let mut synchronized = (0..variable_count).collect::<Vec<_>>();
    synchronized.swap(0, 1);
    for i in 0..chain_length {
        let chain0 = core_size + i;
        let chain1 = core_size + 2 * chain_length + i;
        synchronized.swap(chain0, chain1);
        let q0 = core_size + chain_length + i;
        let q1 = core_size + 3 * chain_length + i;
        synchronized.swap(q0, q1);
    }
    assert!(!preserves_formula(clauses, &pure_core));
    assert!(preserves_formula(clauses, &synchronized));
}

fn core_formula_satisfied(assignment: u64) -> bool {
    assignment.count_ones() <= 2
}

fn weighted_core_enumeration(g0: &[u128], g1: &[u128]) -> u128 {
    let core_size = g0.len();
    assert_eq!(g1.len(), core_size);
    let mut total = 0_u128;
    for assignment in 0..(1_u64 << core_size) {
        if !core_formula_satisfied(assignment) {
            continue;
        }
        let mut ways = 1_u128;
        for core_variable in 0..core_size {
            let factor = if (assignment >> core_variable) & 1 == 1 {
                g1[core_variable]
            } else {
                g0[core_variable]
            };
            ways = ways.checked_mul(factor).expect("small check overflow");
        }
        total = total.checked_add(ways).expect("small check overflow");
    }
    total
}

fn weighted_sparse_core_dp(g0: &[u128], g1: &[u128]) -> BigNat {
    assert_eq!(g1.len(), g0.len());
    // Center clauses allow only Hamming weights 0, 1, or 2.
    let mut dp = [BigNat::one(), BigNat::zero(), BigNat::zero()];
    for (&zero_weight, &one_weight) in g0.iter().zip(g1) {
        let mut next = [BigNat::zero(), BigNat::zero(), BigNat::zero()];
        next[0] = dp[0].multiplied(&BigNat::from_u128(zero_weight));
        next[1] = dp[1].multiplied(&BigNat::from_u128(zero_weight));
        next[1].add_assign(&dp[0].multiplied(&BigNat::from_u128(one_weight)));
        next[2] = dp[2].multiplied(&BigNat::from_u128(zero_weight));
        next[2].add_assign(&dp[1].multiplied(&BigNat::from_u128(one_weight)));
        dp = next;
    }
    let mut total = dp[0].clone();
    total.add_assign(&dp[1]);
    total.add_assign(&dp[2]);
    total
}

fn weighted_sparse_core_mod(g0: &[u128], g1: &[u128], modulus: u64) -> u64 {
    let mut dp = [1_u128, 0, 0];
    for (&zero_weight, &one_weight) in g0.iter().zip(g1) {
        let zero_weight = zero_weight % modulus as u128;
        let one_weight = one_weight % modulus as u128;
        let next = [
            dp[0] * zero_weight % modulus as u128,
            (dp[1] * zero_weight + dp[0] * one_weight) % modulus as u128,
            (dp[2] * zero_weight + dp[1] * one_weight) % modulus as u128,
        ];
        dp = next;
    }
    ((dp[0] + dp[1] + dp[2]) % modulus as u128) as u64
}

fn symmetric_weight_formula(core_size: usize, g0: u128, g1: u128) -> BigNat {
    // S_b has exactly three orbit classes satisfying the center: weights 0,1,2.
    let term0 = BigNat::pow(BigNat::from_u128(g0), core_size);
    let term1 = BigNat::from_u128(core_size as u128)
        .multiplied(&BigNat::from_u128(g1))
        .multiplied(&BigNat::pow(BigNat::from_u128(g0), core_size - 1));
    let term2 = BigNat::from_u128(binomial_2(core_size))
        .multiplied(&BigNat::pow(BigNat::from_u128(g1), 2))
        .multiplied(&BigNat::pow(BigNat::from_u128(g0), core_size - 2));
    let mut total = term0;
    total.add_assign(&term1);
    total.add_assign(&term2);
    total
}

fn clause_satisfied(clause: &Clause, assignment: u64) -> bool {
    clause
        .iter()
        .any(|literal| (((assignment >> literal.variable) & 1) == 1) == literal.positive)
}

fn brute_count(variable_count: usize, clauses: &[Clause]) -> u128 {
    assert!(variable_count < 63);
    (0..(1_u64 << variable_count))
        .filter(|&assignment| {
            clauses
                .iter()
                .all(|clause| clause_satisfied(clause, assignment))
        })
        .count() as u128
}

fn main() {
    for (core_size, chain_length) in [(3, 1), (3, 3), (4, 2), (6, 1)] {
        let lengths = vec![chain_length; core_size];
        let (variable_count, clauses) = build_formula(&lengths);
        let g0 = chain_count_dp(false, chain_length);
        let g1 = chain_count_dp(true, chain_length);
        let weights0 = vec![g0; core_size];
        let weights1 = vec![g1; core_size];
        let weighted = weighted_core_enumeration(&weights0, &weights1);
        let orbit = symmetric_weight_formula(core_size, g0, g1);
        let brute = brute_count(variable_count, &clauses);
        assert_eq!(weighted, brute);
        assert_eq!(orbit.hex(), BigNat::from_u128(brute).hex());
        println!(
            "small check: core={core_size}, chain_len={chain_length}, vars={variable_count}, clauses={}, g0={g0}, g1={g1}, #SAT={brute}",
            clauses.len()
        );
    }

    let different_lengths = [1, 2, 3];
    let (variable_count, clauses) = build_formula(&different_lengths);
    let weights0: Vec<u128> = different_lengths
        .iter()
        .map(|&length| chain_count_dp(false, length))
        .collect();
    let weights1: Vec<u128> = different_lengths
        .iter()
        .map(|&length| chain_count_dp(true, length))
        .collect();
    let weighted = weighted_core_enumeration(&weights0, &weights1);
    let brute = brute_count(variable_count, &clauses);
    assert_eq!(weighted, brute);
    println!(
        "asymmetric small check: core=3, chain_lengths={different_lengths:?}, vars={variable_count}, #SAT={brute}"
    );

    let (core_size, chain_length) = (40, 20);
    let lengths = vec![chain_length; core_size];
    let (variable_count, clauses) = build_formula(&lengths);
    check_synchronized_swap(core_size, chain_length, &clauses);
    let g0 = chain_count_dp(false, chain_length);
    let g1 = chain_count_dp(true, chain_length);
    let count = symmetric_weight_formula(core_size, g0, g1);
    for modulus in [1_000_000_007_u64, 1_000_000_009, 998_244_353] {
        assert_eq!(
            count.modulo(modulus),
            symmetric_formula_mod(core_size, g0, g1, modulus as u128) as u64
        );
    }
    let treewidth = core_size - 1; // core clique lower bound; attached paths add no larger bag.
    println!(
        "large symmetric block: vars={variable_count}, clauses={}, core={core_size}, chain_len={chain_length}, treewidth={treewidth}, g0={g0}, g1={g1}, #SAT_bits={}, #SAT_hex={}",
        clauses.len(),
        count.bit_length(),
        count.hex()
    );

    let lengths: Vec<usize> = (1..=40).collect();
    let (variable_count, clauses) = build_formula(&lengths);
    let mut pure_core_swap: Vec<usize> = (0..variable_count).collect();
    pure_core_swap.swap(0, 1);
    assert!(!preserves_formula(&clauses, &pure_core_swap));
    let weights0: Vec<u128> = lengths
        .iter()
        .map(|&length| chain_count_dp(false, length))
        .collect();
    let weights1: Vec<u128> = lengths
        .iter()
        .map(|&length| chain_count_dp(true, length))
        .collect();
    let count = weighted_sparse_core_dp(&weights0, &weights1);
    for modulus in [1_000_000_007_u64, 1_000_000_009, 998_244_353] {
        assert_eq!(
            count.modulo(modulus),
            weighted_sparse_core_mod(&weights0, &weights1, modulus)
        );
    }
    let treewidth = 39;
    println!(
        "asymmetric sparse-core block: vars={variable_count}, clauses={}, core=40, unique_chain_lengths={}..{}, treewidth={treewidth}, #SAT_bits={}, residues=[{},{},{}]",
        clauses.len(),
        lengths.iter().min().unwrap(),
        lengths.iter().max().unwrap(),
        count.bit_length(),
        count.modulo(1_000_000_007),
        count.modulo(1_000_000_009),
        count.modulo(998_244_353)
    );
}
