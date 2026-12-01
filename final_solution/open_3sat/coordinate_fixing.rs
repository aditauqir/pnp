// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
// GNU Affero General Public License v3.0. See the repository LICENSE.

//! Exact combinatorial sampling for the last coordinate-fixing step.
//!
//! The isolation argument picks a rank below C(n, d), then turns it into a
//! d-element subset. The rank needs up to n bits, so machine integers are not
//! enough for general n. This file uses a small unsigned big integer and does
//! not use unsafe code or an external crate.

use std::cmp::Ordering;

const BASE: u64 = 1u64 << 32;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigNat {
    limbs: Vec<u32>,
}

impl BigNat {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    #[allow(dead_code)] // used by the external arithmetic check harness
    pub fn from_usize(value: usize) -> Self {
        let value = value as u128;
        let low = value as u32;
        let high = (value >> 32) as u32;
        let mut limbs = vec![low];
        if high != 0 {
            limbs.push(high);
        }
        Self { limbs }
    }

    #[allow(dead_code)] // used by the external arithmetic check harness
    pub fn to_usize(&self) -> Option<usize> {
        if self.limbs.len() > 2 {
            return None;
        }
        let low = u64::from(*self.limbs.first().unwrap_or(&0));
        let high = u64::from(*self.limbs.get(1).unwrap_or(&0));
        usize::try_from(low | (high << 32)).ok()
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn mul_small(&mut self, factor: u64) {
        if factor == 0 || self.limbs.is_empty() {
            self.limbs.clear();
            return;
        }
        let mut carry = 0u128;
        for limb in &mut self.limbs {
            let value = u128::from(*limb) * u128::from(factor) + carry;
            *limb = value as u32;
            carry = value >> 32;
        }
        while carry != 0 {
            self.limbs.push(carry as u32);
            carry >>= 32;
        }
    }

    fn div_small(&mut self, divisor: u64) -> u64 {
        assert_ne!(divisor, 0);
        let mut remainder = 0u128;
        for limb in self.limbs.iter_mut().rev() {
            let value = (remainder << 32) | u128::from(*limb);
            *limb = (value / u128::from(divisor)) as u32;
            remainder = value % u128::from(divisor);
        }
        self.normalize();
        remainder as u64
    }

    fn double_add_bit(&mut self, bit: bool) {
        let mut carry = u64::from(bit);
        for limb in &mut self.limbs {
            let value = u64::from(*limb) * 2 + carry;
            *limb = value as u32;
            carry = value >> 32;
        }
        if carry != 0 {
            self.limbs.push(carry as u32);
        }
        if self.limbs.is_empty() && bit {
            self.limbs.push(1);
        }
    }

    fn sub_assign(&mut self, other: &Self) {
        assert!((&*self).cmp(other) != Ordering::Less);
        let mut borrow = 0u64;
        for index in 0..self.limbs.len() {
            let lhs = u64::from(self.limbs[index]);
            let rhs = u64::from(*other.limbs.get(index).unwrap_or(&0)) + borrow;
            if lhs >= rhs {
                self.limbs[index] = (lhs - rhs) as u32;
                borrow = 0;
            } else {
                self.limbs[index] = (lhs + BASE - rhs) as u32;
                borrow = 1;
            }
        }
        assert_eq!(borrow, 0);
        self.normalize();
    }
}

impl Ord for BigNat {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            Ordering::Equal => self.limbs.iter().rev().cmp(other.limbs.iter().rev()),
            order => order,
        }
    }
}

impl PartialOrd for BigNat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Return C(n, k) exactly. The result can be larger than any machine word.
pub fn binomial(n: usize, k: usize) -> Option<BigNat> {
    if k > n {
        return None;
    }
    let k = k.min(n - k);
    let mut value = BigNat::one();
    for i in 1..=k {
        let factor = u64::try_from(n - k + i).ok()?;
        let divisor = u64::try_from(i).ok()?;
        value.mul_small(factor);
        assert_eq!(value.div_small(divisor), 0);
    }
    Some(value)
}

/// Reduce a big-endian bit stream modulo a positive integer.
///
/// If the caller supplies n independent fair bits and modulus <= 2^n, every
/// residue has probability at least 1/(2*modulus). The caller owns that random
/// bit source; this function only does the exact arithmetic.
pub fn rank_from_bits(bits: &[bool], modulus: &BigNat) -> Option<BigNat> {
    if modulus == &BigNat::zero() {
        return None;
    }
    let mut remainder = BigNat::zero();
    for &bit in bits {
        remainder.double_add_bit(bit);
        if remainder >= *modulus {
            remainder.sub_assign(modulus);
        }
    }
    Some(remainder)
}

/// Turn rank in [0, C(n,k)) into its lexicographically ranked subset.
pub fn unrank_subset(n: usize, k: usize, rank: &BigNat) -> Option<Vec<usize>> {
    let total = binomial(n, k)?;
    if rank >= &total {
        return None;
    }

    let mut remaining_rank = rank.clone();
    let mut subset = Vec::with_capacity(k);
    let mut next = 0usize;

    for position in 0..k {
        let left = k - position - 1;
        let last = n.checked_sub(left)?;
        let mut selected = None;
        for candidate in next..last {
            let block = binomial(n - candidate - 1, left)?;
            if remaining_rank < block {
                selected = Some(candidate);
                break;
            }
            remaining_rank.sub_assign(&block);
        }
        let value = selected?;
        subset.push(value);
        next = value + 1;
    }
    Some(subset)
}

/// Sample a subset rank from exactly n caller-supplied fair bits.
pub fn sample_subset_from_bits(n: usize, k: usize, bits: &[bool]) -> Option<(BigNat, Vec<usize>)> {
    if bits.len() != n {
        return None;
    }
    let count = binomial(n, k)?;
    let rank = rank_from_bits(bits, &count)?;
    let subset = unrank_subset(n, k, &rank)?;
    Some((rank, subset))
}
