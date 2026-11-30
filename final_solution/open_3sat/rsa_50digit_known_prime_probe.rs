// SPDX-License-Identifier: AGPL-3.0-only
// Copyright (C) 2026 Adi (Noor Tauqir)
//
// Trial division using every known prime through 10,000. One semiprime has
// a planted small factor and is found. A balanced 50-digit semiprime is not.
// The factors were screened with `openssl prime -checks 64`; this file does
// not claim a formal primality certificate for the large factors.
#![forbid(unsafe_code)]

const EASY_P: &str = "9973";
const EASY_Q: &str = "8758655229394400098537223077203283479986149777";
const BALANCED_P: &str = "7742593561498641194136629";
const BALANCED_Q: &str = "8985575342160223790208661";
const PRIME_LIMIT: usize = 10_000;

fn multiply_decimal(left: &str, right: &str) -> String {
    assert!(!left.is_empty() && !right.is_empty());
    assert!(left.bytes().all(|byte| byte.is_ascii_digit()));
    assert!(right.bytes().all(|byte| byte.is_ascii_digit()));
    let mut digits = vec![0_u32; left.len() + right.len()];
    for (left_index, left_digit) in left.bytes().rev().enumerate() {
        for (right_index, right_digit) in right.bytes().rev().enumerate() {
            digits[left_index + right_index] +=
                u32::from(left_digit - b'0') * u32::from(right_digit - b'0');
        }
    }
    for index in 0..digits.len() - 1 {
        let carry = digits[index] / 10;
        digits[index] %= 10;
        digits[index + 1] += carry;
    }
    while digits.len() > 1 && digits.last() == Some(&0) {
        digits.pop();
    }
    digits
        .iter()
        .rev()
        .map(|&digit| char::from_digit(digit, 10).expect("decimal digit"))
        .collect()
}

fn primes_through(limit: usize) -> Vec<u32> {
    if limit < 2 {
        return Vec::new();
    }
    let mut composite = vec![false; limit + 1];
    let mut primes = Vec::new();
    for candidate in 2..=limit {
        if composite[candidate] {
            continue;
        }
        primes.push(candidate as u32);
        if candidate <= limit / candidate {
            for multiple in (candidate * candidate..=limit).step_by(candidate) {
                composite[multiple] = true;
            }
        }
    }
    primes
}

fn decimal_remainder(number: &str, divisor: u32) -> u32 {
    let mut remainder = 0_u64;
    let divisor = u64::from(divisor);
    for digit in number.bytes() {
        remainder = (remainder * 10 + u64::from(digit - b'0')) % divisor;
    }
    remainder as u32
}

fn decimal_quotient(number: &str, divisor: u32) -> (String, u32) {
    let divisor = u64::from(divisor);
    let mut remainder = 0_u64;
    let mut quotient = String::with_capacity(number.len());
    for digit in number.bytes() {
        remainder = remainder * 10 + u64::from(digit - b'0');
        let quotient_digit = remainder / divisor;
        remainder %= divisor;
        quotient.push(char::from_digit(quotient_digit as u32, 10).expect("decimal digit"));
    }
    let trimmed = quotient.trim_start_matches('0');
    (
        if trimmed.is_empty() { "0" } else { trimmed }.to_string(),
        remainder as u32,
    )
}

fn trial_factor(number: &str, known_primes: &[u32]) -> Option<u32> {
    known_primes
        .iter()
        .copied()
        .find(|&prime| decimal_remainder(number, prime) == 0)
}

fn check_case(label: &str, p: &str, q: &str, primes: &[u32], expect_hit: bool) {
    let number = multiply_decimal(p, q);
    assert_eq!(number.len(), 50, "{label} must be exactly 50 digits");
    let found = trial_factor(&number, primes);
    match found {
        Some(factor) => {
            assert!(expect_hit, "{label}: unexpected small factor {factor}");
            assert!(factor.to_string() == p || factor.to_string() == q);
            let (quotient, remainder) = decimal_quotient(&number, factor);
            assert_eq!(remainder, 0);
            let expected_quotient = if factor.to_string() == p { q } else { p };
            assert_eq!(quotient, expected_quotient);
            println!(
                "{label}: {} digits; found {factor} * {quotient}; matches planted factors = true",
                number.len(),
            );
        }
        None => {
            assert!(!expect_hit, "{label}: expected a known-prime hit");
            println!(
                "{label}: {} digits; no factor among {} known primes; full factor match = false",
                number.len(),
                primes.len()
            );
        }
    }
}

fn main() {
    let primes = primes_through(PRIME_LIMIT);
    assert_eq!(primes.last(), Some(&9973));
    assert_eq!(primes.len(), 1229);
    check_case("small-factor control", EASY_P, EASY_Q, &primes, true);
    check_case("balanced semiprime", BALANCED_P, BALANCED_Q, &primes, false);
}
