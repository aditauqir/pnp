/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Exact 0/1 knapsack decision baseline. This is capacity-indexed dynamic
programming, so its time and memory use depend on the numeric capacity.
*/
use std::io::{self, Read};

fn gcd(mut left: u64, mut right: u64) -> u64 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

fn solve(items: &[(u64, u64)], capacity: u64, target: u64) -> Result<bool, String> {
    if target == 0 {
        return Ok(true);
    }

    // Common-factor scaling is exact: all subset weights are multiples of g.
    let common_factor = items
        .iter()
        .fold(0u64, |factor, (weight, _)| gcd(factor, *weight));
    let divisor = common_factor.max(1);
    let capacity = capacity / divisor;
    let total_weight = items.iter().try_fold(0u128, |sum, (weight, _)| {
        sum.checked_add(u128::from(*weight / divisor))
            .ok_or_else(|| "sum of scaled item weights overflows u128".to_string())
    })?;
    let limit = u128::from(capacity).min(total_weight);
    let limit = usize::try_from(limit)
        .map_err(|_| "capacity range does not fit this machine's address size".to_string())?;
    let state_count = limit
        .checked_add(1)
        .ok_or_else(|| "capacity state count overflows usize".to_string())?;

    // dp[c] is the greatest value reachable with weight at most c.
    let mut dp: Vec<u128> = Vec::new();
    dp.try_reserve_exact(state_count)
        .map_err(|err| format!("cannot allocate {state_count} DP states: {err}"))?;
    dp.resize(state_count, 0);

    // Reverse order matches the Lean recurrence, which removes the head item.
    for &(original_weight, value) in items.iter().rev() {
        let weight = original_weight / divisor;
        if weight > capacity {
            continue;
        }
        let weight = usize::try_from(weight)
            .map_err(|_| "an item weight does not fit this machine's address size".to_string())?;
        if weight > limit {
            continue;
        }

        // Descending order means each item is used at most once.
        for used_weight in (weight..=limit).rev() {
            let new_value = dp[used_weight - weight]
                .checked_add(u128::from(value))
                .ok_or_else(|| "sum of item values overflows u128".to_string())?;
            if new_value > dp[used_weight] {
                dp[used_weight] = new_value;
            }
            if dp[used_weight] >= u128::from(target) {
                return Ok(true);
            }
        }
    }

    Ok(false)
}

fn run() -> Result<bool, String> {
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|err| format!("could not read input: {err}"))?;
    let mut words = input.split_whitespace();

    let n: usize = words
        .next()
        .ok_or_else(|| "expected: n capacity target, then n weight value pairs".to_string())?
        .parse()
        .map_err(|_| "n must be a nonnegative machine-sized integer".to_string())?;
    let capacity: u64 = words
        .next()
        .ok_or_else(|| "missing capacity".to_string())?
        .parse()
        .map_err(|_| "capacity must be an unsigned 64-bit integer".to_string())?;
    let target: u64 = words
        .next()
        .ok_or_else(|| "missing target value".to_string())?
        .parse()
        .map_err(|_| "target must be an unsigned 64-bit integer".to_string())?;

    let mut items = Vec::new();
    items
        .try_reserve_exact(n)
        .map_err(|err| format!("cannot allocate space for {n} items: {err}"))?;
    for index in 0..n {
        let weight: u64 = words
            .next()
            .ok_or_else(|| format!("missing weight for item {index}"))?
            .parse()
            .map_err(|_| format!("weight for item {index} must be unsigned 64-bit"))?;
        let value: u64 = words
            .next()
            .ok_or_else(|| format!("missing value for item {index}"))?
            .parse()
            .map_err(|_| format!("value for item {index} must be unsigned 64-bit"))?;
        items.push((weight, value));
    }
    if words.next().is_some() {
        return Err("unexpected extra input after the item pairs".to_string());
    }

    solve(&items, capacity, target)
}

fn main() {
    match run() {
        Ok(true) => println!("YES"),
        Ok(false) => println!("NO"),
        Err(message) => {
            eprintln!("error: {message}");
            std::process::exit(2);
        }
    }
}
