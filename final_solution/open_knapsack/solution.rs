/*
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Exact 0/1 knapsack decision solver. It uses a capacity table or an exact
baseline-plus-deviation table, chosen by a work estimate.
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

fn try_solve_spread(
    items: &[(u64, u64)],
    divisor: u64,
    capacity: u64,
    target: u64,
    capacity_states_estimate: u128,
) -> Option<bool> {
    let mut item_count = 0usize;
    let mut base: Option<u64> = None;
    let mut max_weight = 0u64;
    for &(weight, _) in items {
        let weight = weight / divisor;
        if weight <= capacity {
            item_count += 1;
            base = Some(base.map_or(weight, |old| old.min(weight)));
            max_weight = max_weight.max(weight);
        }
    }
    if item_count == 0 {
        return Some(false);
    }
    let base = base?;
    let max_delta = max_weight - base;
    // For a chosen subset, total weight is count * base + summed deviations.
    // Lean proves this representation preserves every subset outcome.
    let max_delta = usize::try_from(max_delta).ok()?;
    let deviation_span = item_count.checked_mul(max_delta)?;
    let width = deviation_span.checked_add(1)?;
    let rows = item_count.checked_add(1)?;
    let cells = rows.checked_mul(width)?;

    // Work bounds are O(n^3 * spread) here and O(n * capacity) for the table DP.
    let spread_work = (item_count as u128).checked_mul(cells as u128)?;
    let capacity_work = (items.len() as u128).checked_mul(capacity_states_estimate)?;
    if spread_work >= capacity_work {
        return None;
    }

    const UNREACHABLE: u128 = u128::MAX;
    let mut best = Vec::new();
    best.try_reserve_exact(cells).ok()?;
    best.resize(cells, UNREACHABLE);
    best[0] = 0;

    let mut processed = 0usize;
    for &(original_weight, item_value) in items.iter().rev() {
        let weight = original_weight / divisor;
        if weight > capacity {
            continue;
        }
        let delta = usize::try_from(weight - base).ok()?;
        let previous_deviation_limit = processed.checked_mul(max_delta)?;
        for count in (0..=processed).rev() {
            for deviation in 0..=previous_deviation_limit {
                let previous = best[count * width + deviation];
                if previous == UNREACHABLE {
                    continue;
                }
                let next_count = count + 1;
                let next_deviation = deviation + delta;
                let index = next_count * width + next_deviation;
                let value = (previous + u128::from(item_value)).min(u128::from(target));
                if best[index] == UNREACHABLE || value > best[index] {
                    best[index] = value;
                }
                let weight = (next_count as u128)
                    .checked_mul(u128::from(base))?
                    .checked_add(next_deviation as u128)?;
                if value >= u128::from(target) && weight <= u128::from(capacity) {
                    return Some(true);
                }
            }
        }
        processed += 1;
    }
    Some(false)
}

pub fn solve(items: &[(u64, u64)], capacity: u64, target: u64) -> Result<bool, String> {
    if target == 0 {
        return Ok(true);
    }

    // Common-factor scaling is exact: all subset weights are multiples of g.
    let common_factor = items
        .iter()
        .fold(0u64, |factor, (weight, _)| gcd(factor, *weight));
    let divisor = common_factor.max(1);
    let capacity = capacity / divisor;
    let total_weight = items
        .iter()
        .filter(|(weight, _)| *weight / divisor <= capacity)
        .try_fold(0u128, |sum, (weight, _)| {
            sum.checked_add(u128::from(*weight / divisor))
                .ok_or_else(|| "sum of scaled item weights overflows u128".to_string())
        })?;
    let limit = u128::from(capacity).min(total_weight);
    let capacity_states_estimate = limit + 1;
    if let Some(answer) = try_solve_spread(
        items,
        divisor,
        capacity,
        target,
        capacity_states_estimate,
    ) {
        return Ok(answer);
    }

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
