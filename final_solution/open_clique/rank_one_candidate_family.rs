/*
 * Copyright (C) 2026 Adi (Noor Tauqir)
 * Licensed under the GNU Affero General Public License, version 3.
 */

fn choose(n: u32, k: u32) -> u128 {
    let k = k.min(n - k);
    let mut value = 1u128;
    for i in 1..=k {
        value = value * (n - k + i) as u128 / i as u128;
    }
    value
}

fn is_clique(mask: u64, r: usize) -> bool {
    let n = 2 * r;
    for i in 0..n {
        if mask & (1 << i) == 0 {
            continue;
        }
        for j in (i + 1)..n {
            if mask & (1 << j) != 0 && i / 2 == j / 2 {
                return false;
            }
        }
    }
    true
}

fn main() {
    let r = 4usize;
    let n = 2 * r;
    let k = r + 1;
    let mut tested = 0u128;
    let mut rank_one_candidates = 0u128;
    for mask in 0u64..(1u64 << n) {
        if mask.count_ones() as usize != k {
            continue;
        }
        tested += 1;
        if is_clique(mask, r) {
            rank_one_candidates += 1;
        }
    }
    assert_eq!(tested, choose(n as u32, k as u32));
    assert_eq!(rank_one_candidates, 0);
    println!("r=4, n=8, target=5: examined {tested} subsets, rank-one candidates={rank_one_candidates}");

    for r in [4u32, 8, 12, 20, 40] {
        let n = 2 * r;
        let k = r + 1;
        println!("r={r}, n={n}, k={k}: C(n,k)={}", choose(n, k));
    }
}
