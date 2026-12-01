# Knapsack audit

## Status

OPEN. This folder does not prove P = NP and does not give a polynomial-time algorithm for binary-encoded knapsack. It gives a correct exact baseline whose running time depends on the numeric capacity. I found no polynomial algorithm during this attempt; that is not a proof that none exists.

## Problem and known status

This folder uses the decision form: given `(weight_i, value_i)`, capacity `W`, and target `V`, ask whether a subset has total weight at most `W` and total value at least `V`. The Rust parser accepts unsigned 64-bit inputs; the Lean recurrence is over unbounded natural numbers. Karp's classic completeness paper lists KNAPSACK in an exact 0-1 equation form and gives a reduction into it. The threshold form here also captures subset sum by using `weight_i = value_i = a_i`, `W = V = T`.

A proposed subset is checked by adding its weights and values, so this decision problem is in NP. Karp's reduction establishes NP-hardness for the related exact form; the subset-sum mapping above connects it to this threshold form. Therefore solving this version in polynomial time would solve an NP-complete problem.

## Recurrence and bound

Let `D(i, c)` be the greatest value reachable using the first `i` items with total weight at most `c`. The recurrence is

`D(i, c) = D(i-1, c)` if `weight_i > c`, otherwise `max(D(i-1, c), value_i + D(i-1, c - weight_i))`.

Lean proves the capacity recurrence, the gcd feasibility transform, and the shifted subset identity `weight = count * base + deviation`. It also proves that removing overweight items preserves the decision and, assuming a cell contains an attained maximum, that this value preserves the threshold decision for that count/deviation. These are mathematical properties, not a verification of Rust's filtering or table updates. Rust chooses between the capacity table and a count/deviation table; the latter has no capacity-sized dimension.

After scaling by gcd `g`, let `C` be the smaller of scaled capacity and the sum of eligible scaled weights. The capacity path uses O(n(C + 1)) time and O(C + 1) memory. The alternate path uses base `B = min(weight_i/g)` over eligible items and spread `Δ = max(weight_i/g) - B` over those items; it uses O(n²(nΔ + 1)) time and O(n(nΔ + 1)) memory. Items over capacity cannot appear in a feasible subset and are skipped. Both bounds depend on numeric magnitudes. The selector estimates work, tries the count/deviation table when it looks cheaper, and falls back to capacity DP if that table cannot be allocated. The worst-case bound remains nonpolynomial in binary input length because C or Δ can be large.

## Further search

`research.md` records the exact approaches checked beyond the capacity table. Meet-in-the-middle removes dependence on numeric capacity but remains exponential in the item count. Sparse Pareto frontiers have exponential worst cases. Recent deterministic improvements remain polynomial in numeric item weights, not in their bit lengths. No approximation or random-input result was counted as a worst-case exact solution.

## Checks

- Lean 4.36.0: `lean final_solution/open_knapsack/proof.lean` succeeds with no warnings.
- Rust 1.99.1: `rustc --edition=2024 final_solution/open_knapsack/solution.rs -o probes/legacy/pnp-knapsack/knapsack` succeeds.
- Manual checks in `/tmp` covered common-factor scaling, gcd 1, zero-weight items, target zero, and near-`u64::MAX` weights.
- Two Rust differential runs matched brute-force subset enumeration: one checked 4,000 seeded small and large-offset cases; the parent independently checked 20,000 seeded small cases, including `u64::MAX`-capacity cases. A case with capacity `u64::MAX`, weights `u64::MAX` and `u64::MAX - 1`, and spread 1 returned `YES`; it exercises the alternate path before capacity-table index conversion. No harness files were added to the repository.
- Lean checks the recurrence and the pruning facts above, not the Rust implementation. Finite differential checks do not prove the implementation for all inputs, a polynomial-time bound, or P = NP.

## Source

- Richard M. Karp, “Reducibility Among Combinatorial Problems,” 1972. The paper lists KNAPSACK and the exact 0-1 equation form, then gives an EXACT COVER-to-KNAPSACK reduction: [paper PDF](https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf).
