# Knapsack audit

## Status

OPEN. This folder does not prove P = NP and does not give a polynomial-time algorithm for binary-encoded knapsack. It gives a correct exact baseline whose running time depends on the numeric capacity. I found no polynomial algorithm during this attempt; that is not a proof that none exists.

## Problem and known status

This folder uses the decision form: given `(weight_i, value_i)`, capacity `W`, and target `V`, ask whether a subset has total weight at most `W` and total value at least `V`. The Rust parser accepts unsigned 64-bit inputs; the Lean recurrence is over unbounded natural numbers. Karp's classic completeness paper lists KNAPSACK in an exact 0-1 equation form and gives a reduction into it. The threshold form here also captures subset sum by using `weight_i = value_i = a_i`, `W = V = T`.

A proposed subset is checked by adding its weights and values, so this decision problem is in NP. Karp's reduction establishes NP-hardness for the related exact form; the subset-sum mapping above connects it to this threshold form. Therefore solving this version in polynomial time would solve an NP-complete problem.

## Recurrence and bound

Let `D(i, c)` be the greatest value reachable using the first `i` items with total weight at most `c`. The recurrence is

`D(i, c) = D(i-1, c)` if `weight_i > c`, otherwise `max(D(i-1, c), value_i + D(i-1, c - weight_i))`.

The Lean file proves the recurrence returns the greatest value achievable under a capacity and decides whether the target is reached. It also proves that dividing all item weights and the capacity by any positive common divisor preserves the yes/no answer. The Rust code applies this gcd scaling, then stores the best value for each capacity and visits capacities in descending order, so each item is used at most once. It processes items in reverse input order to match the Lean recurrence.

Let `g` be the gcd of item weights (use 1 if all weights are zero) and `C = min(floor(W/g), sum_i floor(weight_i/g))`. This implementation uses O(n(C + 1)) time and O(C + 1) memory. Gcd scaling removes a shared factor, but when `g = 1`, C can still be about W. Since W is binary encoded, that is pseudo-polynomial, not polynomial in input length.

## Further search

`research.md` records the exact approaches checked beyond the capacity table. Meet-in-the-middle removes dependence on numeric capacity but remains exponential in the item count. Sparse Pareto frontiers have exponential worst cases. Recent deterministic improvements remain polynomial in numeric item weights, not in their bit lengths. No approximation or random-input result was counted as a worst-case exact solution.

## Checks

- Lean 4.36.0: `lean final_solution/open_knapsack/proof.lean` succeeds with no warnings.
- Rust 1.99.1: `rustc --edition=2024 final_solution/open_knapsack/solution.rs -o /tmp/pnp-knapsack/knapsack` succeeds.
- Five manual runs in `/tmp` returned `YES`, `NO`, `YES`, `YES`, and `YES` for: a feasible case, a capacity-blocked target, a common-factor scaled feasible case, zero capacity with zero-weight items, and target zero. No test artifacts were added to the repository.
- These checks cover basic behavior. They do not prove the time bound or P = NP.

## Source

- Richard M. Karp, “Reducibility Among Combinatorial Problems,” 1972. The paper lists KNAPSACK and the exact 0-1 equation form, then gives an EXACT COVER-to-KNAPSACK reduction: [paper PDF](https://cgi.di.uoa.gr/~sgk/teaching/grad/handouts/karp.pdf).
