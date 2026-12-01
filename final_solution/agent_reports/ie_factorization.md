<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Inclusion-exclusion coefficient factorization

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

## Question

Can the inclusion-exclusion coefficients from `log_clause_ie.md` be stored in a compact exact form for unrestricted 3-CNF, and would that form make the count polynomial-time?

## Exact compact form

For each variable `x_i`, use symbols `a_i` and `b_i` for the falsifying events `x_i=0` and `x_i=1`. Work in the integer algebra with `a_i²=a_i`, `b_i²=b_i`, and `a_i b_i=0`. The first two relations say a repeated force is still one force; the last says opposite forces conflict.

For a clause `C`, let `m_C` be the product of the symbols required to falsify its literals. Then

```text
P_F = product over clauses C of (1 - m_C)
```

expands to the inclusion-exclusion sum. A selected clause subset with inconsistent falsifying requirements contributes zero; a consistent subset reduces to the monomial for its induced partial assignment. Therefore the coefficient of monomial `p` is exactly `c_p` from `unrestricted_aggregation.md`. The circuit has `O(m)` clause factors and `O(m)` gates for an input with `m` clauses. This is an exact polynomial-size representation of the full coefficient vector, even when that vector has exponentially many entries.

The desired count is still a separate operation: apply the linear weight `W(p)=2^(n-fixed(p))` to every monomial coefficient. This map is not a ring homomorphism, so substituting values independently at circuit gates is not justified. A different way to evaluate this weighted sum may exist; the circuit alone does not provide one.

## Exponential support even for satisfiable 3-CNF

For each block `i`, use three fresh variables `x_i,a_i,b_i` and two clauses:

```text
(x_i ∨ a_i ∨ b_i)  and  (¬x_i ∨ a_i ∨ b_i)
```

All clauses have three distinct variables. Setting `a_i=true` satisfies both clauses, so the formula is satisfiable. The two falsifying events in a block induce either the free state, the state `(x_i,a_i,b_i)=(0,0,0)`, or the state `(1,0,0)`. Selecting both clauses is inconsistent. Each of the three consistent states has coefficient respectively `+1,-1,-1`.

With `k` disjoint blocks, the coefficient polynomial is a product of these block polynomials. It has exactly `3^k` nonzero partial-assignment coefficients on `3k` variables and `2k` clauses. Under ordinary DIMACS variable IDs, input length is `Θ(k log k)`, so listing all coefficients takes superpolynomial space in the input length. The formula is easy: each block is equivalent to `a_i ∨ b_i` and has six satisfying assignments, so the whole formula has `6^k` models. Thus dense coefficients defeat an explicit-table strategy, but do not imply that the SAT instance is hard.

## Reproduction

The temporary Rust helper `probes/legacy/ie_dense_state_probe.rs` enumerates every clause subset, discards inconsistent force sets, and accumulates the signed coefficients. It checks `k=1..8`, up to 24 variables and 16 clauses:

```sh
rustc --edition=2021 -D warnings -O probes/legacy/ie_dense_state_probe.rs -o probes/legacy/ie_dense_state_probe
probes/legacy/ie_dense_state_probe
```

It reports `3^k` distinct nonzero states and checks every coefficient against the product rule. The scalable count follows from the disjoint-block algebra above; the run is a finite implementation check, not the proof.

## Result and next step

The exact arithmetic circuit is a useful representation, but evaluating its weighted coefficient sum is the unresolved part. Explicitly expanding the coefficients can take exponential space even on an easy satisfiable 3-CNF. No lower bound against factored evaluation follows from this example.

Next, try to contract the clause-factor circuit without expanding states. A candidate contraction rule must preserve the linear weights, handle factors shared by variables, and have a polynomial worst-case bit-cost bound for every 3-CNF. The current results do not establish such a rule or solve SAT.
