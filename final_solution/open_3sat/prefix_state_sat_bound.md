<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Prefix-state barrier for SAT

**Status: OPEN for the general algorithm question.** This is a barrier on one class of compact prefix summaries. It is not a lower bound for all SAT algorithms and not a proof of P ≠ NP.

## Family and model

For `n`, use variables `x₀,y₀,x₁,y₁,…,x_{n−1},y_{n−1}` and the 2-CNF

```
F_n = ∧_{i<n} (x_i ∨ y_i).
```

A prefix fixes the `x` bits in order; a suffix fixes the `y` bits. All formulas in this family are trivially satisfiable (set all `y` true), so the point is state compression, not decision hardness.

Consider an exact algorithm that reads the `x` bits one at a time and replaces the prefix by a summary `σ`, with the requirement that any two prefixes with the same `σ` accept exactly the same suffixes. Such an algorithm cannot merge prefixes with different continuation languages.

## Separation lemma

Let `p ≠ q` be two prefixes with the same number of true bits. Put

```
A = { i : p_i = false },  B = { i : q_i = false }.
```

Equal weight gives `|A| = |B|`, and `p ≠ q` gives `A ≠ B`, so there is some `j ∈ B \ A`, i.e. `q_j = false` and `p_j = true`.

Choose the suffix `s` with `s_i = true` exactly when `i ∈ A`. Then:

- for every `i`, either `p_i = true` or `s_i = true`, so `F_n(p,s) = true`;
- at `j`, `q_j = false` and `s_j = false`, so clause `j` fails and `F_n(q,s) = false`.

Hence the continuation languages differ, and `σ(p) ≠ σ(q)` is required.

## Pigeonhole count

The weight class `w` contains `C(n,w)` prefixes. The largest class has at least `2^n/(n+1)` members, so any prefix summary that merges equal weights — more generally, any summary taking fewer than `2^n/(n+1)` values — must incorrectly merge two prefixes on this family. On an explicit input of `Θ(n)` clauses, `2^n/(n+1)` is exponential in the input length.

This rules out the plain split-and-merge dynamic program whose state is a polynomial-size function of the prefix (Hamming weight, clause-satisfaction counts, or any coarser summary). It does not rule out an algorithm that keeps the full set of false `x` positions, nor a global method that does not process prefixes.

## Lean check

[`prefix_state_sat_bound.lean`](prefix_state_sat_bound.lean) checks the finite instances `n = 4` and `n = 5` by `decide`: for every pair of distinct prefixes with equal weight, there exists a suffix that satisfies the formula from one and falsifies it from the other. The proof uses only `[propext, Quot.sound]`. The general separation lemma and pigeonhole count above are the mathematical argument; the finite theorem checks its local core.

## Relation to the rest of the repo

This is the SAT analogue of `open_tsp/prefix_language_state_bound.md`. Unlike that TSP family, this one is a 2-CNF with a product solution set, so the finite check is cheap and the construction is explicit. It retires the merge-sort-style "short ordered summary across a split" idea from `idea_dump.md` for this family. It says nothing about the VV/affine route, which was closed separately by `vv_nullspace_scale.md`.

Copyright (C) 2026 Adi (Noor Tauqir). AGPL-3.0.
