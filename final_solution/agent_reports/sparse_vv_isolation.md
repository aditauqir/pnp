<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Sparse hashing for UniqueSAT

## Route

The Valiant–Vazirani reduction adds random parity constraints over GF(2) and isolates a satisfying assignment with inverse-polynomial probability. These constraints need not preserve fixed clause width; encoding them as 3-CNF with helper variables is polynomial, but changes the variable count and does not make the result easier to solve.

Calabro, Impagliazzo, Kabanets, and Paturi give a sparse-hyperplane isolation lemma for k-CNF. With fixed `ε`, each row has bounded width and the success bound is exponentially small in `n`. Their result keeps the original `n` variables and is designed for subexponential-time comparisons. The paper's open section asks for inverse-subexponential isolation useful for comparing k-SAT with Unique k-SAT, and asks whether polynomial-size families can isolate solution sets of k-CNFs. It says an oblivious strategy cannot work. It does **not** state the unrestricted claim that inverse-polynomial isolation for k-CNF is open; that claim needs its output model specified. See [Lemma 3 and Section 5](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/CalabroImpagliazzoKabanetsPaturi_2008_jcss.pdf).

Bounded row size also does not mean bounded treewidth. The rows may connect variables across the full input, and the resulting incidence graph can still have large separators. So the known sparse lemma does not directly make the IE or factor-elimination contraction small.

## Checked limit for a homogeneous variant

[`sparse_hash_coverage.lean`](../open_3sat/sparse_hash_coverage.lean) proves a simple coverage bound. If there are `m` homogeneous parity rows, each mentioning at most `d` variables, and `m*d + 2 ≤ n`, then two variables are absent from every row. The two unit assignments on those variables both satisfy all the homogeneous equations. Thus this low total-support version cannot isolate the solution set `{e₁, …, eₙ}`.

This only gives a necessary budget of at least `n-1` variable occurrences for that one solution family and that homogeneous construction. It does not cover random right-hand sides, rows with total support at least `n-1`, the Calabro et al. method, or general SAT algorithms. The theorem uses Lean's standard axioms `[propext, Classical.choice, Quot.sound]`; it proves only the finite coverage statement.

## Next step and status

The useful target for this repo is more specific: a polynomial-time, input-dependent family of filters, with an explicit output-size and variable-count bound, that isolates a solution with a proved inverse-subexponential success rate and also leaves a structure that a fixed algorithm can contract in polynomial time. The paper's switching-lemma bound blocks oblivious filters. An October 2026 preprint gives a barrier for explicit affine filters in a specified model; nonlinear filters remain outside that result ([scope note](vv_modular_rsa.md#recent-affine-isolation-barrier), [paper](https://arxiv.org/abs/2610.11432)). No candidate meeting this target is established yet, and it would still need a deterministic step to prove `P = NP`.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
