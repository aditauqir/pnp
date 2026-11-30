<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Sparse hashing for UniqueSAT

## Route

The Valiant–Vazirani reduction adds parity constraints over GF(2). Dense random rows isolate a satisfying assignment with inverse-polynomial probability, but they can connect many variables in the SAT factor graph. The question here is whether sparse rows can keep the formula easier to contract while retaining enough isolation probability.

This direction is already studied. Calabro, Impagliazzo, Kabanets, and Paturi give a sparse-hyperplane isolation lemma for k-CNF. Each row touches a bounded number of variables for fixed parameters, and the construction also fixes a small set of variables. It preserves UNSAT and isolates a solution with probability at least `1/(32 n² 2^(3 h(2ε)n))`, where `h` is binary entropy. For fixed `ε`, this is exponentially small in `n`; repeating it does not give an RP reduction. The authors explicitly list inverse-polynomial isolation for k-CNF as an open problem. See their [paper](https://www2.cs.sfu.ca/~kabanets/papers/CIKP.pdf), Lemma 3 and Section 5; the journal version is [Calabro et al. (2008)](https://doi.org/10.1016/j.jcss.2007.06.015).

Bounded row size also does not mean bounded treewidth. The rows may connect variables across the full input, and the resulting incidence graph can still have large separators. So the known sparse lemma does not directly make the IE or factor-elimination contraction small.

## Checked limit for a homogeneous variant

[`sparse_hash_coverage.lean`](../open_3sat/sparse_hash_coverage.lean) proves a simple coverage bound. If there are `m` homogeneous parity rows, each mentioning at most `d` variables, and `m*d + 2 ≤ n`, then two variables are absent from every row. The two unit assignments on those variables both satisfy all the homogeneous equations. Thus this low total-support version cannot isolate the solution set `{e₁, …, eₙ}`.

This only gives a necessary budget of at least `n-1` variable occurrences for that one solution family and that homogeneous construction. It does not cover random right-hand sides, rows with total support at least `n-1`, the Calabro et al. method, or general SAT algorithms. The theorem uses Lean's standard axioms `[propext, Classical.choice, Quot.sound]`; it proves only the finite coverage statement.

## Next step and status

The real target is an isolation family with inverse-polynomial success whose output constraints admit a proven polynomial contraction on every input. That is stronger than keeping each individual row short. It remains open here, and no P=NP result follows from the current lemma or the published sparse-hash result.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
