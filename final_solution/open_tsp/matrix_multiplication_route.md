<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Matrix multiplication and exact search

**Status: OPEN.** The OpenAI paper does not give a SAT, TSP, or Hamiltonian Path solver. It proves a lower bound for arithmetic matrix multiplication, matching the known upper exponent.

## What the paper proves

The paper proves that the square matrix multiplication exponent is `9/4` over every field. For each `n ≥ 2`, a formal arithmetic circuit multiplying two `n × n` matrices needs at least `n^(9/4)/2` multiplication or division gates, even if additions are free. It also records upper bounds of `O(n^(9/4+ε))` for every `ε > 0`. The new result is the lower bound matching that upper exponent, not a new faster algorithm. [Primary paper](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf)

Its proof uses tensor networks to study how cheaply circuits can compute a batched test for duplicate words. That test can be done by sorting; the circuit lower bound is used to contradict an assumed matrix multiplication exponent below `9/4`. This is a circuit-complexity argument, not an algorithm for an NP-complete decision problem.

## What transfers to TSP or Hamiltonian Path

Ordinary matrix powers can count walks, but walks may visit a vertex more than once. A Hamiltonian path must visit every vertex exactly once. The Held–Karp exact method tracks the visited vertex set, so it has `2^n` subset states. Replacing a polynomial-size matrix operation inside that method can change a polynomial factor, but does not remove the `2^n` states. For example, even `2^n` matrix products of order `n` would still cost `2^n n^(9/4+ε)`.

Weighted TSP dynamic programs often use min-plus operations (`min` and `+`). The paper's exponent concerns arithmetic circuits over fields, so it does not directly give a faster min-plus product. It also gives no encoding that enforces “visit each city once” using only polynomially many matrix entries.

## What transfers to SAT

Boolean matrix multiplication uses `OR` and `AND`, not field addition and multiplication. Fast arithmetic matrix multiplication can help some graph and linear-algebra tasks, but this paper gives no reduction of arbitrary SAT to a polynomial number of such products. A reduction of that kind would need to encode all clauses and assignments with polynomial size and preserve YES/NO exactly; the paper supplies no such construction.

## Related result in the same release

A separate OpenAI preprint claims superpolynomial arithmetic-circuit lower bounds for the directed Hamiltonian-cycle polynomial and the permanent. That concerns circuits for counting polynomials, not a decision algorithm for Hamiltonian Path or TSP. It is a distinct result and needs its own audit before relying on its formalization or implications. [Companion paper](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/README.md)

## Result for this project

This paper does not improve the current exact TSP or SAT routes and does not change their exponential worst case. A useful next step would need an explicit polynomial-size encoding of the no-repeated-vertex condition, or a proof that the relevant subset states can be merged without losing exactness. No such encoding follows from the `9/4` result. No novelty claim is made.
