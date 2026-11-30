<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# VV hash width sweep

## Probe

`../open_3sat/vv_hash_factor_probe.rs` builds a base CNF with `k` clauses `(xᵢ ∨ yᵢ)`, so it has `3^k` models. It adds `ceil(log₂(3^k))` homogeneous parity rows, encoded as XOR chains in 3-CNF. The generator exhaustively searches small instances for rows that leave exactly one base model. A second, separate sample uses rows of weight three; those rows are not tested for isolation.

The generator checks the planted assignment against every emitted clause. A release build of the current `sat-dpll` returned SAT with zero DPLL nodes and decisions for all listed dense instances. Its affine prepass handles these constructed parity constraints before branching.

## Results

Widths below are from deterministic min-fill elimination on the raw CNF primal graph. They are upper bounds from one heuristic ordering, not exact treewidths or lower bounds. The dense and sparse samples use fixed seeds.

| Pairs `k` | Base models | Dense rows | Variables | Clauses | Dense width | Weight-3 width |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 81 | 7 | 24 | 75 | 5 | 5 |
| 8 | 6,561 | 13 | 96 | 341 | 13 | 5 |
| 10 | 59,049 | 16 | 173 | 638 | 19 | 6 |
| 12 | 531,441 | 20 | 242 | 904 | 23 | 8 |
| 13 | 1,594,323 | 21 | 291 | 1,094 | 25 | 8 |
| 14 | 4,782,969 | 23 | 308 | 1,157 | 27 | 8 |
| 15 | 14,348,907 | 24 | 361 | 1,363 | 29 | 10 |
| 16 | 43,046,721 | 26 | 404 | 1,530 | 31 | 9 |

## What it says

In this toy family, dense parity rows raise the raw encoding's min-fill width with `k`; the sampled weight-three rows keep that estimate lower. But the sparse sample is not an isolating hash, and bounded row size alone gives no inverse-polynomial isolation guarantee. Meanwhile the affine-aware solver solves every dense sample without DPLL decisions. This is evidence about this encoding and solver route, not a general SAT result or progress toward a polynomial-time algorithm.

The dense matrix is selected by exhaustive search over the `3^k` base assignments. Therefore the generator is itself exponential and cannot be used as the desired SAT algorithm. It also measures no Valiant–Vazirani success probability.

## Next probe

Sample genuine random affine hashes (including random right-hand sides), measure isolation frequency and raw/post-affine residual widths, and record where the solver leaves the affine route. That would test the width-versus-isolation tradeoff more directly; it still would not prove a polynomial worst-case bound.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
