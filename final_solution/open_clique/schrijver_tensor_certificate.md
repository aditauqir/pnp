# SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir)

# Schrijver theta on the lexicographic family

**Status: OPEN.** Adding Schrijver’s entrywise-nonnegative constraint does not improve the theta bound on the lexicographic Shrikhande family. A higher SOS level may improve it; no uniform level bound was found.

## A feasible theta-prime matrix

For an independent-set instance `H`, Schrijver’s `θ′(H)` maximizes `sum_ij X_ij` subject to `X` positive semidefinite, entrywise nonnegative, `trace(X)=1`, and `X_ij=0` on edges of `H`. It satisfies `α(H) ≤ θ′(H) ≤ θ(H)`; see [Schrijver (1979)](https://doi.org/10.1109/TIT.1979.1056072).

Use the graph `S` defined in [`hoffman_lex_family.md`](hoffman_lex_family.md), and let `H` be its complement. Its adjacency matrix `A` obeys `A²=4I+2J`, with eigenvalues `6`, `2` (multiplicity 6), and `−2` (multiplicity 9). Set

```text
X = (2I + A)/32.
```

This matrix has trace 1 and nonnegative entries. It is zero on every edge of `H`, and its eigenvalues are `1/4`, `1/8` (six times), and `0` (nine times), so it is positive semidefinite. Its objective is `sum_ij X_ij = (32 + 96)/32 = 4`. Since `θ(H)=4`, this proves `θ′(H)=4`, although `α(H)=ω(S)=3`.

## The obstruction tensors

For the lexicographic power `H_t`, use the normalized tensor `X_t = X⊗t`. It remains positive semidefinite, entrywise nonnegative, and trace 1. If two product vertices are adjacent, either their outer coordinates are adjacent in `H`, making the outer matrix entry zero, or those coordinates match and their inner coordinates are adjacent, making an inner entry zero. Thus `X_t` is feasible for `θ′(H_t)` and has objective `4^t`.

The Lovász theta value is multiplicative under lexicographic products, and `θ(H)=4`, so `θ(H_t)=4^t`. Therefore

```text
θ′(H_t) = θ(H_t) = 4^t,       α(H_t) = ω(S_t) = 3^t.
```

For the no-instance target `k=3^t+1`, this stronger SDP bound still does not reject. The gap is `(4/3)^t = n^(log_16(4/3))`, where `n=16^t`. The base witness `X` has rank 7, and `X_t` has rank `7^t`; this is the explicit low-level pseudo-solution that the tensor structure preserves.

## What a hierarchy would need

The next missing parameter is the minimum SOS degree `d(G,k)` that refutes the infeasible clique equations

```text
x_i² − x_i = 0                         for every vertex i
x_i x_j = 0                            for every nonedge {i,j}
Σ_i x_i − k = 0.
```

These equations have a real solution exactly when `G` has a `k`-clique. A standard degree-`d` moment SDP has `n^{O(d)}` entries, so a general polynomial-time guarantee through this hierarchy needs a uniform constant bound on `d(G,k)` for all no-instances, or a separate compression proof. The tensor matrix only certifies failure at the theta-prime level; it does not establish a lower bound on higher SOS degree. Finding such a uniform degree bound, or proving it cannot hold, remains open.

## Checks

The Rust probe `probes/legacy/schrijver_tensor_probe.rs` checks `A²=4I+2J`, base feasibility and objective, and the tensor-square constraints and objective 16. It compiles with:

```sh
rustc --edition=2024 -D warnings -O probes/legacy/schrijver_tensor_probe.rs -o probes/legacy/schrijver_tensor_probe
probes/legacy/schrijver_tensor_probe
```

Lean’s `probes/legacy/shrikhande_base.lean` checks the finite graph facts used here: degree 6, two common neighbors for every distinct pair, a triangle, and no 4-clique. The PSD claim follows from the exact eigenvalues above; the Lean file does not formalize SDP feasibility or SOS degree.

Lovász theta multiplicativity under lexicographic products is proved in [Sason (2026)](https://arxiv.org/abs/2608.06573). No claim is made that this hierarchy work solves CLIQUE. The folder stays open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
