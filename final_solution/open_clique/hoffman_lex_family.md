# SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir)

# Hoffman bound test on lexicographic products

**Status: OPEN.** The Hoffman spectral upper bound is exact on some CLIQUE inputs but has a polynomially growing gap on an explicit family. This rejects a Hoffman-only decision rule; it does not rule out other exact search methods.

## Candidate certificate

For graph `G`, let `H` be its complement. A clique in `G` is an independent set in `H`. When `H` is `d`-regular with least adjacency eigenvalue `τ < 0`, Hoffman’s ratio bound gives

```text
ω(G) = α(H) ≤ |V(H)| · (−τ)/(d−τ).
```

The bound is a sound rejection certificate if its right side is less than the requested clique size. If it is not, an exact method still needs branching or another certificate. The bound and its spectral method go back to Hoffman; see [Hoffman and Howes (1970)](https://doi.org/10.1111/j.1749-6632.1970.tb56474.x).

## Explicit family with a growing gap

Let `S` have vertices `Z₄ × Z₄`; join two vertices when their difference is one of `±(1,0)`, `±(0,1)`, or `±(1,1)` modulo 4. Exhaustive checks show that `S` is 6-regular, every distinct vertex pair has two common neighbors, and `ω(S)=3`. Its matrix relation is `A² = 4I + 2J`, so its eigenvalues are `6`, `2` (six times), and `−2` (nine times). The complement `H` is 9-regular with least eigenvalue `−3`.

Let `S_t` be the `t`-fold lexicographic product of `S`, and `H_t` its complement. The clique number multiplies under this product: a clique projects to a clique of outer vertices, and within each used fiber it contains a clique of the inner graph. Conversely, max cliques in the outer graph and each selected fiber form a clique in the product. Thus `|V(S_t)| = 16^t` and `ω(S_t) = 3^t`.

The complement is the corresponding lexicographic product of `H`. Its degree and least eigenvalue satisfy

```text
d_t = 16 d_(t−1) + 9,       d_1 = 9
τ_t = 16 τ_(t−1) + 9,       τ_1 = −3
```

The product spectrum gives these recurrences, since the constant-vector eigenspace scales an outer eigenvalue by 16 and adds 9; the other inner eigenvalues are `1` and `−3`. Therefore `d_t = 3(16^t−1)/5` and `τ_t = −3(16^t+4)/20`. Hoffman’s bound on `ω(S_t)` is exactly `(16^t+4)/5`, while the true clique number is `3^t`. For target `k=3^t+1`, this certificate does not reject. Its bound-to-optimum ratio is `Θ((16/3)^t)`, or `Θ(n^(1−log_16 3))` for `n=16^t`.

For example, at `t=2`, the graph has 256 vertices, clique number 9, and Hoffman upper bound 52. At `t=3`, the values are 4096, 27, and 820. The family exposes the missing invariant: degree and least eigenvalue do not capture enough of the edge arrangement to close the clique bound.

## Stronger SDP bound on the same family

The Lovász theta bound improves on Hoffman here, but it still does not close the gap. The strongly regular parameters `(16,6,2,2)` give `θ(S)=θ(H)=4`; theta is an upper bound on the independence number. It is multiplicative under lexicographic products, so `θ(H_t)=4^t` while `ω(S_t)=3^t`. At `t=2`, this bound is 16 versus the true clique number 9; for `k=3^t+1`, it never rejects. Its ratio to the true clique number is `(4/3)^t = n^(log_16(4/3))`, still an unbounded polynomial factor. The strongly regular theta formula is given by [Sason (2023)](https://arxiv.org/abs/2301.02820); lexicographic multiplicativity is stated and proved in [Sason (2026)](https://arxiv.org/abs/2608.06573).

## Checks and limits

The Rust probe `probes/legacy/shrikhande_spectral_probe.rs` checks the base Shrikhande and 4×4 rook graphs against the same `(16,6,2,2)` common-neighbor relation, exhaustively finds clique numbers 3 and 4 respectively, and searches the `t=2` lexicographic product to confirm clique number 9. It also prints the recurrence values for `t=1,…,4`.

Lean checks `probes/legacy/shrikhande_base.lean` verify the base graph’s degree, common-neighbor counts, a triangle witness, and absence of any 4-clique. Run with:

```sh
rustc --edition=2024 -D warnings -O probes/legacy/shrikhande_spectral_probe.rs -o probes/legacy/shrikhande_spectral_probe
probes/legacy/shrikhande_spectral_probe
lean probes/legacy/shrikhande_base.lean
```

These checks support this spectral counterexample. They do not measure a recursive brancher’s node count, and they do not show that every spectral or exact algorithm has this gap. Adding branching preserves correctness but no polynomial worst-case state bound follows from this certificate. CLIQUE remains open here.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
