<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Vertex-cover LP route

**Status: OPEN.** The LP and kernel reduction are exact preprocessing. On the family below they leave a linear-size kernel at a balanced target; an exact search over that kernel still has exponential worst-case cost.

## Route

For a graph `G` and target `k`, let `H` be the complement. Then `G` has a `k`-clique exactly when `H` has an independent set of size `k`, or a vertex cover of size at most `s=n−k`.

The vertex-cover LP minimizes `Σ_v x_v`, subject to `x_u+x_v≥1` on every edge and `0≤x_v≤1`. Its optimum is a lower bound on the cover size. Basic optima are half-integral. The Nemhauser–Trotter result says variables fixed to 0 or 1 by an optimum can keep those values in an integer optimum; remove them and search the remaining half-valued graph. If its LP cost exceeds the remaining budget, reject. Otherwise its number of vertices is at most twice the remaining budget. This is a useful kernel when `s` is small, but with `s=Θ(n)` it still leaves `Θ(n)` vertices. See the original [Nemhauser–Trotter paper](https://doi.org/10.1007/BF01580444), whose abstract states the half-integrality and persistence result.

Brute force on the kernel takes at most `2^(2s)·poly(n)` time. This is polynomial when `s=O(log n)`, but not when `s` grows linearly with `n`.

## Balanced gap family

Let `H_q` be two disjoint odd cycles, each of length `2q+1`, with `q≥2`. Then `n=4q+2` and `α(H_q)=2q`. Ask whether `G_q=\overline{H_q}` has a clique of size `k=2q+1`; it does not. The corresponding cover budget is `s=n−k=2q+1`.

For one odd cycle, summing its `2q+1` LP edge constraints gives `2Σx_v≥2q+1`. Setting every `x_v=1/2` attains equality. Equality forces every edge constraint tight, and the odd cycle then forces the all-half solution uniquely. Thus `LP(H_q)=2q+1=s`; the LP cannot reject. Each cycle has matching size `q`, so the matching lower bound is only `2q≤s`. Since the unique optimum has no 0- or 1-valued variables, the kernel keeps all `n=2s` vertices, attaining the usual kernel-size limit. Yet the integer cover needs `2q+2` vertices.

An adjacency-matrix encoding has `L=Θ(n²)` bits. Brute force on the unreduced kernel costs `2^n=2^{Θ(√L)}`, which is super-polynomial in `L`. This measures the LP-plus-kernel-plus-brute-force route, not every algorithm: this particular graph also has an easy cycle decomposition. It shows the LP does not remove the need for a new exact step at balanced `k` and `n−k`.

## Check

The Rust probe `probes/legacy/lp_clique_gap_probe.rs` enumerates half-integral assignments on each cycle, independent sets on two cycles, and matchings for `q=2,3,4,5`. It confirms `α=2q`, LP value `s=2q+1`, integer cover `s+1`, and that the kernel bound is tight. Run it with:

```sh
rustc --edition=2021 -O probes/legacy/lp_clique_gap_probe.rs -o probes/legacy/lp_clique_gap_probe
probes/legacy/lp_clique_gap_probe
```

The problem folder remains open. This route gives no polynomial-time CLIQUE algorithm.
