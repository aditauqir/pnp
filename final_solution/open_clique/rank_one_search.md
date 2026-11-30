# Rank-one search cost

The test `M[S]` has rank one exactly when `S` is a clique, where `M=I+A`. The issue left by this certificate is selecting `S`.

Use the complete multipartite graph with `r` parts of size two. It has `n=2r` vertices and clique number `r`. For target `k=r+1`, every candidate subset has two vertices from one part, so its corresponding 2-by-2 principal minor is 1 rather than 0. A literal scan of all candidates rejects every one.

The scan examines `C(2r,r+1)` subsets. Since `C(2r,r) ≥ 4^r/(2r+1)`, this count is at least `2^(2r)·r/((r+1)(2r+1))`: exponential in `n`, and super-polynomial in adjacency-matrix input length `L=Θ(n²)`. The Rust helper exhaustively checked the `r=4` instance (56 rejected subsets) and computed exact counts for larger `r`. This shows the cost of this scan only; it is not a lower bound on every procedure for finding rank-one principal submatrices.

## Different exact certificate: Motzkin–Straus

The Motzkin–Straus theorem gives another exact encoding. For a graph `G`, maximize `F(x)=Σ_{ {i,j}∈E } x_i x_j` over the simplex `x_i≥0`, `Σx_i=1`. Its maximum is `1/2·(1−1/ω(G))` ([Motzkin and Straus, 1965](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00039493)). A maximum clique of size `k` gives a rational point with `x_i=1/k` on the clique and zero elsewhere. Conversely, the theorem says the global optimum value determines `ω` exactly. The value has only `O(log n)` bits because `k≤n`.

This removes subset enumeration from the written formula, but leaves global maximization of a non-concave quadratic over a simplex. A local optimum is insufficient: on `K₃ ⊔ K₄`, uniform weight on `K₃` is a local maximum with value `1/3`, while the global maximum is `3/8` from `K₄`. If total weight `t` is on `K₃`, then `F≤t²/3+3(1−t)²/8`; this is below `1/3` for `t<1` sufficiently close to 1. Lean checks the exact cross-multiplied objective values in [`motzkin_small.lean`](motzkin_small.lean). Exact rational arithmetic can evaluate a proposed point and verify it meets a clique threshold, but it does not certify that no better point exists. Searching supports returns to up to `2^n` subsets.

No polynomial bit-cost algorithm for this global optimization follows from the theorem. The next target is a polynomial-size exact certificate that proves the global quadratic upper bound for every input, or a polynomial procedure that finds a better support without scanning subsets. A general CLIQUE solver must still meet the all-input bound before the SAT-to-CLIQUE transfer in [`next_route.md`](next_route.md) can establish `P=NP`.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
