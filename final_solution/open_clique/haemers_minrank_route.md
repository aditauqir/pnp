# Haemers rank bound

The minimum-rank bound is another exact algebraic upper bound on CLIQUE. For a graph `H`, minrank over a field is the least rank of a matrix with nonzero diagonal and zeros at distinct nonadjacent pairs. Every independent set gives an identity submatrix, so `α(H)≤minrank(H)`. Thus `ω(G)≤minrank(complement(G))` ([minrank definition](https://web.math.princeton.edu/~nalon/PDFS/minrank8.pdf)).

For `C₅`, this bound is not exact. The cycle is self-complementary and has clique number 2, but its minrank over `Q` is 3. Here is an integer-scaled fitting matrix:

```text
12  24   0   0   4
 4  12   9   0   0
 0   4  12   4   0
 0   0   9  12   4
 4   0   0  24  12
```

Its diagonal is 12 and its entries at the five-cycle's nonedges are zero. It factors through three coordinates: `M=UVᵀ`, with rows of `U` equal to `(1,i,i²)` for `i=0,…,4`, and rows of `V` equal to `(12,−10,2)`, `(24,−14,2)`, `(0,12,−3)`, `(0,−2,2)`, `(4,−6,2)`. The leading 3-by-3 minor is 144, so its rank is exactly 3. Lean checks the diagonal, nonedge zeros, and minor in [`haemers_c5.lean`](haemers_c5.lean); Rust checks the same matrix and `α(C₅)=2` in [`haemers_c5.rs`](haemers_c5.rs).

No fitting matrix of rank at most two exists. If `M=UVᵀ` factored through two coordinates, write its row vectors as `u_i` and its columns as `v_j`. For each `i`, the two nonneighbor columns `v_(i+2)` and `v_(i+3)` lie in the one-dimensional kernel of the nonzero functional `u_i`. As `i` ranges around the cycle, every consecutive pair of columns must be dependent, so all columns lie on one line. They are nonzero because the diagonal is nonzero. Then `M_(i,i+2)` is a nonzero multiple of `M_(i,i)`, contradicting its required zero. This proves minrank is 3.

The exact rank bound therefore gives 3 for a graph whose clique number is 2. A fixed rational matrix can be rank-tested in polynomial bit time, but choosing the minimum-rank completion is a separate optimization problem. I found no polynomial all-input method for it. The counterexample rejects minrank itself as an exact CLIQUE answer; it does not rule out using it to prune another exact search.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
