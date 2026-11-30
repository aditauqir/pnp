# CLIQUE color-bound attempt

The old solver prunes only when too few candidates remain. This runnable Rust binary reads 3-CNF DIMACS and uses the existing 3-SAT-to-CLIQUE reduction. It greedily puts candidates into independent color classes. A clique can use at most one vertex per class, so the class count bounds the clique size. Branches whose bound is too small are skipped. A witness is still checked before it is returned.

Checking one proposed `k`-clique takes `O(k²)` edge checks with constant-time edge lookup. Brute force checks up to `binomial(n,k)` candidate sets; `binomial(100,50)` is about `1.01e29`. Fast checking shows CLIQUE is in NP. That brute-force count does not prove every method needs exponential time.

The Lean file proves that an injective map `Fin k → Fin q` requires `k ≤ q`, then applies it to a clique under any proper `q`-coloring. This checks the counting bound used for pruning. It does not prove the Rust coloring routine or full search correct, and it gives no polynomial algorithm.

No polynomial exact CLIQUE method came from this attempt. The search remains exact, but no polynomial worst-case bound is established. With `n` vertices, a crude bound is `O(n! n²)`: every search path adds distinct vertices, and each greedy coloring takes at most `O(n²)` work. Coloring can prune inputs, but CLIQUE and P=NP remain open here.

## Matrix route

A Nov 2026 preprint gives an exact `k`-clique counting algorithm in `n^((ω−δ)k/3)` time for large enough `k`, with a fixed `δ > 0`. It reduces to weighted 9-vertex pattern counting. This improves the known exponent, but `k` remains in it, so it is not polynomial when `k` grows with `n`. The paper itself leaves open whether that linear dependence can be removed: [Vassilevska Williams and Zamir, *The k-Clique hypothesis is dead, for good*](https://arxiv.org/abs/2611.09764).

OpenAI's Nov 24 preprint claims the square matrix multiplication exponent is `9/4` over every field. Substitution gives `n^((3/4−δ/3)k)` for the clique bound above. That changes the coefficient; it does not remove `k` or prove a CLIQUE lower bound: [OpenAI, *The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf). The growing-pattern check below finds no polynomial-time result from this route.

## Growing `k`

For a weighted 9-vertex pattern, the paper proves time `N^(3ω−α₃₆+o(1))`. Its displayed recurrence starts at `α₀=1` and chooses `αₘ=(1/4) min(αₘ₋₁, δₘ)`, so this proof gives `α₃₆ ≤ 4^-36 ≈ 2.12e-22`. Grouping `k=9t` vertices into nine parts, with `N=n^t`, gives `n^((ω/3−α₃₆/9)k+o(k))`. With `ω=9/4`, the coefficient is `3/4−α₃₆/9`, still times `k`. For arbitrary large `k`, the paper chooses saving `δ=α₃₆/9` in `n^((ω−δ)k/3)`, giving coefficient `3/4−α₃₆/27`. It explicitly leaves removing that dependence open: [paper](https://arxiv.org/abs/2611.09764). This audits that bound only; it is no lower bound on other algorithms.

The rank-or-swap proof uses two disjoint wedges in its 9-vertex pattern. A naive product across `r` wedges creates `N^(rε)` swap terms. Its construction bounds the term exponent by `H₂(η)+2η`; Hoeffding certifies rank saving `δ≈η²/(2 ln 2)`, ignoring floors. If `rt` grows like `k` after grouping, keeping the term count polynomial in `n` forces `ε=O(1/k)`, hence `η` is about `1/(k log k)`. The saving certified by this parameter choice totals only about `rt·δ=O(1/(k log²k))`. This does not rule out a different combined decomposition or a sharper bound.

## Exact route for narrow path decompositions

If a graph is supplied with a path decomposition of width `w`, each vertex occurs in an interval of bag indices. Edges give pairwise-overlapping intervals, and a clique's intervals therefore share one bag. Lean checks this interval fact in [`color_search.lean`](color_search.lean). Scanning each bag by subset search is exact in `O(B·2^(w+1)·w²)` time for `B` bags, hence polynomial when `w=O(log n)` and `B` is polynomial. This is not a general polynomial algorithm: `K_{m,m}` has clique size 2 but treewidth, and therefore pathwidth, `m` ([treewidth of complete bipartite graphs](https://research.tue.nl/files/4328537/390173.pdf)). The result applies only when a narrow path decomposition is available.
