# CLIQUE color-bound attempt

The old solver prunes only when too few candidates remain. This runnable Rust binary reads 3-CNF DIMACS and uses the existing 3-SAT-to-CLIQUE reduction. It greedily puts candidates into independent color classes. A clique can use at most one vertex per class, so the class count bounds the clique size. Branches whose bound is too small are skipped. A witness is still checked before it is returned.

Checking one proposed `k`-clique takes `O(k²)` edge checks with constant-time edge lookup. Brute force checks up to `binomial(n,k)` candidate sets; `binomial(100,50)` is about `1.01e29`. Fast checking shows CLIQUE is in NP. That brute-force count does not prove every method needs exponential time.

The Lean file proves that an injective map `Fin k → Fin q` requires `k ≤ q`, then applies it to a clique under any proper `q`-coloring. This checks the counting bound used for pruning. It does not prove the Rust coloring routine or full search correct, and it gives no polynomial algorithm.

No polynomial exact CLIQUE method came from this attempt. The search remains exact, but no polynomial worst-case bound is established. With `n` vertices, a crude bound is `O(n! n²)`: every search path adds distinct vertices, and each greedy coloring takes at most `O(n²)` work. Coloring can prune inputs, but CLIQUE and P=NP remain open here.

## Matrix route

A Nov 2026 preprint gives an exact `k`-clique counting algorithm in `n^((ω−δ)k/3)` time for large enough `k`, with a fixed `δ > 0`. It reduces to weighted 9-vertex pattern counting. This improves the known exponent, but `k` remains in it, so it is not polynomial when `k` grows with `n`. The paper itself leaves open whether that linear dependence can be removed: [Vassilevska Williams and Zamir, *The k-Clique hypothesis is dead, for good*](https://arxiv.org/abs/2611.09764).

OpenAI's Nov 24 preprint claims the square matrix multiplication exponent is `9/4` over every field. Substitution gives `n^((3/4−δ/3)k)` for the clique bound above. That changes the coefficient; it does not remove `k` or prove a CLIQUE lower bound: [OpenAI, *The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf). A next route to investigate is whether the weighted pattern method can give a saving that grows with pattern size. No polynomial-time candidate has come from that idea yet.

