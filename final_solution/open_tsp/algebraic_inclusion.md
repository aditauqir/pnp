# Algebraic inclusion-exclusion candidate

## Idea

For each vertex subset `S`, let `A_S` be the weighted adjacency matrix induced by `S`. In `trace(A_S^n)`, each term is a closed walk of `n` edges that stays inside `S`. The alternating sum

`H(x) = sum over S (-1)^(n-|S|) trace(A_S(x)^n)`

cancels any walk that misses a vertex. A walk of `n` edges that uses all `n` vertices is a Hamiltonian cycle. Set each edge entry to `x^(edge cost)`; then the coefficient of `x^c` counts Hamilton walks of cost `c`.

## Limit found

This is exact, but it has `2^n` subsets. Matrix multiplication can make the work for each subset polynomially faster; it does not remove the subset sum. The November 2026 matrix paper is about arithmetic over fields. The TSP formula also needs polynomial weights, and its subset loop remains. The paper does not yield a polynomial-time TSP algorithm by direct substitution.

Even for costs 1 and 2, deciding whether cost `n` is possible is exactly asking if the cost-1 graph has a Hamilton cycle. So a method that handles every binary 1/2-cost instance must handle general Hamiltonicity.

## Lean check and boundary

`subset_cancellation.lean` proves the core cancellation for any number `m` of unvisited vertices: the signed extension sum is 1 when `m = 0` and 0 otherwise. It also proves that its explicit sign list has `2^m` entries. `algebraic_inclusion.lean` checks two four-city examples: a split pair graph gives zero Hamilton walks, and a four-cycle gives eight oriented, started walks. The Lean files do not yet connect the general core to arbitrary matrix traces, and the subset count remains exponential.

## Next avenue

Try an algebraic detector that avoids listing all vertex subsets, or prove a polynomial-size representation of the same multilinear coefficient. The known determinant-sum method is still exponential: Björklund gives an `O*(1.657^n)` randomized Hamiltonicity algorithm. This is a better exponential base, not a polynomial worst-case bound.

## Sources

- [Björklund, *Determinant Sums for Undirected Hamiltonicity*](https://arxiv.org/abs/1008.0541): states the `O*(1.657^n)` Monte Carlo bound and describes the prior `O*(2^n)` TSP bound.
- [OpenAI, *The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf): states its arithmetic-circuit result over fields. It does not analyze min-plus multiplication or TSP.
