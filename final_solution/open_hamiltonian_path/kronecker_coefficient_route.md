<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Kronecker coefficient extraction attempt

In the spanning-tree polynomial from [the degree-profile route](degree_cost_spanning_tree_route.md), each tree contributes a monomial whose exponents are its vertex degrees. To turn its target degree profile into one univariate coefficient, substitute

`x_i = z^(n^i)` for vertices `i = 0,...,n−1`.

Each degree is between 0 and `n−1`, so base `n` gives every degree vector a unique exponent. The Hamilton-path profile with endpoints `i,j` becomes one coefficient at `K(i,j) = Σ_k d_k n^k`, where `d_i=d_j=1` and all other `d_k=2`. This is an exact encoding.

The encoding index is compact in bits, but the univariate polynomial is not compact to expand densely. Its degree is below `n^n`, so direct dense coefficient extraction or full interpolation needs up to `n^n` slots or evaluations. For an adjacency-matrix graph input of length `L=Θ(n²)`, this is still superpolynomial in `L`. A roots-of-unity filter also needs a period above the degree and one evaluation per root. A smaller period can merge profiles: for `n=4`, the path profile `[1,2,2,1]` maps to exponent 105, while the star profile `[3,1,1,1]` maps to 87; both are 15 modulo 18. A single evaluation at `z=1` also maps both polynomials to 1, although the target coefficient is 1 for the path and 0 for the star.

An outside-repository Rust probe confirmed that base-4 encoding assigns 256 distinct codes to the `4^4` possible degree vectors. The Lean file [kronecker_hash_probe.lean](kronecker_hash_probe.lean) checks the example codes and the modulo-18 collision.

This rejects dense interpolation and small-modulus hashing as polynomial-time solutions. It does not prove that every compact coefficient extractor takes exponential time: a new method could exploit the determinant structure without expanding its polynomial. No such extractor was found, so the folder remains open.

For K_n, every positive degree sequence summing to `2n−2` occurs as a tree degree sequence: in a Prüfer word, vertex `i` appears `d_i−1` times. Thus the polynomial can have `binom(2n−3,n−1)` distinct profiles, already exponential. This rules out a polynomial-size list of all its monomials as the general representation. Karp’s original reductions from Exact Cover through Hamilton Circuit are in [the 1972 paper](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf); the Hamilton Circuit to Path reduction is recorded in the degree-profile route.
