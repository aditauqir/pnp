# Spectral and rank routes

I checked spectral bounds, exact adjacency spectra, and a rank-one submatrix test. These give exact bounds or certificates, but no polynomial all-input CLIQUE solver.

## Hoffman bound: exact bound, wrong answer

For a `d`-regular graph `H` with least adjacency eigenvalue `τ<0`, the Hoffman ratio bound is `α(H) ≤ n(-τ)/(d-τ)`. To see it, let `x` be the indicator of an independent set of size `s` and write `x=(s/n)1+y`, with `y⊥1`. Since `xᵀAx=0` and `yᵀAy ≥ τ||y||²`, rearranging gives the bound. This derivation also applies when `H` is disconnected.

Take `H` to be five disjoint copies of `C₅`. Each component has independence number 2 and least eigenvalue `−(1+√5)/2`, so `α(H)=10`, `n=25`, `d=2`, and the bound is `25/√5=5√5`. Its floor is 11, since `11²<125<12²`. Thus for `G= complement(H)`, the exact spectral bound permits a clique of size 11 although `ω(G)=10`. The same value is the Lovász theta bound: `ϑ(C₅)=√5`, and theta adds over disjoint unions ([Lovász, 1979](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), [Knuth, 1994, §18](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1a1/pdf)).

This does not make the bound useless: it can still prune a search when it falls below a known clique. It does show that even an exact theta or Hoffman value, rounded to an integer, does not recover CLIQUE on every input. The Lean file checks the needed integer inequalities `121<125<144`; the Rust helper also checks `α(C₅)=2` by enumerating its 32 vertex subsets.

## Exact adjacency spectrum: same spectrum, different answer

Here are two 7-vertex graphs, with vertices numbered `0` through `6`:

| Graph | Edges | Clique number |
|---|---|---:|
| A | `(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,4)` | 3 |
| B | `(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,5),(2,3),(2,4)` | 4 |

Both adjacency matrices have characteristic polynomial `x⁷−9x⁵−8x⁴+9x³+6x²−4x`. So they have exactly the same eigenvalues, multiplicities, traces of powers, and ranks of every polynomial in the adjacency matrix. Graph A contains triangle `{0,1,2}` but no 4-clique; graph B contains 4-clique `{0,1,2,3}`. Lean checks those clique facts. Rust computes the characteristic polynomials by Newton identities and enumerates all vertex subsets to check both clique numbers.

Computing this polynomial does have polynomial bit cost. For an `n×n` 0/1 matrix, entries of `A^j` for `j≤n` count at most `n^j` walks, so their bit lengths are `O(n log n)`. Newton identities use polynomially many additions and multiplications on polynomial-bit integers. This gives an exact, rationally encoded spectral summary, but the counterexample shows that the summary is not complete for CLIQUE.

## Rank-one principal submatrices: exact but exponential search

Let `M=I+A`, where `A` is the graph's symmetric 0/1 adjacency matrix. A chosen `k`-vertex set `S` is a clique exactly when the principal submatrix `M[S]` is all ones, which has rank 1. Conversely, if `M[S]` has rank 1, each two-row, two-column principal minor is zero. Its determinant is `1−Aᵢⱼ²`; because `Aᵢⱼ∈{0,1}`, this forces every pair in `S` to be an edge. Lean checks this pairwise minor equivalence in [`spectral_counterexample.lean`](spectral_counterexample.lean).

This gives an exact certificate for a proposed set, with rational arithmetic and polynomial bit cost per set. Searching all sets costs `C(n,k)·poly(n)`; at `k≈n/2` this is exponential. The rank condition moves the clique choice into the search over principal submatrices. I found no polynomial procedure to choose one.

## Current obligation

The spectral bounds can improve exact search but do not settle its worst case. Adjacency-spectrum summaries lose edge placement, while rank-one principal submatrices retain it only after a candidate set is chosen. The next target is a polynomial method for finding such a submatrix, or a different exact algebraic object that does not require enumerating subsets. Any successful general CLIQUE algorithm still needs a deterministic polynomial bit-cost bound on every graph; the existing 3-SAT reduction in [`next_route.md`](next_route.md) then transfers that result to `P=NP`.
