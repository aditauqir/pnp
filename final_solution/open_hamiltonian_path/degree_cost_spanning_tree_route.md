# Spanning-tree degree profile route

## Exact reformulation

For a connected graph on `n ≥ 2` vertices, a Hamilton path is exactly a spanning tree whose vertex degrees are all at most 2. Define `D(T) = Σ_v deg_T(v)^2` for each spanning tree `T`.

Every tree has `deg_T(v) ≥ 1` and `Σ_v deg_T(v) = 2n − 2`. For every positive integer `d`, `3d ≤ d² + 2`, with equality only at `d = 1` or `d = 2`. Summing gives `D(T) ≥ 4n − 6`. Equality holds exactly when every degree is 1 or 2; a connected tree with those degrees is a path. So `G` has a Hamilton path exactly when `min_T D(T) = 4n − 6`.

The decision question “is there a spanning tree with `D(T) <= 4n−6`?” is exactly Hamiltonian Path. A witness tree is polynomial to check, so this degree-cost decision version is NP-complete by the Hamiltonian Path reduction below. Computing the exact minimum would also decide Hamiltonian Path by checking equality with `4n−6`. This reformulation does not remove the hard step. Lean checks the numerical lower bound and equality cases for one degree in [degree_cost_bound.lean](degree_cost_bound.lean); the graph argument above is stated directly.

## Determinant encoding

Give each edge `uv` weight `x_u x_v`. The weighted Matrix-Tree Theorem gives a determinant cofactor whose polynomial is

`F_G(x) = Σ_T ∏_v x_v^(deg_T(v))`,

where the sum is over spanning trees. Its coefficient on `x_i x_j ∏_{k≠i,j} x_k²`, summed over endpoint pairs `i < j`, counts Hamilton paths as edge sets.

The encoding is exact, but extracting these coefficients is the open step. Each variable has degree at most `n−1`; full-grid interpolation uses `n^n` determinant evaluations. That is only a direct method, not a lower bound on every possible extractor. Evaluating once at all `x_v = 1` counts spanning trees and loses the degree profile.

## Probe and result

An in-repository Rust enumerator at `probes/legacy/hpath_treepoly_probe.rs` found:

- `P4`: 1 spanning tree, and it is a path.
- `K1,3`: also 1 spanning tree, but it is not a path.
- `K4`: 16 spanning trees, of which 12 are paths and 4 are stars.

So the total tree count, or an arbitrary single spanning tree, cannot decide the target. The full degree profile does decide it, but no polynomial-time way to optimize or extract that profile has been established. Folder status remains **open**.

## Connection to the P = NP goal

Karp’s original paper gives reductions from Exact Cover to Directed Hamilton Circuit and from Directed to Undirected Hamilton Circuit ([paper, pp. 96–97](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf)). For inputs with at least three vertices, undirected Hamilton Circuit reduces to undirected Hamilton Path as follows: split one vertex `v` into `v_L,v_R`, connect each copy to every former neighbor of `v`, and attach a new leaf to each copy. A Hamilton path must use the new leaves as endpoints. Its middle segment runs from one neighbor of `v`, through every other vertex, to another neighbor of `v`; restoring `v` closes a cycle. Conversely, deleting `v` from a Hamilton cycle gives the required path between its two copies. A Rust brute-force probe checked this reduction on all 1,096 graphs with three through five vertices and found no mismatch. Thus a polynomial solver for this folder’s all-graph path problem would solve an NP-complete problem.

Goemans’s 2006 paper states on PDF page 1, Theorem 2, that a polynomial-time algorithm returns a spanning tree of maximum degree at most `k+2` and cost at most `OPT(k)`. At `k=2`, its output bound is degree 4. The paper identifies the degree-2 feasibility problem as Hamiltonian Path, but this relaxed output bound does not decide it. The paper does not optimize `Σ_v deg(v)^2`; that is a separate objective in this reduction. [Goemans, FOCS 2006, Theorem 2](https://math.mit.edu/~goemans/PAPERS/bmst-focs06.pdf).

Björklund’s determinant-sum algorithm is a useful nearby result, but its undirected Hamiltonicity bound is randomized `O*(1.657^n)`; its label-subset sum remains exponential ([paper](https://arxiv.org/abs/1008.0541)). This route has not removed that exponential dependence or proved `P = NP`.
