# Color-coding and exact algebra route

## Trace inclusion-exclusion

For each vertex subset `S`, let `A[S]` be its adjacency matrix. `trace(A[S]^N)` counts closed walks of length `N` that stay in `S`. Sum these traces with sign `(-1)^(N-|S|)` over every `S`. A walk missing a vertex cancels because its total weight is `(1-1)^r`; a walk using all `N` vertices remains. With `N` steps and `N` visited vertices, it is a Hamilton cycle.

Add one new vertex joined to every old vertex. A Hamilton cycle through the new vertex exists exactly when the old graph has a Hamilton path. The external Rust probe at `/Users/aditauqir/Code/pnp-check/hpath-probes/inclusion_exclusion_probe.rs` implements the alternating trace count for graphs with at most nine old vertices. The Lean file checks the cancellation for every visited mask on a three-vertex universe.

This is exact and deterministic, but it visits `2^(n+1)` subsets. Recomputing each trace takes polynomial work per subset. The bit-operation bound is still exponential, so this route is not a P solution.

## Color coding

Color-coding finds a simple path on `k` vertices by tracking which of `k` colors have appeared. The state table has `2^k` color sets. For Hamiltonian Path, `k=n`, so this remains exponential. Since the input graph already has exactly `n` vertices, assigning each vertex its own color makes every Hamiltonian path colorful; it does not remove the `2^n` table. A family of random or perfect-hash colorings also cannot remove that state cost in this direct method.

## Result

The trace identity is a correct algebraic reformulation and Lean checks its finite cancellation case. It does not yield a polynomial algorithm. Color-coding also leaves an exponential state table at `k=n`. Neither route changes the folder status from open.
