# Degree-sum closure attempt

For a Hamilton path, add one dummy vertex joined to every original vertex. The result has a Hamilton cycle exactly when the original graph has a Hamilton path. On an `N`-vertex graph, repeatedly add a missing edge `u-v` when `degree(u)+degree(v) >= N`. Each addition preserves whether a Hamilton cycle exists. If the closure becomes complete, the answer is YES.

For the preservation step, suppose a Hamilton cycle after adding `u-v` uses that new edge. Delete it; the rest is a path `x1=u, x2, ..., xN=v`. Among the `N-1` positions `i=2..N`, mark those where `u-x_i` is an old edge, and those where `v-x_(i-1)` is an old edge. Their counts are `degree(u)` and `degree(v)`. Since the sum is at least `N`, the marks overlap. Reconnect at that position to get an old Hamilton cycle.

This process is polynomial. It adds at most `N(N-1)/2` edges. A simple round recomputes degrees and checks every pair, giving at most O(N⁴ log N) bit operations with binary vertex IDs.

It is not a decision method because an incomplete closure can still be Hamiltonian. The Rust probe checks the YES input P6 and both existing NO examples. None of their augmented closures becomes complete. Lean checks that P6 is a valid path and that its closure has no eligible edge. The method is sound when it returns YES, but it leaves these cases undecided.

Status: open; this is a sufficient YES test, not a complete solver.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
