# Audit

## Attempt

I checked the direct subset recurrence: a path over a vertex set ending at `v` can be extended to end at `w` when `w` is outside the set and the edge `v-w` exists. The recurrence is exact, but it has up to `2^n` subsets. This gives no polynomial bound in the graph input length. I found no polynomial-time algorithm or proof for Hamiltonian Path here.

## Code

The Rust solver uses one 64-bit endpoint set per vertex subset. It supports at most 63 vertices and caps its table at 256 MiB. Duplicate edges and self-loops do not change the answer. The empty graph is reported as `NO` by convention.

The verifier checks that a proposed list has exactly `n` distinct in-range vertices and that each consecutive pair is an input edge. Given the adjacency table, checking a certificate takes O(n) operations. Building that table takes O(n+m) time and O(n) words.

## Proof boundary

Lean proves that the Boolean certificate check is equivalent to the stated path conditions, plus the local edge recurrence. It does not connect the Rust implementation to Lean, prove the full subset search correct, or prove any polynomial-time upper bound. This folder remains `open_hamiltonian_path`.

## Algebraic route checked

Determinant sums give a randomized algorithm for undirected Hamiltonicity in `O*(1.657^n)` time and polynomial space ([Björklund](https://arxiv.org/abs/1008.0541)). A 2026 paper gives a randomized `O*(1.9133^n)` algorithm for directed Hamiltonian Cycle ([Koana and Kumabe](https://arxiv.org/abs/2609.39062)). These are useful exact-search improvements, but both still have exponential dependence on the number of vertices; the second also solves a directed cycle problem. They do not give a polynomial-time algorithm for this folder's Hamiltonian Path problem.

The next question for this route is whether determinant-based parity counting can remove its exponential dependence on vertex subsets while keeping a deterministic worst-case guarantee. No such step has been found here.
