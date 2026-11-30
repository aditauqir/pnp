<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Twin-class count DP

**Status: OPEN.** This exact route compresses identical vertices. Its state count grows too fast when the graph has many different neighborhoods, so it is not an all-graph polynomial algorithm.

## Route

Partition vertices into classes. Vertices in one class have the same neighbors outside the class; each class is either a clique or an independent set. Between two classes, either every possible edge is present or none is. For class `i` with size `s_i`, store how many of its vertices a partial path uses, plus the last class. Extend a state across a quotient edge. A class can follow itself only when it is a clique.

Every partial path gives one such state. Conversely, a valid class sequence can be filled with distinct vertices from each class, because adjacency is uniform between classes and within each clique. Thus the count-vector DP is exact on these graphs.

With `k` classes, the table has at most `k · ∏ᵢ(s_i+1)` states; checking possible next classes costs another factor of `k`. This is polynomial for fixed `k`. The Lean file proves the exact count-vector table size and the `2^k` case when all classes are singletons. It does not prove the path-to-class-sequence implementation.

## A family that makes this table exponential

Take a clique `c₁,…,cₙ`, then attach a private leaf `ℓᵢ` only to each `cᵢ`. The graph has a Hamilton path `ℓ₁,c₁,c₂,…,cₙ,ℓₙ`. For `n≥3`, no two vertices are twins: leaves have different core neighbors, core vertices have different private leaves, and core and leaf degrees differ. So all `2n` twin classes are singletons.

This graph is also prime for modular decomposition. If a module contains two core vertices, each of their private leaves must join it; then any outside core distinguishes a core member from its leaf, forcing all vertices into the module. If it contains at most one core, an outside private leaf or core distinguishes any two members. Thus its modular-width grows with `n` too.

For any nonempty subset `S` of clique vertices, choose a start `i∈S` and finish `j∈S`. The path starts `ℓᵢ,cᵢ`, then visits the rest of `S` in any order ending at `cⱼ`. If `|S|>1`, require `j≠i`; if `|S|=1`, use `j=i`. These give distinct reachable `(visited-set,last-vertex)` states. Their exact count is

`n(n−1)2^(n−2) + n`.

For `n=20`, that is 99,614,740 states, while the graph has 40 vertices and an adjacency-matrix input of 1,600 bits. In general the state count is `2^Ω(n)` for an input of `Θ(n²)` bits. This rejects the twin-class count table as a general polynomial route. The graph itself is easy and has a Hamilton path, so this is not a hardness result for Hamiltonian Path.

The Rust probe `/Users/aditauqir/Code/pnp-check/hpath-probes/twin_class_states.rs` ran Held–Karp on the family for `n=2,…,8`, checked that all predicted witness states are reachable, and matched the formula. It also verified there is no twin pair in those finite graphs. The larger counts above use the closed-form state count.

## Related work and next attempt

This twin compression is not new. Gajarský, Lampis, and Ordyniak give fixed-parameter algorithms for Hamiltonian Path and path partitioning by modular width, which generalizes neighborhood diversity. Their dependence is on that width; it does not give a polynomial bound when the width grows with the graph. [Primary paper](https://arxiv.org/abs/1308.2858).

The modular-width algorithm is the next candidate to audit, but this prime family already has width `2n`, so its parameter bound does not give polynomial time here. A useful follow-up is to look for a summary that handles a large prime part without a width-sized ILP. The folder remains open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
