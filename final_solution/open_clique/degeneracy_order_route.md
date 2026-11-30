<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Clique search by a degeneracy order

**Status: OPEN.** This gives an exact solver that is polynomial when the graph's degeneracy is logarithmic. It does not cover every graph.

## Search rule

Repeatedly remove a vertex of minimum remaining degree. Direct every edge from its earlier removed endpoint to its later endpoint. If the maximum removed degree is `d`, every vertex has at most `d` later neighbors.

For each vertex `v`, search for a `(k−1)`-clique among its later neighbors. Any `k`-clique has a first vertex in the order, and all its other vertices are later neighbors of that vertex. The recursive search keeps only vertices adjacent to every chosen vertex. So it returns YES exactly when the graph has a `k`-clique.

Each root has at most `d` candidates, so it has at most `2^d` partial subsets. With a simple adjacency matrix and list filtering, the time is `O(n² + n d² 2^d)`. When `d ≤ c log₂ n` for a fixed `c`, this is polynomial in the graph input size. This also covers some high-treewidth graphs with low degeneracy.

## Checked cases

An external Rust probe matched this search with brute force on all 269,749 graph/target pairs through six vertices. The probe is outside the repository at `/Users/aditauqir/Code/pnp-check/clique-degeneracy/probe.rs`:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/clique-degeneracy/probe.rs -o /tmp/clique-degeneracy-probe
/tmp/clique-degeneracy-probe --exhaustive
```

## Where this search still grows

Take the complete `r`-partite graph with two vertices in each part. Its clique number is `r`, its vertex count is `2r`, and its degeneracy is `2r−2`. Ask for a clique of size `r+1`; the answer is NO.

For the first removed vertex, the search has both vertices from each of the other `r−1` parts as candidates. Choose one vertex from each of the first `r−2` parts. Each such choice is a valid partial clique, and the remaining candidate count is still large enough that the search does not prune it by size. This gives at least `2^(r−2)` distinct visited states at that root. Since an adjacency-matrix input has `Θ(r²)` bits, this is super-polynomial in the input length for this search.

The external probe measured 33,240 states on the `r=12` graph (`n=24`, `d=22`). A coloring bound can reject this particular family quickly; the result only marks the limit of this degeneracy search. It is not a lower bound on all CLIQUE algorithms.

## Related work

Buchanan, Walteros, Butenko, and Pardalos already give an exact maximum-clique algorithm for `d`-degenerate graphs in `O(nm+nT_d)` time, where `T_d` is the cost of exact clique on `d` vertices. They cite `T_d=O(2^(d/4))` and a peer-reviewed `O(1.2114^d)` alternative. They also give a common-neighbor ordering based on community-degeneracy. Those routes are stronger than this simple `2^d` search, so this note makes no novelty claim; it records a transparent baseline and its explicit bad family. [Primary paper](https://austinlbuchanan.github.io/files/CliqueDegeneracy.pdf).

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
