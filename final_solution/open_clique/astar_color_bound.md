# Best-first clique search with coloring bounds

This is an exact search experiment, not a new polynomial algorithm. Coloring-based branch-and-bound for maximum clique is established work; Tomita et al. describe approximate-coloring bounds and computational improvements in MCS ([2013 paper](https://doi.org/10.1587/transinf.E96.D.1286)). This prototype changes the search order to best-first and checks whether that makes the worst-case search small.

## Search rule

A state stores a chosen clique `S` and vertices `C` still able to join it. Greedy coloring partitions `C` into `q` independent classes, so an extension clique takes at most one vertex per class. The state upper bound is `|S| + q`. Lean checks this bound in [`astar_coloring.lean`](astar_coloring.lean), assuming the coloring is proper and the extension vertices form a clique.

The queue pops the state with the largest upper bound, breaking ties by greater depth. It branches on the lowest remaining vertex: exclude it, or include it and keep only its later neighbors. A greedy clique completion improves the lower bound. Each node has at most two children, and the first-vertex rule gives a unique include/exclude path for each subset.

## Runtime and evidence

The state tree has at most `2^(n+1)-1` nodes. A greedy coloring or clique completion costs `O(n²)` with a simple adjacency matrix, giving a crude `O(2^n n²)` time bound. The queue order and coloring heuristic do not change that worst-case guarantee. This analysis does not prove an exponential lower bound for this implementation.

I compiled a Rust prototype inside the repository and ran 500 deterministic random graphs for each density from 90% through 99%, at `n=64`. The largest search expanded 250,743 states: density 97%, seed 44, with maximum clique size 38. All sampled searches terminated exactly. On `K_{m,m}` and disjoint unions of triangles, the root coloring bound matched the greedy clique, so the search expanded zero states. These are measurements, not a runtime proof.

The abstract coloring bound is Lean-checked with:

```sh
lean -o probes/legacy/color_search.olean final_solution/open_clique/color_search.lean
LEAN_PATH=/tmp lean final_solution/open_clique/astar_coloring.lean
```

This checks the finite theorem used by the prune. It does not verify the Rust coloring implementation. The problem stays open; no polynomial worst-case bound was found.
