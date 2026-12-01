<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Greedy color bound still branches exponentially

**Status: OPEN.** This attack checks the exact greedy-color CLIQUE search in `color_search.rs`. It does not give a lower bound on all CLIQUE algorithms.

## Family

Take the complete join of `t` separate 5-cycles. Each cycle contributes five vertices and its five cycle edges. Add every edge between vertices from different cycles. The maximum clique has size `2t`: a clique can use at most two vertices from each cycle, and any edge from each cycle gives a clique of that size. Ask for size `k=2t+1`, so the answer is NO.

An adjacency matrix uses `L=Θ(t²)` bits. The graph is dense because every two different cycles are fully joined.

## Why the color prune leaves many branches

On an untouched 5-cycle, `color_order` uses three color classes: a cycle needs at least three colors and the greedy routine uses at most three since each vertex has two neighbors. Its first class is a maximal independent set of two vertices. For a join, each greedy color class lies inside one cycle, so the order handles one cycle's three classes before moving to the next.

Choose one vertex from the first color class of the last remaining cycle. The recursive prefix keeps all earlier cycles. Any earlier vertex from that same first class is nonadjacent to the chosen vertex and is removed by the neighbor filter. So the recursive candidate graph is again a join of untouched 5-cycles. There are two choices at each such step, and the search does not memoize the resulting branches.

After `i` choices, `t-i` cycles remain. The bound stored for the first class of the last remaining cycle is `3(t-i)-2`. Thus the pruning test sees

```text
i + 3(t-i) - 2 = 3t - 2i - 2
```

The target is `2t+1`, and `3t-2i-2 ≥ 2t+1` whenever `2i ≤ t-3`. Therefore none of these paths is cut before depth `j=floor((t-3)/2)`. The search visits at least `2^j` distinct partial cliques. Since `j=Θ(t)` and `L=Θ(t²)`, this is `2^{Ω(√L)}`, which is super-polynomial in the graph's encoded length.

This is a search-tree bound for this specific branch and color-bound implementation. A different solver may combine graph structure in another way.

## Checks

The Rust probe `probes/legacy/clique_join_c5_probe_small.rs` ran the repository's `find_clique_colored` on `t=1,…,8`. For `t≤4`, exhaustive subset checking confirmed no clique of size `2t+1` and a clique of size `2t`. Measured search nodes:

| `t` | vertices | target | visited nodes |
|---:|---:|---:|---:|
| 1 | 5 | 3 | 3 |
| 2 | 10 | 5 | 27 |
| 3 | 15 | 7 | 161 |
| 4 | 20 | 9 | 953 |
| 5 | 25 | 11 | 5,607 |
| 6 | 30 | 13 | 32,971 |
| 7 | 35 | 15 | 193,853 |
| 8 | 40 | 17 | 1,139,737 |

`lean final_solution/open_clique/join_c5_color_bound.lean` checks that one 5-cycle has no clique larger than two. This is the local fact used in the family argument; it does not verify the Rust search or the full node-count derivation.

The Rust helper is inside the repository, so it can be rebuilt without adding probe code here:

```sh
rustc --edition=2021 -D warnings -O probes/legacy/clique_join_c5_probe_small.rs -o probes/legacy/clique_join_c5_probe_small
probes/legacy/clique_join_c5_probe_small
```

The folder stays open. This attack only rejects the current greedy-color search as a polynomial route.
