<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# A* with a minimum-spanning-tree relaxation

**Status: OPEN.** The unit-edge MST heuristic gives no ordering signal for Hamiltonian Path. The example below rejects this specific relaxation as an all-graph polynomial route; it is not a lower bound against other heuristics or algorithms.

## State and lower bound

Use a state `(S,v)`, where `S` is the set of cities already on a simple path and `v` is its endpoint. The path cost is `g=|S|−1`. Let `R=V\S`. Any completion is a path through `{v}∪R`, so its edges form a spanning tree on those `|R|+1` vertices. If that induced graph is connected, its unit-cost MST has exactly `|R|` edges. Therefore the admissible MST estimate is `h=|R|`, and every surviving state has

```text
f = g+h = (|S|−1)+|V\S| = n−1.
```

Connectivity checks can discard states when the remaining induced graph is disconnected or the current endpoint has no edge into it. Those checks do not change the constant `f` on states that survive.

## No-instance family with many surviving states

Take the complete bipartite graph `K_{m,m+2}`. It has no Hamilton path: any path alternates between the two sides, so their sizes can differ by at most one. Yet, for any `k<m`, choose `k` vertices from each side and let `S` be their union. Every such subset is reachable by an alternating path. Its remaining graph has both sides nonempty and is connected. Every endpoint in `S` also has a neighbor in the remaining graph. Thus the connectivity filters keep all these states.

For each `S`, any of its `2k` vertices can be the endpoint of an alternating prefix. All those states have `g=2k−1`, `h=2m+2−2k`, and `f=2m+1`. There are

```text
2k · binom(m,k) · binom(m+2,k)
```

such states in this one layer. With `k=⌊m/2⌋`, the count is exponential in `m`. For `K_{20,22}` there are 2,389,434,567,520 surviving states in that layer, all sharing the same A* score. Tie-breaking by depth reduces to breadth-first search and cannot avoid them on this NO instance.

## Checks

The outside-repository Rust probe is `/Users/aditauqir/Code/pnp-check/hpath-astar/probe.rs`. It runs best-first search on `K_{m,m+2}`, using the MST estimate plus the stated residual-connectivity filters, and confirms the balanced layer count for `m=2,…,8`:

```text
K_{4,6}: n=10, popped=2010, survivors=1870, balanced layer=360
K_{6,8}: n=14, popped=41818, survivors=41314, balanced layer=6720
K_{8,10}: n=18, popped=787194, survivors=785874, balanced layer=117600
K_{20,22}: n=42, formula-only balanced layer=2389434567520
```

The formula-only rows use the exact binomial count; the larger search trees were not enumerated. Reproduce the state-search probe with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/hpath-astar/probe.rs -o /tmp/pnp-hpath-astar
/tmp/pnp-hpath-astar
```

The external Lean check `/Users/aditauqir/Code/pnp-check/hpath-astar/astar_layer.lean` confirms that the `K_{4,6}` balanced layer has 360 states, each passes these connectivity checks, and each has `f=9`:

```sh
lean /Users/aditauqir/Code/pnp-check/hpath-astar/astar_layer.lean
```

This only shows that this MST/connected-residual heuristic remains blind on a family of NO instances. Stronger graph-specific tests or a different state representation could behave differently. The Hamiltonian Path folder remains open.
