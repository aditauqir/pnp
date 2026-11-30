<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Expander cut breaks ordered frontier tables

**Status: OPEN.** This gives an exponential lower bound for one exact representation used by factor aggregation: an ordered binary decision diagram (OBDD), even if its variable order is chosen well. It is a lower bound for representing the full satisfying-assignment function. It does not rule out a polynomial SAT decision algorithm.

## Formula family

Take a bounded-degree expander graph `G=(V,E)` with `N` vertices. Make one Boolean variable `x_v` per vertex and one clause `(¬x_u ∨ ¬x_v)` for each non-loop edge `{u,v}`. Its satisfying assignments are exactly the independent sets of `G`. The formula has `O(N)` clauses and `O(N log N)` bits in a standard binary variable encoding.

An explicit choice is the 8-regular Margulis–Gabber–Galil family on `Z_m × Z_m`, with `N=m²`. Remove self-loops and merge parallel edges; this preserves a constant edge-expansion bound up to a constant factor. The construction and spectral bound are described in [Gabber and Galil](https://doi.org/10.1016/0022-0000(81)90040-4) and [Hoory, Linial, and Wigderson, Theorem 8.2](https://www.ias.edu/sites/default/files/math/csdm/05-06/shoory_expander_graphs_and_their_applications.pdf).

## Why each order needs exponentially many states

Fix any OBDD variable order. Cut it after the first `floor(N/2)` variables, calling the prefix vertices `A` and the rest `B`. Expansion gives at least `cN` edges across this cut for a constant `c>0`. Since graph degree is bounded by a constant `Δ`, those edges contain a matching of size `Ω(N)`.

From the left endpoints of the matching, keep a set `I` with no conflicts of these three kinds: an edge between two kept left endpoints, an edge from a kept left endpoint to another matching edge's right endpoint, or the reverse. The conflict graph has degree at most `3Δ`, so a greedy independent set keeps `Ω(N)` endpoints. For every subset `Q ⊆ I`, set exactly its left endpoints true and set the other prefix variables false. This prefix satisfies every clause wholly inside `A`.

These `2^|I|` prefixes leave different residual Boolean functions on `B`. For two subsets that differ at endpoint `a_i`, use the matching partner `b_i` as the suffix witness: set `b_i=true` and every other variable of `B` false. The prefix selecting `a_i` violates `(¬x_a_i ∨ ¬x_b_i)`. The other prefix satisfies every crossing clause because the kept endpoints were chosen conflict-free, and it satisfies all clauses inside `B`. Therefore each prefix must reach a different OBDD state at this cut. The OBDD needs `2^Ω(N)` states for every variable order.

Lean checks the exact state-separation step in [`obdd_frontier_expander.lean`](obdd_frontier_expander.lean): prefixes with different suffix behavior cannot share a state. The graph argument above supplies exponentially many such prefixes. A Rust probe in `/Users/aditauqir/Code/pnp-check/obdd-expander/probe.rs` builds small Margulis–Gabber–Galil graphs, checks balanced cuts, constructs the conflict-free matching endpoints, and enumerates the resulting residual truth tables. Reproduce it with:

```sh
rustc --edition 2024 -D warnings -O /Users/aditauqir/Code/pnp-check/obdd-expander/probe.rs -o /tmp/obdd-expander-probe
/tmp/obdd-expander-probe
```

The run found minimum balanced cut sizes 8 on 9 vertices and 12 on 16 vertices. For five tested cuts on 9, 16, and 25 vertices, it found respectively 1, 2, and 3–4 conflict-free endpoints, and exactly `2`, `4`, and `8`–`16` distinct residual truth tables. These are finite checks of the construction; the asymptotic lower bound uses the expander theorem and the matching argument above.

## Scope

The formula is always SAT: the all-false assignment works. So this does not make SAT decision hard and does not rule out a representation that stores only whether a completion exists. It shows that a general #SAT or exact factor route cannot rely on one small ordered frontier table, regardless of variable order. Next, a decision solver would need a different summary of the residual beyond its full truth table.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
