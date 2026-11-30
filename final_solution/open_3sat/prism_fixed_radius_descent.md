<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Fixed-radius descent traps from prism parity systems

**Status: OPEN.** For every fixed move radius `r`, this constructs arbitrarily large satisfiable 3-CNF formulas with a non-solution that is locally minimal under strict decrease of false clauses. This rejects that local-search rule; it does not imply anything about P = NP.

## The family

Let `P_m = C_m □ K₂` be the prism graph: two `m`-cycles joined by `m` rungs. For `m ≥ 2r+2`, use one Boolean variable per edge and impose at every vertex the XOR of its three incident edge variables. Charge `000` on the top cycle and the top vertex `r+1` steps away by 1; charge every other vertex by 0. The two charges have graph distance exactly `r+1`.

Encode each degree-three equation by the four 3-clauses that exclude its four wrong-parity assignments. The formula has `3m` variables, `2m` equations, and `8m` clauses. It is satisfiable: set the edges of the top-cycle path between the two charged vertices to 1. The odd-degree boundary of that path is exactly the charged pair.

At the all-zero assignment, only the two charged equations fail, so exactly two clauses are false. Each wrong local parity falsifies exactly one of the four clauses for that vertex.

## Boundary proof

Flip a set `F` of at most `r` edge variables. In the selected subgraph `(V,F)`, every connected component has at most `r` edges and diameter at most `r`. Since the charges are farther apart than `r`, no component contains both charged vertices.

The parity toggles at the odd-degree boundary `∂F`. A component with a nonempty odd-degree boundary has at least two boundary vertices: the handshaking lemma makes the number of odd-degree vertices even. It contains at most one charged vertex, so at most half of its boundary vertices are charged. Components with empty boundary contribute nothing. Summing over components gives

```text
|C ∩ ∂F| ≤ |∂F|/2,
```

where `C` is the two-vertex charge set. The new number of violated equations, and hence false clauses, is

```text
|C Δ ∂F| = 2 + |∂F| − 2|C ∩ ∂F| ≥ 2.
```

So no move of at most `r` variables strictly improves the all-zero assignment, even though the formula has a satisfying assignment. For each fixed `r`, every `m ≥ 2r+2` gives another instance, so this is an unbounded family.

## Checks

The outside-repository Rust probe is `/Users/aditauqir/Code/pnp-check/sat-prism-radius/probe.rs`. It builds the actual clauses and checks all flips of size at most `r` for radii 1 through 5, plus a larger prism at radius 2. On the six-rung prism (`r=2`), it also compares the clause score and equation-violation count over all 262,144 assignments:

```text
r=1, m=4: vertices=8, edge_vars=12, clauses=32, charge_distance=2, flips_checked=13
r=2, m=6: vertices=12, edge_vars=18, clauses=48, charge_distance=3, flips_checked=172
  exhaustive encoding check: 262144 edge assignments, satisfying assignments=128
r=3, m=8: vertices=16, edge_vars=24, clauses=64, charge_distance=4, flips_checked=2325
r=4, m=10: vertices=20, edge_vars=30, clauses=80, charge_distance=5, flips_checked=31931
r=5, m=12: vertices=24, edge_vars=36, clauses=96, charge_distance=6, flips_checked=443704
r=2, m=10: vertices=20, edge_vars=30, clauses=80, charge_distance=3, flips_checked=466
```

Each tested radius had minimum score 2 across its checked flips. Reproduce with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/sat-prism-radius/probe.rs -o /tmp/pnp-sat-prism-radius
/tmp/pnp-sat-prism-radius
```

[`prism_radius2_trap.lean`](prism_radius2_trap.lean) checks the radius-two instance on the six-rung prism: 172 listed flips, the zero score, and a satisfying top path. The general boundary argument above covers arbitrary fixed `r` and `m ≥ 2r+2`.

The route only rules out strict descent using moves whose radius is at most the charge separation. It does not rule out larger moves, restarts, different scores, or other SAT algorithms. The SAT folder remains open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
