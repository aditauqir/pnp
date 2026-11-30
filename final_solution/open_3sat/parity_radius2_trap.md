# SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir)

# Radius-two parity local minimum

**Status: OPEN.** This is a counterexample to strict radius-two descent on false-clause count. It does not imply anything about polynomial-time SAT or rule out other local-search neighborhoods.

## Consistent 3-CNF instance

Use the cube graph `Q₃`, with vertices `000,…,111` and one Boolean variable for each of its 12 edges. At every vertex impose that the XOR of its three incident edge variables equals a charge bit. Set the charges to 1 at `000` and `111`, and 0 at the other six vertices.

Encode each degree-three XOR equation by the four 3-clauses that exclude the four local assignments of the wrong parity. The formula has 12 variables and 32 clauses. It is satisfiable: set the three edges of a cube path from `000` to `111` to 1 and all other edges to 0. The selected edge set has odd degree exactly at those two endpoints, so it satisfies all eight equations.

The all-zero edge assignment violates exactly the two charged equations. Each violated parity equation makes exactly one of its four clauses false, so the assignment has false-clause score 2.

## Why no one- or two-variable flip improves it

Let `F` be the set of flipped edges and `∂F` the vertices incident to an odd number of edges in `F`. Flipping `F` toggles the local parity precisely on `∂F`. If `C={000,111}` is the charged pair, the new violated-equation set is `C Δ ∂F`; hence its size is

```text
2 + |∂F| − 2|C ∩ ∂F|.
```

For `|F|≤2`, the boundary is empty, has two vertices, or has four vertices. If it has two vertices, those are either the endpoints of one cube edge (distance 1) or of a two-edge path (distance 2); they cannot be the antipodal charged pair, whose distance is 3. Thus `|C∩∂F|≤1=|∂F|/2`. If the boundary has four vertices, `|C∩∂F|≤2=|∂F|/2`. In every case the score is at least 2. The all-zero assignment is therefore a non-solution that is locally minimal for strict descent within Hamming radius two.

This only defeats a search rule that accepts a move when it strictly lowers the number of false clauses and only examines flips of at most two variables. A larger move can solve this instance; the three-edge path above does. It is not a lower bound for SAT algorithms.

## Checks

The external Rust probe is `/Users/aditauqir/Code/pnp-check/sat-radius2/probe.rs`. It builds all 32 clauses, checks all `2¹²` assignments against the equation violations, verifies the explicit satisfying path, and checks every radius-two flip:

```text
Q3 parity encoding: 12 edge variables, 8 equations, 32 clauses
all assignments: CNF false-clause count matches violated-equation count; satisfying assignments=32
explicit path 0-1-3-7 satisfies all equations; zero assignment false clauses=2
all radius-2 flips checked=79; false-clause histogram={2: 28, 4: 42, 6: 9}; no strict descent
```

Run it with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/sat-radius2/probe.rs -o /tmp/pnp-sat-radius2
/tmp/pnp-sat-radius2
```

[`parity_radius2_trap.lean`](parity_radius2_trap.lean) exhaustively checks the zero score, the satisfying path, and the radius-two score bound over all 4,096 edge assignments. This finite check covers the stated cube instance; the boundary proof above explains the radius-two property directly.

The SAT folder remains open.

The repo's DPLL helper also returns SAT on this file with zero branch decisions; its XOR prepass recognizes the complete parity groups. This example tests local descent, not the solver's hard cases.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
