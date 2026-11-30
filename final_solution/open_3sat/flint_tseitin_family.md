<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Small Tseitin checks of the Flint rule

Status: open. I checked the explicit Rust reading in `/Users/aditauqir/Code/pnp-check/flint_general.rs`. This is a test of that reading, not every possible completion of the paper's underspecified rules.

## What I tested

For each cubic graph, make one Boolean variable per edge. Each vertex adds an XOR equation on its three incident edges. Encode each equation as four 3-clauses that forbid the wrong local parity. If the total vertex charge is odd, summing all equations counts each edge twice but asks for an odd result, so the system is impossible. With all charges even, the displayed systems have the listed number of models.

I ran the simulator with its strengthened `--both-outside` Phi option. The Rust helper exhaustively counted the formula models before invoking it.

| Graph | Variables | Clauses | Even-charge models | Odd-charge models | Simulator: even / odd |
|---|---:|---:|---:|---:|---|
| K4 | 6 | 16 | 8 | 0 | SAT / UNSAT |
| K3,3 | 9 | 24 | 16 | 0 | SAT / UNSAT |
| Triangular prism | 9 | 24 | 16 | 0 | SAT / UNSAT |
| Cube | 12 | 32 | 32 | 0 | SAT / SAT |

The cube is the first false result in this small run: it has zero models, while the simulator reaches its completed-round condition and says SAT. The Lean file [`flint_cube_tseitin.lean`](flint_cube_tseitin.lean) builds the exact 32-clause formula and checks by finite reduction that it is UNSAT, has no duplicate clauses, uses three distinct variables per clause, and has both signs of every variable.

For the cube, edge IDs 0–3 make the bottom cycle, 4–7 the top cycle, and 8–11 join corresponding vertices. Vertex 0 has charge 1 and the other seven have charge 0. Every edge ID occurs at two vertices. Each vertex equation forbids four of its eight local assignments, giving four 3-clauses; no clause repeats a variable.

For a connected graph, the even-charge incidence equations have `2^(E−V+1)` solutions. The table's even counts match this: K4 has `2^3`, each 6-vertex graph has `2^4`, and the cube has `2^5`. This checks the SAT partner formulas against a separate linear-algebra count.

The Lean check can be rerun from the repository root:

```sh
lean final_solution/open_3sat/flint_cube_tseitin.lean
```

It checks the equation encoding and the generated CNF, then reports `[propext]` as the only extra axiom for the printed theorems. The exhaustive Rust counter and Lean reduction agree on the cube's zero model count.

Reproduce the Rust comparison outside the repo:

```sh
rustc --edition 2021 -D warnings -O /Users/aditauqir/Code/pnp-check/flint_tseitin_family_probe.rs -o /tmp/flint_tseitin_family_probe
/tmp/flint_tseitin_family_probe
```

## Limit of this result

The paper's printed Phi rule uses “at least one” occurrence outside endpoint cells, then explains the rejection using the case where both are outside. The tested flag uses the stronger “both outside” condition. Separately, the paper does not fully spell out how Rules 1 and 2 act on vertex-sequences. So this shows a false SAT result for the recorded explicit interpretation; it does not refute every possible interpretation of the claimed algorithm.

The literal OR reading already has a separate 11-clause satisfiable witness that the simulator rejects. The two examples show that the OR reading and this simple strengthening each fail in the tested implementation. They do not rule out a different, fully specified rule that has a proof. The next useful step is to resolve the vertex-rule semantics and check whether they can be implemented consistently with the claimed preservation invariant.

This is an audit of a proposed 3-SAT algorithm, not a new polynomial solver. The general 3-SAT folder stays open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
