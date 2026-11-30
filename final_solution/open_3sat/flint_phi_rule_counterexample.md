<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Flint 3-SAT Phi-rule witness [open]

**Status: open.** This checks a specific step in the 3-SAT method of Flint, Wickramasinghe, Brasse, and Fowler, [arXiv:1903.10081v9](https://arxiv.org/html/1903.10081v9), §3. The P = NP goal remains open.

## Formula

The 11 clauses are:

```text
C1  (x, z, a)       C2  (y, b, c)       C3  (z, -x, -y)
C4  (-z, s, t)      C5  (w, -x, -y)     C6  (-w, x, y)
C7  (-a, x, y)      C8  (-b, x, y)      C9  (-c, x, y)
C10 (-s, x, y)      C11 (-t, x, y)
```

Every clause has three different variables. No clause has opposite literals, no clauses repeat, and every variable occurs in both signs. So the paper's optional pure-literal, duplicate, and quantum-clause preprocessing removes nothing. The assignment `x=y=z=w=s=true` and all other variables false satisfies every clause.

## Comparison checked

Take target edge-sequence `I_xy` with endpoints `x` in C1 and `y` in C2. Compare it with the set `S_3,5`, whose clauses are C3 and C5. Local LCR/KK closure leaves `I_xy` and `I_zw` alive. An external Rust model of construction-time Rules 1–4, using the same-endpoint-label reading of Rule 1, also leaves both alive, along with all 33 vertex-sequences. It processed 190 closure events and left 457 edge-sequences.

After closure, `I_zw` is the only sequence in `S_3,5` whose intersection with `I_xy` stays nonzero after LCR/KK. Its intersection cells are:

| Cell | Bits |
|---|---|
| C1 | `100` |
| C2 | `100` |
| C3 | `100` |
| C4 | `011` |
| C5 | `100` |
| C6 | `011` |
| C7–C11 | `111` each |

Here `1` means the literal occurrence remains possible. The intersection is nonzero and supports the satisfying selection `x,y,z,s,w,x,x,x,x,x,x` across C1–C11.

## Phi-rule issue

In this intersection, the occurrence of `z` in C1 is zero, and C1 is an endpoint cell. The occurrence of `-z` in C4 is zero, and C4 is outside the four endpoint cells C1, C2, C3, and C5. The rule's written “at least one” condition is therefore true, while its explanation uses the stronger case where both zero occurrences are outside the endpoint cells.

Applying the written rule sets this intersection to zero. Since it is the only support for `I_xy` from `S_3,5`, that comparison removes a sequence used by a satisfying solution. This is a counterexample to the local safety of the Phi rule as written. The final answer of the complete method on this input remains unverified, and the status of P versus NP remains open. A version using a “both outside” condition would need separate checking.

## Checks

`flint_phi_rule_counterexample.lean` proves the finite formula is satisfiable, has no pure variables, and that the written condition holds while the both-outside condition fails. It also computes the unique nonzero support for this comparison and shows the written rule removes it. Lean reports no `sorryAx`.

External Rust helpers are in `/Users/aditauqir/Code/pnp-check/`: `flint_phi_saturation.rs`, `flint_phi_real_intersection.rs`, `flint_phi_copies.rs`, and `flint_phi_vertices.rs`. They are outside this repository. The saturation helper applies the construction-time rules before checking the comparison.
