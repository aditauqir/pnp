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

Applying the written rule sets this intersection to zero. Since it is the only support for `I_xy` from `S_3,5`, that comparison removes a sequence used by a satisfying solution. The full Rust replay now returns UNSAT on this formula under its explicit rule readings; see [`flint_full_comparison_audit.md`](flint_full_comparison_audit.md). The paper leaves some implementation details open, so the full-run claim is conditional. P = NP remains open. The “both outside” case has a separate local Lean check.

The Lean file also checks a disjoint-pair example: target `I_(z,b)` from C1/C2 and support `I_(-x,s)` from C3/C4. Both endpoint filters pass, and the intersection keeps the satisfying selection `y=z=b=s=true`, `x=w=a=c=t=false`. Here `y` is zero at C2, an endpoint cell, and `-y` is zero at C5, outside all four endpoint cells. So the written OR condition fires, while the both-outside condition does not. The pairs use four distinct clauses, avoiding shared-cell ambiguity.

## Full-loop replay

An external Rust model at `/Users/aditauqir/Code/pnp-check/flint_full_sim.rs` runs the construction closure, all S-set comparisons and directions, and repeated rounds. Under the printed OR rule and the explicit readings listed in its companion notes, it returns **UNSAT in round 1** for this formula. Exhaustive assignment enumeration gives 188 satisfying assignments. The first lexicographic Phi hit is `I_xy` against `I_xz`; their intersection contains the satisfying assignment `x=y=z=w=s=true`.

The result was reproduced under reversed, target-first, and ten seeded pair/direction orders. The simulator also returned UNSAT when restricted to disjoint S-set comparisons. With Phi disabled, or with the stronger both-outside condition, it completed a round with SAT and no refinements. These are runs of an explicit Rust model, not a Lean proof of the whole program.

The paper does not say how Rules 1–2 apply to vertex sequences. The model follows the edge rules as written and applies the stated vertex updates; all 33 vertex sequences survive construction. So treat the full-loop output as conditional on those explicit readings. It is evidence against the written OR rule and the paper's preservation argument, not a proof that P ≠ NP. The P = NP goal stays open.

## Checks

`flint_phi_rule_counterexample.lean` checks both finite intersections, the satisfying selections, the endpoint filters, and the written OR versus both-outside conditions. It also proves that the selected literals survive every initial edge sequence. `flint_phi_both_outside.lean` proves the stronger local LCR fact. Lean reports only standard axioms for these files; there is no `sorryAx`.

`flint_formula_count.lean` independently checks all 512 assignments to the nine variables and proves this formula has exactly 188 models. Its proofs use kernel reduction and have no `sorryAx`.

Rebuild the full replay outside this repository with `rustc --edition=2021 -D warnings -O /Users/aditauqir/Code/pnp-check/flint_full_sim.rs -o /tmp/flint_full_sim && /tmp/flint_full_sim`. The source mapping, output, and limits are in `/Users/aditauqir/Code/pnp-check/flint_full_sim_notes.md`.
