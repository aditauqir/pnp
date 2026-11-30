<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Flint full-comparison audit [open]

**Status: open.** An external Rust replay of Flint et al.'s printed comparison rules returns UNSAT on the 11-clause formula in [`flint_phi_rule_counterexample.md`](flint_phi_rule_counterexample.md). Exhaustive assignment enumeration finds 188 satisfying assignments. This is a counterexample for the explicit rule readings below. The paper leaves some implementation details open, so this is not a proof about every possible completion of its procedure. P = NP remains open.

## The first unsafe comparison

The default run first compares target edge `I_xy` from `S_1,2` with support edge `I_xz` from `S_1,3`. Both edges use endpoint `x` in C1. In their LCR/KK intersection, the occurrence of `z` in C1 is zero and the occurrence of `-z` in C4 is zero.

C1 is an endpoint cell of both edges. C4 is an endpoint cell of neither. So the written condition, “at least one” zero occurrence outside the endpoint cells, holds, while the explanation's “both” case does not. The intersection still contains the satisfying choice `x,y,z,s,w,x,x,x,x,x,x` for C1–C11. The Phi step discards that intersection.

Because C1 is shared by both edges, the result is the same whether “endpoint cells” means the target's endpoint cells, the other edge's endpoint cells, or their union. The first comparison's zero at C1 is inside all three readings; the zero at C4 is outside all three.

There is a second checked case with disjoint clause pairs: target `I_(z,b)` from `S_1,2` and support `I_(-x,s)` from `S_3,4`. Both endpoint filters pass. Its intersection contains the satisfying choice `y=z=b=s=true`, `x=w=a=c=t=false`. Here `y` is zero at endpoint cell C2, and `-y` is zero at C5, outside all four endpoint cells.

## Full Rust replay

The Rust model is outside this repository at `/Users/aditauqir/Code/pnp-check/flint_full_sim.rs`. It constructs the sequences, closes them under LCR/KK and Rules 1–4, compares every pair of S-sets in both directions, repeats rounds, and applies the stated SAT/UNSAT stopping rule.

| Run | Result |
|---|---|
| Default lexicographic order | UNSAT in round 1; 24 Phi hits, 42 intersections |
| Reversed order | UNSAT in round 1 |
| Target comparison first | UNSAT in round 1 |
| Ten seeded pair/direction orders | UNSAT in every run |
| Disjoint S-set comparisons only | UNSAT in round 1; first false Phi hit contains assignment 166 |
| Phi disabled | SAT after one unchanged round |
| “Both outside” condition | SAT after one unchanged round |

The default first Phi hit contains assignment 143, which sets `x=y=z=w=s=true` and the other variables false. The disjoint-pair hit contains assignment 166, which sets `y=z=b=s=true` and the other variables false. The simulator also reports 33 live vertex sequences and 457 live edge sequences after construction closure, before comparisons.

These runs test several orders; they do not enumerate every possible order. Under the simulator's explicit rules, the updates appear monotone and only remove bits. A finite fixed-point argument may establish order independence, but that argument has not been formalized here.

## Match to the paper

Primary source: [Flint et al., arXiv:1903.10081v9](https://arxiv.org/html/1903.10081v9).

- Initial edge and vertex sequences follow §2, Definitions 2.2 and 2.6.
- LCR and the K rule follow §2, Definitions 2.8 and 2.9.
- Rule 1 propagates among copies with the same signed endpoint literals. This reading matches §4's assertion that copies labelled `I_(x,y)` share zero literals.
- Rule 2 propagates a forbidden triple to the other two endpoint pairs.
- Rule 3 uses the printed condition `m+n != i+j` for copies removed after an edge is zero.
- Rule 4 removes a literal's vertex sequences and updates incident edges when a vertex sequence becomes zero.
- The comparator keeps support edges with the target's endpoint bits, intersects, applies LCR/KK, applies Phi, unions surviving intersections, then refines the target.
- The Phi predicate uses the written OR condition from §3, lines 228–229. The explanation on the next line uses the stronger both-outside case.
- A run stops UNSAT when a clause loses all its vertex sequences, and stops SAT after a full run with no refinement.

The simulator applies vertex updates stated in the paper. The paper does not define Rules 1–2 for vertex sequences in the same detail as for edge sequences. No vertex sequence becomes zero during this formula's construction phase, but later updates still use the simulator's explicit interpretation. This is why the full-loop output is conditional on those readings.

## The “both outside” repair also fails

I also tested the natural repair to Phi: require **both** zero polarities to occur outside the four endpoint cells. The formula is an odd-charge Tseitin system on the Petersen graph. It has 15 edge variables and 10 equations, one at each degree-3 vertex. Each equation is encoded by its four 3-clauses that forbid the wrong parity, for 40 clauses total.

XOR all ten equations. Every edge variable occurs at its two endpoints and cancels; the right sides XOR to 1. The system is therefore inconsistent. `flint_petersen_tseitin.lean` independently enumerates all 32,768 assignments to the generated CNF and proves there are zero models. Lean also checks 40 unique clauses, three distinct variables per clause, and both signs of every variable. No pure-literal, duplicate-clause, or quantum-clause cleanup changes this input.

The external Rust replay with `--both-outside` keeps all 120 vertices and 6,780 edges, completes 36,738,780 intersections with no refinements and no Phi hits, then reports SAT. Every live edge has 1 entries, yet this formula has no solution. Under these simulator readings, that contradicts Theorem 4.1's claim that each surviving 1 belongs to a full solution. The run uses `/Users/aditauqir/Code/pnp-check/flint_general.rs` and `/Users/aditauqir/Code/pnp-check/flint_tseitin_petersen_check.rs`; it is still conditional on the paper's underspecified Rule 1–2 handling for vertex sequences. It does not prove P ≠ NP.

The repository's separate XOR prepass returns UNSAT on the same formula by collecting the ten four-clause parity groups and row-reducing them over GF(2). The full DPLL wrapper also returns UNSAT with zero search nodes. This is an exact result for parity-structured formulas, not unrestricted 3-SAT.

`flint_phi_preservation_contract.lean` states the local invariant needed to justify the stronger Phi test: if each input edge retains every assignment-true literal outside its own endpoints, their intersection cannot have both polarities zero outside all four endpoint cells. The full simulator failure shows that this local condition alone does not establish global completeness.

## Lean checks and literature

[`flint_phi_rule_counterexample.lean`](flint_phi_rule_counterexample.lean) checks the two finite intersections, satisfying choices, endpoint filters, and Phi predicates. It does not formalize the full Rust loop.

[`flint_phi_both_outside.lean`](flint_phi_both_outside.lean) proves a general local fact: if both edge sequences start from endpoints chosen by one satisfying assignment and only LCR steps follow, the true polarity remains available outside the four endpoint cells. Thus both polarities cannot each have a zero occurrence outside. This theorem assumes no prior cross-S-set refinements; it does not prove the full SAT method correct.

[`flint_petersen_tseitin.lean`](flint_petersen_tseitin.lean) exhaustively checks the unsatisfiable 40-clause Petersen instance. [`flint_phi_preservation_contract.lean`](flint_phi_preservation_contract.lean) proves the conditional preservation lemma used to state the stronger Phi rule's local requirement.

A focused Pi/Exa search returned the arXiv paper and an earlier viXra version, but no separate critique of this exact mismatch. The search was narrow, so it does not establish novelty.

## Reproduce

Run the full model outside the repository:

```sh
rustc --edition=2021 -D warnings -O /Users/aditauqir/Code/pnp-check/flint_full_sim.rs -o /tmp/flint_full_sim
/tmp/flint_full_sim
/tmp/flint_full_sim --disjoint-only
/tmp/flint_full_sim --reverse
/tmp/flint_full_sim --no-phi
/tmp/flint_full_sim --both-outside
```

Run the larger Petersen check with:

```sh
rustc --edition=2021 -D warnings -O /Users/aditauqir/Code/pnp-check/flint_general.rs -o /tmp/flint_general
rustc --edition=2021 -D warnings -O /Users/aditauqir/Code/pnp-check/flint_tseitin_petersen_check.rs -o /tmp/flint_tseitin_petersen_check
/tmp/flint_tseitin_petersen_check
```

The source-to-model notes and full output are at `/Users/aditauqir/Code/pnp-check/flint_full_sim_notes.md`. No result here proves P ≠ NP, and the P = NP goal remains open.
