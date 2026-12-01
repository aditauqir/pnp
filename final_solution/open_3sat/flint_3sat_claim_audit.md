<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Flint et al. 3-SAT claim: proof audit

**Status: OPEN.** This is an audit of the proof in the version linked below. It finds a missing implication in the proof of Theorem 4.1. It does **not** give a counterexample to the algorithm or prove its result false.

## Source and scope

I checked Flint, Wickramasinghe, Brasse, and Fowler, [*Determining satisfiability of 3-SAT in polynomial time*, arXiv:1903.10081v9](https://arxiv.org/html/1903.10081v9), dated 1 July 2020. The abstract and §1 claim a deterministic polynomial-time 3-SAT algorithm (HTML lines 23–32). The audit below concerns the stated `S`-set comparison rules and the proof of Theorem 4.1, which Lemma 4.3 uses for the polynomial-time decision claim.

The paper builds one edge-sequence for each compatible pair of literal occurrences from two clauses. Its cells hold candidate literal occurrences from the clauses. The comparison step intersects a target sequence with supported sequences from another `S`-set, unions those intersections cell by cell, and repeats until a full run makes no refinements. The paper calls this fixed-point condition “equivalent” `S`-sets (PDF §3, pp. 15–18; HTML lines 209–251). That is an algorithmic stopping condition; the global support property still needs proof.

## Specific proof gap

Theorem 4.1 claims that at the fixed point every `1` in an edge-sequence `I_{x,y}` has a literal that extends with `x,y` to a full solution `K_C` (PDF §4, pp. 28–36; HTML lines 344–348). Its induction step does not establish this for case 3(ii).

In case 3(ii), the proof considers `x,y,z` that occur as edge-singletons in `I_{x,y}`, where `I_{x,y}` itself survives but no full solution uses all three. After discussing clause deletion, it asserts that the comparisons can remove the unsupported `z` only because there is a compatible family `P_i` of earlier `A`-triples (PDF p. 35; HTML lines 413–419). The proof does not derive that such a `P_i` must exist from the case hypotheses, or prove that all possible ways for `z` to lack a full extension fall into this form.

The next step relies on that assertion: it selects a clause whose negations lie in three distinct cells, removes groups of `S`-sets, truncates sequences, and concludes that comparison on those truncated sequences forces the required bit-change in a full sequence (PDF pp. 35–36; HTML lines 420–431). Earlier text states this clause pattern under additional conditions (PDF p. 34; HTML lines 411–413), but the proof does not establish those conditions for the current case or give a separate argument when they fail. It also does not prove the needed implication from truncated comparison results to the full-length sequence. This is the bridge from local fixed-point data to a full satisfying assignment, so leaving it open leaves Theorem 4.1 unproved in the checked version.

There is a related reason this bridge needs a real argument. One comparison unions intersections coordinate by coordinate (PDF §3, pp. 15–16; HTML lines 217–239). For example, one intersected sequence may support a candidate in cell `C₃` while a different one supports a candidate in `C₄`; their union retains both bits even if no single intersected sequence supports both together. That observation does not refute the eventual fixed-point claim: later comparisons could remove the combination. It does show why per-cell support alone is not already a full-solution witness.

## What is and is not established here

The source explicitly presents the polynomial-time claim and its dependency: Lemma 4.3 begins “By theorem 4.1” and then counts the work of the comparisons (PDF p. 37; HTML lines 433–452). The audit found no issue with that dependency being stated; the problem is that the proof provided for Theorem 4.1 leaves the key case above unsupported. The comparison-count calculation is therefore conditional on the claimed correctness result.

## K₄ probe and implementation gap

The in-repository Rust helper `probes/legacy/flint_k4_probe.rs` builds the odd-charge Tseitin formula on `K₄`: six edge variables, one parity-1 vertex and three parity-0 vertices. It encodes each three-variable XOR relation with four clauses. Exhaustive evaluation confirms `0/64` satisfying assignments. The helper also checks the clauses have no duplicates or pure variables, then constructs the §2 sequences and applies local LCR/K normalization:

```text
initial vertex sequences: 48 total, 48 survive local LCR/K, 0 changed by LCR
initial edge sequences: 984 survive local LCR/K, 0 removed, 720 changed by LCR; S-sets=120
```

Reproduce with `rustc --edition 2021 -O probes/legacy/flint_k4_probe.rs -o probes/legacy/flint_k4_probe && probes/legacy/flint_k4_probe`. This does **not** run §3 comparison or global refinements, so it is not a test of the claimed decision procedure.

Two details block a faithful full implementation from the checked text:

- §3 says refinement actions apply during vertex-sequence construction (PDF p. 12; HTML lines 172–175), but Rules 1–2 are defined for edge-sequences with two endpoint cells (PDF p. 13; HTML lines 181–186). A vertex sequence has one endpoint cell, and the text gives no corresponding Rule 1/2 propagation.
- The Φ rule applies to an intersection when opposite literals have zero entries and an occurrence is outside “the endpoint cells” (PDF p. 16; HTML lines 228–229). When the two S-sets overlap, the text does not specify whether this means the target sequence's endpoint cells, the compared sequence's endpoint cells, or their union. The rule says “at least one” occurrence is outside, then justifies the conclusion using the case where “both” are outside; it does not bridge those conditions.

No global fixed point was computed and no counterexample was verified. The audit remains a proof gap in the checked proof, not a refutation of the algorithm. Resolving these two rule semantics is the next step before running the full K₄ comparison test.
