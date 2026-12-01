<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Finding exchangeable variable classes

**Status: OPEN.** A deterministic polynomial pass can find some useful symmetry classes from raw 3-CNF. The class count can grow to `n`, so this does not give a polynomial solver for arbitrary 3-SAT.

## Candidate pass

Normalize each clause and treat the input as a clause multiset. For every variable pair `(u, v)`, swap their names throughout the formula and compare the normalized clause sets. Duplicate clauses do not matter. Add an edge `uv` when the swap preserves the formula. Return the connected components of this graph as variable classes.

This is sound: every edge is a verified formula automorphism. The swaps along a connected graph generate every permutation of its vertices, so each returned class can be permuted freely, independently of the other classes. Testing all pairs and comparing formulas takes polynomial time, for example `O(n^2 M log M)` for 3-CNF. The orbit count is `∏_j (m_j + 1)` for class sizes `m_j`. This may still be exponential when the number of classes grows with `n`.

## Implementation

`dpll.rs` now calls `symmetry_prepass.rs` after the affine prepass. It tests one assignment per orbit and returns `UNSUPPORTED` if the raw tuple count exceeds a cubic bound in the normalized formula size. DPLL then continues its ordinary search. The check verifies exact clause-set symmetries; it can miss semantic symmetries or groups with no individual transpositions.

The external full-solver probe `probes/pnp-check/sat-symmetry/full_solver_probe.rs` checks a satisfiable positive-triples formula and an unsatisfiable formula with both positive and negative triples. At `n=20`, each is settled before any DPLL branching: SAT and UNSAT respectively, both with zero DPLL nodes.

## Checks on examples

An Rust probe at `probes/legacy/symmetry_partition_probe.rs` applies the swap tests directly to normalized clause multisets. With pairwise at-most-one on 8 variables it returns one class of size 8 and 9 representatives. On the two-class family

```text
∧_(i<j,k) (¬x_i ∨ ¬x_j ∨ ¬y_k)
```

with 4 variables in each class, it returns sizes `[4, 4]` and 25 representatives. These are the full symmetric classes used in [`product_symmetry_route.md`](product_symmetry_route.md).

## Adversarial cyclic family

For `n ≥ 5`, define

```text
F_n = ∧_(i mod n) (¬x_i ∨ x_(i+1) ∨ x_(i+2)).
```

The probe at `n = 12` returns 12 singleton classes, hence 4096 representatives for the class-count method. It independently verifies that all 12 rotations preserve the formula. In fact, its polarity-preserving variable-permutation automorphism group is exactly the cyclic rotations: each clause has a unique negative variable, which must map its anchor to the next anchor; the unordered positive pair forces the images of the next two indices to be the next two indices in order (the swapped order contradicts the following clause for `n ≥ 5`). Thus no variable transposition is available, despite a nontrivial global symmetry.

The formula is true exactly on cyclic bit strings avoiding `100`. Concatenating any choices of the blocks `110` and `101` gives `2^(n/3)` distinct satisfying assignments when 3 divides `n`. Since each rotation orbit has at most `n` assignments, there are at least `2^(n/3)/n` satisfying-assignment orbits. This lower bound is exponential. At `n = 12`, the probe finds 323 satisfying assignments and 32 rotation orbits; all 16 assignments from the block construction satisfy the formula.

So extending the pass from transposition classes to the entire easily visible cyclic group still leaves exponentially many assignment orbits on this family. This refutes the idea that a nontrivial variable orbit, by itself, is enough for polynomial orbit counting. It does not rule out other representations or algorithms.

## Follow-up: eliminate count factors

The exponential orbit count does not block low-width factor elimination. [`symmetry_quotient_dp.md`](symmetry_quotient_dp.md) groups clauses into factors and eliminates class-count variables. On `F_n` at `n=30`, the current solver uses 240 initial factor-table cells and returns a checked SAT model without DPLL branches. This is a positive result for that family; it gives no bound for dense quotient graphs.

## Reproduction

```sh
rustc --edition=2024 -D warnings -O probes/legacy/symmetry_partition_probe.rs -o probes/legacy/symmetry_partition_probe
probes/legacy/symmetry_partition_probe
```

The finite probe checks the listed examples and counts. `symmetry_orbits.lean` proves that adjacent-swap-invariant predicates need only one assignment per true-count, and gives the two-class version used by orbit compression. Its checks assume the predicate invariance; they do not verify the Rust code. The general class soundness and cyclic lower bound follow from the group-generation and block arguments above; neither proves a lower bound against other SAT algorithms. The route remains open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
