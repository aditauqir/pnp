<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Audit: Asher et al. 3-SAT claim

**Status: OPEN.** The paper claims a deterministic polynomial-time 3-SAT algorithm. This audit finds that its stated local-descent lemma is false on a four-clause satisfiable formula. This refutes that proof step, not P = NP or every possible algorithm.

## Source checked

The [Zenodo record](https://doi.org/10.5281/zenodo.17565045) lists a 2025 preprint, version 1.0.0. Its [75-page PDF](https://zenodo.org/records/17565046/files/P=NP%20Unified%20Torsion%20Proof%20-%20v1.pdf?download=1) claims to decide 3-SAT by local descent on a rational potential, with a fixed reparametrization menu for plateaus and a local contradictory-core output for UNSAT.

The relevant claims are in §§1.4–2.5 and 3, Appendix B (pp. 52–54), Appendix C (pp. 55–57), and Appendix D (pp. 58–60). The PDF was text-extracted and pages 25, 56, and 59 were rendered and inspected.

## Counterexample to Lemma 2.1

The paper defines `Φ = U + F/B`, where `U` is the number of unsatisfied clauses, `B = n^4`, and each clause's three literal weights are 1, 2, and 3. Lemma 2.1 on PDF p. 25 claims that if any clause is unsatisfied, the selected single-variable flip reduces `Φ` by at least `1/B`.

Use these clauses, with variables `x,y,z`:

```text
C0 = ( x ∨  y ∨  z)
C1 = (¬x ∨  y ∨  z)
C2 = ( x ∨ ¬y ∨  z)
C3 = ( x ∨  y ∨ ¬z)
```

At assignment `000`, only `C0` is unsatisfied. Flipping `x`, `y`, or `z` makes `C1`, `C2`, or `C3` the sole unsatisfied clause, respectively. Thus `U` remains 1. A fully false 3-literal clause contributes `1+2+3=6` to the stated sum `F`, regardless of which clause it is. Since `B=3^4=81`, every candidate flip has the same scaled potential:

| Assignment | Sole unsatisfied clause | `U` | `BΦ = 81U + F` |
|---|---|---:|---:|
| `000` | `C0` | 1 | 87 |
| `100` | `C1` | 1 | 87 |
| `010` | `C2` | 1 | 87 |
| `001` | `C3` | 1 | 87 |

But `111` satisfies all four clauses. So `000` is a non-solution where none of the three permitted flips strictly decreases the paper's potential. Choosing the minimum post-flip value cannot make the decrease claimed by Lemma 2.1. The Lean check in [`asher_local_descent.lean`](asher_local_descent.lean) proves these counts and the equal-potential result by kernel-checked finite computation; `#print axioms` reports only `propext`.

The potential is written two different ways in the PDF: one display uses a minimum literal weight per unsatisfied clause, while later definitions use the sum of false-literal weights. This example still has equal potential after each flip under either version: the minimum is 1 for each sole unsatisfied clause, and the sum is 6.

## Other proof gaps in the checked version

- Lemma 2.2 (§2.2, PDF pp. 26–27) asserts that some reparametrization must expose descent. Its proof says that failure for all listed transforms would imply that all clauses are satisfied or identically unsatisfied; it does not prove that implication or define a polynomial-size transform list with that property.
- Appendix C's G3 gadget (PDF pp. 56–57) does preserve satisfiability under projection. Its preservation argument does not prove the separate claim that applying the gadget creates a lower-potential flip. The escape proof asserts this from the gadget's guard clauses.
- Appendix D (PDF pp. 58–60) says a plateau makes a constant-size neighborhood inconsistent and then says a resolution refutation follows. No derivation is supplied from the plateau condition to that inconsistency. The listed extractor itself returns `FAIL` if it cannot find a resolvable pair, while the text only asserts this branch is unreachable.
- Appendix B (PDF pp. 52–54) is not a formal proof. The Lean and Isabelle sections contain `sorry` placeholders; definitions for the potential, transition relation, plateau, and core are incomplete.

## Result for this project

This version does not establish a polynomial-time 3-SAT algorithm. The concrete check disproves its stated strict-descent lemma, and the plateau and UNSAT-core steps remain unsupported in the checked text. It does not prove `P ≠ NP`. Keep this folder open and do not use the preprint as a solved result.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
