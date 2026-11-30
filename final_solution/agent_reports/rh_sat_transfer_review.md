<!-- SPDX-License-Identifier: AGPL-3.0-only | independent review -->

# Independent review: RH-to-SAT transfer

## Scope

Reviewed `final_solution/open_3sat/rh_method_transfer.md` and `rh_cover_lift.lean`, and compared the RH summary with Alpöge's note, the Lean FRO/Mathlib statement, and Michael Rubinstein's outline of the shorter proof. I did not rebuild or inspect all 17 million lines of the RH archive.

## Findings

The attribution is accurate with one useful distinction: Alpöge says he discovered the proof while working with Claude, and credits Claude with suggesting the square-root lift-chain length. That supports “Alpöge's proof with Claude,” not sole authorship by Claude. The Lean and Mathlib communities publicly say the formal statement and proof passed their stated checks. Rubinstein's newer document is an explanatory outline of the shorter Lean rewrite; it outlines three deep theorems and their inputs rather than supplying a complete human-readable derivation.

The summary of the RH mechanism is substantially accurate. The outline describes repeated theta lifts giving a gain linear in the lift count, accumulated costs quadratic in that count, and a Gram determinant bounded above and below relative to a shared main term. Balancing at about the square root is specific to the number-theoretic construction. It does not by itself suggest an operation on CNF formulas.

The K4 example is correct. Every base edge variable occurs in two vertex equations, so XOR-summing the four equations cancels the left side while leaving an odd right side. The listed two-sheet cover switches the sheets on edge (0,1); each lifted edge still appears twice. The copied charge now has even total, and mask 70 satisfies the eight lifted parity equations. Each equation's four clauses exclude exactly the assignments of wrong parity. Lean checked the CNF/parity equivalence over all 64 base and 4096 lifted assignments, the base unsatisfiability, and the lifted witness. I reran Lean v4.36.0 in the repository; it succeeded, with `propext` reported for the two checked theorems.

This falsifies only the naive transfer “take a graph cover and expect an odd-parity obstruction to accumulate.” It does not falsify the RH method: automorphic theta lifts are not graph covers, and the example gives no reason every SAT-specific lift must lose its obstruction.

## Closest faithful SAT analogue

The one-sided positivity step has a simple exact analogue. If `u(a)` counts clauses false under assignment `a`, then `Z_F(t) = sum_a t^u(a)` has nonnegative coefficients and constant term equal to `#SAT(F)`. SAT is equivalent to that term being positive. This is mathematically correct but not an algorithm: evaluating the sum directly visits up to `2^n` assignments, and extracting the coefficient is the #SAT task itself. The missing result would be a polynomial-size representation or evaluation method for that term on unrestricted 3-CNF.

## Suggested wording and next question

The sentence “I found no theorem in the proof” is stronger than this review can support without auditing the full archive. Safer wording is “The author's note, the checked proof summaries, and the reviewed outline give no SAT reduction or SAT algorithm.”

The next concrete question is whether a SAT-specific lift can preserve an explicit unsatisfiability witness while accumulating a measure that has a polynomial-size representation and a provable polynomial cost. No such map or bound was found in this review. The graph-cover counterexample is a useful rejection of one simple route, not a lead to a general polynomial solver.

## Sources

- [Alpöge's note](https://alpo.ge/remark.pdf)
- [Lean FRO and Mathlib statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
- [Rubinstein's outline of the shorter proof](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf)
- [MIT verification record for the shorter proof](https://math.mit.edu/~drew/shortgrh/)
