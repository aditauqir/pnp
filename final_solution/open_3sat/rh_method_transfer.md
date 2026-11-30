<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# What the recent Riemann proof suggests for this work

On 20 November 2026, Levent Alpöge announced a Lean proof of RH and GRH for Dirichlet L-functions, saying he found it while working with Claude. The Lean and Mathlib communities later said they had checked the statement and proof with Lean's kernel and other checkers. Clay's page still labels RH “Active” as of this check. [Author's note](https://alpo.ge/remark.pdf) · [Lean community statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [verification record](https://math.mit.edu/~drew/grh/) · [Clay status](https://www.claymath.org/millennium/riemann-hypothesis/).

## What the proof report says

The original Lean archive has about 17 million lines. The verification report records that the theorem matches Mathlib's RH statement, the project builds, and Lean's kernel plus other checkers accept the exported proof. A shorter version appeared on 25 November: the readable edition has 803 files and the compact edition 794. Both versions passed the recorded proof checks. This is evidence for the formal theorem; the Clay page has not changed its prize-status label.

The author's four-page note is a strategy sketch, not a readable derivation of every step. It says the work started from two ideas in a toy model. Fourier analysis there suggested a determinant with a useful sign. The argument then adapted Stepanov's multiplicity method to number fields and iterated theta lifts, with a chain length on the order of the square root of the prime-sum length. These steps use zeta functions, automorphic forms, and prime-counting structure.

## What can transfer

The author's note, checked proof summaries, and reviewed outline give no SAT reduction or SAT algorithm. I did not audit all 17 million lines of the RH archive.

The transferable workflow is: build a small model, identify an invariant, prove why it survives in the full setting, then check the formal statement independently. The parity formulas in [`flint_tseitin_family.md`](flint_tseitin_family.md) are small stress cases for 3-SAT. They currently disprove the simulator's tested local rule on the cube, but they do not give a general invariant or a polynomial-time solver.

## Transfer attempt: repeated lifts for SAT

Michael Rubinstein's newer outline follows the shorter Lean rewrite and makes the mechanism more concrete; he says he extracted it with Claude, Codex and Gemini. A chain of theta lifts gains `m × rem`, while denominator costs grow about `m²`; choosing `m ≈ √x` balances them. A global Gram determinant connects short vectors at all conjugates to an arithmetic lower bound. These are automorphic and number-theoretic inputs, not generic properties of iteration. The outline is a study guide: it states and sketches three deep theorems, but does not prove all their inputs. [Rubinstein's outline](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf) · [author's note](https://alpo.ge/remark.pdf).

I tested the closest simple SAT analogue: repeatedly lift a parity system to graph covers and hope each lift accumulates an unsatisfiability signal. Start with the odd-charge Tseitin system on `K4`. Its six edge bits occur twice in the four vertex equations, so summing the equations gives `0 = 1`. Encoding each parity equation by four 3-clauses gives an unsatisfiable 3-CNF with 6 variables and 16 clauses.

A connected two-sheet cover that switches sheets on one edge has 12 edge bits and 32 clauses. Copying the odd charge to both lifts makes the total charge even, and the lifted formula is satisfiable. A Rust enumeration finds no base model and finds a lifted model. Lean checks that the CNFs match their parity systems on every assignment, that the base has no model, and that assignment mask 70 satisfies the lift. See [`rh_cover_lift.lean`](rh_cover_lift.lean). So the naive graph-cover operation loses the obstruction instead of amplifying it. This does not refute the RH method; it rules out this direct SAT translation.

I also checked the RH proof's one-sided positivity idea. For a 3-CNF F, let `u(a)` count its false clauses on assignment `a`, and define `Z_F(t) = Σ_a t^u(a)`. Its coefficients are nonnegative, and its constant term is exactly the number of satisfying assignments. Thus SAT asks whether that term is positive. There is a literal size/divisibility analogue: if `N = #SAT(F)`, then `0 ≤ N ≤ 2^n`, so `N mod (2^n + 1) = 0` exactly when F is unsatisfiable. [`rh_count_modulus.lean`](rh_count_modulus.lean) checks this numeric lemma. Computing the full residue would give the exact count; SAT needs only a zero/nonzero test, which may be cheaper. The direct sum still visits up to `2^n` assignments. The missing step is a polynomial-size way to prove or test zero without expanding assignments. I do not have one.

One reason the analogy breaks is that repeating a Boolean satisfaction indicator cannot amplify it: for `P ∈ {0, 1}`, `P^m = P`. The RH proof's gain comes from distinct spaces and its arithmetic divisibility theorem. A SAT version would need a polynomial-size lift that preserves a global unsatisfiability witness and adds a measurable gain at each step, plus a matching size bound. I have no such construction yet. The current concrete result is a failed transfer test, not a lead to a general polynomial-time solver.

This is a research note, not a claim that the Riemann proof's mathematics transfers to SAT. The target remains one correct polynomial-time algorithm for every 3-SAT input.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
