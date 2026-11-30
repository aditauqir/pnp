<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# What the recent Riemann proof suggests for this work

On 20 November 2026, Levent Alpöge announced a Lean proof of RH and GRH for Dirichlet L-functions. The Lean and Mathlib communities later said they had checked the statement and proof with Lean's kernel and other checkers. Clay's page still labels RH “Active” as of this check. [Author's note](https://alpo.ge/remark.pdf) · [Lean community statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/) · [verification record](https://math.mit.edu/~drew/grh/) · [Clay status](https://www.claymath.org/millennium/riemann-hypothesis/).

## What the proof report says

The original Lean archive has about 17 million lines. The verification report records that the theorem matches Mathlib's RH statement, the project builds, and Lean's kernel plus other checkers accept the exported proof. A shorter version appeared on 25 November: the readable edition has 803 files and the compact edition 794. Both versions passed the recorded proof checks. This is evidence for the formal theorem; the Clay page has not changed its prize-status label.

The author's four-page note is a strategy sketch, not a readable derivation of every step. It says the work started from two ideas in a toy model. Fourier analysis there suggested a determinant with a useful sign. The argument then adapted Stepanov's multiplicity method to number fields and iterated theta lifts, with a chain length on the order of the square root of the prime-sum length. These steps use zeta functions, automorphic forms, and prime-counting structure.

## What can transfer

I found no theorem in the proof or its verification report that reduces SAT to RH, or gives a SAT algorithm. That is my conclusion from the reviewed sources, not a statement made by the RH authors.

The transferable workflow is: build a small model, identify an invariant, prove why it survives in the full setting, then check the formal statement independently. The parity formulas in [`flint_tseitin_family.md`](flint_tseitin_family.md) are small stress cases for 3-SAT. They currently disprove the simulator's tested local rule on the cube, but they do not give a general invariant or a polynomial-time solver.

This is a research note, not a claim that the Riemann proof's mathematics transfers to SAT. The target remains one correct polynomial-time algorithm for every 3-SAT input.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
