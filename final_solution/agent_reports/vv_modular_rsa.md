<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Valiant–Vazirani and modular SAT counts

## Conditional result

On the zero-or-one solution promise, counting modulo any integer `p > 1` decides existence: residue `1` means one solution; residue `0` means none. Lean checks this arithmetic in [`open_3sat/vv_modular_unique.lean`](../open_3sat/vv_modular_unique.lean).

Valiant–Vazirani randomly adds GF(2) inner-product constraints. For an `n`-variable satisfiable formula, their reduction produces a unique-solution formula with probability at least `1/(4n)`; for an unsatisfiable input every output remains unsatisfiable. Thus a polynomial-time counter that is correct only on zero/one-solution inputs would give an RP algorithm for SAT: repeat the hashes and accept if any residue is nonzero. Since SAT is NP-complete, this gives `NP = RP`, not a deterministic proof of `P = NP`. The original paper says deterministic reductions to UniqueSAT are open and shows a relativization barrier; it does not say derandomizing the hash is equivalent to `P = NP`.

This narrows the inclusion–exclusion target from exact `#SAT` to a promise counter, but does not supply the missing contraction. The existing coefficient table can still be dense on a unique-solution formula: one positive unit clause per variable has one model and `2^n` distinct coefficients, each `+1` or `-1`, hence nonzero modulo every prime. This blocks sparse explicit-table evaluation; a compact factored contraction remains unproved.

## Recent affine-isolation barrier

An October 2026 arXiv preprint by Ben Daniel claims that any polynomial-size, input-dependent isolator which outputs explicit affine equations and succeeds with probability `Ω(n^-δ)` for a fixed `δ < 1` on every circuit whose nonempty solution set is affine implies `NP ⊆ P/poly`. It does not cover the Valiant–Vazirani `Θ(1/n)` endpoint, arbitrary UniqueSAT algorithms, or a modular counter that does not output affine filters. The result is a scope warning for attempts to improve affine hashing; it does not derandomize Valiant–Vazirani or prove `P ≠ NP`. This is an arXiv preprint, not independently verified here. [Ben Daniel, arXiv:2610.11432](https://arxiv.org/abs/2610.11432).

## RSA benchmark and lower-bound scope

The multiplier CNFs in [`rsa_factor_scale_probe.md`](rsa_factor_scale_probe.md) are a useful unique-witness test ladder. Their planted assignments are unique because the semiprime has only the two prime-factor orders, `p < q` keeps one, and each Tseitin gate output is forced. This says nothing about unrestricted SAT contraction: a solver that passes these structured cases has not handled the hard worst cases.

Be careful with “prove FACTOR is not in P”: it mixes a search problem and a language. The ordinary language “N is composite” is in P. In contrast, the language “does N have a divisor in [2,k]?” is in NP, so a superpolynomial lower bound for that language would prove `P ≠ NP`. Factoring itself is a search problem in `FNP`; proving it is not in `FP` would also imply `P ≠ NP`, since `P = NP` lets us find a witness by asking NP decision queries for its prefixes. A lower bound for IE contraction or prefix-DP is useful only after its model is specified, and only rules out that model unless it covers all polynomial-time algorithms. No such lower bound is established here.

## #P claim check

The standard counting-complexity reference says `#P = FP` implies `P = NP`, while the reverse implication is not known. A 2026 arXiv manuscript claims `P = NP ⇒ #P = FP`, but its stated exhaustive dichotomy does not justify that conclusion: an arbitrary SAT decider is not shown to be either local or to compute the topological invariant, and a lower bound for subcube-query algorithms is applied to all algorithms. This is my proof audit, not a formal disproof of every possible route to that implication. I do not use the manuscript as an established theorem.

## Sources

- L. Valiant and V. Vazirani, [“NP is as easy as detecting unique solutions”](https://ics.uci.edu/~vazirani/ValVaz.pdf), Theorem 1.1 and Corollary 1.2; see also its open-problems section.
- S. Arora and B. Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), §9.1, which states that the converse `P = NP ⇒ #P = FP` is unknown in that edition.
- M. Alasli, [“Topological Collapse: P = NP Implies #P = FP via Solution-Space Homology”](https://arxiv.org/abs/2603.22211), arXiv manuscript, March 2026. Its Lemma 3.1 and proof of Theorem 1.1 are the steps audited above.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
