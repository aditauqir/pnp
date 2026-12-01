<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Polynomial-calculus certificate route

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

**Status: OPEN.** Low-degree algebraic refutations are exact certificates for UNSAT, but known random 3-CNF families need linear refutation degree in this proof system. This blocks a low-degree polynomial-size route; it does not block other SAT algorithms.

## Candidate

Over a field such as `F₃`, represent each variable by `xᵢ²−xᵢ=0`. For a clause `C`, let `q_C` be the product of its literal-false indicators: use `1−xᵢ` for a positive literal and `xᵢ` for a negated literal. Then `C` is true exactly when `q_C=0`.

The formula is unsatisfiable exactly when these polynomials and the Boolean equations have no common zero. The Boolean equations force every root over the algebraic closure to be 0 or 1, so UNSAT has no common root there. The weak Nullstellensatz gives a certificate; because its coefficient equations are linear over `F₃`, a solution over the algebraic closure also gives one over `F₃`. The paper uses the equivalent `±1` encoding, related by an affine variable change. UNSAT therefore has a certificate

```text
1 = Σ_C p_C q_C + Σ_i r_i (x_i² − x_i).
```

At a fixed degree `d`, searching for such a certificate is linear algebra over the field. After reducing by the Boolean equations, the table has `Σ_{j≤d} binom(n,j)` multilinear monomials. This is polynomial for fixed `d`, but exponential when `d` is a positive fraction of `n`. A low-degree certificate proves UNSAT; failure to find one does not prove SAT.

## Known obstruction for this proof system

Ben-Sasson and Impagliazzo prove that for every constant clause density `Δ>0`, random `k`-CNF formulas have linear Polynomial Calculus refutation degree with high probability over fields of characteristic greater than two; see their [Theorem 1.2 and §4](https://www.ias.edu/sites/default/files/math/csdm/10-11/ebensasson_random_cnfs_are_hard.pdf). Their paper also gives an exponential proof-size consequence for linear degree. This applies to ordinary random 3-CNF clauses, not only to parity-gate formulas.

Take `m=6n` independent random 3-clauses with three distinct variables. For any fixed assignment, a clause is satisfied with probability `7/8`, so

```text
E[number of satisfying assignments] = 2^n (7/8)^(6n)
                                  = (235298/262144)^n → 0.
```

Markov's inequality says these formulas are UNSAT with high probability. Combining that with the theorem, a constant-density random 3-CNF is, with high probability, an UNSAT formula whose Polynomial Calculus refutation needs degree `Ω(n)` and exponential size. Thus enumerating only polynomially many low-degree monomials cannot give a complete UNSAT procedure for this proof system. The input has `Θ(n log n)` bits under ordinary variable-index encoding, so exponential-in-`n` proof size is still super-polynomial in the input length.

## Small external check

The Rust probe `probes/legacy/pc_degree_probe.rs` builds a fixed-seed 8-variable, 48-clause 3-CNF, checks every assignment, and searches certificate spans over `F₃` using the Boolean quotient. Seed 2 is UNSAT; its first certificate in this monomial search appears at degree 4. This is a finite encoding check, not evidence for the asymptotic theorem. Run it with:

```sh
rustc --edition=2021 -O probes/legacy/pc_degree_probe.rs -o probes/legacy/pc_degree_probe
probes/legacy/pc_degree_probe
```

The route remains open: an exact general solver could use another proof system, find SAT models directly, or exploit a different structure. Nothing here proves that P≠NP or that all algebraic methods fail.
