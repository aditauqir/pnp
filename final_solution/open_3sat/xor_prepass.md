# XOR-only SAT prepass

Status: open route. This is an exact polynomial fast path for formulas encoded entirely as complete parity groups. It is not a solver for general 3-SAT.

## Rule

A 3-clause with three distinct variables excludes exactly one assignment to those variables. Four clauses on the same three variables form an XOR equation when their four excluded assignments have the same parity. The Lean theorem `four_clauses_are_exactly_xor` checks this truth-table equivalence for both right-hand sides.

`xor_prepass.rs` groups clauses by variable set. It accepts a group only when all four clauses for one forbidden parity occur once. If every clause belongs to such a group, it builds a binary linear system and uses Gaussian elimination. It returns `Some(true)` or `Some(false)` only for this recognized class. It returns `None` for other formulas, so a complete SAT solver must continue with another exact method.

The row system has `q` equations and `v` active variables, with `v ≤ 3q`. The simple elimination uses `O(q v²)` bit entries and `O(q v²)` Boolean operations, plus polynomial-time clause grouping. Unused declared variables are removed before building the matrix. This is a bound for the abstract procedure; the current Rust API does not include or formally bound parsing arbitrary-length DIMACS identifiers.

## Check

The Rust probe is outside the repository at `/Users/aditauqir/Code/pnp_xor_probe/probe.rs`; it imports this source file. Run it with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp_xor_probe/probe.rs -o /tmp/pnp_xor_probe
/tmp/pnp_xor_probe
```

It checked odd-charge and zero-charge parity formulas on 3-regular Möbius ladders with up to 192 vertices, 288 variables, and 768 clauses. The odd total charge is inconsistent because every edge variable occurs twice; zero charge has the all-false assignment. It also checked all 256 subsets of the eight signed clauses on three variables against brute force: every SAT answer returned by the prepass matched, and the ordinary single-clause case returned `None`. A huge declared variable count with only 12 active variables also returned the correct answer without allocating by the declared count.

The Lean theorem proves the four-clause encoding only. The Rust checks do not prove the general Gaussian-elimination implementation, and this route leaves arbitrary non-XOR clauses unresolved.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
