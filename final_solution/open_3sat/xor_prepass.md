# XOR and small-nullity SAT prepass

Status: open route. This is an exact fast path for formulas with useful parity clauses or a small remaining solution space. It does not decide every 3-CNF.

## Method

A 3-clause on three different variables excludes one assignment. Four clauses on the same variables exclude all four assignments of one parity, which is exactly one XOR equation. Lean theorem `four_clauses_are_exactly_xor` checks this truth-table equivalence for both right-hand sides.

The Rust code extracts every complete parity group it finds, then row-reduces those equations over GF(2). A conflict proves the CNF unsatisfiable. If the equations are consistent and cover every clause, the CNF is satisfiable. Otherwise, let `d` be the number of free variables left by elimination. When `d <= floor(log2 S)`, where `S = clauses + literals + active variables + 1`, it checks all `2^d` assignments against the full original formula. It returns `Some(answer)` only when that exact check settles the result. For larger `d`, it returns `None`, meaning a complete solver must keep working.

The matrix has `q` equations and `v` active variables, with `v` no larger than the number of literal occurrences. Elimination uses `O(q v^2)` Boolean operations. The small-nullity path checks at most `S` assignments, each against the input formula, so both paths take polynomially many operations in the explicit formula size. Unused declared variables are compacted away. The current Rust API does not parse or formally bound arbitrary-length DIMACS variable identifiers.

## Checks

The external Rust probe is `/Users/aditauqir/Code/pnp_xor_probe/probe.rs`; it imports `xor_prepass.rs`. Run it with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp_xor_probe/probe.rs -o /tmp/pnp_xor_probe
/tmp/pnp_xor_probe
```

It checked parity formulas on 3-regular Möbius ladders up to 192 vertices, 288 variables, and 768 clauses. Odd total charge is inconsistent because each edge variable occurs twice; zero charge has the all-false model. It also compared every one of the 256 formulas over three variables and eight signed 3-clauses with brute force, checked parity formulas with extra tautological and contradictory clauses, and confirmed that a 20-variable residual case returns `None`. A huge declared variable count with only 12 active variables did not enlarge the matrix.

The Lean theorem proves the local four-clause encoding. The finite Rust checks do not prove the implementation for every formula. General formulas with many free variables and no useful parity groups still need another exact method.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
