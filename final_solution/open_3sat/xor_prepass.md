# XOR and small-nullity SAT prepass

Status: open route. This is an exact fast path for formulas with useful parity clauses, a residual that becomes 2-CNF after an affine basis change, or a small remaining solution space. It does not decide every 3-CNF.

## Method

A unit clause fixes one bit, so it is one linear equation. For two distinct variables, two clauses that exclude one parity class also give one XOR equation. Four 3-clauses on three distinct variables that exclude one parity class give a 3-variable XOR equation. Lean file [`xor_clause_family.lean`](xor_clause_family.lean) checks both truth tables and the unit equation.

The Rust code extracts unit equations and complete 2-variable and 3-variable parity groups, then row-reduces them over GF(2). If the equations conflict, the CNF is unsatisfiable. If they are consistent and cover every clause, it is satisfiable. Otherwise, it writes each original variable as an affine form in the free bits. It greedily selects independent forms that occur in residual clauses, fills any missing basis rows with standard coordinates, and rewrites the clauses. When every remaining clause becomes 2-CNF on single coordinates, iterative strongly connected components solve it exactly and the model is mapped back. If this route does not apply, let `d` be the number of free variables left. When `d <= floor(log2 S)`, where `S = clauses + literals + active variables + 1`, it checks all `2^d` assignments against the full formula. For larger `d`, it returns `None`, so a complete solver must keep working.

`dpll.rs` calls the model-returning version first. It expands the sparse values for variables used by clauses, checks the resulting model, and returns it when the prepass settles SAT. If the prepass returns `Unsupported`, DPLL continues its full search.

The matrix has `q` equations and `v` active variables, with `v` no larger than the number of literal occurrences. Elimination uses `O(q v^2)` Boolean operations. Basis selection, matrix inversion, and rewriting use polynomially many Boolean operations. The 2-SAT graph has at most twice the nullity vertices and a linear number of edges in the residual literals. The small-nullity path checks at most `S` assignments, each against the input formula. Each prepass route is polynomial in the explicit formula size; the DPLL fallback can still take exponential time. Unused declared variables are compacted away. The current Rust API does not parse or formally bound arbitrary-length DIMACS variable identifiers.

## Checks

The external Rust probe is `/Users/aditauqir/Code/pnp_xor_probe/probe.rs`; it imports `xor_prepass.rs`. Run it with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp_xor_probe/probe.rs -o /tmp/pnp_xor_probe
/tmp/pnp_xor_probe
```

It checked parity formulas on 3-regular Möbius ladders up to 192 vertices, 288 variables, and 768 clauses. Odd total charge is inconsistent because each edge variable occurs twice; zero charge has the all-false model. It also compared every one of the 256 formulas over three variables and eight signed 3-clauses with brute force, checked parity formulas with extra tautological and contradictory clauses, and confirmed that a 20-variable residual case returns `None`. A huge declared variable count with only 12 active variables did not enlarge the matrix.

An additional probe at `/Users/aditauqir/Code/pnp-check/xor-affine-extensions/probe.rs` checks all 256 subsets of the four unit clauses and four 2-variable clauses on two variables against brute force:

```sh
rustc --edition 2021 -D warnings -O /Users/aditauqir/Code/pnp-check/xor-affine-extensions/probe.rs -o /tmp/xor-affine-extensions
/tmp/xor-affine-extensions
```

The affine-basis probe at `/Users/aditauqir/Code/pnp-check/affine_basis_picker/coord_probe.rs` checks a `d=20` XOR-gate family with a non-unit 2-CNF residual. Its nullity is 20 and the small-nullity cutoff is 12, but the basis route returns the correct SAT and UNSAT answers. The same family has canonical residual treewidth `d-1` and transformed treewidth 2. These finite checks do not prove the implementation for every formula. General formulas can still fall through to DPLL.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
