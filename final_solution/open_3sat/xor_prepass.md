# XOR and small-nullity SAT prepass

Status: open route. This is an exact fast path for useful parity clauses, affine residual 2-CNF, small nullity, and residual factors where min-fill finds logarithmic width. It does not decide every 3-CNF.

## Method

A unit clause fixes one bit, so it is one linear equation. For two distinct variables, two clauses that exclude one parity class also give one XOR equation. Four 3-clauses on three distinct variables that exclude one parity class give a 3-variable XOR equation. Lean file [`xor_clause_family.lean`](xor_clause_family.lean) checks both truth tables and the unit equation.

The Rust code extracts unit equations and complete 2-variable and 3-variable parity groups, then row-reduces them over GF(2). If the equations conflict, the CNF is unsatisfiable. Otherwise it writes each original variable as an affine form in the free bits. It greedily selects independent forms from residual clauses, fills any missing basis rows with standard coordinates, and changes coordinates. If the residual becomes 2-CNF on single coordinates, strongly connected components solve it exactly.

If that fails and `d > floor(log2 S)`, the code builds one Boolean factor per remaining clause over the affine coordinates. It makes each factor scope a clique, computes a deterministic min-fill order, and returns `Unsupported` when its induced width exceeds `floor(log2 S)`. Otherwise bucket elimination removes coordinates exactly and stores choices to rebuild a model. The returned model is checked against the original clauses. Min-fill may miss a low-width order, so this check is sufficient but not complete. When `d <= floor(log2 S)`, it checks all `2^d` assignments instead.

`dpll.rs` calls the model-returning version first. It expands the sparse values for variables used by clauses, checks the resulting model, and returns it when the prepass settles SAT. If the prepass returns `Unsupported`, DPLL continues its full search.

The matrix has `q` equations and `v` active variables, with `v` no larger than the literal count. Elimination, basis selection, and inversion use polynomially many Boolean operations. If the factor order has width `W <= floor(log2 S)`, each table has at most `2^(W+1) <= 2S` rows; the number of factors and elimination steps is polynomial in `S`. Thus every accepted prepass path is polynomial in the explicit formula size. DPLL fallback can still take exponential time. Unused declared variables are compacted away. The current Rust API does not parse or formally bound arbitrary-length DIMACS variable identifiers.

## Checks

`affine_factor_elimination.lean` states the local DP rule: eliminate one Boolean variable by OR-ing the two bucket rows. Its theorems prove the result is true exactly when some extension satisfies every bucket factor; the saved false-first choice is sound and complete. It also proves that width `W <= log2(S)` bounds a table by `2S` rows. This is a finite recurrence proof, not a proof of the Rust implementation or of general SAT.

For a separator row `z` and bucket `B`, the transition is `G(z) = (AND over F in B of F(z, false)) OR (AND over F in B of F(z, true))`. A true row stores `false` when the first side works, otherwise `true`. During reverse backtracking, `z` is already assigned because it contains only variables eliminated later. This reconstructs one full coordinate assignment without saving every complete solution.

The external factor-DP probe is `/Users/aditauqir/Code/pnp-check/xor-treewidth-dp/factor_dp_probe.rs`. It checks a width-2 3-CNF chain with 80 variables, a padded unsatisfiable core on the same low-width structure, and 300 random 7-variable formulas against brute force. It verifies every SAT model and rejects false SAT/UNSAT outcomes. Run it outside the repository:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/xor-treewidth-dp/factor_dp_probe.rs -o /tmp/pnp_affine_treewidth_probe
/tmp/pnp_affine_treewidth_probe
```

The expected output is:

```text
low-width SAT chain: SAT model validates
low-width padded contradiction: UNSAT
random CNF cross-check: 300 formulas, no false SAT/UNSAT
```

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
