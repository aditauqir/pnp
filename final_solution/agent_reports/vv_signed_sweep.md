<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Signed-base VV sweep: the zero-decision result is capped enumeration

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

## Question

Does the repo's exact SAT prepass decide Valiant–Vazirani-hashed formulas without branching, and would that give a polynomial route? The earlier `vv_hash_width_sweep.md` reported zero DPLL nodes/decisions on dense hashed instances. This report checks whether that is a structural win or an artifact of small inputs.

## Verdict

It is an artifact. `nodes: 0` hides a bounded affine enumeration whose cost is exponential in the number of independent base pairs `k`, and the solver's logarithmic cutoff hides it on today's small cases. No polynomial algorithm follows.

## Code path that does the hidden work

In `open_3sat/xor_prepass.rs`:

- `solve_xor_cnf_with_model` (lines 806–909) first tries full affine elimination. If every clause is consumed (line 852) it assigns directly.
- Otherwise it tries `solve_affine_two_cnf` (line 863).
- Otherwise, when `system.free_columns.len() > log_measure` (line 882), it tries `solve_affine_treewidth`. That function sets `width_limit = floor(log2 input_measure)` (line 745) and rejects any wider ordering. Its factor tables have size `2^scope.len()` with `scope ≤ width_limit`, so that branch is polynomial-capped.
- If the width gate fails, the solver returns `Unsupported` and DPLL takes over.
- When the free dimension is **at most** `log_measure`, lines 896–908 enumerate `2^free_columns` free assignments and test each against the residual clauses. This is the hidden cost. `log_measure = floor(log2(clauses + literals + active variables + 1))`, so the enumeration is only taken while it fits a polynomial in the input size.

So zero decisions means one of the polynomial-capped branches succeeded. It does not mean the work was constant, and it does not scale.

## Analytic cost on the reported family

The base family in `vv_hash_factor_probe.rs` has `k` monotone pairs, `n = 2k` variables, and `3^k` models. An isolating VV hash needs `rows = ceil(log2 3^k) = k·log2 3 ≈ 1.585k` independent GF(2) rows. The reduced affine system therefore leaves

```
f = n − rank(H) = 2k − k·log2 3 ≈ 0.415k
```

free variables, and the enumeration cost is

```
2^f = 4^k / 2^ceil(k·log2 3), within a factor of two of (4/3)^k ≈ 2^(0.415037k).
```

For `k = 16` the ceiling gives `r = 26` rows, `f = 6` free bits, and **64** candidate assignments; the smooth `(4/3)^16 ≈ 100` estimate applies only before the ceiling. Both are easily under the cutoff. The count is exponential in `k` and eventually exceeds `log2(input_measure) ≈ O(log k)`, at which point the prepass returns `Unsupported` and DPLL starts branching — observed at `k = 44` in `vv_nullspace_scale.md`. The exact asymptotic exponent `2 − log2 3 ≈ 0.415037` matches the user-supplied observation.

## Signed mixed-SAT probe

New probe: `probes/vv_signed_sweep/probe.rs`. It builds a planted 3-CNF with mixed signs (`n = 12`, `m = 32`), enumerates its exact solution set (`136` models), then samples genuine random GF(2) hashes with random right-hand sides at three densities: full, quarter, and exactly weight three. `rows = ceil(log2 136) = 8`.

| Density | Isolated / 300 | Isolation rate | Mean rank | Min-fill width of emitted CNF |
|---|---:|---:|---:|---:|
| full (p = 1/2) | 99 | 0.330 | 7.91 | 11 |
| quarter (p = 1/4) | 38 | 0.127 | 7.56 | 8 |
| weight-3 | 54 | 0.180 | 7.82 | 8 |

Base min-fill width is 8. Sparse rows add no width in the sampled instance but isolate materially less often; dense rows isolate best and add three to the width estimate. Mean rank near 8 leaves `f ≈ 4.1`, so the hidden enumeration here is only about `2^4.1 ≈ 17` assignments — which is why every emitted instance solved with `nodes: 0, decisions: 0, forced assignments: 0` under `final_solution/target/release/sat-dpll`.

Reproduce:

```sh
rustc --edition=2021 -O probes/vv_signed_sweep/probe.rs -o probes/vv_signed_sweep/probe
probes/vv_signed_sweep/probe 12 32 300 all probes/vv_signed_sweep/out
final_solution/target/release/sat-dpll probes/vv_signed_sweep/out/full_isolated_0.cnf
```

## What follows

- The conjecture that "VV-hashed formulas are decided by the affine prepass without branching" is false as a polynomial-time claim: the deciding work is `(4/3)^k` on the original family, which is exactly the ratio of all `4^k` assignments to the `3^k` solutions.
- A nullspace-based generator is the right diagnostic upgrade. It avoids the generator's own `3^k` enumeration and lets one measure `f`, the isolation rate, and the crossover with `log2(input_measure)` at larger `k`.
- Even with a cheap isolating hash, this route needs `f = O(log n)`, i.e. `rank(H) ≈ n − O(log n)` and therefore `|S| ≈ 2^(n−O(log n))`. For satisfiable instances with a exponentially smaller solution set, the prepass enumeration is superpolynomial.
- Nothing here proves or disproves P = NP. It removes one candidate shortcut and replaces it with a precise cost formula.

Copyright (C) 2026 Adi (Noor Tauqir). AGPL-3.0.
