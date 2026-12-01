# Nullspace basis change probe

## Result

The post-parity graph depends on which nullspace basis is used. For every even `d >= 4`, let `M = J + I` over GF(2), where `J` is the all-ones matrix. Give the residual formula the unit clauses `y_i = 1` and parity equations `y = M t`.

Each row of `M` has ones everywhere except its diagonal. In the original free coordinates `t`, every unit factor `y_i` uses all `t_j` except `t_i`. Every pair of parameters occurs together in some factor, so the residual primal graph is `K_d`, with treewidth `d-1`.

Now set `u = M t`. Since `J² = dJ = 0` for even `d` and `2J = 0` over GF(2), `M² = I`. Thus `t = M u` and `y = M t = M²u = u`. The residual clauses are now separate unit factors, and the residual graph has treewidth zero. This strictly widens the low-width route for this family.

The parity equations can be encoded in 3-CNF using a chain of ternary XOR gates. Each gate is exactly four 3-clauses excluding odd parity. For each `i`, compute the XOR of the `d-1` bits `t_j` with `j != i`; use `d-2` gates, with `y_i` as the last output. Add the residual unit `y_i`. There are `d(d-1)` variables, `d(d-2)` parity gates, and `4d(d-2)+d` clauses. The formula has one model: `t_i=y_i=1` for every `i`, with the chain variables fixed by their gates.

Assign all gate outputs IDs before the `t` variables. Their equations have an invertible triangular block on the outputs, so the current left-to-right Gaussian elimination pivots every output and leaves `t` as its canonical free basis. The new coordinates use the independent residual forms `y_i` instead.

## Checked probes

The in-repository Rust probe is `probes/legacy/nullspace_basis_enum.rs`. It builds the actual 3-CNF gates, calls the current `xor_prepass.rs`, checks a small formula by assignment enumeration, and searches every invertible basis for `d=4`.

```text
d=4: vars=12, gates=8, clauses=36, #SAT=1, affine nullity=4
canonical y supports=[14, 13, 11, 7], tw=3; invertible bases=20160, best tw=0, best C=[14, 13, 11, 7]
d=20: vars=380, gates=360, clauses=1460, canonical tw=19, transformed tw=0, input-measure=6181, prepass=Some(true)
```

Lean file `affine_basis_change.lean` checks the `d=4` matrix product, clique scopes, and transformed unit scopes. Before the unit-clause extraction update, the prepass returned `None` at `d=20` because nullity `20` exceeded its `floor(log₂(6181)) = 12` enumeration cutoff. The updated prepass turns those units into equations and returns SAT. The basis result still shows how coordinate choice can change the residual graph from a clique to isolated vertices.

## Non-unit residual probe

The next family has no residual units. For even `d`, use `y = (J+I)t` over GF(2). Each `y_i` is the XOR of every `t_j` except `t_i`. Encode these equations with 3-CNF XOR gates. Add binary clauses that force `y_0`, carry it down the path, and either conflict at the last endpoint or leave a one-model satisfiable partner.

The residual clauses are `(y_0 ∨ y_1)`, `(y_0 ∨ ¬y_1)`, the implications `(¬y_i ∨ y_{i+1})` for `0 ≤ i < d-1`, and one endpoint clause. Use `(¬y_{d-1} ∨ ¬y_0)` for UNSAT, or `(¬y_{d-1} ∨ y_0)` for the SAT partner. The first two clauses force `y_0`; the implications force every `y_i`. So the two formulas have 0 and 1 models. Since `M²=I`, the all-true `y` has one `t`; each XOR-gate output is then fixed.

In the canonical `t` coordinates, every residual clause on distinct `y_i,y_j` uses all `d` parameters. The residual primal graph is `K_d`, so its treewidth is `d-1`. The rows of `J+I` are independent when `d` is even. Greedily selecting the affine forms that occur in the residual clauses therefore picks the `y_i` rows as a full basis. In the new coordinates `u=(J+I)t`, each `y_i=u_i`; the residual graph is a cycle with treewidth 2.

The cycle has treewidth at least 2, and eliminating vertices in order `0,1,…,d-1` uses bags of size at most 3, so its width is exactly 2. The 3-CNF circuit uses `d(d-2)` XOR gates, `d(d-1)` total variables, and `4d(d-2)+d+2` clauses. The canonical graph has one full-scope factor for each binary clause; the transformed scopes are the cycle edges.

The Rust prepass now tries this basis rule after parity elimination. It re-expresses the residual literals and runs exact 2-SAT when every residual clause becomes a clause on at most two single coordinates. Selected affine offsets are carried into the new literals, including polarity changes for negated forms. The transformation is invertible, so it preserves satisfiability. A returned model is mapped back and checked against the original clauses. Other residuals still go to the small-nullity check or DPLL.

The Rust probe is `probes/pnp-check/affine_basis_picker/coord_probe.rs`. It generates both versions, checks the XOR gate truth table, checks the basis and graph widths, compares small cases with enumeration, and calls the current prepass. For `d=20`, the affine nullity is 20 while `floor(log2(input_measure))` is 12, so the prepass result comes from the new 2-SAT route. At `d=100`, it checks 9,900 variables, 39,302 clauses, canonical width 99, and transformed width 2. This probe uses a known cycle order to measure width; it is not a generic treewidth algorithm.

Run it inside the repository with:

```sh
rustc --edition=2024 -D warnings -O probes/pnp-check/affine_basis_picker/coord_probe.rs -o probes/legacy/pnp-affine-coordinate-probe
probes/legacy/pnp-affine-coordinate-probe
```

The probe can also emit DIMACS files for the integrated solver check:

```sh
probes/legacy/pnp-affine-coordinate-probe --write-dimacs
probes/legacy/pnp-sat-dpll probes/legacy/pnp-affine-d20-unsat.cnf
probes/legacy/pnp-sat-dpll probes/legacy/pnp-affine-d20-sat.cnf
```

The first file returns `UNSAT` with zero DPLL nodes. The second returns `SAT`; `dpll.rs` checks the model against all original clauses before printing it.

Lean file `affine_basis_change.lean` checks the `d=4` matrix inverse, complete canonical scopes, cycle scopes, an unsatisfiable residual formula, and a one-model partner. The finite Lean checks are for `d=4`; the general even-`d` argument above is ordinary GF(2) algebra.

## Why the code path is exact

RREF writes every parity-feasible assignment as `x = x₀ + B t`. The selected affine forms make an invertible coordinate map `u = Q t + q`. For a variable form `a·t + c`, the basis routine finds `λ` with `a = λQ` and rewrites it as `λ·u + (c XOR λ·q)`. A negated literal flips its polarity using this new constant.

The route continues only when each nonconstant literal has one coordinate in its support and each residual clause has at most two literals. Constant literals are removed exactly. Kosaraju decides the resulting 2-CNF. For SAT, the code applies `Q⁻¹`, reconstructs `t` and `x`, then checks the original CNF before returning the model. The basis work and inversion are polynomial in the explicit input size.

## Remaining gap

The basis rule is polynomial, but it does not promise a low-width residual graph for arbitrary formulas. A dense signed 3-CNF with one clause per triple has no extracted parity equations; the basis is then only a relabeling of the original variables, and its primal graph stays complete. The low-width route therefore still has no general fallback. The 3-SAT folder remains open, and this result is not a P = NP proof.

There is also a known barrier to the broad mixed class. Satisfiability with even-parity constraints on triples plus positive binary OR clauses is NP-complete by Schaefer's dichotomy: the combined language is not 0-valid, 1-valid, Horn, dual-Horn, affine, or bijunctive. That result does not rule out this narrower route. It says the affine change must make the residual clauses genuinely 2-SAT; arbitrary parity forms inside binary clauses remain hard. [Schaefer, “The Complexity of Satisfiability Problems,” STOC 1978](https://doi.org/10.1145/800133.804350).

The Lean file `mixed_xor_2cnf.lean` checks these witnesses: even parity fails closure under AND, OR, and majority; binary OR fails affine closure; positive binary OR is not 0-valid, and even parity is not 1-valid. Schaefer's theorem supplies the NP-completeness result.

A direct reduction also shows why the mixed case matters. For each 3-SAT clause, add three selector bits. Binary clauses require a selected bit to point to a true literal and allow at most one selector. A ternary XOR equation requires an odd number of selectors, so exactly one is selected. The selector exists exactly when the original clause is true.

For clause `(l₁ ∨ l₂ ∨ l₃)`, use `(¬aᵢ ∨ lᵢ)` for each selector and `(¬aᵢ ∨ ¬aⱼ)` for each pair. Add `a₁ XOR a₂ XOR a₃ = 1`. This adds a constant number of constraints per clause, so the reduction is polynomial.

Related work: Kashyap's [Matroid Pathwidth and Code Trellis Complexity](https://doi.org/10.1137/070691152) proves that computing representable-matroid pathwidth, and therefore linear-code trellis-width, is NP-hard. That is related to choosing coordinates for low-width computation, but it is not this SAT factor-graph objective. The exact greedy affine-form rule here is not being claimed as new.
