# Nullspace basis change probe

## Result

The post-parity graph depends on which nullspace basis is used. For every even `d >= 4`, let `M = J + I` over GF(2), where `J` is the all-ones matrix. Give the residual formula the unit clauses `y_i = 1` and parity equations `y = M t`.

Each row of `M` has ones everywhere except its diagonal. In the original free coordinates `t`, every unit factor `y_i` uses all `t_j` except `t_i`. Every pair of parameters occurs together in some factor, so the residual primal graph is `K_d`, with treewidth `d-1`.

Now set `u = M t`. Since `J² = dJ = 0` for even `d` and `2J = 0` over GF(2), `M² = I`. Thus `t = M u` and `y = M t = M²u = u`. The residual clauses are now separate unit factors, and the residual graph has treewidth zero. This strictly widens the low-width route for this family.

The parity equations can be encoded in 3-CNF using a chain of ternary XOR gates. Each gate is exactly four 3-clauses excluding odd parity. For each `i`, compute the XOR of the `d-1` bits `t_j` with `j != i`; use `d-2` gates, with `y_i` as the last output. Add the residual unit `y_i`. There are `d(d-1)` variables, `d(d-2)` parity gates, and `4d(d-2)+d` clauses. The formula has one model: `t_i=y_i=1` for every `i`, with the chain variables fixed by their gates.

Assign all gate outputs IDs before the `t` variables. Their equations have an invertible triangular block on the outputs, so the current left-to-right Gaussian elimination pivots every output and leaves `t` as its canonical free basis. The new coordinates use the independent residual forms `y_i` instead.

## Checked probes

The outside-repository Rust probe is `/tmp/nullspace_basis_enum.rs`. It builds the actual 3-CNF gates, calls the current `xor_prepass.rs`, checks a small formula by assignment enumeration, and searches every invertible basis for `d=4`.

```text
d=4: vars=12, gates=8, clauses=36, #SAT=1, affine nullity=4
canonical y supports=[14, 13, 11, 7], tw=3; invertible bases=20160, best tw=0, best C=[14, 13, 11, 7]
d=20: vars=380, gates=360, clauses=1460, canonical tw=19, transformed tw=0, input-measure=6181, prepass=Some(true)
```

Lean file `affine_basis_change.lean` checks the `d=4` matrix product, clique scopes, and transformed unit scopes. Before the unit-clause extraction update, the prepass returned `None` at `d=20` because nullity `20` exceeded its `floor(log₂(6181)) = 12` enumeration cutoff. The updated prepass turns those units into equations and returns SAT. The basis result still shows how coordinate choice can change the residual graph from a clique to isolated vertices.

## Next algorithmic step

The raw unit-clause case is now handled before substitution: the units are added to the GF(2) system. The wider next step is to collect independent affine forms that appear after substitution, use them as new coordinates, rebuild the factor scopes, and run the logarithmic-width DP. Gaussian elimination can do the coordinate change in polynomial time; finding a basis that keeps the whole residual graph narrow is still open.

For general formulas, a useful next probe is to try a polynomial-sized set of candidate bases: residual unit forms first, then independent rows selected from short clauses. Measure the best resulting width against exhaustive basis search at tiny nullity. This gives a concrete candidate-basis algorithm to test; it is not a proof that a low-width basis always exists or can always be found in polynomial time.
