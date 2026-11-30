<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Positive triples and affine width

Status: this is a limit of one affine-width route. It is not a hard SAT instance or a P = NP result.

For every three distinct variables, include one clause containing all three positively. Setting every variable to true satisfies the whole formula.

Now change coordinates by any invertible affine map `x = x₀ + Bt`. Each coordinate of `t` appears in some row of `B`, since an invertible matrix has no zero column. The factor scope for a clause is the union of the supports of its three rows.

`positive_triples_affine_width.lean` proves that every pair of coordinates appears together in the scope of some triple of rows. So the union-of-support graph is complete and has treewidth `n−1`, even after any invertible affine coordinate change. The formula has `Θ(n³ log n)` bits in a standard explicit encoding, so this width is not `O(log L)` for input length `L`.

The Rust probe at `/Users/aditauqir/Code/pnp-check/xor-treewidth-dp/positive_triples.rs` confirms the affine prepass returns `Unsupported` at `n=20`. The full DPLL fallback still solves it in one node: pure-literal propagation sets all 20 variables true. This is an easy formula, so the result only limits affine substitution followed by union-scope treewidth DP; it says nothing against other exact algorithms.

The full-solver probe is `/Users/aditauqir/Code/pnp-check/xor-treewidth-dp/positive_triples_full_solver.rs`; both Rust probes are outside the repo.

## Bipolar asymmetric variant

The same affine obstruction survives a less obvious, bipolar formula. Keep all 1,140 positive triples on 20 variables, then add 17 negative clauses along a path anchored at `x0` and one negative tag clause `(¬x0 ∨ ¬x1 ∨ ¬x2)`. The witness `x0=x1=false`, all other variables true, satisfies all 1,158 clauses. Lean checks the witness, both signs for every variable, three distinct variables per clause, and that every clause is all-positive or all-negative. So no triple has four distinct parity masks, and no pure-literal or complete-XOR cleanup applies.

The positive triples already make every parameter pair share a factor scope after any invertible affine change, by [`positive_triples_affine_width.lean`](positive_triples_affine_width.lean). A Lean check also confirms that none of the 190 single variable transpositions preserves the negative marker block; the positive block is invariant under every variable permutation. The Rust affine prepass reports `Unsupported` on this input. The full DPLL solver returns the supplied easy model with zero search nodes, so this remains a limit of that prepass, not a hard instance or a P = NP result.

The fixed formula and its Lean checks are in [`affine_bipolar_counterexample.lean`](affine_bipolar_counterexample.lean). The external Rust probe is `/Users/aditauqir/Code/pnp-check/affine_adversary.rs`.

Run the Lean check from the repo root:

```sh
lean final_solution/open_3sat/positive_triples_affine_width.lean
```
