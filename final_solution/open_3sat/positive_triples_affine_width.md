<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Positive triples and affine width

Status: this is a limit of one affine-width route. It is not a hard SAT instance or a P = NP result.

For every three distinct variables, include one clause containing all three positively. Setting every variable to true satisfies the whole formula.

Now change coordinates by any invertible affine map `x = x₀ + Bt`. Each coordinate of `t` appears in some row of `B`, since an invertible matrix has no zero column. The factor scope for a clause is the union of the supports of its three rows.

`positive_triples_affine_width.lean` proves that every pair of coordinates appears together in the scope of some triple of rows. So the union-of-support graph is complete and has treewidth `n−1`, even after any invertible affine coordinate change. The formula has `Θ(n³ log n)` bits in a standard explicit encoding, so this width is not `O(log L)` for input length `L`.

The Rust probe at `/Users/aditauqir/Code/pnp-check/xor-treewidth-dp/positive_triples.rs` confirms the affine prepass returns `Unsupported` at `n=20`. The full DPLL fallback still solves it in one node: pure-literal propagation sets all 20 variables true. This is an easy formula, so the result only limits affine substitution followed by union-scope treewidth DP; it says nothing against other exact algorithms.

The full-solver probe is `/Users/aditauqir/Code/pnp-check/xor-treewidth-dp/positive_triples_full_solver.rs`; both Rust probes are outside the repo.

Run the Lean check from the repo root:

```sh
lean final_solution/open_3sat/positive_triples_affine_width.lean
```
