<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Fixed-class symmetry route

**Status: OPEN.** This gives an exact polynomial route for a promised family of high-treewidth 3-CNF formulas. It does not decide arbitrary 3-SAT.

## Exact compression

After parity elimination, assignments satisfying the extracted equations have the form `x=x₀+Bt`, with one free-coordinate vector `t` per feasible assignment. Suppose the residual predicate on `t` is unchanged by any permutation inside each of a fixed number `r` of coordinate classes, of sizes `m₁,…,mᵣ`. The group is `S_{m₁} × ··· × S_{mᵣ}`. Its assignment orbits are exactly the tuples of true counts `(a₁,…,aᵣ)`, so there are `∏ⱼ(mⱼ+1) ≤ (n+1)^r` representatives. Since the affine map is one-to-one, the same representatives decide the original formula and the same orbit weights count its models.

For each tuple, set the first `aⱼ` variables of class `j` true and the rest false, then evaluate the formula. SAT holds iff one representative passes. Exact counting is

```text
#SAT(F) = Σ_(a₁,…,aᵣ) [F(rep(a₁,…,aᵣ))] · ∏ⱼ binom(mⱼ,aⱼ).
```

Every assignment belongs to one unique tuple, and the product of binomial coefficients is that orbit's size. For fixed `r`, there are polynomially many representatives; evaluating each takes polynomial time. The count and intermediate integers have at most `n+1` bits, so ordinary exact integer arithmetic preserves a polynomial bit bound.

With a supplied class partition, invariance is polynomial-time checkable when the residual is explicit 3-CNF: normalize clauses, then for each clause enumerate all images obtained by replacing its at most three variables with variables from the same classes, preserving equality and signs. Check that every image is present. There are at most `O(n³)` images per clause. General affine substitution can produce factors with large scopes, so efficiently certifying their invariance is an extra requirement. The route requires fixed `r`; if `r` grows with `n`, the representative count can again be exponential.

## High-treewidth example

For `m ≥ 3`, use two classes `X={x₁,…,xₘ}` and `Y={y₁,…,yₘ}` and formula

```text
Fₘ = ∧_(i<j, k) (¬xᵢ ∨ ¬xⱼ ∨ ¬yₖ).
```

This formula is invariant under independent permutations of `X` and `Y`, so it has `(m+1)²` assignment representatives. A representative with `a` true `X` variables and `b` true `Y` variables satisfies exactly when `a ≤ 1` or `b = 0`. Therefore

```text
#SAT(Fₘ) = 2ᵐ + (2ᵐ−1)(m+1).
```

Its primal graph has `X` as a clique, each `Y` vertex adjacent to every `X` vertex, and no edges inside `Y`. A clique containing `X` and any one `Y` vertex has size `m+1`, giving treewidth at least `m`. Bags `X` and `X∪{yₖ}` give a decomposition of width `m`, so the treewidth is exactly `m`.

To make this a post-parity example, introduce shadow variables `uᵢ`, use them in `Fₘ`, and add `(¬uᵢ ∨ xᵢ) ∧ (uᵢ ∨ ¬xᵢ)` for each `i`. The prepass extracts `uᵢ=xᵢ`; substituting leaves exactly `Fₘ` on free-coordinate classes `X,Y`. The full formula has a synchronized permutation action on each `(xᵢ,uᵢ)` pair plus independent permutations of `Y`.

For `m=20`, this formula has 60 variables, 3,840 clauses, and residual treewidth 20. It has 441 symmetry representatives and exactly 23,068,651 satisfying assignments. The existing parity prepass extracts the 20 equalities but returns `Unsupported`: the remaining free dimension is 40 and its logarithmic cutoff is 13. The orbit route handles this residual without a factor table whose size depends on treewidth.

## Probe and limit

The Rust probe is outside the repository at `/Users/aditauqir/Code/pnp-check/sat-product-symmetry/probe.rs`. It imports the current `xor_prepass.rs`, confirms the prepass declines `m=20`, checks every representative, and compares orbit counts with exhaustive enumeration for `m=1,…,6`:

```text
small m=1..6: orbit counts match exhaustive counts
large m=20: vars=60, clauses=3840, literals=11480, assignment_orbits=441,
            exact_count=23068651, treewidth=20, parity_prepass=Unsupported
```

Run it with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/sat-product-symmetry/probe.rs -o /tmp/pnp-sat-product-symmetry
/tmp/pnp-sat-product-symmetry
```

[`product_symmetry.lean`](product_symmetry.lean) checks the direct model count and orbit sum agree at `m=4`. This finite check supports the example only; the general orbit formula follows from the group action and orbit sizes above. `symmetry_orbits.lean` proves the one- and two-class SAT representative rule under adjacent-swap invariance.

This is an exact method for formulas with a small, efficiently certified symmetry quotient. It gives no such partition or quotient for an arbitrary 3-CNF. Finding one for every input, or proving another polynomial representation exists, remains unresolved; 3-SAT stays open.
