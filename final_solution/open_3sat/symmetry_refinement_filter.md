<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Signed-incidence filter for swap checks

`find_classes` previously checked every active-variable pair for an exact
transposition. It now first refines colors on the signed variable-clause
incidence graph. Pairs with different final colors cannot be transpositions
that preserve the formula, so the code skips them. Pairs with matching colors
still go through the original exact check.

The safety argument is direct. A formula-preserving variable swap also maps
each clause node to its swapped clause and preserves literal-sign edges. The
initial colors (variable versus clause, and clause length) are preserved. At
each round, the new color records the old color and the sorted multiset of
neighbor signs and colors. Therefore any such swap keeps colors equal through
every round. Color refinement can reject a candidate pair; it cannot certify a
swap by itself.

The Lean file `symmetry_refinement.lean` proves the same isomorphism invariant
for a simpler sum-based refinement. The Rust implementation uses the stronger
full sorted neighbor signatures; the theorem does not verify that code. In the
external probe, 3,200 random formulas through 8 variables contained 372 exact
swap pairs, and none crossed colors. On the 451-variable, 1,486-clause guarded
Tseitin probe, refinement reduced 101,475 possible pairs to zero. That probe
only measures the filter; it does not establish a hard SAT instance or a
runtime bound for the full solver.

There are at most `M` incidence nodes and `M` edges for input measure `M`.
At most `M` rounds can split color classes. Sorting neighbor signatures and
canonicalizing them each round is polynomial work, covered by the existing
`O(M^9)` prepass bound. Symmetric formulas can keep one large color class, so
the worst case still tests `O(M^2)` pairs. DPLL still has an exponential
worst-case bound.

## Reproduce the external checks

The random checker and profile helper are in `/Users/aditauqir/Code/pnp-check/`.
They include a stripped diagnostic copy of `symmetry_prepass.rs`; they are not
part of the repo build. Compile the random checker with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/symmetry_refinement_probe.rs -o /tmp/symmetry-refinement-probe
/tmp/symmetry-refinement-probe
```

The profile helper takes a DIMACS file as its argument. It measures candidate
pair reduction only, not the SAT solver or the full quotient prepass.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
