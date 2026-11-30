<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# A redundant tag that defeats the class-count prepass

**Status: OPEN.** This is a counterexample to the current prepass's coverage. It is not a lower bound for SAT or for DPLL.

## Padding rule

Let `F` be any 3-CNF, and choose fresh variables: a tag `t`, core variables `x₁,…,xᵣ`, and leaves `y₁,…,yᵣ`. Add the unit clause `(t)`. Let the gadget graph have every core-to-core edge and each private edge `(xᵢ,yᵢ)`. For every gadget edge `{u,v}`, add `(t ∨ u ∨ v)`.

The unit clause forces `t=true`; then every added three-literal clause is true. So the padded formula is satisfiable exactly when `F` is. Lean proves this for any base formula that does not use the fresh tag in [`symmetry_padding.lean`](symmetry_padding.lean). The gadget variables are also chosen fresh in the probe.

## Why the current quotient rejects it

The primal interaction graph contains a clique on `t` and all `r` core variables, so its treewidth is at least `r`. The private leaves distinguish the core variables. The gadget graph has no pair of vertices whose swap alone preserves it; the unit clause rules out swaps involving `t`. Every gadget variable also has a positive occurrence with `t` and no matching negative clause, so its tested sign flip fails. With `F` empty, the probe confirms all classes are singletons, all flips are `None`, and each count domain has size two.

For this family, `E = r(r−1)/2 + r` padding edges, `m=E+1` clauses, `T=3E+1` occurrences, and `N=2r+1` active variables. Thus `M=m+T+N+1=2r²+4r+4`. At `r=48`, `M=4804`: the `2^97` orbit product exceeds the direct cap, and any elimination order eventually needs a table on at least `r+1=49` clique variables. Its `2^49` rows exceed the quotient cap `M^4`.

## Probe

An external Rust probe using a diagnostic copy of `symmetry_prepass.rs` confirmed singleton classes, two-state domains, small initial factors (largest table had 8 rows), then `UNSUPPORTED` at union scopes 49 and 65 for `r=48` and `r=64`. The unmodified prepass also returned `UNSUPPORTED` on both. Files are outside the repository in `/Users/aditauqir/Code/pnp-check/symmetry-padding/`.

This only shows that redundant clauses can hide a high-width interaction graph from the current symmetry quotient. The full `sat-dpll` binary was also run on the `r=48` CNF: it returned SAT with zero search nodes and zero decisions. Its affine prepass handles the forced tag before DPLL, so this is a prepass-coverage gap, not a hard SAT family or a lower bound.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
