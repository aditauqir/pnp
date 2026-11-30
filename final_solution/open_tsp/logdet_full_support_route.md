<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Log-determinant full-support route

**Status: OPEN.** This gives an exact algebraic detector for one Hamiltonian cycle. It removes disconnected cycle covers at the identity level, but the full-support coefficient is still the unresolved step.

## Exact identity

Let `A` be a directed adjacency matrix and `X = diag(x₀,…,xₙ₋₁)`. In formal power series over the rationals,

```text
-log det(I − A X) = Σₖ≥1 trace((A X)^k) / k.
```

Each term of `trace((A X)^k)` is a closed walk of length `k`. The coefficient of `x₀x₁…xₙ₋₁` has total degree `n`, so it can only come from `k=n`. A walk contributing to this monomial visits every city exactly once. It is therefore a directed Hamilton cycle with a chosen starting city. Each directed cycle has `n` starting positions, which cancel the factor `1/n`. For a symmetric graph with `n≥3`, this coefficient is twice the number of undirected Hamilton tours, one for each orientation.

For weighted TSP, set `Mᵢⱼ = Aᵢⱼ xⱼ z^(cᵢⱼ)`. Then `[x₀x₁…xₙ₋₁](-log det(I−M))` is a cost-generating polynomial whose coefficient of `z^q` counts directed tours of cost `q`. Thus TSP asks whether any coefficient through degree `B` is nonzero. The log is useful: a disconnected cycle cover does not contribute to the full-support single-cycle coefficient.

## Where the exponential work returns

The determinant and logarithm are compact arithmetic expressions, but the target is a mixed coefficient in `n` variables. One direct extraction evaluates the degree-`n` homogeneous part on all Boolean points and takes the Möbius sum:

```text
[x₀x₁…xₙ₋₁] Fₙ(x) = Σ_{S⊆[n]} (−1)^(n−|S|) Fₙ(1_S).
```

Because `Fₙ` has total degree `n`, a monomial supported on all `n` variables must be exactly the target squarefree monomial. The sum cancels every monomial with a missing variable. This is the same `2ⁿ` subset dimension as the existing trace-cancellation route. Fast matrix multiplication can reduce the work per evaluation; it does not remove the subset evaluations. Storing every squarefree monomial explicitly also uses `2ⁿ` slots.

Computing the mixed coefficient by another method may still be possible. The identity does not prove that coefficient extraction needs exponential time. It identifies the missing operation: a uniform polynomial-time test for whether this full-support coefficient is nonzero, without enumerating subsets or materializing all squarefree terms. For binary edge costs, expanding the `z` polynomial can itself take time proportional to a numeric cost bound; the unweighted Hamiltonian-cycle special case already contains the main barrier.

## Finite check

The external Rust probe is `/Users/aditauqir/Code/pnp-check/tsp-logdet-route/logdet_probe.rs`. It evaluates the trace-side Möbius sum on 4-city graphs and compares the result with a direct enumeration of directed Hamilton cycles rooted at city 0:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/tsp-logdet-route/logdet_probe.rs -o /tmp/tsp-logdet-probe
/tmp/tsp-logdet-probe
```

```text
two disconnected 2-cycles: logdet full-support coefficient=0, direct directed-cycle count=0
one undirected 4-cycle: logdet full-support coefficient=2, direct directed-cycle count=2
complete K4: logdet full-support coefficient=6, direct directed-cycle count=6
```

This checks the small examples and the factor of two for undirected tours. It does not compute a general mixed coefficient in polynomial time. The existing Lean checks in `subset_cancellation.lean`, `determinant_cycle_cover.lean`, and `algebraic_inclusion.lean` cover the finite cancellation and cycle-cover examples; this formal-series identity is stated here but is not yet formalized in Lean.
