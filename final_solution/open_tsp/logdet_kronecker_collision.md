<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Kronecker substitution collision for the log-determinant route

**Status: OPEN.** This rejects one direct way to compress the multivariate series into a single variable. It is not a lower bound on other coefficient extractors.

## The proposed compression

For `M = A diag(x₀,…,xₙ₋₁)`, the full-support coefficient of `−log det(I−M)` counts directed Hamilton cycles. A tempting encoding substitutes `xᵢ = t^(2^i)`, so the target monomial `x₀x₁…xₙ₋₁` maps to `t^(2ⁿ−1)`. A coefficient query at that exponent would appear to replace a Boolean subset sum with one univariate query.

## Collision in the full series

Take four vertices with only the undirected edges `(0,1)` and `(0,3)`. City 2 is isolated, so the graph has no Hamilton cycle. The target monomial maps to

```text
x₀ x₁ x₂ x₃  ↦  t^(1+2+4+8) = t^15.
```

But the six-step closed walk `0→1→0→1→0→3→0` appears in the trace term `trace(M^6)/6`. Its destination counts give the monomial `x₀³ x₁² x₃`, which also maps to

```text
x₀³ x₁² x₃  ↦  t^(3·1 + 2·2 + 1·8) = t^15.
```

So the coefficient of `t^15` in the untruncated `−log det` series is positive even though the Hamilton-cycle coefficient is zero. With nonnegative adjacency entries, this extra walk cannot cancel. A single univariate coefficient query on the full series gives a false YES.

The external Rust probe is `/Users/aditauqir/Code/pnp-check/tsp-logdet-route/kronecker_collision_probe.rs`. It verifies the walk, its edge membership, its destination counts, and the exponent collision:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/tsp-logdet-route/kronecker_collision_probe.rs -o /tmp/tsp-kronecker-collision
/tmp/tsp-kronecker-collision
```

```text
target x0*x1*x2*x3 -> t^15, degree 4
non-tour closed walk x0^3*x1^2*x3 -> t^15, degree 6
untruncated -logdet coefficient is contaminated although Hamilton-cycle count is 0
```

## Truncating to degree n leaves a large coefficient

If the series is first restricted to its homogeneous degree-`n` part, the binary weights do isolate the target among degree-`n` monomials: `2ⁿ−1` has `n` one-bits, and expressing it as a sum of exactly `n` powers of two permits no carry, so each weight must occur once. However, the target exponent is already `2ⁿ−1`, and the substituted polynomial can have degree `n·2ⁿ⁻¹`. Evaluating or materializing it densely takes exponential space or evaluations; a succinct arithmetic circuit still needs a nontrivial high-degree coefficient extractor.

Using a larger base avoids collisions for bounded-degree monomials but makes the target exponent even larger. This does not rule out a different polynomial-time coefficient method. It shows that Kronecker substitution alone hides the exponential subset information in either collisions or an exponential univariate degree. The TSP folder stays open.
