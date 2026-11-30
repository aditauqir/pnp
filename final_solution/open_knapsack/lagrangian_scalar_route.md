# SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir)

# Scalar Lagrangian route: the multiplier does not choose the subset

## Setup

For binary coefficients `xᵢ ∈ {0,1}`, the rank-one CVP objective is

`D(x) = Σᵢ(2xᵢ − 1)² + 16(Σᵢ aᵢxᵢ − T)² = n + 16(Σᵢaᵢxᵢ − T)²`.

Use the exact identity `16r² = max_{λ∈ℝ}(λr − λ²/64)`. At a fixed multiplier, this gives the separable score

`Lλ(x) = n + λ(Σᵢaᵢxᵢ − T) − λ²/64`.

The difference between taking and skipping item `i` is `λaᵢ`. If every `aᵢ > 0`, then every coordinate has the same choice: for `λ > 0`, skip all items; for `λ < 0`, take all items; for `λ = 0`, every binary subset ties. There is just one breakpoint, and it does not distinguish subsets.

## Exact yes-instance

Take weights `[3, 4]` and target `T = 3`. The unique exact subset is `{3}`. Yet for positive multipliers the unique binary minimizer is the empty subset, and for negative multipliers it is `{3,4}`. At zero all four subsets minimize equally. A fixed tie rule that skips each tied item returns the empty subset at zero too.

This is not a claim that `{3}` is absent from the set of minimizers: it is in the zero-multiplier tie. A tie rule that finds it must do extra work inside a face containing all four choices. In general that face contains `2ⁿ` subsets. The multiplier by itself supplies no rule for finding one that sums to `T`.

More generally, weights `[1,2,4,…,2ⁿ⁻¹]` with target `1` give an infinite family of unique proper-subset witnesses. For each instance, nonzero multipliers select only empty or full, and zero ties all subsets. Under the fixed skip-on-tie rule, the witness is never returned.

## Dual bound also loses the answer

For `0 < T < S`, where `S = Σᵢaᵢ`, minimize `Lλ` over binary subsets. When `λ > 0`, the minimum uses sum `0`, so its value is `n − λT − λ²/64 < n`. When `λ < 0`, it uses sum `S`, giving `n + λ(S−T) − λ²/64 < n`. At `λ = 0`, the value is `n`. Therefore the scalar Lagrangian dual maximum is `n` for every interior target, whether or not a subset sums to `T`.

The external Rust probe checked all four subsets for 4,020 rational multipliers on `[3,4]`, and compared exact-scaled dual values for one YES and one NO target. Both dual maxima were `n`. Lean checks that `[3,4]` has the unique target subset `{3}`, that positive and negative rational multipliers have only the empty and full binary minimizers respectively, and that zero ties all choices. The Lean theorem also checks that the stated fixed tie rule never returns `{3}`. The Lean file was checked from `/tmp`; its printed axioms for the main statements are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

## What this rules out

This rejects the proposed scalar-multiplier method if it relies on a unique coordinatewise minimizer or a fixed skip-on-tie rule to expose a proper exact subset. It does not rule out algorithms that search or compress the large tie set, use several coupled parameters, or otherwise solve the original combinatorial choice problem. The folder remains OPEN.
