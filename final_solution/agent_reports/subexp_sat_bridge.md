<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Subexponential SAT route: parameter bridge audit

## Question

Can the exact SAT counting algorithm in OpenAI's October 2026 paper be made polynomial by retuning its group count, Taylor order, or measurement count? I checked the enumeration factors in the source and tried to aggregate the Boolean-substitution terms by simple size classes.

## Exact cost and construction constraints

For each interpolation point, the algorithm enumerates at most

```text
C_q · (2D + 1)^(2 τ n) · 2^(2n/r)
```

objects, up to polynomial overhead, where

```text
C_q = Σ_{j≤q} 2^j binom(n,j),   q = floor(3nR/Q),   D = r^(2Q).
```

The paper's simultaneous parameter choice is

```text
r = Θ(√log n / (log log n)^2)
Q = Θ(log n / log log n)
R = Θ(√log n)
τ = Θ(1 / (r log n))
D = r^(2Q) ≤ (2n)^(1/128).
```

These formulas and the three factors are in [the paper's cost analysis](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L950-L1005). The overview's [incidence bound](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L565-L573) gives `n≤M≤3n`; its deterministic schedule step uses `12D²≤M` in [the balance requirements](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L1285-L1300). The general form is the hypothesis `2(b+w)D²≤M` in [Lemma `incidence-labels`](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L2440-L2455), which gives 12 when `b=w=3`. [Step 5](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L1390-L1405) verifies this condition for the selected parameters using `D≤(2n)^(1/128)`. The exact `C_q` sum and Boolean-substitution identity appear in [the counting routine](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L1935-L2058).

## Why parameter retuning cannot make this routine polynomial

Each factor is at least one. If the total were polynomial in `n`, each enumeration factor would have to be polynomial in `n` by itself.

1. `2^(2n/r) ≤ n^c` requires `r ≥ 2n/(c log₂ n)`, for some fixed polynomial degree `c`.
2. The Taylor factor is polynomial only when `q=O(1)`. Indeed, for `q≤n/2`, `C_q ≥ 2^q binom(n,q) ≥ 2^q(n/q)^q`; if `q` grows, this is superpolynomial (for `q≤√n`, the binomial lower bound has log at least `(q/2)log n`; for `√n<q≤n/2`, monotonicity gives an even larger bound). For `q>n/2`, `C_q` is exponential. Thus `q=floor(3nR/Q)=O(1)`, requiring `Q=Ω(nR)`.
3. These requirements conflict with the design size. For any `Q≥1`, `D=r^(2Q) ≥ r² = Ω(n²/log² n)`. On the paper's three-occurrence, width-three inputs, its incidence equation gives `M≤3n`; only variables with no clause occurrence receive one dummy incidence. The schedule lemma requires `12D²≤M`, so `D≤√(n/4)`, contradicting the lower bound above for sufficiently large `n`.

The paper's chosen parameters also certify the stronger bound `D≤(2n)^(1/128)`; this is shown in [Step 5](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L1355-L1405). So retuning `r,Q,R` cannot make the *existing enumeration routine and design construction* polynomial. This is an obstruction to that construction, not a lower bound on other SAT algorithms. Compressing local group sums or changing the auxiliary-coordinate design could evade it, but would need new correctness and construction proofs.

For the paper's chosen parameters, put `L=log₂ n`. Then `r=Θ(√L/(log L)^2)`, so

```text
log₂(2^(2n/r)) = Θ(n (log L)^2 / √L) = ω(log n).
```

Also `q=Θ(n log L/√L)` and `log₂ C_q=Θ(n(log L)^2/√L)`. For the exact chosen `r,Q`, `log₂D=Θ(L)`; with `τ=1/(rL)`, this gives `log₂((2D+1)^(2τn))=Θ(n/r)`. Thus each listed factor is subexponential in `n` but superpolynomial.

## Check on `E,U` compression

There is a black-box limit for the Boolean-differences identity itself. Let `p(X)` be an arbitrary multilinear polynomial of degree at most `q<n`. Its values at Boolean points `1_U`, `|U|≤q`, form a square zeta matrix against its monomials `X_S`, `|S|≤q`; the entry is one exactly when `S⊆U`. The matrix is invertible. To recover `p(1_[n])` from these values, the unique weights are

```text
c_U = Σ_{j=0}^{q−|U|} (−1)^j binom(n−|U|,j)
    = (−1)^(q−|U|) binom(n−|U|−1,q−|U|).
```

Every weight is nonzero. Thus, in the exact value-oracle model, all `Σ_{j≤q} binom(n,j)` distinct values are needed to compute `p(1_[n])` for arbitrary degree-`q` inputs. This is superpolynomial when `q` grows. For the general identity, set `p_x=0` except at `x=1_[n]`; then every allowed restricted-sum query `Z_{t,E,U}` returns exactly `p(1_U)`. This transfers the same oracle bound to that identity. It only rules out black-box compression of its evaluations; a shortcut using the internal factor structure of SAT polynomials could still do better.

Size-only batching also fails directly: with `p_x(X)=X₁` for every Boolean `x`, the restricted term for `(E,U)=({1},{1})` is `2^(n−1)`, while for `({2},{2})` it is `0`, though both pairs have the same sizes. The correction depends on the actual `U` through `ΔP(t,z)`, while the assignment restriction depends on the actual set `E`. I found no factor-aware transform that sums all pairs while retaining separation by measurement tuples. The next step is to seek a low-rank or factorized representation for this joint dependence and test it on formulas with distinct correction vectors.

## Evidence and scope

- Retrieved the paper's current raw TeX to `probes/legacy/openai_eth_false.tex` and inspected its cost formula, parameter choice, Taylor identity, and auxiliary-design bound.
- This report audits the paper's parameter equations; it is not an independent verification of the proof or a build check of the theorem.
- `probes/legacy/subexp_eu_weights.rs` checked the interpolation-weight identity for every `n≤9`, `q<n`, and monomial of degree at most `q`; compile/run command: `rustc --edition=2021 -D warnings -O probes/legacy/subexp_eu_weights.rs -o probes/legacy/subexp_eu_weights && probes/legacy/subexp_eu_weights`. The general identity follows from the partial alternating-binomial-sum formula, not from the finite test.
- No repo solver or proof file was changed. The numeric experiment is only a finite check; neither it nor the oracle bound is a lower bound on SAT algorithms that inspect formula structure.
- This report does not prove a polynomial-time SAT algorithm, ETH, or its negation. It rules out only a direct parameter retuning of the displayed routine under its stated design bound.
