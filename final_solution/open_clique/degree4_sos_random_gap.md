# SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir)

# Degree 4 SOS has a random-graph CLIQUE gap

## Result

This gives a published fixed-degree gap instead of a new calculation on the lex powers. Meka, Potechin, and Wigderson prove that for a uniformly random graph `G ~ G(n, 1/2)`, with high probability the `r`-round SOS relaxation for maximum clique has integrality gap at least

```text
n^(1/(2r)) / (C^r (log n)^2)
```

for an absolute constant `C`. At `r = 2`, this is the degree-4 moment/SOS relaxation and the gap is at least `n^(1/4)/(C^2 (log n)^2)`. Meanwhile, the true maximum clique is `(2 + o(1)) log_2 n` with high probability. So degree 4 is polynomial-time computable, but its estimate can exceed the true answer by a polynomial factor on typical random graphs. The paper states that fixed `r` takes `n^{O(r)}` time. [Theorem 1.1 and the random-clique estimate](https://arxiv.org/abs/1503.06447)

## What the certificate is

Use Boolean variables `x_v`, nonedge equations `x_u x_v = 0`, and objective `sum_v x_v`. For each set `I` with `|I| <= 2r`, the paper defines a linear functional on squarefree monomials by

```text
M_G(product_{i in I} x_i)
  = deg_G(I) * binom(k, |I|) / binom(2r, |I|),
```

where `deg_G(I)` counts the `2r`-vertex cliques containing `I`; extend it multilinearly and reduce powers using `x_v^2 = x_v`. It satisfies the clique equations. Their main technical theorem shows the associated moment matrix is positive semidefinite with high probability for `k <= 2^(-cr) * (sqrt(n)/log n)^(1/r)`, for an absolute `c > 0`. Thus it is a degree-`2r` pseudoexpectation certifying relaxation value at least `k`, even when the actual graph clique number is only logarithmic. [Certificate construction and PSD theorem](https://arxiv.org/abs/1503.06447)

At `r = 2`, the PSD matrix is indexed by monomials of degree at most 2, so its dimension is `1 + n + binom(n,2) = O(n^2)`; moments through degree 4 give `O(n^4)` scalar entries. This is a concrete polynomial-size relaxation with a growing gap. In general, the hierarchy uses `n^{O(r)}` time and has the stated random-graph gap. The theorem does not say that every polynomial-time CLIQUE algorithm fails, and it does not give a deterministic hard graph family.

## Evidence and limit

This note reports the paper's asymptotic theorem and its explicit certificate formula; it adds no local Rust or Lean verification. It does not test degree 4 on `H_2` from the lex-power route. The graph distribution, high-probability PSD proof, and constants are exactly the paper's scope. The folder stays open: this is a limitation of one polynomial-time SDP family, not a proof that CLIQUE lacks a polynomial-time exact algorithm.
