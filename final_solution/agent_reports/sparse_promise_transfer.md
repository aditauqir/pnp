<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Sparse-promise monotone transfer: SAT check

## Scope

This checks the theorem statement supplied in the project conversation. I did not find that theorem or its proof in this repository, so the notes below assume the statement is correct; they do not verify its Lean proof.

The result changes an ordinary circuit into a monotone AND/OR circuit, but only on inputs satisfying `live` and having at most `D` true bits. Its gate bound contains both `3^D` and `2^max(1,D)`.

## When the bound is polynomial

Let `n` be the circuit input width. If `g` and `c` are polynomial in `n` and `D ≤ a log₂(n)` for a fixed constant `a`, then

```text
3^D ≤ n^(a log₂ 3),     2^max(1,D) ≤ 2 n^a.
```

The displayed circuit bound is then polynomial in `n`. If `D` grows faster than `log n`, the `3^D` factor alone is superpolynomial. At `D = Θ(n)` it is exponential.

## Try it on 3-SAT

Encode a formula as a set of selected clauses, one Boolean input per possible clause. Let `f` mean UNSAT. Adding clauses preserves UNSAT, so `f` is monotone; `live` can say that at most `D` clauses are selected.

When `D = O(log n)`, each live formula has at most `3D` variables that occur. Enumerate assignments to those variables and check the clauses: at most `2^(3D) poly(n) = poly(n)` work. So this setting only covers sparse formulas that are already easy by direct search. At `D = Θ(n)`, the transfer bound is exponential and gives no general solver.

There is another gap: `HasCircuitSize n f g` asks for a small ordinary circuit for `f` on all inputs. A polynomial-size circuit for unrestricted UNSAT is not supplied by this theorem. If we use a small circuit only for an easy sparse-input extension, the conclusion still covers only that sparse promise. The existential circuit in the statement also needs an effective construction before it gives a uniform algorithm.

## Result

This may give monotone circuits for restricted sparse cases. It does not presently give a polynomial-time algorithm for unrestricted SAT or P = NP. The useful target would be a polynomial-size, efficiently constructible encoding of every hard SAT instance with only `O(log n)` active input bits; no such encoding is known here.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
