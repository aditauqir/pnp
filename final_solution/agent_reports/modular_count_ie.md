<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Inclusion-exclusion modulo `2^n + 1`

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

## Question and exact reduction

Let `r` be the number of active variables after removing unused variables, and let `M=2^r+1`. For any 3-CNF `F`,

```text
0 ≤ #SAT(F) ≤ 2^r < M.
```

So `#SAT(F) mod M` equals the exact count. In particular, its residue is nonzero exactly when `F` is satisfiable. A polynomial-time zero/nonzero test for this residue would solve unrestricted 3-SAT in polynomial time. The modulus makes the decision target exact; it does not by itself provide a way to evaluate it.

For the coefficient circuit from [`ie_factorization.md`](ie_factorization.md), write `t(p)` for the number of fixed variables in partial assignment `p`. Its exact weighted sum is

```text
#SAT(F) = Σ_p c_p · 2^(r - t(p)).
```

Since `2^r ≡ -1 (mod M)` and `M` is odd, let `u=2⁻¹ mod M`. Then

```text
#SAT(F) ≡ -Σ_p c_p · u^t(p)  (mod M).
```

This is a degree-weighted evaluation of the coefficient circuit. It is an exact modular construction, but still needs a way to apply the weights without listing the `p` states.

## Why direct circuit substitution does not work

The coefficient algebra has `a_i²=a_i`, `b_i²=b_i`, and `a_i b_i=0`. A scalar substitution sending both force symbols to `u` cannot respect these identities: `u` is invertible modulo `M`, while `u²≡u` would imply `u≡1`, contradicting `2u≡1` for `M>1`. Also, `u²` is not zero, so the opposite-force relation fails. Therefore evaluating the existing algebra circuit gate by gate at `u` is invalid. This rules out that direct shortcut, not other circuit-evaluation methods.

There is an exact matrix interpretation. For each Boolean variable, use the two diagonal projectors `A=diag(1,0)` and `B=diag(0,1)`. A clause's falsifying monomial is the tensor product of the projectors for its falsifying literal values, with identity on other variables. The product of `(I - falsifying_projector_C)` over all clauses is diagonal with a `1` exactly on satisfying assignments. Its trace modulo `M` is `#SAT(F) mod M`.

This matrix has dimension `2^r`. Storing its diagonal explicitly costs `Θ(r·2^r)` bits because each residue uses `r+1` bits. Keeping the factors tensorized avoids writing that diagonal, but then the trace is a tensor contraction. A tree-decomposition contraction is exponential in its separator width; no polynomial bound for unrestricted 3-CNF follows. A polynomial-time contraction or zero-test would itself be a polynomial SAT algorithm.

## Bit costs and encoding detail

With `r` active variables and input length `L`, `r≤L` and `M` has `r+1` bits. Schoolbook modular addition costs `O(r)` bit operations and multiplication costs `O(r²)`. Direct inclusion-exclusion uses `2^m` clause subsets; each subset can be checked and its term accumulated in `poly(L)` bit operations, for total `2^m·poly(L)`. A grouped table can contain up to `3^r` states; each coefficient has at most `m+1` bits, so direct accumulation remains exponential.

The modulus must use the active-variable count. If a binary-encoded DIMACS header declares a huge number of unused variables, writing `2^n+1` itself needs `n+1` bits and may be superpolynomial in the input length. Compacting to `r` active variables preserves satisfiable versus unsatisfiable and keeps the modulus polynomial-size. Handle the zero-active-variable case directly, since `2^0+1=2` is even and has no inverse of two.

The modulus also does not make the coefficient vector sparse. In each block

```text
(x_i ∨ a_i ∨ b_i) ∧ (¬x_i ∨ a_i ∨ b_i),
```

the coefficient polynomial is `1 - A_x A_a A_b - B_x A_a A_b`: its three coefficients are `+1,-1,-1`. Across `k` disjoint blocks there are `3^k` nonzero coefficients, all still nonzero modulo `2^(3k)+1`. The formula is satisfiable and has `6^k` models. The probe checks this family through `k=5`.

## Probe and result

[`probes/modular_count_ie.rs`](../../probes/modular_count_ie.rs) builds grouped coefficients from clause subsets, applies the degree-weight formula modulo `M`, and compares it with direct assignment counting. Run:

```sh
rustc --edition=2021 -D warnings -O probes/modular_count_ie.rs -o probes/bin/modular_count_ie
probes/bin/modular_count_ie
```

It checked the 256 subsets of all eight signed 3-clauses on three variables, 200 generated formulas on 3–6 variables, and the disjoint-block family through 15 variables. Exact counts, residues, and zero tests agreed. This is finite validation of the identities and code, not evidence for a polynomial algorithm. The executable was built in `probes/bin/` for the run and removed afterward; only source and report remain.

## Relation to the RH lift probe

This route is separate from the RH lift idea. The modular trick gives an exact target residue and a matrix-trace representation; it does not supply a new lift or an invariant that makes the contraction small. The common missing step is a proven polynomial-size way to combine local pieces into the global answer. No transfer from the RH argument to this SAT contraction is established here.

## Limit and next step

The residue formulation is useful because it turns UNSAT into a zero test with a modulus only `r+1` bits long. But for active variables, it equals the full `#SAT` count without wraparound. The direct subset and state expansions remain exponential, and the scalar-evaluation shortcut fails. The next step would need a new polynomial-time tensor contraction or a decision-only invariant that proves the trace is zero or nonzero for every 3-CNF. No such method is established here; 3-SAT remains open.
