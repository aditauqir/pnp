<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Nonlinear masked hash: first core

## Status

This checks one filter idea. It does not solve SAT. It still has no fixed polynomial-time contractor. It is Valiant–Vazirani hashing with a formula-picked quadratic mask, so there is no novelty claim here.

The finite Lean core is [`nonlinear_filter_core.lean`](../open_3sat/nonlinear_filter_core.lean). It checks the two-variable masked hash table, that the quadratic mask is not affine, and that the AND/XOR gate encodings preserve their truth tables. It also checks variable, clause, and literal counts for the circuit encoding. `#print axioms` reports only Lean's standard `propext` for the finite hash check; the gate checks have no axioms.

## One input-dependent nonlinear filter

First compact the active variables in a 3-CNF `F` to `x₁,…,xₙ`. If `n<2`, decide directly. Otherwise pick a pair `(u,v)` from a clause of `F`. If no clause has two active variables, use `(x₁,x₂)`. This gives one fixed mask

```text
q_F(x) = x_u AND x_v.
```

For a random row `a ∈ {0,1}ⁿ` and random bit `c`, retain assignments satisfying

```text
c XOR (a · x) XOR q_F(x) = 0.
```

The pair depends on `F`, and the filter is nonlinear in `x`. Take distinct `x,y` and a bit where they differ. If all other random bits are fixed, `c` and that bit of `a` give each output pair `(h(x),h(y))` exactly once. So each row is pairwise independent. Independent rows give the usual Valiant–Vazirani isolation guarantee.

To choose a depth `k`, generate `s=ceil(log₂ n)` bits `r` and set `k=1+(r mod n)`. Each depth has probability at least `1/(2n)`, so this distribution assigns at least half the mass of a uniform depth choice to every depth. The standard Valiant–Vazirani bound for independent pairwise-independent hash rows is at least `1/(4n)`; this selector therefore gives at least `1/(8n)`. This is an isolation bound only; it does not find the surviving assignment.

## Parsimonious 3-CNF encoding

Create one helper variable `z` for `x_u AND x_v`. Its clauses are `(¬x_u ∨ ¬x_v ∨ z)`, `(x_u ∨ ¬z)`, and `(x_v ∨ ¬z)`. They force exactly one value of `z` for each `x`.

Each selected parity row has at most `n+1` inputs: the `n` original bits and `z`. A chain of XOR gates uses at most `n` helper variables. Each XOR gate has four clauses of length three; a final unit clause sets the requested parity. These encodings give a one-to-one extension of every original assignment, so they preserve whether a hash bucket has zero, one, or many solutions.

For `k≤n`, let `N` be the variable count, `C` the clause count, and `R` the literal count. The exact upper bounds are

```text
N ≤ n + 1 + k n
C ≤ m + 3 + k (4n + 1)
R ≤ 3m + 7 + k (12n + 1)
```

Here `m` is the number of input clauses. These bounds match the Lean arithmetic lemmas. They count every helper variable and every gate clause.

## Bit cost

Use a binary CNF format with two fixed-width header fields, a two-bit clause length, and a sign bit plus a fixed-width variable ID for each literal. Define

```text
ℓ = ceil(log₂(N+1))
h = ceil(log₂(N+C+1))
B = 2h + 2C + (ℓ+1)R.
```

`B` is an explicit upper bound on the output bits. Sampling all `n` rows uses `n(n+1)` random bits; the depth selector uses `ceil(log₂ n)` more. With input bit length `L`, `m≤L`, `n≤3m`, and `k≤n`, so `N,C,R=O(L²)` and `B=O(L² log L)`. Compacting at most `3m` variable IDs by comparison sorting costs `O(L² log L)` bit operations when each comparison scans at most `L` bits. Building and writing the gates costs `O(B)`. Thus filter generation has polynomial bit cost and uses `O(L²)` variables.

The quadratic variable growth matters: this does not preserve CIKP's same-`n` comparison scale. Its inverse-polynomial success is stronger than inverse-subexponential as a probability, but the output has up to `O(n²)` variables, so it does not transfer a `2^{σ n}` Unique-k-SAT bound to the original `n` variables.

## The missing contractor

Every row still touches the original variables, so the formula has no proved low-width structure. Gaussian elimination can simplify the parity equations, but after conditioning on `q_F(x)`, it leaves an affine subspace intersected with the original 3-CNF. The subspace may have dimension `n-k`; enumerating it costs `2^(n-k)`. The isolation proof does not bound that dimension by `O(log L)`.

The next obligation is one fixed total procedure `Contract(F,k,a,c)`. It must decide every emitted zero-or-one formula correctly, halt for every seed, and use at most `C₀ B^d` bit operations. The constants `C₀,d` cannot depend on `F`. No such procedure is here. Rank and enumeration do not meet this bound.

## What would reach P = NP

If a polynomial-time promise solver for the zero-or-one formulas above were supplied, the isolation family would give `SAT ∈ RP`: UNSAT stays UNSAT, and a satisfiable input is isolated with probability at least `1/(8n)`. Amplification stays polynomial. This is not `P = NP`.

There are two separate ways to finish the bridge. A deterministic polynomial-size list in which every output has zero or one model, and at least one output is uniquely satisfiable whenever `F` is, plus the promise solver, would give a deterministic SAT decider. Alternatively, a theorem `RP=P` would turn the randomized SAT decider into a deterministic one. Under the Impagliazzo–Wigderson exponential-circuit hardness assumption for a language in `E`, `P=BPP`, hence `RP=P`; that route also still needs the promise solver. Neither missing piece is proved here. The repo's [`complexity_transfer.lean`](../complexity_transfer.lean) then transfers a polynomial SAT decider through Cook–Levin reductions.

## Sources and scope

- Valiant and Vazirani, [“NP Is as Easy as Detecting Unique Solutions”](https://ics.uci.edu/~vazirani/ValVaz.pdf), Theorem 1.1 and the isolation proof. The filter above uses the standard pairwise-independent hash form.
- Calabro, Impagliazzo, Kabanets, and Paturi, [“The Complexity of Unique k-SAT”](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/CalabroImpagliazzoKabanetsPaturi_2008_jcss.pdf), Section 5. Their comparison concerns the number of variables; this construction increases it quadratically.
- Impagliazzo and Wigderson, [“P=BPP unless E has sub-exponential circuits”](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf), Theorem 2.
- Ben Daniel, [“Near-Inverse-Linear Barriers for Explicit Affine Witness Isolation”](https://arxiv.org/abs/2610.11432), an October 2026 preprint. This report's mask is nonlinear; no claim is made that the affine-filter theorem applies to it.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
