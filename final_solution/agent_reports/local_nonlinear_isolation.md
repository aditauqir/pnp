<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Local nonlinear isolation

## Status

This is a cleaner candidate than `nonlinear_masked_hash.md`: it keeps the
original `n` witness variables and has a polynomial-size CNF encoding while
getting inverse-subexponential isolation. The Lean file checks the finite
two-bit core. The polynomial-time contractor is still missing, so this does
not solve SAT or prove P = NP.

The family is not claimed as new. Its isolation analysis copies the sparse
hash argument of Calabro, Impagliazzo, Kabanets, and Paturi (CIKP), replacing
each sparse parity row by a local truth-table row. The difference is that our
row has a formula-picked nonlinear mask. That mask does not improve the
collision bound.

## Filter

Compact the variables that occur in the 3-CNF `F`. Write their number as `n`.
If `F` is trivial or has fewer than two active variables, decide it directly.
Otherwise choose two different active variables `u,v` from one clause of `F`
and set

```text
q_F(x) = x_u AND x_v.
```

For one row, choose `w-2` variables uniformly from the other `n-2` variables.
Let `S` contain those variables and `u,v`. Sample independent uniform bits
`a_j` for `j` in `S`, and a uniform bit `c`. Keep the assignments satisfying

```text
c XOR (XOR over j in S of (a_j AND x_j)) XOR q_F(x) = 0.
```

The row reads `w` original variables. Its Boolean relation is nonlinear when
the selected mask is AND. Its support is chosen using a pair in `F`, so the
filter depends on the input. Each row still has only one fixed-width local
truth table to encode; there are no new witness variables.

## Isolation calculation

Take two assignments `x,y` whose restrictions to `S` differ. Pick a coordinate
`j` in `S` where they differ. Once every other random bit is fixed, `c` and
`a_j` make the ordered pair of row outputs take each of its four values once.
The fixed term `q_F` only flips outputs by constants; it does not change that
count. Thus their outputs are independent uniform bits on this event.

Now suppose the Hamming distance between `x` and `y` is at least `r=ceil(εn)`.
If they differ only on `u,v`, their restrictions to `S` always differ. In the
other case they differ on at least `r-2` of the `n-2` randomly sampled
coordinates. For `n >= 4/ε`, this gives

```text
Pr[x|S = y|S] <= (1 - ε/2)^(w-2)
                 <= exp(-ε(w-2)/2).
```

Choose `w = 2 + ceil((2/ε) ln(2/ε))`. Then the last probability is at most
`ε/2`, and the collision probability of a row is at most `1/2 + ε/4`.
This is stronger than the `1/2 + ε/2` collision bound used in CIKP's sparse
parity argument. Their concentration, solution-clustering, and final random
coordinate-fixing steps therefore give the same lower bound on the chance
that an output has exactly one satisfying assignment:

```text
1 / (32 n 2^(3 h(2ε)n))
```

Here `h` is binary entropy and the row count for a guess `z` of the solution
count is `M = z + ceil(4εz) + 2`, with `1 <= z <= n`. One of the `n` guesses
has `log₂ |Sol(F)| <= z <= 1 + log₂ |Sol(F)|`. The `n`-factor accounts for
guessing it. Unsatisfiable inputs stay unsatisfiable because only constraints
are added.

Use `ε_n=min(1/8,1/sqrt(ln n))` for `n>=3`, and cap the row width at `n`:

```text
w(n) = 2 + min(n-2, ceil((2/ε_n) ln(2/ε_n))).
```

If the cap makes `w=n`, a row sees every variable and distinct assignments
never collide. Otherwise the distance estimate above applies. For `n>e^64`,
`w=O(sqrt(ln n) ln ln n)` and `h(2ε_n)n=o(n)`. So the success is
`2^-o(n)/poly(n)`, the CIKP comparison scale. For every fixed `ε`, the bound
is still exponential in `n`; the inverse-subexponential statement uses the
parameter choice that shrinks with `n`.

## Exact output and bit cost

Encode each row relation by its canonical CNF: for every local assignment
where the row is false, add the width-`w` clause that excludes that assignment.
There are at most `2^w` clauses and at most `w 2^w` literals per row. The
original formula has `m` clauses and at most `3m` literals. The final
coordinate-fixing step adds at most `n` unit clauses. Since `ε<=1/8`,
`M <= 2n+2`. The output bounds are therefore

```text
variables: N = n
clauses:   C <= m + (2n+2) 2^w + n
literals: R <= 3m + (2n+2) w 2^w + n.
```

For `n<=e^64`, `w<=47`, so `2^w<=2^47`. For `n>e^64`,
`w<=2 ln n+2`, so `2^w<=4n^2`. Thus, for every `n>=3`,
`2^w<=2^47+4n^2`, an explicit polynomial bound. In particular,
`C<=m+(2n+2)(2^47+4n^2)+n` and
`R<=3m+(2n+2)w(2^47+4n^2)+n`. With input bit length `L`, both `m` and `n`
are at most `L`; these are polynomial-size outputs. The fixed `2^47` term is
large, but it is a constant and does not hide an input-dependent exponent.

For a binary CNF encoding, let

```text
V = ceil(log₂(N+1))       variable-ID bits
H = ceil(log₂(N+C+1))     header bits per field
Q = ceil(log₂(w+1))       clause-width bits
B = 2H + C Q + (V+1)R    total encoded bits
```

Each literal uses one sign bit and `V` index bits. The two headers store `N`
and `C`; each clause stores its width and literals. The bounds above give
`B=O(L^3 log^2 L)` for the chosen `ε`. Generating the rows takes polynomial
random bits. Enumerating the local truth tables and writing the CNF takes
polynomial bit operations, including the explicit `2^47` small-parameter
bound. The hash is randomized; this is not a deterministic SAT algorithm.

The Lean core is [`local_nonlinear_isolation.lean`](../open_3sat/local_nonlinear_isolation.lean).
For every one of the 16 Boolean functions on two bits, it checks that all
distinct input pairs map uniformly over all eight affine seeds. It also records
the exact truth-table clause and literal bounds. It does not formalize the
asymptotic entropy estimate or the full CIKP transfer.

## The missing contractor and P = NP step

The output keeps `F` and adds random local constraints. Its width is
`O(sqrt(ln n) ln ln n)`. The isolation proof says that some seeds leave one
model; it does not provide an algorithm for deciding those zero-or-one
outputs. No fixed polynomial-time contractor is known for this family. This
is the main missing algorithmic step.

Even a contractor here would use `2^o(n)` trials at this success rate, giving
at best a randomized subexponential SAT algorithm. To get P = NP, one still
needs a polynomial-size deterministic list that includes a useful seed and a
correct contractor, or a separate derandomization result strong enough to
make the SAT decision deterministic in polynomial time. The isolation proof
alone supplies neither.

## Source

- Calabro, Impagliazzo, Kabanets, and Paturi, [“The Complexity of Unique k-SAT”](https://www2.cs.sfu.ca/~kabanets/papers/CIKP.pdf), Lemma 3. We use their proof after checking the same far-pair collision bound for local nonlinear rows.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
