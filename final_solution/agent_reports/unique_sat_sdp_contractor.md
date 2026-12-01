<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Degree-4 moment contractor: explicit failure

## Result

The order-2 Boolean moment/SOS relaxation below accepts a valid zero-solution
output of the nonlinear filter. It therefore does not decide all filter
outputs, including outputs with zero or one solution. This is a counterexample
to this particular contractor, not a lower bound for other SDP levels or a
complexity separation.

The core is the odd-charge Petersen Tseitin 3-CNF already defined and proved
unsatisfiable in [`flint_petersen_tseitin.lean`](../open_3sat/flint_petersen_tseitin.lean).
It has 15 edge variables, 10 parity constraints of width three, and 40 clauses.
Vertex 0 has odd charge; the other vertices have even charge. XORing all ten
equations makes every edge occur twice while the charges sum to one, so the
formula has no model.

## Relaxation

Use spin variables `z_e ∈ {-1,+1}`. For each edge subset `S`, write
`z_S = ∏_{e∈S} z_e`. Keep moments `y_S` for `|S| ≤ 4`, set `y_∅ = 1`, and
form the order-2 moment matrix

```text
M[A,B] = y_(A △ B),   |A|, |B| ≤ 2,    M ⪰ 0.
```

For each clause `C`, let `q_C = (1/8)∏(1 + s_e z_e)`, where each `s_e` is the
spin value that falsifies that literal. A satisfying assignment has
`q_C = 0`. Add the degree-4 equations `E[q_C z_T] = 0` for every constant or
single-spin multiplier `z_T` (`|T| ≤ 1`). This is a sound relaxation: any
actual satisfying assignment gives a feasible moment vector.

## Exact feasible point

For a vertex subset `U`, let `δ(U)` be its incident-edge cut. Set

```text
y_S = charge(U)   if S = δ(U) and |S| ≤ 4,
y_S = 0           otherwise,
```

choosing the smaller side of a cut. For the Petersen graph, the only nonzero
moments are `y_∅`, the ten vertex cuts of size three, and the fifteen cuts of
adjacent vertex pairs of size four. These are the 26 entries in the Lean file.

The 121 basis characters of degree at most two are grouped into 61 classes
under symmetric difference by a cut. The Lean file supplies an explicit class
and sign for each character and checks every matrix entry equals

```text
M[A,B] = sign(A) sign(B)  if class(A) = class(B),
         0                 otherwise.
```

Thus `M` is the Gram matrix of signed one-hot vectors, so it is positive
semidefinite. The same Lean check verifies all 640 cleared localizer equations
(40 clauses times 16 multipliers); each is exactly zero. All certificate
entries are integers in `{−1,0,+1}` before the clause factor `1/8`.

The finite certificate is in
[`unique_sat_sdp_contractor.lean`](../open_3sat/unique_sat_sdp_contractor.lean).
It reports only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`
for the `decide` checks; the gate checks use no axioms.

## Embedding it in a filter output

Add a fresh input bit `u`, the unit clause `¬u`, and the tautology
`(u ∨ ¬u ∨ e₀)` to the Petersen formula. The unit fixes `u=0`; the tautology
puts `{u,e₀}` in the filter's pair list without changing satisfiability. The
input remains unsatisfiable, hence it has zero solutions.

For `n=16`, choose `z=1`, select `{u,e₀}` in all four rows, set every row
coefficient and constant to zero, and choose coordinate count `d=0`. The
filter code then gives four rows with `q=u∧e₀=0`. Its Tseitin output adds one
product variable `y_i` per row, the three AND clauses, and the unit `¬y_i`;
there are no XOR gates because every coefficient is zero. Set `u=y_i=0`.
Each added clause is then satisfied for every edge assignment. Lean checks the
AND clauses and padding directly. Extend the moment vector by fixing each new
spin to `+1`; this only duplicates Gram vectors, and the added clause
false-indicators vanish identically. The emitted formula is still unsatisfiable
but its degree-4 moment relaxation is feasible.

This is one valid filter seed, not a statement about typical seeds. In this
16-variable instance there are 31 eligible pairs. With the filter's modulo
sampler, the specified event has probability at least
`(1/16)(1/32)^4(2^-64)(1/16)(1/4) = 2^-94`: the factors are `z=1`, the four
pair choices, all-zero coefficients on 16 variables in each row, all-zero
constants, and `d=0` (the latter has probability `1/4` for `below(5)`). Support
is the full 16 variables because the filter draws 128 support indices. No
claim about typical seeds is made.

The same construction gives a padded family with `N=15+k` input variables:
add `k` forced-zero variables, each with a unit clause and a tautology paired
with `e₀`. It has `N+15` eligible pairs. For `z=1`, the row count remains four.
Each row support has at most `2 + 4t ceil(log₂(2t))` variables, where
`t=max(8,ceil(sqrt(ceil(log₂ N))))`; hence the chance that all four coefficient
vectors are zero is `2^{-O(sqrt(log N) log log N)} = N^{-o(1)}`. For sufficiently
large `N` this is at least `N^{-1}`. The modulo samplers give probability
`Ω(N^{-1})` for `z=1`, `Ω(N^{-4})` for all four pair choices, and `Ω(N^{-1})`
for `d=0`; all four constants are zero with probability `1/16`. Together this
is an `Ω(N^{-7})` event of valid seeds whose outputs retain the feasible
degree-4 moments. This is an inverse-polynomial counterexample event, not a
claim that most filter seeds fail.

## Size and bit cost

For an output with `N` variables and `m` clauses, the relaxation has
`Σ_{i=0}^4 binom(N,i) = O(N⁴)` moment coordinates, an `O(N²) × O(N²)` PSD
matrix, and `O(mN)` localizer equations. Its explicit dense encoding has
`O((N⁴ + mN) log(N+m))` bits; coefficients have constant bit length. Building
that encoding takes polynomial bit time, bounded by the same expression.
This is the description cost only: no polynomial-time bound for solving
arbitrary exact SDP feasibility is claimed.

## Reproduction

The Lean check was run on a copy outside the repository, as required for repo
checks:

```sh
cp final_solution/open_3sat/unique_sat_sdp_contractor.lean /tmp/unique_sat_sdp_contractor.lean
lean /tmp/unique_sat_sdp_contractor.lean
```

Lean 4.36 exited `0`. The output prints the axiom lists described above.
