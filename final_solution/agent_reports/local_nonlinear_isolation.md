<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Local nonlinear isolation

## Status

This is an input-dependent nonlinear filter candidate. It keeps the original
witness variables, has polynomial output size, and reaches the
inverse-subexponential isolation scale. Lean checks a finite core. The full
isolation transfer is an adaptation of CIKP's proof and is not formalized.
A fixed polynomial-time contractor is still the key missing algorithm.

This is a scoped result, not a P = NP proof. The filter's success is
subexponential, and a contractor for every zero-or-one output in this family
would already imply NP = RP. A further derandomization step is needed for
P = NP.

## Filter

Compact the variables occurring in the 3-CNF F, and call their number n.
If n<4, decide directly. Let P(F) be the ordered list of distinct variable
pairs that occur together in a clause. If |P(F)|<2, the formula reduces to
1-SAT or 2-SAT, so decide directly. For each row, sample one pair (u_i,v_i)
independently from P(F), and set
q_i(x)=x_{u_i} AND x_{v_i}. This picks each nonlinear mask from the input.

Let ell=ceil(log2 n), T=max(8,ceil(sqrt(ell))), eps_n=1/T,
N=n-2, and s=4T*ceil(log2(2T)). These are integer-computable
parameters; eps_n is rational. For each row, start its support S with u_i,v_i.
If s>=N, add every other variable. Otherwise draw s indices independently
with replacement from the N remaining variables and add the selected ones
to S. Repeated draws add only one variable to S.

For each variable j in S, sample an independent fair bit a_j, and sample a
fair constant c. Keep x when

~~~text
c XOR (XOR over j in S of (a_j AND x_j)) XOR q_i(x) = 0.
~~~

Each row reads at most w=2+min(N,s) original variables. Its Boolean
relation is nonlinear. The Rust builder uses fresh Tseitin variables for the
AND/XOR gates. Each gate output is fixed by its inputs, so every kept original
assignment has exactly one extension to the output variables.

## Bounded random bits and isolation

All random choices can use a fixed number of unbiased bits. To sample from
{0,...,k-1}, take ceil(log2 k) bits and reduce modulo k. Each result then has
probability at least 1/(2k). Each support draw therefore hits any chosen
coordinate with probability at least 1/(2N); separate bit blocks make the
draws independent. Each row samples its pair from P(F), then uses one fair
coefficient bit for each variable in S and one fair constant bit.

Let r=floor(n/T). Condition on a chosen row pair (u_i,v_i). Consider x,y at
distance greater than r. If they differ on u_i or v_i, their restrictions to
S differ. Otherwise at least
r+1-2 > eps_n n-2 differing coordinates remain outside {u_i,v_i}. Whenever
s<N, n-2>s>=16T, so n>=4T. This makes the number of differing
coordinates at least eps_n n/2. Each support draw hits one of those
coordinates with probability at least eps_n/4. Since
s>=4T ln(2T)= (4/eps_n) ln(2/eps_n), it follows that

~~~text
Pr[x and y agree on S] <= (1-eps_n/4)^s
                         <= exp(-eps_n s/4)
                         <= eps_n/2.
~~~

If s>=N, S contains every variable and distinct assignments cannot agree on
S. When x and y differ on S, the random coefficient at a differing
coordinate and c make their two row outputs uniform over {0,1}^2. When
their restrictions agree, their row outputs agree because q_i reads only
variables in S. Combining these cases gives collision probability at most
1/2+eps_n/4 for every pair at distance greater than r. Rows are independent.

The concentration part of CIKP's isolation proof uses this far-pair
collision bound, independent rows, and a uniform output bit for each fixed
assignment (see [Calabro et al., Lemma 3](https://www2.cs.sfu.ca/~kabanets/papers/CIKP.pdf)).
Those properties hold here. Let z be a guess for
log2(|Sol(F)|), not for the number of solutions itself. For a correct z,
let M=z+ceil(4 eps_n z)+2 rows. The CIKP calculation gives probability
at least 2^(-5-(4 eps_n+h(eps_n))n) of retaining a semi-isolated solution
in the all-zero output fiber, where h is binary entropy.

For a satisfiable formula, 0<=log2(|Sol(F)|)<=n, so one of the n guesses
z=1,...,n satisfies log2(|Sol(F)|)<=z<=1+log2(|Sol(F)|). Select z by the
bounded modulo sampler, so each guess has probability at least 1/(2n). The
retained solutions then lie within radius r of one semi-isolated solution,
hence have diameter at most 2r. Let d be the diameter and C the differing
coordinates of a furthest pair. Choose d from 0,...,dmax, with dmax=2r,
using the same modulo sampler. Choose a d-subset by sampling a rank modulo binom(n,d) and
combinatorially unranking it, then assign its variables uniformly. The
particular set C and assignment that leave one solution each have
probability at least 1/(2 binom(n,d)) and 2^-d, respectively. Since
d<=2 eps_n n and eps_n<=1/8, binom(n,d)<=2^(n h(2 eps_n)).

Combining these bounds gives the conservative success probability

~~~text
p >= 1/[256 n (dmax+1)]
     * 2^(-(6 eps_n + h(eps_n) + h(2 eps_n)) n).
~~~

The factors account for the correct z guess, the d guess, modulo sampling,
and the CIKP concentration and coordinate-fixing steps. Unsatisfiable inputs
stay unsatisfiable because the filter only adds constraints. For fixed eps,
the bound is exponential in n. With eps_n above,
6 eps_n+h(eps_n)+h(2 eps_n)=o(1), so p=2^-o(n)/poly(n).

## Why vary the nonlinear mask by row

If every row reused one q_F(x)=x_u AND x_v, that term would cancel when two
rows are XORed. The current builder instead samples a row-specific pair.

Let t=|P(F)|. Each pair has probability at least 1/(2t). The first two
rows use two fixed different pairs with probability at least 1/(4t^2). Then
their XOR has two distinct degree-two monomials. This event is not needed for
isolation; it marks outputs where the quadratic terms do not cancel. Since
t<=n(n-1)/2, this extra condition costs only a polynomial factor.

The same isolation calculation appears to carry over without changing the
row count or width. Condition on any sequence of sampled pairs. For each
fixed row and each fixed x,y, q_i contributes only a fixed offset. If x and y
differ on the sampled support, one random coefficient and the row constant
make their two row outputs uniform over the four bit-pairs. If their support
restrictions are equal, their outputs agree because q_i reads only variables
in that support. The support-hit estimate is unchanged and uniform in the
chosen pair. Row seeds are independent, so averaging over the pair choices
keeps the same bound. The finite Lean check verifies pairwise uniformity for
two independent rows using two arbitrary local truth tables.

The row-pair choices use at most M*ceil(log2 t) random bits. The output-size
bound is unchanged. The all-same-pair seed is allowed, so a deterministic
contractor for every zero-or-one output still has the Unique-3-SAT
implication below. A contractor working only on a random subset does not.
This is a sharper filter candidate, not a SAT solver. The full CIKP transfer
and a polynomial contractor remain open.

## Output size and bit cost

The row function is a small circuit: one AND for q_i, then XOR gates for
the selected variables, then a unit clause for the row constant. Encode each
gate with Tseitin clauses. Its output is determined by its inputs, so every
kept assignment has exactly one auxiliary extension. This keeps the model
count, including the zero-or-one promise, unchanged.

If row i has k_i coefficients equal to one, it adds 1+k_i variables,
4+4k_i clauses, and 8+12k_i literal occurrences. The AND adds one variable,
three clauses and seven literals. Each XOR adds one variable and four
three-literal clauses. The final unit adds one clause and one literal. With
w the maximum support width, k_i<=w, M<=2n+2, and d<=n, the output bounds
are:

~~~text
variables: Nout <= n + M(w+1)
clauses:   C <= m + M(4+4w) + n
literals: R <= 3m + M(8+12w) + n
~~~

For ell<32, T=8 and w<=130. For ell>=32, T^2<=2ell and
ceil(log2(2T))<=T, so s<=8ell and w<=8ell+2. Thus, for all n>=4,
w<=130+8ceil(log2 n)=O(log n). It follows that Nout, C, and R are
O(m+n log n). If L is the input bit length, m,n=O(L). With variable IDs
and headers encoded in binary, the output length is O(L log^2 L).

The sampler uses at most s*ceil(log2(n-2)) support bits, w+1 coefficient
and constant bits, and ceil(log2 t) bits to choose a row pair, where
t=|P(F)|. A full random-bit bound is

~~~text
M*(ceil(log2 t)+s*ceil(log2(n-2))+w+1) + ceil(log2 n)
  + ceil(log2(dmax+1)) + 2n.
~~~

The last 2n bounds the subset rank and coordinate assignment. Since
M=O(n), w=O(log n), and s=O(sqrt(log n)*log log n), the support draws
use O(n (log n)^(3/2) log log n) bits in total. This dominates the other
terms.
The rank helper uses O(n)-bit integers and polynomial-time arithmetic.

The exact subset-rank helper is [coordinate_fixing.rs](../open_3sat/coordinate_fixing.rs).
It computes C(n,d) without a machine-word limit, reduces the supplied n-bit
stream modulo that count, and un-ranks the subset. External checks cover every
subset through n=9, every modulo bucket through n=8, and C(200,100). This is
only the sampling helper. It does not contract the filtered SAT formula.

The row builder is [nonlinear_row_filter.rs](../open_3sat/nonlinear_row_filter.rs).
It takes an in-memory CNF and a bit source, picks row masks and support,
compiles the gate clauses, then adds the coordinate fixing. The caller
must supply independent fair bits for the probability claim. This builder
rejects small inputs and formulas with fewer than two distinct variable
pairs, which reduce to 1-SAT or 2-SAT. It does not parse or print DIMACS.
Variable compaction walks only IDs that occur in clauses, so a large binary
declared range of unused variables does not add a linear scan.
External Rust checks cover row encoding, model-subset soundness, and active
variable compaction. They ran outside the repository.

The Lean core is [local_nonlinear_isolation.lean](../open_3sat/local_nonlinear_isolation.lean).
It checks every two-bit Boolean mask against all distinct input pairs and
all affine seeds, the constant-row behavior, truth-table clause and literal
bounds, exact AND and XOR gate clauses, and one two-input row with a unique
auxiliary extension exactly when it keeps the input. It proves any finite
XOR chain has one extension for fixed inputs, then proves the full row
semantics for an arbitrary term list (`nonlinear_row_has_unique_auxiliaries`):
the AND and prefix XOR outputs are forced, and the final keep equation decides
whether an extension exists. The Lean file does not prove that the Rust code
refines this relation, the asymptotic entropy estimates, or the full CIKP
transfer. It also proves the modulo width satisfies k<=2^w<2k and that every
residue has enough preimages to give probability greater than 1/(2k), in
`bounded_modulo_probability_bound`.

## Contractor experiments

The [contractor attempt](nonlinear_contractor_attempt.md) gives two exact
methods. Gaussian linearization is polynomial when its affine nullity is
O(log L), but an allowed four-row seed leaves n free bits. Boolean-ideal
elimination decides the full promise by quotient dimension, but its exact
matrix has 2^(O(n)) coordinates. Neither gives a polynomial contractor for
every output.

## Contractor target and implication chain

For a uniquely satisfiable 3-CNF F in the nontrivial case, the correct
logarithmic count guess is z=1 and M=4. Choose one pair (u,v) from P(F),
use it in all four rows, set every coefficient to zero, and set d=0. This is
an allowed seed. Make two candidates: all four constants are zero, or all
four are one. The unique witness has one fixed value of x_u AND x_v, so
exactly one candidate keeps it. If F is unsatisfiable, both candidates are
unsatisfiable. Both outputs have zero or one models. The direct 1-SAT and
2-SAT cases can be solved before this step.

A deterministic polynomial-time solver for every zero-or-one output in this
filter family would decide Unique-3-SAT by running on those two candidates.
Valiant-Vazirani's randomized reduction then gives the chain:

~~~text
filter contractor in P
  => Unique-3-SAT in P
  => NP subseteq RP
  => NP = RP
  + derandomize Valiant-Vazirani (or show RP=P)
  => P = NP
~~~

The Unique-3-SAT step uses the standard uniqueness-preserving conversion
from SAT to 3-CNF. The contractor implication names the exact missing
subproblem and the consequence of solving it. The isolation probability
does not itself give a SAT decider: a deterministic polynomial contractor
would imply NP=RP, while P=NP still requires removing randomness from the
Valiant-Vazirani step (or another deterministic polynomial route).

## Source

- Calabro, Impagliazzo, Kabanets, and Paturi, [“The Complexity of Unique k-SAT”](https://www2.cs.sfu.ca/~kabanets/papers/CIKP.pdf), Lemma 3 and its concentration and isolation proof.
- Valiant and Vazirani, [“NP Is as Easy as Detecting Unique Solutions”](https://ics.uci.edu/~vazirani/ValVaz.pdf), for Unique-SAT implying NP=RP.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
