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
If n<4, decide directly. If no clause contains two distinct variables,
simplify to 1-CNF and decide directly. Otherwise take the first clause with
two distinct variables and its first such pair u,v in input order. Define
q_F(x)=x_u AND x_v. This nonlinear mask is picked from the input formula.

Let ell=ceil(log2 n), T=max(8,ceil(sqrt(ell))), eps_n=1/T,
N=n-2, and s=4T*ceil(log2(2T)). These are integer-computable
parameters; eps_n is rational. For each row, start the support S with u,v.
If s>=N, add every other variable. Otherwise draw s indices independently
with replacement from the N remaining variables and add the selected ones
to S. Repeated draws add only one variable to S.

For each variable j, sample an independent fair bit a_j, and sample a fair
constant c. Keep x when

~~~text
c XOR (XOR over j in S of (a_j AND x_j)) XOR q_F(x) = 0.
~~~

Each row reads at most w=2+min(N,s) original variables. Its Boolean
relation is nonlinear and uses no new witness variables. Encode it by its
canonical truth-table CNF.

## Bounded random bits and isolation

All random choices can use a fixed number of unbiased bits. To sample from
{0,...,k-1}, take ceil(log2 k) bits and reduce modulo k. Each result then has
probability at least 1/(2k). For a support draw, each of the N coordinates
therefore has probability at least 1/(2N); separate bit blocks make the draws
independent. Generate n independent coefficient bits and use the bits for
variables in S.

Let r=floor(n/T). Consider x,y at distance greater than r. If they
differ on u or v, their restrictions to S differ. Otherwise at least
r+1-2 > eps_n n-2 differing coordinates remain outside {u,v}. Whenever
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
their restrictions agree, their row outputs agree because q_F reads only
variables in S. Combining these cases gives collision probability at most
1/2+eps_n/4 for every pair at distance greater than r. Rows are independent.

The concentration part of CIKP's isolation proof uses this far-pair
collision bound, independent rows, and a uniform output bit for each fixed
assignment. Those properties hold here. Let z be a guess for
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

## Next variant: vary the nonlinear mask by row

In the current version every row uses the same q_F(x)=x_u AND x_v. When
two row equations are XORed, this common term cancels. So the current filter
is one quadratic condition plus affine differences. A stronger candidate
uses a different clause-pair mask in different rows.

Let P(F) be the ordered list of distinct unordered pairs of variables that
occur together in an input clause. If P(F) is empty, simplify to 1-CNF. If
it has one pair, simplify to 2-CNF. Both cases are decidable in polynomial
time. Otherwise, let t=|P(F)| and sample a pair from P(F) independently for
each row, and use
q_i(x)=x_{u_i} AND x_{v_i} for that row's pair. Include u_i and v_i in its
support as before. Each pair has probability at least 1/(2t). The first two
rows use two fixed different pairs with probability at least 1/(4t^2). Then
their XOR has two distinct degree-two monomials. Conditioned on this event,
the isolation bound remains p, so both events occur with probability at
least p/(4t^2). Since t<=n(n-1)/2, the loss is polynomial.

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

The row-pair choices add at most M*ceil(log2 t) random bits. The output-size
bound is unchanged. The all-same-pair seed is allowed, so a deterministic
contractor for every zero-or-one output still has the Unique-3-SAT
implication below. A contractor working only on a random subset does not.
This is a sharper filter candidate, not a SAT solver. The full CIKP transfer
and a polynomial contractor remain open.

## Output size and bit cost

A row of width at most w has at most 2^w clauses and w*2^w literals.
There are M<=2n+2 rows, and coordinate fixing adds at most n unit clauses.
For the output CNF, with m input clauses:

~~~text
variables: Nout = n
clauses:   C <= m + (2n+2) 2^w + n
literals: R <= 3m + (2n+2) w 2^w + n
~~~

For ell<32, T=8, s=128, and w<=130. For ell>=32, T^2<=2ell
and ceil(log2(2T))<=T, so s<=8ell, w<=8ell+2, and
2^w<=4*2^(8ell)<=1024n^8. Hence, for every n>=4,

~~~text
2^w <= 2^130 + 1024n^8.
~~~

This gives C=O(m+n^9) and R=O(m+n^9 log n), with a large fixed constant.
If L is the input bit length, m,n=O(L), so the output has polynomial
binary size. For one explicit encoding, define

~~~text
V = ceil(log2(n+1))       variable-ID bits
H = ceil(log2(n+C+1))     header bits per field
Q = ceil(log2(w+1))       width bits per clause
B = 2H + C Q + (V+1)R    total output bits
~~~

The bounds give B=O(L^9 log^2 L). Support sampling uses at most
s*ceil(log2(n-2)) bits per row; coefficients and c use n+1 bits per row.
For N=n-2, a concrete upper bound on all random bits is

~~~text
M*(s*ceil(log2 N)+n+1) + ceil(log2 n)
  + ceil(log2(dmax+1)) + 2n.
~~~

Here the last 2n bounds the subset rank and coordinate assignment. Since
M<=2n+2 and s=O(sqrt(log n)*log log n), this is O(n^2) bits. Time to
enumerate truth tables and write the output is polynomial in L. Modulo
reduction and combinatorial unranking use integers with O(n) bits.

The exact subset-rank helper is [coordinate_fixing.rs](../open_3sat/coordinate_fixing.rs).
It computes C(n,d) without a machine-word limit, reduces the supplied n-bit
stream modulo that count, and un-ranks the subset. External checks cover every
subset through n=9, every modulo bucket through n=8, and C(200,100). This is
only the sampling helper. It does not contract the filtered SAT formula.

The Lean core is [local_nonlinear_isolation.lean](../open_3sat/local_nonlinear_isolation.lean).
It checks every two-bit Boolean mask against all distinct input pairs and
all affine seeds, the constant-row behavior, truth-table clause and literal
bounds, and that adding rows preserves a zero-or-one model-count promise.
It does not prove the asymptotic entropy estimates or the full CIKP transfer.

## Contractor target and implication chain

For a uniquely satisfiable 3-CNF F, the correct logarithmic count guess is
z=1 and M=4.
Set every coefficient a_j to zero. Make two candidate outputs: all four
constants c are zero, or all four are one, with d=0. The unique witness has
one fixed value of q_F, so exactly one candidate keeps it. If F is
unsatisfiable, both candidates are unsatisfiable. Both candidates therefore
satisfy the zero-or-one promise.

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
