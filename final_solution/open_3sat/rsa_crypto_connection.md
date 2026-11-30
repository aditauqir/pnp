# RSA and the 3-SAT target

No RSA key files are present in this repository. The cryptography connection gives a consequence of `P = NP`, but it does not currently give a route to prove it.

## What follows if `P = NP`

Given a public RSA input `(N, e, c)`, define a decision question for each plaintext prefix: does some `m < N` with that prefix satisfy `m^e = c mod N`? The witness `m` uses at most `ceil(log2 N)` bits, and modular exponentiation verifies it in time polynomial in the input bit length. So each prefix question is in NP.

If `P = NP`, each prefix question has a polynomial-time decision algorithm. Ask it for the next bit, keeping a prefix that still has a completion. At most `ceil(log2 N)` queries recover a plaintext. The same prefix search applies to factors of `N`. Thus `P = NP` would make RSA inversion and integer factorization polynomial-time search tasks.

The implication does not run backward. A fast RSA inverter or factoring algorithm would solve those particular tasks; it would prove `P = NP` only if every NP problem had a polynomial-time reduction to that task. No such reduction is known. The original RSA paper says the scheme's security rests partly on factoring, while later work records that the general relation between RSA inversion and factoring remains unresolved; a specific result covers algebraic reductions for low-exponent RSA. [Rivest, Shamir, and Adleman (1978)](https://people.csail.mit.edu/rivest/pubs/RSA78.pdf), [Boneh and Venkatesan (1998)](https://crypto.stanford.edu/~dabo/pubs/papers/no_rsa_red.pdf).

Shor's factoring algorithm is polynomial-time on a quantum computer. That is a separate model of computation and is not a classical polynomial-time algorithm for 3-SAT. [Shor (1995)](https://arxiv.org/abs/quant-ph/9508027).

## Effect on the current work

RSA gives a consequence to check against a proposed `P = NP` algorithm, not a solver for arbitrary 3-SAT. Keep the proof target on 3-SAT and require one algorithm with a polynomial worst-case bound for every input. The RSA investigation found no general 3-SAT lead.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
