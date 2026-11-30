# Idea dump: next routes

This is a list of candidate directions and the thing each one still needs to prove. It is not a P = NP proof.

## Is the base case the foundation?

The TXT's first step is a warm-up/control case: take a known fast task such as sorting and compare solving it with checking a proposed result. `BASE_CASE_merge_sort` records that example. Sorting itself is a function, not a yes-or-no language; its decision version can be checked quickly, but it is not an NP-complete target and no SAT reduction comes from it here. So the current SAT work is not logically built on merge sort. The base case helps explain P versus NP, but it gives no shortcut for SAT.

The next TXT step is the actual target: an exact, deterministic polynomial-time solver for a decision problem such as SAT. Its time must be polynomial in the number of input bits, for every input. Since every NP problem reduces to SAT in polynomial time, that would give P = NP. A solver for Clique, Knapsack, or TSP would also work if its input and decision form are precise and SAT reduces to it.

I also tried the merge-sort analogy directly. Merge sort can combine two sorted halves using a short ordered summary. If SAT variables are split into halves, clauses crossing the split couple their assignments; a direct dynamic program must keep the separator assignments. With a separator of size `s`, that table can have `2^s` entries, and arbitrary formulas can have `s = Θ(n)`. This shows why the plain split-and-merge pattern fails; it does not rule out a different compact summary.

## Certificate-size check

The general NP rule is that the whole certificate has polynomially many bits in the input length. Individual fields need not be constant-size; a vertex ID needs `O(log n)` bits, and binary arithmetic must count the bits of the values. SAT uses an `n`-bit assignment; Clique can use `k` vertex IDs (`O(k log n)` bits); Hamiltonian Path and TSP can use one `n`-vertex order; Knapsack and Partition can use an `n`-bit chosen-item list. Each proposed witness is checked in polynomial bit time. An exponential truth table is a bad certificate choice, but that alone does not prove a problem has no other short certificate. The hard step here remains finding a satisfying witness in polynomial time for every input.

## Candidate routes

- **A* and Dijkstra:** better ordering can cut many states on easy cases. TSP A* still uses up to `n * 2^n` states. Need a proof that every input uses only polynomially many states, or a different exact compressed state representation.
- **SAT counting and inclusion-exclusion:** for general CNF with possibly wide clauses, exact cancellation gives a polynomial counter when `m <= c log n` and all `n` variables appear. This is not a useful asymptotic subcase for fixed-width 3-SAT: `n <= k*m` there, so the clause bound forces `n` to stay bounded. The direct sum has `2^m` terms and stops helping when `m` grows with `n`. The OpenAI subexponential method improves this for unrestricted fixed-width formulas, but its current parameter constraints still leave a superpolynomial group-enumeration term. See `open_3sat/openai_eth_followup.md`.
- **Matrix multiplication for Clique:** fast matrix products help with fixed-size patterns such as triangles. For variable clique size, counting walks does not directly count cliques, and an exponent depending on `k` is not polynomial in the full input. The active experiment tries to make this route exact for variable `k`.
- **SAT algebra:** Gaussian elimination solves XOR constraints. General OR clauses are not just linear equations. A useful result would be a polynomial-size exact encoding/elimination for every SAT instance, not only XOR-heavy cases.
- **LP/SDP or spectral bounds:** a bound can reject some inputs without search. The hard part is proving it is always tight enough, or has a polynomial-size exact certificate when the answer is no.
- **Graph separators and treewidth:** dynamic programming is fast when the graph has small separators. The general problem needs a polynomial bound even when those separators are large.
- **Neural nets or SVM:** these may choose a promising branch or pattern. That can make examples faster, but an exact solver with a fallback may still take exponential time. A proof needs a global bound or a checkable certificate that avoids that fallback.
- **Knapsack generating functions:** the product can encode all subsets, but binary weights can make the coefficient range exponential in the input length. The active experiment checks whether exact compression avoids that growth.

## Current next checks

The TSP agent added assignment and MST bounds. On a cheap-clique-plus-pair family, row and full assignment bounds expand `1 + (n−3)·2^(n−4)` states; MST saves only `n−3` of them. At `n=14` it still expands 11,254 states. Lean checks the lower-bound cores; Rust matched brute force on 1,096 small weighted graphs.

The Knapsack agent packed all subset counts into one large-base integer. It is exact, but the integer has at least `Θ(n2^n)` bits on powers-of-two weights with only `Θ(n²)` input bits. Meet-in-the-middle helps small item counts but is still exponential in the count.

For Clique, `trace(A^k)` is a false test for variable `k`: a 4-cycle has 32 closed walks of length 4 but no 4-clique. Faster matrix multiplication does not fix that. The fixed-`k` clique bound still has an exponent depending on `k`.

A local Pi literature search also found an OpenAI Math preprint claiming fixed-width SAT counting in subexponential time. Its paper theorem and Lean scope note use different `log log n` factors. Both exponents are `o(n)` and `ω(log n)`, so both bounds are subexponential but still superpolynomial. The separate `Final.lean` contains the formal proof; a comparator wrapper has a `sorry`. This is a useful newer baseline to study, not a P=NP result. A source-graph audit found no local `sorry` or custom `axiom` in its 2,619-module import closure; 51 imports are external Lean/Mathlib modules, and no independent upstream build was run.

Keep each folder `open` unless a full polynomial algorithm and proof are actually established.
