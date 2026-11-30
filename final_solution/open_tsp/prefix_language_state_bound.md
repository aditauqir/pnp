# SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir)

# Prefix-state compression bound

**Status: OPEN.** This rejects a polynomial-state compression of exact path-prefix dynamic programming. It is not a lower bound on all TSP algorithms.

## Candidate and test family

A natural attempt is to merge partial tours that have the same current city, visited-city count, and cost-so-far. For each `n`, use the complete symmetric cost matrix

```text
c(i,j) = 1+i+j  when i ≠ j;    c(i,i)=0.
```

It is a metric: for distinct `i,j,k`, `c(i,j) ≤ c(i,k)+c(k,j)`. Every tour costs at most `B=2n(n−1)`, since every off-diagonal edge costs at most `2n−2`. Thus the TSP answer is YES, but the budget leaves all completions available and exposes which cities remain unvisited.

Consider prefixes that start at city 0, visit `S={0,1}∪T`, and end at city 1, where `T⊆{2,…,n−1}`. Take the path `0`, then the cities of `T` in increasing order, then `1`. If `k=|T|` and `s=Σ_{v∈T}v`, its cost is `k+2+2s`. So any two different sets `T` with the same `(k,s)` produce prefixes with the same endpoint, visited count, and cost.

There are `2^(n−2)` choices of `T`. The pair `(k,s)` has at most

```text
G(n) = (n−1) · (1 + Σ_{v=2}^{n−1} v) = n(n−1)²/2
```

possible values. Therefore some single `(endpoint, count, cost)` state represents at least `2^(n−2)/G(n)` different visited sets. This lower bound is exponential in `n` and superpolynomial in the explicit `Θ(n² log n)` cost-matrix input length.

## Exact missing information

Let `S≠T` be two such visited sets in the same cost class. Append to the prefix for `S` the cities in `[n]\S` in increasing order, then close the tour to city 0. This is a valid budget-feasible completion from `S`. Since `S` and `T` have the same size, they are incomparable; the suffix contains a city in `T\S`, which has already been visited from `T`. So this suffix is invalid from `T`.

Thus these prefixes have different continuation languages even though their endpoint, count, and cost agree. Any exact dynamic program that processes one city at a time and merges prefixes only when every future suffix has the same accept/reject result needs at least `2^(n−2)/G(n)` states on this family. It cannot get a polynomial state bound from endpoint, visited count, cost, or any coarser summary that merges those continuation classes. The missing invariant is the remaining-city set, or an equally informative representation of which suffixes remain legal.

This does not rule out a global algorithm that does not process path prefixes or a different algebraic certificate. The family itself is an easy YES instance. It only shows why an exact path-prefix state machine cannot compress the remaining-city information to polynomially many continuation-equivalent states on every TSP input.

## Checks

The outside-repository Rust probe is `/Users/aditauqir/Code/pnp-check/prefix-language/probe.rs`. It checks every pair of same-`(count,sum)` prefixes for `n=5,…,10`: the sorted complement completes one prefix and fails from the other. It also computes the largest class by a polynomial-size count DP for larger `n`.

```text
n=10: all same-(size,sum) prefix pairs separated; largest class=8
n=20: subsets=262144, groups<=3610, pigeonhole lower bound=72
n=40: subsets=274877906944, groups<=30420, pigeonhole lower bound=9036091
n=100: subsets=316912650057057350374175801344, groups<=490050,
       pigeonhole lower bound=646694521083679931382870
```

Reproduce with:

```sh
rustc --edition=2024 -D warnings -O /Users/aditauqir/Code/pnp-check/prefix-language/probe.rs -o /tmp/pnp-prefix-language
/tmp/pnp-prefix-language
```

[`prefix_language_state_bound.lean`](prefix_language_state_bound.lean) checks the exact suffix distinction for every pair of six-city prefix sets with the same size and label sum. It is a finite check of the local claim; the general count and continuation argument are given above.

The TSP and Hamiltonian Path folders remain open. This result only rules out one class of compact path-state representations.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
