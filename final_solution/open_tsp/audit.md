<!-- Copyright (C) 2026 Adi (Noor Tauqir). Licensed under GNU AGPL v3.0. -->

# TSP attack notes

## Problem and encoding

The decision question is whether a symmetric complete graph has a Hamiltonian tour of cost at most `B`. The Rust input has `n`, `B`, then an `n × n` matrix of nonnegative `u64` costs. `B` is a nonnegative `u128`. Diagonal entries are ignored. The executable checks that the matrix is symmetric.

The problem is in NP: a proposed order of the cities has length `n`. Check its range, distinctness, coverage, and the sum of its `n` tour edges. These checks take polynomial time. It is NP-hard because an undirected graph can be changed into this cost matrix in polynomial time: give each existing edge cost 1 and each missing edge cost 2, then set `B=n`. A tour of cost at most `n` must use only existing edges, so it is exactly a Hamiltonian cycle. Thus this decision version is NP-complete.

The costs are binary encoded. Addition and comparison need time polynomial in their bit lengths. That does not remove the exponential number of subsets in Held-Karp. This implementation also has a 63-vertex mask limit and a 512 MiB table limit.

The parser is narrower than the mathematical problem: it accepts edge costs up to `u64::MAX` and a bound up to `u128::MAX`. The hard 1-or-2 cost instances already fit this limit, so the cap does not make the TSP part easy.

## Exact baseline

`proof.lean` proves the boolean certificate checker matches the stated tour conditions. It does not prove the Rust DP implementation or its running time.

For every subset `S` of cities other than city 0, and each last city `v` in `S`, the DP stores the cheapest path from city 0 through `S` ending at `v`.

`D[S,v] = min over u in S without v of (D[S without v,u] + cost(u,v))`.

The base case is `D[{v},v] = cost(0,v)`. The final answer closes each full path back to 0 and compares the cheapest cycle with `B`. There are `(n-1)·2^(n-1)` states and up to `n-1` transitions per state, giving O(n²·2ⁿ) arithmetic operations and O(n·2ⁿ) memory. This is exact and exponential.

## Polynomial assignment filter

`assignment.rs` uses the Hungarian algorithm in O(n³) time to find a cheapest cycle cover. Every tour is a cycle cover, so a cover cost above `B` safely proves NO. If the cheapest cover is already one loop and costs at most `B`, it proves YES. If it has multiple loops, the filter says `UNKNOWN`.

The checked counterexample has four cities split into `{0,1}` and `{2,3}`. Edges within each pair cost 0; edges between pairs cost 1. A minimum cover is `0↔1` and `2↔3`, with cost 0. Any tour joining both pairs must cross between them and costs at least 1. At `B=0`, Held-Karp returns NO while the polynomial filter returns UNKNOWN. So assignment alone does not decide TSP.

## Exact assignment branch-and-bound

`assignment.rs --exact` uses that same minimum assignment as a lower bound. If the cheapest cover is over `B`, it returns NO. If it is one loop under `B`, it returns YES. If the cover has a smaller loop, every valid tour must omit at least one arc in that loop. The program branches once per such arc, forbids it, and tries again. The branches cover all tours; a memo table avoids revisiting the same forbidden-arc set.

There are at most `n(n-1)` directed arcs that can be forbidden, so the memo table can contain up to `2^(n(n-1))` states. Each state runs an O(n³) assignment algorithm. This gives a crude O(n³·2^(n(n-1))) time bound. It is exact but exponential, with a worse worst-case bound than Held-Karp. The local harness matched brute force on all 1,096 symmetric 1-or-2 cost graphs with 3–5 vertices; this finite check is not a proof of the algorithm.

The Lean example checks the zero-cost cover and its two separate 2-cycles in `assignment_attack.lean`. The certificate file separately checks the tour verifier's conditions.

## Other exact methods checked

A July 2026 paper gives an exact `exp((log n)^(2+o(1)))`-time algorithm with high probability for random ATSP costs. That is quasi-polynomial, not polynomial, and it assumes independent random costs. It does not decide every worst-case symmetric TSP input. See [Bell and Frieze, 2026](https://www.math.cmu.edu/users/af1p/Texfiles/enum.pdf).

Recent worst-case TSP work improves exact time-space tradeoffs, but still gives exponential-base bounds. The next useful question is whether a polynomially checkable cut or other compact condition can force a cycle cover to be one tour for every graph. This folder has no proof of that.

## Matrix multiplication lead

The Nov. 24 OpenAI paper claims the square matrix-multiplication exponent is `9/4` over every field. It proves the matching lower bound for formal field arithmetic circuits; its introduction says the upper bound was already known. This is not a new `9/4` algorithm for TSP.

The TSP recurrence in the recent space-time paper uses the min-plus semiring: choose the minimum of `old_cost + edge_cost`. Field matrix multiplication uses field addition and multiplication, and its circuits can also subtract or divide. `min` has no additive inverse, so the field algorithm cannot be substituted directly. A separate APSP paper does reduce some min-plus products to finite-field rectangular products, but that is an extra reduction with its own costs, not an equality of the two products.

In this Held-Karp code, each subset update already takes O(n²) comparisons and additions. A square field matrix product at O(n^(9/4+ε)) would not improve that update, even if the algebra mismatch were fixed. More importantly, there are exponentially many subsets. A new reduction that handles the whole subset family would be needed to change the worst-case class. No such reduction is proved here. Sources: [OpenAI's Nov. 24 paper](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md) and [Williams on min-plus products via circuit methods](https://doi.org/10.1137/21M1418654).

A plain matrix power also loses the “visit every city once” rule. In the four-city example, the zero-cost graph has two separate 2-cycles. It still has a closed walk of length 4 inside one pair, so a Boolean `A⁴` test can say YES when the zero-cost TSP answer is NO. Marking every city as visited needs extra state; the current exact DP uses the subset mask for that state. The 2026 TSP paper reduces which subset states it stores, but still uses the subset DP; it does not apply field matrix multiplication to make the state count polynomial.

## Further checks on 1/2-cost instances

`poly_candidates.lean` checks a 4-city complete graph with cost 1 on `(0,1)` and `(2,3)`, and cost 2 on every other edge. At `B=4`, the assignment cover `0↔1`, `2↔3` costs 4. The closed walk `0→1→0→1→0` also costs 4. But every order of four distinct cities costs at least 6. So assignment and ordinary min-plus matrix powers both fail on a 1/2-cost instance. A determinant of the cost-1 adjacency matrix also sees a nonzero permutation made from those two cycles; that only proves a cycle cover exists.

The same Lean file encodes the nine-city 1,2-TSP example from [Qian et al.](https://arxiv.org/abs/1107.1630). Its cost-1 edges are the six horizontal edges `(0,1),(1,2),(3,4),(4,5),(6,7),(7,8)` and the six links `(0,3),(0,6),(3,6),(2,5),(2,8),(5,8)`. The checked fractional solution puts weight 1 on the horizontal edges and 1/2 on the six links. Lean checks every degree is 2, every required subtour cut is at least 2, and its cost is 9. It also checks all `2^12` subsets of cost-1 edges and finds no 2-regular spanning subgraph. A tour of cost at most 9 would have to use only cost-1 edges, so none exists. The explicit tour in the file costs 10. This is a concrete failure of the full subtour LP as an exact decision rule at `B=9`.

This pins down what blocks the LP route: its constraints enforce local degree and cut connectivity, but still allow a fractional point below every integer tour. Adding only a fixed polynomial-size selection of subtour constraints is also not enough for every instance: [Vercesi and Buchanan (2026)](https://arxiv.org/abs/2611.17386) construct instances needing exponentially many constraints in that formulation. That result concerns explicit cut collections; it does not rule out dynamic separation, and it is not a lower bound against all algorithms. Even solving the full subtour LP with a separation oracle does not close the nine-city gap above.

These counterexamples reject the tested relaxations and simple algebraic tests. They do not prove that no other polynomial algorithm exists. A remaining exact route would need a uniform way to enforce one connected tour and to overcome the fractional 1,2-TSP example, with a polynomial bound for every binary input. No such route is established here.

## Complexity status

The current Clay page lists P versus NP as unsolved. Recent TSP work improves exact time-space tradeoffs, but still gives exponential-base bounds such as `T^(n+o(n))`, with `T > 2`; it does not give polynomial worst-case time. See [Clay's P vs NP page](https://www.claymath.org/millennium/p-vs-np/) and [Dallant and Kozma, 2026](https://arxiv.org/abs/2604.05645).

An exact polynomial-time algorithm for this decision problem would settle the target only with a proof that it works on every encoded instance. No such algorithm or proof is in this folder. `open_tsp` remains open.
