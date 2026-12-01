<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Generalizing the weighted-core DP

**Status: OPEN.** This note tests whether the chain/block weighted-core count can cover arbitrary 3-CNF. It finds a precise failure of state enumeration and treewidth aggregation. It does not show that SAT is hard, and it does not give a P = NP proof.

## The proposed extension

Let a 3-CNF `F` have core variables `Y`, core clauses `G(Y)`, and disjoint leaf components `H_i(B_i,Z_i)`. Here `B_i ⊆ Y` is the boundary and `Z_i` is private to component `i`. For a core assignment `a`, let `g_i(a|B_i)` count the satisfying extensions to `Z_i`. Then

```text
#SAT(F) = Σ_{a ⊨ G} ∏_i g_i(a|B_i).
```

Each satisfying assignment has exactly one restriction to `Y`; with that restriction fixed, the private components are independent. So the identity counts every assignment once. This is the general form of the chain/block identity in [the earlier restricted result](chain_block_followup.md).

There are two straightforward exact evaluation methods:

- Enumerate the `q` satisfying core assignments and evaluate the component weights: `O(q · poly(L))` bit operations.
- Supply a tree decomposition of the core of width `w`, then use weighted variable elimination: `O(poly(L) · 2^(w+1))` table operations.

Here `L` is the encoded formula length. Counts are at most `2^n` and therefore have at most `n+1` bits. With schoolbook integer arithmetic, the arithmetic adds a polynomial factor; it does not remove the `q` or `2^w` term.

## What a useful certificate would need to say

A decomposition certificate can list `Y`, the core clauses, each private variable set, its boundary, the ordered clauses of every leaf chain, and the local dynamic-programming recurrences. A checker can verify clause coverage, variable disjointness, boundaries, and recurrences by scanning the listed data. Its length and checking time can be polynomial in `L`.

That certificate alone does not solve SAT. The algorithm also needs a polynomial-size *and polynomial-time computable* exact aggregation of the core weights. Putting all variables into `Y` is always a valid certificate, but then the “core” is the original SAT input. A list of all core assignments may be exponential. A short satisfying assignment only verifies a yes-instance; it gives no deterministic search bound and no result for a no-instance.

## A scalable chain/block counterexample to this route

For any `r ≥ 4`, use core variables `z,x₁,…,xᵣ`. Put these clauses in the core:

```text
(z ∨ x_i ∨ x_j)       for every 1 ≤ i < j ≤ r
(¬z ∨ x₁ ∨ x₂)
```

For each `x_i`, attach a private chain of length `i`, using fresh `p_{i,t},q_{i,t}` variables:

```text
(¬x_i ∨ p_{i,0} ∨ q_{i,0})
(¬p_{i,t−1} ∨ p_{i,t} ∨ q_{i,t})   for 1 ≤ t < i
```

These are ordinary 3-clauses on three distinct variables. Chains are disjoint and each touches the core only at its own `x_i`. So this has exactly the center-plus-leaf structure the weighted-core method wants, and each chain has a constant-width DP.

Set `z=true`, choose `(x₁,x₂) ≠ (false,false)`, and set every private variable true. This satisfies the formula for every choice of the remaining core bits. Thus the center has at least `3·2^(r−2)` satisfying assignments, and every one has a leaf extension. The number of variables is `N=(r+1)²`; the number of clauses is `r²+1`. The core primal graph is `K_(r+1)`, so its treewidth is exactly `r`: the clique gives the lower bound, and a bag containing the core plus one size-3 bag per chain clause gives the matching upper bound.

The core assignments are also not interchangeable by a core-variable permutation. The large clique is the unique clique of size `r+1`. After removing it, the component attached to `x_i` has `2i` private variables, so the distinct chain lengths identify each `x_i`; `z` has no attached component. The tree decomposition certificate is short and easy to check. A dense table on its core bag has `2^(r+1)` entries; even a sparse table must retain at least `3·2^(r−2)` satisfying core states here. Since `N=Θ(r²)`, both bounds are superpolynomial in the formula size. This blocks the proposed `q`/`w` generalization unless it adds a new exact compression for such cores.

This family is deliberately easy to satisfy. Its purpose is only to make the state-count gap visible: it is not evidence that this SAT family is hard, nor that another solver must inspect every state. Algebraic aggregation may still compress it.

## Concrete Rust check

The in-repository probe `probes/legacy/core_block_scaling_probe.rs` builds the `r=20` instance and checks the advertised extensions by evaluating every one against every clause. It also checks clause sizes, distinct variables per clause, and the formula counts.

```text
$ rustc --edition 2021 -O probes/legacy/core_block_scaling_probe.rs -o probes/legacy/core_block_scaling_probe
$ probes/legacy/core_block_scaling_probe
r=20 variables=441 clauses=401 core_variables=21
advertised satisfying core states=786432 = 3*2^18
core primal graph=K_21; treewidth=20 by matching lower/upper bounds
leaf chain lengths=1..20; private variables disjoint=true
all clauses have 3 distinct variables=true; checked extensions=786432
core clique edges=210
```

The generator uses increasing `i` and `j` for the center pairs, then increasing `i` and `t` for chain clauses. The checked assignment has `z` and all private variables true; it visits all masks on `x₁,…,xᵣ` except the one with `x₁=x₂=false`. The check supports the stated construction; the scalable state lower bound follows from the displayed formula and count, not from extrapolating the `r=20` run.

## Next exact route and the missing claim

The next route is a proof-producing exact solver at the core: unit propagation, connected-component splitting, 2-SAT solving for residual components, and deterministic branching with memoized residual formulas and learned resolution clauses. Its run can be represented as a resolution DAG whose local steps and 2-SAT leaves are checkable in time polynomial in the DAG size.

The missing claim is that a fixed deterministic branching and merging rule produces a polynomial-size DAG for **every** 3-CNF. No such bound is established here. The immediate experiment is to run this solver on the growing chain/core family above and on unsatisfiable Tseitin instances, recording residual-DAG nodes as `r` grows. For each merge rule, the next proof obligation is an invariant that bounds the number of distinct residuals polynomially. Until a uniform all-input bound is proved, SAT and the folder remain open.

## A limit of resolution-only proof DAGs

There is already a hard family for the resolution-only version of this plan. Ben-Sasson and Wigderson prove that a Tseitin contradiction on a connected 3-regular expander graph needs an exponential-size general resolution refutation (Theorem 4.4 and Corollary 4.5). These are 3-CNF formulas with size linear in the graph. So a solver that must finish by building a resolution DAG cannot have a polynomial bound on every 3-CNF.

This does not rule out a polynomial SAT decision algorithm or stronger proof rules. The current solver's XOR prepass is one such stronger rule and can handle parity formulas. A general route would need to explain how it handles formulas that do not reduce to parity constraints. [Ben-Sasson and Wigderson, *Short Proofs Are Narrow*](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf).
