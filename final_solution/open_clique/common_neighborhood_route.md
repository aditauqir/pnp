# Common-neighborhood state search

**Status: OPEN.** This is an exact state-merging idea with an exponential counterfamily. It gives no polynomial-time CLIQUE solver.

## Exact state rule

For a clique `S`, let `C(S)` be the vertices adjacent to every vertex of `S`, with `C(∅)=V`. Start from `(V,0)`. From state `(C,b)`, each `v∈C` gives the next state `(C∩N(v), b+1)`. Store only the largest `b` for each identical candidate set `C`, plus a predecessor for model recovery. This merge is safe: any clique later built inside `C` extends every partial clique represented by that state. The largest stored `b` therefore dominates the others.

This is an exact maximum-clique dynamic program. With bitset candidate sets, a straightforward implementation costs `O(S·n²/w)` word operations and `O(S·n)` bits, where `S` is the number of distinct reachable candidate sets. The generic bound is `S≤2^n`, so this is not a polynomial bound.

## Greedy-color pruning does not fix this state family

Let `F_r` have a clique `A={a₁,…,aᵣ}` and an independent set `B={b₁,…,bᵣ}`. Join `a_i` to every `b_j` except `b_i`. Also let `H=C₅`, and join every vertex of `H` to every vertex of `F_r`; call the result `G_r`. Then `ω(F_r)=χ(F_r)=r`, while `ω(C₅)=2` and `χ(C₅)=3`. Since the graph is a join, `ω(G_r)=r+2` and `χ(G_r)=r+3`. Ask whether `G_r` has a clique of size `k=r+3`; the answer is NO.

For each `S⊆A`, its common neighborhood is

```text
C(S) = C₅ ∪ (A \ S) ∪ (B \ {b_i : a_i ∈ S}).
```

These `2ʳ` candidate sets are all distinct and reachable by adding the vertices of `S` in any order. If `|S|=s` and `q=r−s`, the induced graph on `C(S)` is the join of `C₅` and `F_q`, so its chromatic number is `q+3`. A greedy coloring uses at least `q+3` colors. Thus the usual bound `storedCliqueSize + coloringCount` is at least `s+q+3=r+3=k`; it cannot prune these states. The plain candidate-count bound also fails: `s+|C(S)|=s+5+2q=2r−s+5>k`. The decision search finds no witness, so it must process all `2ʳ` states under these bounds.

Here `n=2r+5` vertices and an adjacency-matrix input has `L=Θ(n²)` bits. The state count `2ʳ=2^{Θ(√L)}` is super-polynomial in `L`. This only refutes this state representation with this pruning rule; it is not a lower bound for CLIQUE or for other forms of compression.

## Checks

The Rust probe `probes/legacy/common_neighborhood_probe.rs` builds the graphs, verifies all `2ʳ` candidate masks are distinct for `r=3,4,8,12,16`, checks a proper `r−|S|+3` coloring for every state, and brute-forces `ω(G_r)=r+2` for `r=3,4`. Run it with:

```sh
rustc --edition=2021 -O probes/legacy/common_neighborhood_probe.rs -o probes/legacy/common_neighborhood_probe
probes/legacy/common_neighborhood_probe
```

The existing Rust exact searches compile; their small 3-SAT example returned valid target cliques. The existing Lean files checked here also compile, including the SAT-to-CLIQUE witness lemma, coloring bound, complement facts, spectral examples, and finite matrix/rank lemmas. They check those stated facts, not a polynomial-time solver.
