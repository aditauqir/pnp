<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# XOR reduction plus a low-width residual

**Status: OPEN.** This extends the current [XOR prepass](xor_prepass.md) to one standard restricted class. It does not decide unrestricted 3-SAT or give a polynomial-time algorithm for all formulas.

## Exact condition

The prepass extracts unit constraints, complete two-clause XOR pairs, and complete four-clause parity groups, then row-reduces their equations `Ax=b` over GF(2). If inconsistent, the CNF is unsatisfiable. Otherwise choose a particular solution `x₀` and a basis matrix `B` for the nullspace, so every remaining linear solution is represented once as `x=x₀+Bt`, for `t∈GF(2)^d`.

Substitute this form into every clause not already enforced by the parity equations. Each remaining clause becomes a Boolean factor on the free parameters `t`: it is the OR of up to three affine Boolean forms. Let `S_C` be the union of the parameter supports of those forms. Make a graph whose vertices are the `d` free parameters and whose edges join every pair in each `S_C`.

For a fixed constant `c`, consider formulas whose post-affine primal graph has treewidth at most `c log₂(L+2)`, where `L` is the encoded formula length. Its vertices are the `d` free parameters; each residual factor scope `S_C` is made a clique. The graph has polynomial encoding size: at most `L` vertices and `O(L³)` edges, since there are at most `L` clauses and each scope has at most `L` parameters. Standard DP on a decomposition of this width handles high affine nullity `d`; its tables range over bags, not all `2^d` parameter assignments. The next section gives a deterministic way to find a suitable decomposition on this promised class.

## Why the reduction and DP are exact

The certificate identifies the consumed parity groups, `x₀`, `B`, and a tree decomposition. The checker reconstructs `A,b` from the original clauses and verifies each group covers all four distinct forbidden assignments of one parity class on the same three distinct variables. Any duplicate clause occurrences consumed by that group must forbid an assignment in that same class. For `v` active variables, it verifies `Ax₀=b`, `AB=0`, `rank(B)=d`, and `d=v−rank(A)`. The last equality proves the `d` independent columns of `B` span the full kernel of `A`; thus `x₀+Bt` covers every parity solution exactly once.

For every unconsumed original clause, the checker derives its at-most-three affine literal forms from `x₀,B`, recomputes the parameter support `S_C`, and checks the scope is contained in a bag. It then evaluates the OR of those forms for every assignment to that bag, either comparing with a supplied factor table or constructing the table itself. For decomposition width `W`, each table has at most `2^(W+1)` rows. Evaluating a row takes polynomial time in `L`; the check is polynomial when `W=O(log L)`. The decomposition tree, running-intersection conditions, and width bound are also checked in polynomial time.

For each bag assignment, evaluate its local clause factors and combine child messages. Convert the decomposition to a nice form with polynomially many bags and the same width. A Boolean table has at most `2^(W+1)` entries. Standard nice-tree-decomposition DP takes `poly(L)·2^{O(W)}` operations and can store back-pointers to recover a satisfying assignment. If counting assignments to the active variables, every table value is at most `2^d`, so it has at most `d+1 ≤ L+1` bits; schoolbook integer arithmetic adds only a polynomial bit-cost factor. Declared variables that never occur in a clause are ignored for SAT decision. This note does not claim a polynomial-size binary output for counting them when the declared count is huge.

This is standard treewidth dynamic programming after affine substitution. A complete promised-class solver can use the deterministic decomposition finder of Bodlaender et al. ([SIAM J. Comput. 45 (2016), DOI 10.1137/130947374](https://doi.org/10.1137/130947374); [full paper, §5](https://sites.cs.ucsb.edu/~daniello/papers/treewidthApproxJ.pdf)). Theorem 1 gives runtime `2^{O(k)} n_G` and width `5k+4`. Set `k=ceil(c log₂(L+2))`; on the promised class, both decomposition and factor DP take polynomial time. This exact finder is not implemented in the current Rust prepass.

The Rust prepass instead builds the affine factor graph and tries a deterministic min-fill order. When its computed width `W` is at most `floor(log₂ S)`, bucket elimination uses tables of at most `2^(W+1) <= 2S` rows and saves choices for a model. It returns SAT or UNSAT exactly in this case. Min-fill is only a sufficient finder: it can return `Unsupported` even if another order has logarithmic width. This implementation therefore covers a subset of the promised class; the full SAT solver still has an exponential worst case.

If the finder reports `tw(G)>k`, this route has not solved that formula; it only reports that the low-width promise does not apply. Inputs outside the promised class still need a fallback solver, so this is not a polynomial algorithm for unrestricted 3-SAT.

## Rust probes inside the repository

The Rust probe is `probes/legacy/xor_residual_probe.rs`. Run:

```sh
rustc --edition 2021 -D warnings -O probes/legacy/xor_residual_probe.rs -o probes/legacy/xor_residual_probe
probes/legacy/xor_residual_probe
```

Its first family is an equality path on `n` variables, with clauses `(¬xᵢ ∨ xᵢ₊₁)` and `(xᵢ ∨ ¬xᵢ₊₁)` for each adjacent pair. There are no parity groups, so the GF(2) system has rank `0` and nullity `n`. Bags `{xᵢ,xᵢ₊₁}` give a checked width-1 path decomposition. The probe uses a specialized two-state DP for this path and counts its two models without enumerating `2^n` assignments; it does not implement the general decomposition finder or DP. At `n=1000`, the probe reports:

```text
equality path: variables=1000, clauses=1998, affine rank=0, nullity=1000, width=1, bags=999, DP #SAT=2
brute force check: n=16, #SAT=2
```

The second family shows why small factor scope alone is too broad a condition. For each `i<j<k`, include one clause on those variables: all positive literals if `i+j+k` is even, all negative otherwise. For `n≥6`, every variable occurs with both signs; each triple has only one clause, so there are no complete four-clause XOR groups. The assignment `xᵢ=true` exactly for even `i` satisfies the formula. Yet every pair co-occurs in a clause, so the primal graph is `K_n` with treewidth `n−1`. With ordinary variable IDs, the encoded length is `L=Θ(n³ log n)`, so a full-width bag DP's `2^n` states are superpolynomial in `L`. At `n=20`, the probe reports:

```text
dense signed residual: variables=20, clauses=1140, all scopes=3, pure variables=0, complete XOR groups=0
primal graph=K_20, treewidth=19; parity-index assignment is a satisfying witness
a bounded-scope-only DP has bag size 20 and 2^20 states
```

With `k=ceil(c log₂(L+2))`, the finder instead reports `tw(G)>k` for sufficiently large `n`, and this route then needs its missing fallback. This rejects a polynomial-cover claim based only on three-literal scopes or on absence of pure variables and XOR groups. It does not show this family is hard, or rule out another solver.

A separate Rust probe, `probes/legacy/xor_rank_residual_probe.rs`, checks a nonzero-rank parity system feeding residual factors. For each `i<m`, it encodes `xᵢ⊕xᵢ₊₁⊕yᵢ=0` by its four 3-clauses excluding odd parity, then adds the residual unit `yᵢ`. The probe checks the generated groups, verifies `AB=0`, `rank(A)=m`, `rank(B)=m+1=v−rank(A)`, and substitutes `yᵢ=tᵢ⊕tᵢ₊₁`. These factors require adjacent path parameters to differ, so bags `{tᵢ,tᵢ₊₁}` give width 1 and exactly two models. Its path DP is a specialized two-state recurrence, not a general decomposition solver. This is a focused probe, not a generic parity extractor or SAT solver. Run:

```sh
rustc --edition 2021 -D warnings -O probes/legacy/xor_rank_residual_probe.rs -o probes/legacy/xor_rank_residual_probe
probes/legacy/xor_rank_residual_probe
```

It compares against exhaustive original-formula evaluation at `m=8` and runs the same basis and path-DP checks at `m=1000`:

```text
parity-residual probe: blocks=8, active vars=17, clauses=40, rank(A)=8, rank(B)=9, nullity=9, width=1, bags=8, DP #SAT=2
brute force check: blocks=8, active vars=17, #SAT=2
parity-residual probe: blocks=1000, active vars=2001, clauses=5000, rank(A)=1000, rank(B)=1001, nullity=1001, width=1, bags=1000, DP #SAT=2
```

The external `probes/pnp-check/xor-affine-extensions/dense_residual.rs` probe checks a family with a dense original graph and a low-width residual graph. Start with free bits `x₀,…,x_{d−1}`; for every `i<j`, add a fresh `yᵢⱼ` and encode `yᵢⱼ⊕xᵢ⊕xⱼ=0` by its four clauses. For each adjacent pair, add a fresh `zᵢ` and residual clause `(yᵢ,ᵢ₊₁ ∨ zᵢ)`. Each parity equation has its own `y` pivot. The matrix rank is `binom(d,2)` and the nullity is `2d−1`, from the `x` and `z` bits.

After substitution, each residual clause has scope `{tᵢ,tᵢ₊₁,zᵢ}`. These scopes make a path of triangles, with treewidth 2. The original primal graph contains `K_d`, so its treewidth is at least `d−1`. A decomposition uses a central bag of all `x` variables, a triangle bag `{xᵢ,xⱼ,yᵢⱼ}` for each parity group, and a bag `{xᵢ,xᵢ₊₁,yᵢ,ᵢ₊₁,zᵢ}` for each residual clause, attached to its parity bag. This has width `max(d−1,3)`, so the original width is exactly `d−1` for `d≥4`.

The XOR gates fix every `y` and intermediate gate value once the `x` bits are chosen. The path DP counts one `zᵢ` choice when adjacent `t` bits agree and two when they differ. Its transition matrix is `[[1,2],[2,1]]`, so the formula has `2·3^(d−1)` models. The probe compares the count against brute force at `d=5`, and checks the structured case at `d=100`:

```sh
rustc --edition 2021 -D warnings -O probes/pnp-check/xor-affine-extensions/dense_residual.rs -o probes/legacy/xor-dense-residual
probes/legacy/xor-dense-residual
```

```text
dense residual: d=5, vars=19, clauses=44, affine nullity=9, original tw=4, residual tw=2, DP #SAT=162
dense residual: d=100, vars=5149, clauses=19899, affine nullity=199, original tw=99, residual tw=2, DP #SAT bits=158
```

The current prepass settles the `d=100` SAT instance through its affine 2-SAT route and validates the returned model; the probe's specialized path DP independently counts the models. The generic affine factor DP is a separate code path for low-width residuals that are not 2-CNF. This is a structured example, not a novelty claim or a general-SAT algorithm.

## Remaining gap

The existing prepass handles unit clauses, complete 2- and 3-variable parity groups, inconsistent linear systems, formulas fully covered by those groups, and small-nullity residuals. This route gives a deterministic polynomial-time solver when the primal graph of the post-affine factor scopes has logarithmic treewidth. For arbitrary 3-CNF, that graph can have linear treewidth; this method then only detects that it is outside the promise and has no polynomial fallback. The 3-SAT folder remains open.
