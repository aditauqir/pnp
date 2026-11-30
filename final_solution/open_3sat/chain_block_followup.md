# Chain/block route: a polynomial restricted family

Status: this gives an exact polynomial-time #SAT counter for one explicit chain/block family. It does not give a polynomial cover of unrestricted 3-SAT.

## What the paper proves

The source is Cui, Liu, and Yu, [arXiv:2611.16814v1](https://arxiv.org/html/2611.16814), “Improved Deterministic Algorithms for k-SAT: Generalization of Chains and Recurrence Proof” (12 Nov 2026). Theorem 4.1 gives deterministic 3-SAT time `O(1.32736^n)`; Theorem 5.10 sharpens the base to `O(e^(E_t n))` with `e^E_t = 1.3273599467...` (§4 and §5.2). Both are exponential bounds.

The useful structure is the paper's chain/block decomposition. A chain is a sequence of 3-clauses where clauses overlap only with their neighbors (Definition 2.1, §2.2). A block has center clauses plus pairwise variable-disjoint leaf chains, each touching the center (Definition 2.4, §2.2). BR builds chains with branch costs; Expansion adds blocks and ports; PA₂ enumerates block-satisfying assignments and port assignments, then solves the residual 2-CNF (§2.5 and §4, Algorithms 2, 7, and 8). The proof tracks logarithmic costs `P` for BR, `S` for PA₂, and `H` for derandomized local search. It proves `max(P,min(S,H)) ≤ E_t n + O(1)` (§5.2), not `O(log n)`. So its theorem improves the exponential base; its own path still has exponential branches.

The exact counting identity suggested by this structure is more general. Let `Y` be core variables, let `G(Y)` be the center CNF, and let leaf chains have disjoint private variables and touch the rest of the formula only through boundary sets `B_i ⊆ Y`. For a core assignment `a`, let `g_i(a|B_i)` count the satisfying extensions of chain `i`. Then

`#SAT(F) = Σ_{a ⊨ G} ∏ᵢ g_i(a|B_i)`

(times `2^f` for `f` unused variables). Every full assignment determines one core assignment and one extension per disjoint chain, so this counts each once. If the center has `q` satisfying assignments, evaluating the sum with path DPs costs `O(q · poly(N))`. Weighted variable elimination on the core instead costs `O(poly(N)·2^(w+1))` for core factor width `w`. An efficiently enumerable symmetry quotient can replace `q` by its number of weighted orbits. The paper's theorem does not bound any of `q`, `w`, or that orbit count polynomially for arbitrary inputs.

## An exact weighted-core family

Take `b ≥ 3` core variables `y₁,…,y_b`. The center has every all-negative triple clause

`(¬y_i ∨ ¬y_j ∨ ¬y_k)` for `i < j < k`.

Thus a core assignment satisfies the center exactly when at most two `y_i` are true. For each core variable `y_i`, attach a private chain of length `L_i ≥ 1`:

```text
C(i,0) = (¬y_i ∨ p(i,0) ∨ q(i,0))
C(i,t) = (¬p(i,t−1) ∨ p(i,t) ∨ q(i,t))   for 1 ≤ t < L_i
```

The private variables of different chains are disjoint. Consecutive chain clauses share `p(i,t−1)`; nonconsecutive clauses share no variable. Each chain touches the center at `y_i`. So the whole CNF is one block under Definition 2.4, with `b` pairwise disjoint leaf chains.

For chain `i`, let `g_i(a)` be its number of private-variable completions when `y_i=a`. A two-state path dynamic program computes `g_i(0)` and `g_i(1)`. Set

`Dᵢ,0(p) = #{q₀ : ¬a ∨ p ∨ q₀ is true}`

and, for `t ≥ 1`,

`Dᵢ,t(p_t) = Σ_{p_(t−1),q_t} Dᵢ,t−1(p_(t−1)) · [¬p_(t−1) ∨ p_t ∨ q_t]`.

Then `g_i(a) = Σ_p Dᵢ,Lᵢ−1(p)`. The brackets are 1 when the clause holds and 0 otherwise. Every completion is counted once: the recurrence retains the one variable shared with the next clause and sums out the variables that will not occur again.

The exact count is the weighted sum

`#SAT(F) = Σ_{K ⊆ [b], |K| ≤ 2}  ∏_{i∈K} g_i(1) · ∏_{i∉K} g_i(0)`.

Each satisfying assignment has one unique true-core set `K`; once `K` is fixed, leaf chains are independent, so the product counts every combined leaf assignment exactly once. This is a small-support aggregation over the center, not a full assignment-table expansion.

Evaluate the sum with three states. Initialize `d₀=1`, `d₁=d₂=0`; for each chain `i`, update

`d′₀ = g_i(0)d₀`

`d′₁ = g_i(0)d₁ + g_i(1)d₀`

`d′₂ = g_i(0)d₂ + g_i(1)d₁`.

The final count is `d₀+d₁+d₂`. [The Lean file](chain_block_core.lean) proves that these three states equal the weighted sums over assignments with exactly 0, 1, or 2 true core bits, for arbitrary per-variable weights. Its axiom report is only `propext` and `Quot.sound`.

Let `N = b + 2ΣᵢLᵢ` and `M = binom(b,3) + ΣᵢLᵢ`. The chain DPs use constant-size states and `O(ΣLᵢ)` additions on `O(N)`-bit values. The weighted core DP uses `b` stages of polynomial-bit arithmetic; with schoolbook multiplication, a simple total bit-cost bound is `O(N³)`, including an `O(M)` scan once the decomposition is supplied. Every count has at most `N+1` bits. The displayed core/chain certificate is polynomial-time checkable; this note does not give a method that finds such a decomposition for every 3-CNF. On this promised family the exact #SAT count is polynomial-time, and SAT follows by checking whether the count is nonzero.

## Symmetric and asymmetric checks

If all `L_i=L`, the full formula has synchronized permutations that swap a core variable together with its attached chain. The center's satisfying assignments have three Hamming-weight orbits (0, 1, or 2 true core variables), so the weighted sum becomes

`g₀^b + b·g₁·g₀^(b−1) + binom(b,2)·g₁²·g₀^(b−2)`.

The existing hybrid checks only plain variable transpositions, leaving all other variables fixed; it misses these synchronized swaps. If chain lengths differ, that symmetry can disappear, but the three-state DP still works because the center has only `1+b+binom(b,2)` satisfying core assignments.

The Rust probe is outside the repository at `/Users/aditauqir/Code/pnp_chain_block_probe/chain_block_probe.rs` (AGPL-3.0-only header). It checked five small formulas against full assignment enumeration, including unequal chain lengths `[1,2,3]`. It also counted two larger formulas:

| Core and chains | Variables | Clauses | Treewidth | Count check |
|---|---:|---:|---:|---|
| `b=40`, all `Lᵢ=20` | 1,640 | 10,680 | 39 | Exact 1,437-bit count; checked modulo three primes |
| `b=40`, lengths `1,…,40` | 1,680 | 10,700 | 39 | Exact 1,473-bit count; checked modulo three primes |

The core clauses make a clique `K_b`, so treewidth is at least `b−1`. A tree decomposition with one core bag and one size-3 clause bag per leaf-chain clause gives width at most `max(b−1,2)`. Thus both have treewidth exactly 39. For the unequal-length case, a plain swap of core variables 0 and 1 fails to preserve the CNF; the weighted core recurrence does not need that symmetry.

Reproduce with:

```sh
rustc --edition 2021 -O /Users/aditauqir/Code/pnp_chain_block_probe/chain_block_probe.rs -o /tmp/chain_block_probe
/tmp/chain_block_probe
```

## Remaining gap

This result depends on the center having only polynomially many satisfying assignments and on the rest splitting into independent bounded-width chains after the core is fixed. The block definition itself does not ensure this: one block can put every clause into the center and have no leaf chains, leaving the core as the original 3-SAT instance. An arbitrary 3-CNF can have exponentially many satisfying core assignments, long-range overlaps between leaves, or no useful chain/block decomposition. The paper's `P/S/H` bound supplies no polynomial bound on those cases. The next test is to search for a polynomially constructible core-plus-chain factorization and a polynomial-size weighted core state space on asymmetric dense 3-CNF; no such universal cover is established here.
