# Unrestricted coefficient aggregation attempt

Status: this is still an open route. The checks reject a few direct compression claims; they do not prove that polynomial SAT is impossible. No unrestricted solver was found.

## The state-sum target

For each clause `C`, let `p_C` be the partial assignment that makes every literal of `C` false. A selected clause subset `S` contributes `(-1)^|S|` to the combined partial state `p(S)` if its constraints agree, and contributes zero if they conflict. If `p` fixes `a` variables, its falsifying intersection has `2^(n-a)` assignments. Therefore

`#SAT(F) = sum_p c_p * 2^(n - fixed(p))`,

where `c_p = sum_{S : p(S)=p} (-1)^|S|`.

This is the exact clause-subset identity from `log_clause_ie.lean`, regrouped by its ternary state `p ∈ {*,0,1}^n`. The open algorithmic step is to compute this weighted sum without expanding `2^m` subsets or all `3^n` states.

## Adversarial checks on direct compression ideas

**Sparse Walsh transform fails.** Take the CNF with one negative unit clause `¬x_i` for every variable. It has one satisfying assignment, the all-false vector, so its satisfying indicator is a delta at zero. Every unnormalized Walsh coefficient is exactly `1`; none are zero. `unrestricted_aggregation.lean` proves this for every `n` and every frequency. A Rust check computed all frequencies for `n=1..9` and found full support each time. Keeping only a sparse Fourier support cannot work for every 3-CNF. A factored representation could still work.

**Explicit partial-state coefficients can be dense.** For the separate formula with one positive unit clause `x_i` per variable, each selected clause subset forces those selected variables false. Different subsets give different states, and each state's coefficient is `(-1)^|S|`, so there are `2^n` nonzero coefficients. `log_clause_ie.lean` proves the mask-to-state map is injective and has `2^n` outputs. This rejects storing only a sparse list of `c_p`; it does not reject a short factored description of that dense vector.

**One global low-rank split can also fail.** For `r` variable pairs, use `(¬x_i ∨ y_i) ∧ (x_i ∨ ¬y_i)` for each `i`. Across the split `x | y`, the satisfying truth table is the `2^r × 2^r` identity matrix, with rank `2^r`. A Rust check built the formula's truth table and found ranks `2,4,8,16,32` for `r=1..5` over GF(101). This rules out a uniformly small-rank factorization across that split. The example still factors by its independent pairs, so adaptive decomposition remains viable.

These examples test representation-specific ideas, not lower bounds on algorithms.

## Hybrid exact counter on explicit 3-CNF

I implemented a Rust prototype inside the repository at `probes/legacy/hybrid_3cnf.rs`. A clause is a list of at most three signed variable IDs. It splits the primal graph into connected components, finds a min-fill elimination order in each component, tests whether every variable transposition preserves the clause multiset, then picks the cheapest available exact route: enumeration, variable elimination, or full-symmetry orbits. Component counts multiply using the same independent-product rule formalized by Lean's `countPred_cartesian` lemma above.

For component `i`, let `s_i` be its variable count, `c_i` its clause count, `w_i` the maximum number of live neighbors at an elimination step, and `q_i` the number of assignment orbits for a certified, efficiently enumerable symmetry action. A direct cost bound is

`poly(N) + Σ_i min{ poly(s_i,c_i)·2^s_i, poly(s_i,c_i)·2^(w_i+1), poly(s_i,c_i)·q_i }`.

The first term is brute force. The second is table elimination: each temporary factor has at most `w_i+1` variables. The third is available only when the action and orbit representatives are constructively certified. Counts have at most `s_i+1` bits inside a component, so exact integer arithmetic adds only a polynomial bit-cost factor. The prototype's min-fill search and symmetry check are polynomial overheads, bounded by `O(s_i^4 + s_i^2 c_i log(c_i+1))` with its simple implementation.

The orbit route is deliberately narrow. It checks every variable transposition; if all preserve the formula, the full symmetric group acts, the orbits are exactly Hamming-weight classes, and `q_i=s_i+1`. Testing one representative at each weight and multiplying by `binom(s_i,k)` gives the exact count. Lean proves `countAtMostOneAssignments`: there are exactly `n+1` Boolean vectors with at most one true bit. The Lean theorem checks the orbit-class count, while the Rust checks the 3-CNF encoding on the concrete family. An arbitrary orbit count `q_i` alone is not enough: the group, representatives, weights, and certification also need polynomial-cost construction. The prototype uses no orbit route for a formula that fails the full-symmetry check.

Three explicit formula families exercised the combined implementation:

- Eight separate anchored equality chains, each with 8 variables and 15 clauses: 8 components, width 1 each, and `#SAT=1`. Variable elimination was selected in every component; each component's result matched direct enumeration.
- The complete at-most-one formula `∧_{i<j}(¬x_i ∨ ¬x_j)` on 18 variables: one component, width 17, 19 Hamming-weight orbits, and `#SAT=19`. The symmetry route was selected and matched exhaustive enumeration.
- A generated asymmetric 3-CNF on 18 variables with 441 clauses: one component and width 17. Every variable pair co-occurs, so the primal graph is complete; distinct signed occurrence-count pairs force the polarity-preserving variable automorphism group to be trivial, giving `q=2^18`. It has `#SAT=1`; the hybrid used brute force and matched exhaustive enumeration.

The third case reaches all three bad parameters together: component size 18, maximum possible width 17, and maximum assignment-orbit count `2^18` for the checked variable-permutation action. This finite example shows the current three routes do not supply a universal polynomial cover. It is not an asymptotic lower bound or evidence against a different compression.

### Different immediate attempt: unit propagation plus branching

I added a DPLL-style count to the same temporary Rust program: repeatedly apply unit clauses, then branch on the most frequent remaining variable and sum the two exact counts. On the asymmetric wide example above it found the same count of 1 in 7 search nodes. So high width and trivial variable symmetry do not by themselves make that instance difficult. The next test should target formulas that also resist propagation and branch simplification; this route still has an exponential worst case and supplies no general bound.

## Checks

- `lean final_solution/open_3sat/unrestricted_aggregation.lean` passes on Lean 4.36. `#print axioms` reports only `propext` and `Quot.sound` for both the Walsh-delta lemma and `countPred_cartesian`.
- `probes/legacy/ie_compression_checks.rs` checked dense unit-clause states and Walsh support for `n=1..9`, and equality-cut ranks for `r=1..5`.
- `probes/legacy/hybrid_3cnf.rs` matched direct enumeration on both 18-variable cases and checked every 8-variable low-width component separately; it also checked the 7-node propagation/branch count.
- `probes/legacy/sat_variable_elim.rs` checked exact counts and maximum intermediate scopes for the earlier equality-pair and complete-incompatibility formulas.

All helper programs are inside the repository. These are finite checks of the stated examples; Lean proves the Walsh identity, the independent-component product core, and the `n+1` count for at-most-one vectors. It does not formalize the encoding equivalence for the at-most-one CNF or prove a polynomial bound for arbitrary 3-CNF.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
