<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Strong 2-CNF backdoor prepass

## Status

The exact strong 2-SAT backdoor prepass is integrated in `final_solution/open_3sat/dpll.rs`. It runs after the XOR and symmetry prepasses. If it finds no core within its cap, it returns `Unsupported` and the existing exact DPLL search continues.

This is restricted coverage. It is not a polynomial solver for unrestricted 3-SAT and is not a proof that P = NP.

## Method and bound

The prepass normalizes clauses by removing repeated literals and tautologies. Non-tautological clauses wider than three return `Unsupported`; within the width-three scope, empty clauses return `UNSAT`. It seeks a variable set `T` that hits every remaining 3-clause. Assigning `T` then leaves a 2-CNF formula, which is solved by strongly connected components. The implementation checks the core and residual widths, checks any model against the compact clauses, and the CLI checks the printed model against the original clauses.

Let `L` be the number of active variables plus clauses plus raw literal occurrences plus one. The core size cap is `k = floor(log2(L + 2))`. The search chooses an unhit 3-clause and branches on its three variables. Any core must hit that clause, so the search finds any core of size at most `k`. Its node count satisfies `S(0)=1`, `S(k+1)=1+3S(k)`, and `S(k) ≤ 4^k`. If a core is found, at most `2^k` assignments each need one polynomial-time 2-SAT solve. Since `4^k ≤ (L+2)^2`, this prepass is polynomial on inputs within the cap. If none is found, DPLL may take exponential time.

The Lean proof is in [`small_backdoor_bound.lean`](../open_3sat/small_backdoor_bound.lean). It proves the search-node bound and `2^k ≤ 4^k`. This is a bound proof, not a proof about the Rust implementation or all SAT.

## Probe results

The in-repo probe is [`small_backdoor_probe.rs`](../open_3sat/small_backdoor_probe.rs). Its 132-variable family includes equalities `xᵢ = zᵢ`, pairwise positive clauses `(xᵢ ∨ xⱼ)`, and two ternary clauses per `xᵢ` that share the one-variable core `{t}`. The current XOR and symmetry prepasses both return `Unsupported` on this pair. The new prepass finds the core: the first instance is SAT; adding `(t ∨ c)` and `(t ∨ ¬c)` forces `t=true` and makes the partner UNSAT. The probe checks returned models against the input clauses and confirms the integrated DPLL reports zero search nodes for this pair.

The probe also checks duplicate and tautological literals, units, binary and empty clauses, a width-four clause, and a complete 3-uniform hypergraph on 12 variables that has no core within the cap and correctly returns `Unsupported`. Across 500 seeded random six-variable formulas with a shared one-variable core, the prepass result matched brute-force satisfiability.

## Verification and limits

From outside the repository, `rustfmt --check` passed for the three owned Rust files, the in-repo Rust probe passed, `cargo check --bin sat-dpll` passed, and Lean 4.36.0 checked `small_backdoor_bound.lean`. Lean reports `searchNodes_le_four_pow` depends only on `propext` and `Quot.sound`; `assignment_count_le_four_pow` has no axioms. The probe binary and Cargo target cache were created inside the repository and removed after checking. No temporary artifacts remain outside it.

Strong 2-CNF backdoors and their bounded detection are established prior work. Nishimura, Ragde, and Szeider give a `3^k` search for strong backdoors to binary clauses and decide SAT by trying assignments to the found set. This report makes no novelty claim for the method: [Nishimura, Ragde, and Szeider (2004)](https://ac.tuwien.ac.at/files/pub/nishimura-ragde-szeider-2004.pdf). The current result is a tested integration and restricted family for this project; formulas without a small strong backdoor still rely on DPLL.
