# Research notes

## Plain-language class note

The project's plain-language reminder is: NP-Complete: “I can't solve it fast, but if you show me the answer, I can verify it fast.” NP-Hard: “I can't solve it fast, and even if you show me the answer, I might not even be able to verify it fast.” Formally, NP-complete means both NP and NP-hard. NP-hard problems need not be in NP, so fast checking is not guaranteed. “Can't solve it fast” describes the open question, not the definition.

## Known structure

- P consists of decision problems solvable by a deterministic algorithm in polynomial time.
- NP consists of decision problems whose yes instances have certificates checkable in polynomial time (equivalently, by a nondeterministic polynomial-time machine).
- SAT is NP-complete: it is in NP, and every problem in NP reduces to it in polynomial time.
- Thus `SAT in P` is equivalent to `P = NP`.

## Certificate size in the input encoding

The whole certificate must use polynomially many bits in the encoded input length `L`. Each item does not need a constant or logarithmic size by itself. For 3-SAT, one bit per variable that occurs is enough. A formula with `m` clauses has at most `3m` literal occurrences, so it has at most `3m` active variables. A DIMACS header can declare a much larger variable count, but unused variables can be false and need no certificate bits. A verifier rebuilds the sorted active-variable map from the formula and checks each clause. The Rust DPLL code compacts these variables and checks the returned model against the original clauses.

## DisCoVeR D and C for 3-SAT

The tutorial calls `D` the decision question and `C` the certificate. For SAT, `D` is: given a 3-CNF formula `F`, is there an assignment that makes every clause true? The answer must be YES or NO.

For `C`, give one truth bit for each active variable, ordered by its ID. Or use a longer certificate with one bit per literal occurrence and require repeated occurrences of the same variable to agree. Either way its length is at most the number of occurrences, which is at most `3m` for `m` clauses. `sat_certificate_size.lean` checks this bound for formulas with clauses of length at most three.

The verifier reads each literal's sign and variable bit, then checks that every clause has a true literal. This shows SAT is in NP. Cook-Levin supplies the reduction step that makes SAT NP-hard, so the missing part here is a polynomial-time decision method for `D`. It does not find a certificate or decide NO instances in polynomial time. The DPLL solver checks YES models, but its fallback still has an exponential worst case. The current Rust parser also uses fixed-width `usize` and `i64` values, so this note's abstract input-encoding argument does not prove the parser handles arbitrarily long variable IDs.

If a correct polynomial-time SAT decider existed, first ask it about `F`. For a YES answer, use at most one more call per active variable: test whether setting the next variable false still leaves a satisfiable formula, then keep false if YES and true otherwise. This self-reduction takes polynomially many polynomial-size calls. It explains how a decider would find the witness; it does not provide the missing decider.

## Fixed `k` in CLIQUE

With `k` fixed, checking all `k`-vertex subsets takes `O(n^k)`, which is polynomial for that fixed `k`. When `k` is input, the same bound is not a polynomial in the full input length; at `k≈n/2`, the subset count is exponential. Checking one supplied clique still takes only `O(k^2)` pair checks. Fast verification does not provide fast search.

## Why sorting is not the same task

Bubble sort and merge sort solve a sorting task. Complexity classes P and NP classify decision problems, which have yes/no answers. One can ask the decision question “is this list already sorted?” and solve it in linear time, but that does not model SAT. P is contained in NP because a polynomial-time decision can be checked in polynomial time. The hard part is whether every NP decision problem can be solved in polynomial time.

## Other starting problems

The prompt also names Knapsack, Clique, Hamiltonian Path, and the decision version of TSP. Each needs a precise decision input and certificate before proving it is in NP. To show NP-hardness, one must give a polynomial-time reduction from a known NP-hard problem. This repo starts with SAT because it is the direct target in the Cook-Levin theorem. A working program on examples is not a reduction proof.

## What the experiment can and cannot tell us

Correctly solving many small formulas only checks those inputs. The search code enumerates all `2^n` assignments, so it gives an exact answer but no polynomial worst-case runtime. Better observed runtime on selected data also would not establish a bound for all inputs.

## DPLL with propagation and branch scoring

The Rust solver in `dpll.rs` tries a non-learning exact method. It repeatedly applies unit clauses, sets pure literals in the remaining clauses, and chooses a branch variable using the Jeroslow-Wang score. It tries both values if the first branch fails. A returned assignment is checked by the baseline verifier. Since the solver may explore both branches recursively, this method still has exponential worst-case time.

The Lean file `dpll.lean` checks that fixing a pure literal preserves satisfiability, a unit clause forces its literal's value, and trying both values for a branch variable preserves completeness. It also proves a full binary tree over `n` branch variables has `2^(n+1)-1` nodes. This is the exponential size allowed by the search tree; propagation may prune it.

For the full solver, a partial assignment either has a conflict, satisfies every clause, or leaves open clauses. A conflict has no satisfying completion. The Lean-checked unit and pure rules preserve all possible satisfiability outcomes. Otherwise, both values of an unassigned variable are searched, and the Lean-checked branch split covers every model. Induction on the number of unset variables gives completeness. A full model is checked before SAT is returned. This is a logical argument for the DPLL procedure, while the Lean file currently proves its local rules rather than a refinement theorem for the Rust source.

The fixed-seed comparison in `dpll_results.md` generated 2,000 random 3-CNF formulas, with 3 to 12 variables and four clauses per variable. The DPLL search visited 9,631 nodes total. Exhaustive search checked 653,306 assignments before it found a model or finished an unsatisfiable case. The two counts are different kinds of work; the result is only a small-instance comparison. All 2,000 answers matched, and returned models passed the verifier.

## Matrix multiplication paper

The linked OpenAI paper dated November 24, 2026 claims the square matrix multiplication exponent is exactly `9/4` over every field. Its upper bound was already known; its contribution is the matching lower bound. The project README says Lean formalizes the exponent for division-free circuits, while the paper's lower bound for the number of gates in each fixed-size circuit is not formalized. This is a lower-bound result, not a new matrix multiplication routine.

There is no direct SAT speedup in this result. The 3-SAT-to-CLIQUE graph has a target clique size that grows with the formula. Matrix powers can detect fixed-length walks, but walks may repeat vertices and do not certify a clique of an input-sized target. The usual assignment-matrix encoding also has `2^n` rows, so a polynomial matrix algorithm in that expanded size remains exponential in the SAT input. A useful next step would need a smaller encoding plus a proven exact mapping; none is known here.

One limited connection is already in `xor_prepass.rs`: it uses Gaussian elimination over GF(2) on detected parity clauses. Faster matrix multiplication could improve that polynomial fast path, but it does not handle arbitrary formulas whose residual affine space is too large.

Neural nets and SVMs are worth investigating as ways to guide branching, order variables, or identify patterns in a chosen data set. Such guidance may improve practical runtime. It does not change the proof obligations: soundness, completeness, and a polynomial worst-case bound for every encoded formula. If the learned component only proposes a model, the independent verifier handles soundness, while completeness still needs a way to find a model whenever one exists.

## SVM phase-guess experiment

The SVM prototype is in `svm_phase.rs`. It learns a phase guess from four features: positive and negative literal counts, plus positive and negative short-clause scores. It trains on planted 3-CNF formulas, where the generating assignment gives the training labels. It tests one same-distribution set and one shifted set. It checks every guess, then keeps exhaustive search as fallback. The Lean lemma in `svm_phase.lean` proves that any candidate-first shortcut preserves the SAT answer when that fallback is exhaustive.

The [experiment record](svm_phase_results.md) gives the fixed setup, results, and limit.

On this machine, the fixed-seed run had 100 held-out formulas per set, 12 variables and 48 clauses each. On the training-like set, SVM phase accuracy was 90.6%, while the simple occurrence-count rule got 95.1%. The full SVM guess satisfied 74 formulas; the count guess satisfied 88. Average assignment checks were 85 for SVM, 57 for counts, and 247 for plain enumeration. On the shifted set, the guesses satisfied 3 and 4 formulas, and used 1121 and 1092 checks, versus 1138 for plain enumeration. Counts beat the SVM here. This is a small synthetic result, not a general benchmark.

Huang, Li, and Li describe an SVM phase predictor for complete SAT search. Their DPLL method still branches and backtracks; the SVM changes the suggested phases and order. They report finite DIMACS and SATLIB experiments, not a worst-case polynomial bound. Selsam and Bjørner likewise use neural predictions to guide variable scores inside complete CDCL solvers. They report more solved benchmark instances within fixed time limits. These papers support trying learned guidance while keeping a complete solver. They do not prove that the solver takes polynomial time on every input.

## Open proof work

1. Define a deterministic algorithm for SAT on a standard input encoding.
2. Prove it returns SAT exactly for satisfiable formulas.
3. Prove a polynomial upper bound in the encoded input length, for all inputs.
4. Use the NP-completeness reduction to derive `P = NP`.

The current solver is exact and returns verifiable assignments, but its fallback may inspect every assignment. It therefore fails the third item. This is the main unresolved step, not a missing benchmark.

`complexity_transfer.lean` proves the conditional reduction step: a correct polynomial SAT decider gives a polynomial decider for every language supplied with a polynomial-time reduction to SAT. It proves the bound survives composing the reduction and SAT solver. The reduction for every NP language is an assumption, and the Lean cost model is abstract rather than a Turing-machine model. The theorem does not provide a polynomial SAT solver.

## Sources

1. Clay Mathematics Institute, “P vs NP,” official problem page: <https://www.claymath.org/pvsnp/>. The Institute's unsolved-problem archive was checked on 2026-11-29.
2. Stephen A. Cook, “The Complexity of Theorem-Proving Procedures,” STOC 1971, pp. 151–158. Available from the author's page: <https://www.cs.utoronto.ca/~sacook/>.
3. Stephen A. Cook, “The P versus NP Problem,” in *The Millennium Prize Problems*, Clay Mathematics Institute / AMS, 2006, pp. 87–104: <https://www.claymath.org/library/monographs/MPPc.pdf>.
4. Scott Aaronson, “P ≟ NP,” *The Princeton Companion to Mathematics*, 2017 survey draft: <https://www.scottaaronson.com/papers/pnp.pdf>. It surveys known barriers and related progress; it is not a proof of either answer.
5. S. Huang, Y. Li, and Y. Li, “An SVM-Based Prediction Method for Solving SAT Problems,” *Chinese Journal of Electronics*, 2019: <https://doi.org/10.1049/cje.2019.01.004>.
6. D. Selsam et al., “Learning a SAT Solver from Single-Bit Supervision,” ICLR 2019: <https://arxiv.org/abs/1802.03685>.
7. D. Selsam and N. Bjørner, “Guiding High-Performance SAT Solvers with Unsat-Core Predictions,” 2019: <https://arxiv.org/abs/1903.04671>.
8. OpenAI, “The matrix multiplication exponent is nine fourths,” Nov. 24, 2026 preprint: <https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf>.
9. OpenAI Math, formalization scope for “The matrix multiplication exponent is nine fourths”: <https://github.com/openai/math/blob/main/lean/docs/379.md#matrix-multiplication>.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
