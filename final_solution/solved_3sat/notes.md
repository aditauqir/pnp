# Research notes

## Known structure

- P consists of decision problems solvable by a deterministic algorithm in polynomial time.
- NP consists of decision problems whose yes instances have certificates checkable in polynomial time (equivalently, by a nondeterministic polynomial-time machine).
- SAT is NP-complete: it is in NP, and every problem in NP reduces to it in polynomial time.
- Thus `SAT in P` is equivalent to `P = NP`.

## Why sorting is not the same task

Bubble sort and merge sort solve a sorting task. Complexity classes P and NP classify decision problems, which have yes/no answers. One can ask the decision question “is this list already sorted?” and solve it in linear time, but that does not model SAT. P is contained in NP because a polynomial-time decision can be checked in polynomial time. The hard part is whether every NP decision problem can be solved in polynomial time.

## Other starting problems

The prompt also names Knapsack, Clique, Hamiltonian Path, and the decision version of TSP. Each needs a precise decision input and certificate before proving it is in NP. To show NP-hardness, one must give a polynomial-time reduction from a known NP-hard problem. This repo starts with SAT because it is the direct target in the Cook-Levin theorem. A working program on examples is not a reduction proof.

## What the experiment can and cannot tell us

Correctly solving many small formulas only checks those inputs. The search code enumerates all `2^n` assignments, so it gives an exact answer but no polynomial worst-case runtime. Better observed runtime on selected data also would not establish a bound for all inputs.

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

The current solver meets the first two items for its DIMACS parser and solver behavior. It fails the third item because it may inspect every assignment. This is the main unresolved step, not a missing benchmark.

## Sources

1. Clay Mathematics Institute, “P vs NP,” official problem page: <https://www.claymath.org/pvsnp/>. The Institute's unsolved-problem archive was checked on 2026-11-29.
2. Stephen A. Cook, “The Complexity of Theorem-Proving Procedures,” STOC 1971, pp. 151–158. Available from the author's page: <https://www.cs.utoronto.ca/~sacook/>.
3. Stephen A. Cook, “The P versus NP Problem,” in *The Millennium Prize Problems*, Clay Mathematics Institute / AMS, 2006, pp. 87–104: <https://www.claymath.org/library/monographs/MPPc.pdf>.
4. Scott Aaronson, “P ≟ NP,” *The Princeton Companion to Mathematics*, 2017 survey draft: <https://www.scottaaronson.com/papers/pnp.pdf>. It surveys known barriers and related progress; it is not a proof of either answer.
5. S. Huang, Y. Li, and Y. Li, “An SVM-Based Prediction Method for Solving SAT Problems,” *Chinese Journal of Electronics*, 2019: <https://doi.org/10.1049/cje.2019.01.004>.
6. D. Selsam et al., “Learning a SAT Solver from Single-Bit Supervision,” ICLR 2019: <https://arxiv.org/abs/1802.03685>.
7. D. Selsam and N. Bjørner, “Guiding High-Performance SAT Solvers with Unsat-Core Predictions,” 2019: <https://arxiv.org/abs/1903.04671>.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
