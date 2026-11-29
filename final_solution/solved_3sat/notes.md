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

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
