# 3-SAT exact-search baseline

This folder records the part we can prove and run right now. The solver handles Boolean CNF formulas and can therefore also handle 3-CNF formulas, where every clause has at most three literals.

## Problem and certificate

Input: a CNF formula over `n` Boolean variables.

Question: is there an assignment of true or false to those variables that makes every clause true?

Certificate: the assignment. A verifier checks each literal and clause in time linear in the formula size. This gives the familiar NP membership argument for SAT.

## Exact algorithm in this checkpoint

`../solution.py` tries all `2^n` assignments and returns the first satisfying one. If it finds none, it says `UNSAT`. The verifier checks a returned model independently.

With `n` variables, `C` clauses, `L` literal occurrences, and input length `N`, the worst-case running time is `O(N + 2^n * (n + C + L))`. This includes parsing and making each assignment tuple. The working memory is `O(n + C + L)` because the parser stores the clauses and search stores one assignment. This is exponential in general. So this is a correct reference algorithm, but it does not put SAT in P.

`example_3sat.cnf` is a satisfiable formula with three literals per clause. `example_unsat.cnf` is an unsatisfiable formula. Run both through the command shown in `../DIMACS.md` to see a model and an `UNSAT` result.

## What would be needed for P = NP

SAT is NP-complete under polynomial-time many-one reductions. A deterministic polynomial-time algorithm for SAT would therefore imply that every problem in NP has a deterministic polynomial-time algorithm. This folder does not provide such an algorithm. It gives a small base case for experiments and proof checking.

The machine-learning nudge is relevant to finding candidate assignments: a neural network or SVM can rank likely choices or exploit a data distribution. A prediction alone cannot certify that all assignments were considered, and a fallback to exact search keeps the exponential worst case. To prove P = NP, an approach must remain exact on every input and have a polynomial worst-case bound.

## Proof boundary

`../proof.lean` proves that an exhaustive finite search finds a satisfying assignment exactly when one exists for its finite Boolean predicate. It does not define complexity classes, encode Cook-Levin reductions, or prove a polynomial bound. Those are separate obligations.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
