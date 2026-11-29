# SAT baseline

SAT asks whether a Boolean formula can be made true by choosing true or false for each variable. A proposed assignment is quick to check.

`solution.py` tries every assignment. With `n` variables, it may try `2^n` choices. The program is exact, but this is not a polynomial-time algorithm.

The example files include a satisfiable 3-SAT formula and an unsatisfiable formula. 3-SAT limits each clause to at most three literals.

The Lean proof covers finite search. It does not prove P = NP or show that this search is fast.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
