# SAT baseline

SAT asks whether a Boolean formula can be made true by choosing true or false for each variable. A proposed assignment is quick to check.

`solution.rs` tries every assignment. With `n` variables, it may try `2^n` choices. The program is exact, but this is not a polynomial-time algorithm.

The example files include a satisfiable 3-SAT formula and an unsatisfiable formula. 3-SAT limits each clause to at most three literals.

`svm_phase.rs` is a small synthetic experiment that tries an SVM phase guess before exact fallback. Run it with `rustc --edition=2024 final_solution/solved_3sat/svm_phase.rs -o /tmp/svm_phase && /tmp/svm_phase`. The learned guess did worse than the simple occurrence-count rule in this run.

The Lean proof covers finite search. It does not prove P = NP or show that this search is fast.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
