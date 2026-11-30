# SAT baseline

SAT asks whether a Boolean formula can be made true by choosing true or false for each variable. A proposed assignment is quick to check.

`solution.rs` tries every assignment. With `n` variables, it may try `2^n` choices. The program is exact, but this is not a polynomial-time algorithm.

`dpll.rs` is a second exact method. It applies unit propagation and pure-literal choices, then branches on a variable with the largest Jeroslow-Wang score. It checks any returned model. Both branch values are tried when needed, so the method is complete; its worst case is still exponential.

The example files include a satisfiable 3-SAT formula and an unsatisfiable formula. 3-SAT limits each clause to at most three literals.

Run DPLL with `cargo run --manifest-path final_solution/Cargo.toml --bin sat-dpll -- final_solution/open_3sat/example_3sat.cnf`. The fixed random comparison is in `dpll_results.md`.

`dpll.lean` checks pure-literal assignment, unit propagation, both branch values, and the full-tree count `2^(n+1)-1`.

`notes.md` records certificate-size and input bit-cost checks.

`svm_phase.rs` is a small synthetic experiment that tries an SVM phase guess before exact fallback. Run it with `rustc --edition=2024 final_solution/open_3sat/svm_phase.rs -o /tmp/svm_phase && /tmp/svm_phase`. The learned guess did worse than the simple occurrence-count rule in this run.

The Lean proof covers finite search. It does not prove P = NP or show that this search is fast.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
