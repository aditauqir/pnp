# SAT baseline

SAT asks whether a Boolean formula can be made true by choosing true or false for each variable. A proposed assignment is quick to check.

`solution.rs` tries every assignment. With `n` variables, it may try `2^n` choices. The program is exact, but this is not a polynomial-time algorithm.

`dpll.rs` first tries the exact affine prepass for units and complete 2- and 3-variable XOR groups. If that does not settle the formula with a small residual, it falls back to DPLL: unit propagation, pure-literal choices, and branching by Jeroslow-Wang score. It checks every returned model. The full method is exact, but its worst case is still exponential.

The example files include a satisfiable 3-SAT formula and an unsatisfiable formula. 3-SAT limits each clause to at most three literals.

Run DPLL with `cargo run --manifest-path final_solution/Cargo.toml --bin sat-dpll -- final_solution/open_3sat/example_3sat.cnf`. The fixed random comparison is in `dpll_results.md`.

`dpll.lean` checks pure-literal assignment, unit propagation, both branch values, and the full-tree count `2^(n+1)-1`.

`xor_clause_family.lean` checks the unit and XOR clause encodings. `affine_basis_change.lean` checks the small coordinate-change example.

`notes.md` records certificate-size and input bit-cost checks.

`xor_residual_route.md` gives an exact polynomial-time route when the post-parity factor graph has logarithmic treewidth. General SAT remains open.

`basis_change_route.md` shows how a different affine basis can shrink that graph; unit clauses now enter the linear prepass directly.

`svm_phase.rs` is a small synthetic experiment that tries an SVM phase guess before exact fallback. Run it with `rustc --edition=2024 final_solution/open_3sat/svm_phase.rs -o /tmp/svm_phase && /tmp/svm_phase`. The learned guess did worse than the simple occurrence-count rule in this run.

The Lean proof covers finite search. It does not prove P = NP or show that this search is fast.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
