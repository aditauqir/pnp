# P = NP [open]

P = NP is still open. This repo has useful work, but no proof. The [Clay Institute lists the problem as unsolved](https://www.claymath.org/problem/unsolved/).

## Goal

Find a deterministic polynomial-time algorithm for SAT and prove it works on every input. SAT is NP-complete, so this would prove that every NP problem can be solved in polynomial time, and therefore prove P = NP. The runtime bound must hold in the worst case.

## In short

P=NP asks if every problem thats quick to check is also quick to solve. I tried this on 3-SAT. A proposed assignment is quick to check. My program finds one by trying every assignment, which can take exponential time. This is a correct baseline, but it does not prove P=NP.

## Work so far

- [Rust SAT solver](final_solution/solution.rs) and sample formulas
- [Rust DPLL solver](final_solution/solved_3sat/README.md) with unit propagation and branch scoring
- [Lean finite-search proof](final_solution/proof.lean)
- [Lean DPLL rule checks](final_solution/solved_3sat/dpll.lean)
- [3-SAT to CLIQUE reduction, exact search, and Lean proof](final_solution/solved_clique/README.md)
- [SVM phase-guess results](final_solution/solved_3sat/svm_phase_results.md)
- [Merge-sort base case](final_solution/BASE_CASE_merge_sort/README.md)
- [Short paper](final_solution/IEEE_paper.pdf)
- [Short statement](final_solution/statement.md)

![SAT solver flow](final_solution/diagrams/sat-search.svg)

## Run

```sh
cargo run --manifest-path final_solution/Cargo.toml -- final_solution/solved_3sat/example_3sat.cnf
cargo run --manifest-path final_solution/Cargo.toml --bin sat-dpll -- final_solution/solved_3sat/example_3sat.cnf
cargo run --manifest-path final_solution/Cargo.toml --bin clique-search -- final_solution/solved_3sat/example_3sat.cnf
lean final_solution/proof.lean
lean final_solution/solved_3sat/dpll.lean
lean final_solution/BASE_CASE_merge_sort/proof.lean
lean final_solution/solved_clique/proof.lean
```

For `example_3sat.cnf`, `SAT` with `v -1 -2 3 0` means x1=false, x2=false, x3=true. This makes clause 1 and 3 true with x3, and clause 2 true with not-x1. The DPLL solver checks its model before printing it. `UNSAT` means its full search found no satisfying assignment.

## License

GNU AGPL v3. See [LICENSE](LICENSE).
