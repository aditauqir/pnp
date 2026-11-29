# Deliverables

This is a first checkpoint. It does not prove P = NP.

- `solution.rs` solves DIMACS SAT by trying assignments.
- `proof.lean` proves finite-search correctness for CNF formulas.
- `RUST.md` explains the code and proof boundary.
- `IEEE_paper.tex` and `IEEE_paper.pdf` explain the result and limits.
- `statement.md` has the 50-word summary.
- `this_prompt.txt` keeps the prompt and later nudges.
- `BASE_CASE_merge_sort/` records the chosen sorting example.
- `open_clique/` checks the 3-SAT reduction in Lean and audits an unverified polynomial-time CLIQUE claim.
- `open_hamiltonian_path/` has an exact subset search and Lean checks for its certificate and recurrence.
- `open_knapsack/` has an exact capacity table and a Lean proof of its recurrence; its time depends on the numeric capacity.
- `open_tsp/` has exact subset search, a polynomial cycle-cover filter, and a Lean counterexample to the filter deciding TSP.
- `complexity_transfer.lean` checks conditional cost-bound composition; the reductions and SAT solver are assumptions.

Use the links in the root README to run the solver and Lean check.
