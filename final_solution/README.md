# Deliverables

This is a first checkpoint. It does not prove P = NP.

- `solution.rs` solves DIMACS SAT by trying assignments.
- `proof.lean` proves finite-search correctness for CNF formulas.
- `open_3sat/` adds affine XOR, 2-SAT, and low-width factor prepasses, with Lean checks for their local rules.
- `RUST.md` explains the code and proof boundary.
- `IEEE_paper.tex` and `IEEE_paper.pdf` explain the result and limits.
- `statement.md` has the 50-word summary.
- `this_prompt.txt` keeps the prompt and later nudges.
- `BASE_CASE_merge_sort/` records the chosen sorting example.
- `open_clique/` checks the 3-SAT reduction in Lean and records a family defeating one common-neighborhood state merge.
- `open_hamiltonian_path/` has exact subset search and records a degree-cost spanning-tree reformulation.
- `open_knapsack/` has exact capacity tables plus coefficient-packing and interval-list probes; numeric capacity can make tables exponential.
- `open_tsp/` has exact subset search, a cycle-cover filter, and a Petersen-graph branch-count probe.
- `complexity_transfer.lean` checks conditional cost-bound composition; the reductions and SAT solver are assumptions.

Use the links in the root README to run the solver and Lean check.
