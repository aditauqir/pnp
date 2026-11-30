# Deliverables

This is a first checkpoint. It does not prove P = NP.

- `solution.rs` solves DIMACS SAT by trying assignments.
- `proof.lean` proves finite-search correctness for CNF formulas.
- `open_3sat/` adds affine prepasses, fixed-class symmetry counting, and Lean checks; general SAT remains open.
- `RUST.md` explains the code and proof boundary.
- `IEEE_paper.tex` and `IEEE_paper.pdf` explain the result and limits.
- `statement.md` has the 50-word summary.
- `this_prompt.txt` keeps the prompt and later nudges.
- `BASE_CASE_merge_sort/` records the chosen sorting example.
- `open_clique/` checks the 3-SAT reduction in Lean and records limits of common-neighborhood and LP-kernel searches.
- `open_hamiltonian_path/` has exact subset search, a degree-cost reformulation, and a Kronecker coefficient attempt.
- `open_knapsack/` has exact capacity tables and coefficient-packing, interval-list, and CRT probes; numeric capacity can make tables exponential.
- `open_tsp/` has exact subset search, a cycle-cover filter, and branch-count, log-determinant, and Kronecker-collision probes.
- `complexity_transfer.lean` checks conditional cost-bound composition; the reductions and SAT solver are assumptions.

Use the links in the root README to run the solver and Lean check.
