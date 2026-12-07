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
- `magnification/` is Paper 1 of the hardness-magnification program for MCSP (Lean 4.36.0, core+Std): the gate-list circuit model, the row-form `MCSP`, the verifier, the `sRat` size arithmetic, and the conditional headline, with the two cited external facts (A1 streaming, A2 streaming-to-one-tape simulation) named as axioms; 16 satisfiers attacked every cost field; IEEE manuscript, vacuity test, probes, audit trail.
- `magnification2/` is Paper 2 on the identical interface: the A2 refutation (`A1A2_refute_pnp : PEqualsNP -> False` at the `sRat 1 4` threshold), the OTM2 machine repair carrying the general bounded-state simulation, unconditional crossing-sequence palindrome bounds with machine-checked witnesses, the one-pass regime (`2^m <= 1 + 2Q`), hard tables on the `sRat` slice, and the `tableArray` bridge into Paper 1's `MCSP`; eight Lean files (all gated, std-three axiom profiles except Paper 1's A1/A2 in the refutation), two Rust probes, the IEEE manuscript, and the fifteen-round red-team audit record. No P=NP claim; every open conjecture is a `def`, never an axiom.

Use the links in the root README to run the solver and Lean check.
