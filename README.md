# P versus NP research workspace

This repo is a careful start on the question in `P=NP.txt`. It does not contain a proof of P = NP. That is an open problem, and a finite test or a fast heuristic cannot prove a worst-case polynomial bound.

The first checkpoint studies SAT, a standard NP-complete decision problem. It includes an exact brute-force solver, a small Lean theorem about finite exhaustive search, and a short paper explaining what those artifacts do and do not establish.

## Start here

- `P=NP.txt` is the original task prompt. It is kept as supplied.
- `final_solution/statement.md` is the plain-language summary.
- `final_solution/IEEE_paper.tex` is the paper source.
- `final_solution/solution.py` is an exact DIMACS CNF solver.
- `final_solution/solved_3sat/` documents the SAT baseline and its limits.
- `final_solution/proof.lean` proves the finite-search correctness theorem.

The Lean theorem is about searching all Boolean assignments of a fixed finite width. It does not formalize Turing-machine polynomial time, reductions, or P = NP. The Python solver has worst-case exponential running time in its variable count.

## Run the solver

Use Python 3. A DIMACS file can be passed as the first argument:

```sh
python3 final_solution/solution.py path/to/input.cnf
```

The solver prints `SAT` with a satisfying assignment, or `UNSAT` after checking every assignment. For big inputs, exhaustive search may take a very long time.

## Check the Lean proof

Install Lean 4, then run:

```sh
lean final_solution/proof.lean
```

The source contains no `sorry`, custom axiom, or kernel modification. Its theorem is intentionally limited to the finite search it actually defines.

## License

Copyright (C) 2026 Adi (Noor Tauqir). This project is distributed under the GNU Affero General Public License, version 3. See `LICENSE`.
