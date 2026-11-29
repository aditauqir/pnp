# DIMACS input supported by this solver

The program reads one Boolean formula in the basic DIMACS CNF format. A line
whose first non-space character is `c` is a comment. The problem header has
four fields:

```text
p cnf VARIABLE_COUNT CLAUSE_COUNT
```

Each clause is a sequence of signed variable numbers ending in `0`. A positive
number means the variable is true in that literal. A negative number means
the variable is false. Clause literals may continue on a later line.

```text
c x1 OR not-x2, and x2
p cnf 2 2
1 -2 0
2 0
```

This example has two variables and two clauses. The formula is satisfiable by
setting both variables to true. The solver reports a model as signed variable
numbers followed by `0`; the model can be checked independently with
`assignment_satisfies` in `solution.rs`.

An empty clause is written as `0` by itself and makes the formula
unsatisfiable. A formula with no clauses is satisfiable by every assignment,
including the empty assignment when there are zero variables.

The parser checks that the header exists, literal numbers are nonzero and
within the declared variable range, every clause ends in `0`, and the clause
count matches the header. Invalid input produces an error and exit status 2.

Run the solver from the repository root:

```sh
cargo run --manifest-path final_solution/Cargo.toml -- input.cnf
```

The solver prints `SAT` and one model, or `UNSAT` after exhaustive search.
The solver does not use a time limit or learned choices. Large instances may
take a long time because it can check all `2^n` assignments.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
