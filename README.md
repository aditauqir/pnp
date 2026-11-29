# P = NP [status]

P = NP is still open. This repo does not contain a proof. The [Clay Institute lists the question as unsolved](https://www.claymath.org/problem/unsolved/).

We start with SAT. The program checks each possible assignment and gives an exact answer, but it can take exponential time. That does not prove P = NP.

![SAT solver flow](final_solution/diagrams/sat-search.svg)

## Work

- [SAT solver](final_solution/solution.py) and sample formulas
- [Lean finite-search proof](final_solution/proof.lean)
- [Short paper](final_solution/IEEE_paper.pdf)
- [50-word statement](final_solution/statement.md)
- [Merge sort base case](final_solution/BASE_CASE_merge_sort/README.md)

## Run

```sh
python3 final_solution/solution.py final_solution/solved_3sat/example_3sat.cnf
lean final_solution/proof.lean
```

The Lean theorem checks finite search only. It does not prove P = NP.

## License

GNU AGPL v3. See [LICENSE](LICENSE).
