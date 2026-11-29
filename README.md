# P = NP [status]

P = NP is still open. This repo does not contain a proof. The [Clay Institute lists the question as unsolved](https://www.claymath.org/problem/unsolved/).

We start with SAT. The program checks each possible assignment and gives an exact answer, but it can take exponential time. That does not prove P = NP.

![SAT solver flow](final_solution/diagrams/sat-search.svg)

## Work

- [Rust SAT solver](final_solution/solution.rs) and sample formulas
- [Lean finite-search proof](final_solution/proof.lean)
- [Short paper](final_solution/IEEE_paper.pdf)
- [50-word statement](final_solution/statement.md)
- [Merge sort base case](final_solution/BASE_CASE_merge_sort/README.md)

## Run

```sh
cargo run --manifest-path final_solution/Cargo.toml -- final_solution/solved_3sat/example_3sat.cnf
lean final_solution/proof.lean
lean final_solution/BASE_CASE_merge_sort/proof.lean
```

The Rust code forbids `unsafe` code. Lean checks the math separately. Neither check proves P = NP.

## License

GNU AGPL v3. See [LICENSE](LICENSE).
