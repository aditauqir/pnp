# P = NP [Attempt Failed]

P = NP cuz why not. Built with deepseek, luna, feel free to continue. I am bored as hellll.

It is still [unsolved](https://www.claymath.org/millennium/p-vs-np/).

**Status: Attempt failed.** No deterministic polynomial-time SAT decider, no worst-case polynomial bit-cost proof, and no end-to-end Lean-checked `P = NP` proof was found. The repo contains restricted solvers, probes, counterexamples, and scoped reports; none establish `P = NP`.

## In short

P=NP asks if every problem thats quick to check is also quick to solve. I tried this on 3-SAT. A proposed assignment is quick to check. My program finds one by trying every assignment, which can take exponential time. This is a correct baseline, but it does not prove P=NP. SAT is NP-complete, so one fast SAT decider with a worst-case polynomial proof would make every NP problem fast too. The runtime bound must hold in the worst case.

## Work so far

- [Rust SAT solver](final_solution/solution.rs) and sample formulas
- [3-SAT (open): Rust DPLL solver](final_solution/open_3sat/README.md) with affine and [symmetry prepasses](final_solution/open_3sat/symmetry_partition_attack.md), [signed-flip proofs](final_solution/open_3sat/signed_flip_orbits.lean), a [prepass work bound](final_solution/open_3sat/count_quotient_complexity.md), and a [padding coverage check](final_solution/open_3sat/symmetry_padding_attack.md)
- [Lean finite-search proof](final_solution/proof.lean)
- [Lean DPLL rule checks](final_solution/open_3sat/dpll.lean)
- [Lean affine-factor elimination checks](final_solution/open_3sat/affine_factor_elimination.lean)
- [Lean conditional SAT-to-NP cost transfer](final_solution/complexity_transfer.lean)
- [CLIQUE (open): 3-SAT reduction, exact search, and Lean proof](final_solution/open_clique/README.md), plus [state-merge](final_solution/open_clique/common_neighborhood_route.md), [LP-kernel](final_solution/open_clique/lp_vertex_cover_route.md), and [degeneracy-search](final_solution/open_clique/degeneracy_order_route.md) limits
- [Lean counterexample to a claimed polynomial CLIQUE method](final_solution/open_clique/omegaMAX_counterexample.lean)
- [Hamiltonian Path (open): exact subset search](final_solution/open_hamiltonian_path/README.md), plus [degree-cost](final_solution/open_hamiltonian_path/degree_cost_spanning_tree_route.md), [Kronecker](final_solution/open_hamiltonian_path/kronecker_coefficient_route.md), and [A* MST](final_solution/open_hamiltonian_path/astar_mst_relaxation.md) routes
- [Knapsack (open): exact capacity table](final_solution/open_knapsack/README.md), plus [interval-list](final_solution/open_knapsack/generating_function_pack.md) and [CRT](final_solution/open_knapsack/modular_crt_route.md) route checks
- [TSP (open): exact search and cycle-cover filter](final_solution/open_tsp/README.md), plus [Petersen](final_solution/open_tsp/assignment_branch_petersen.md), [log-determinant](final_solution/open_tsp/logdet_full_support_route.md), [Kronecker collision](final_solution/open_tsp/logdet_kronecker_collision.md), [matrix](final_solution/open_tsp/matrix_multiplication_route.md), and [circuit-bound](final_solution/open_tsp/algebraic_lower_bound_vs_pnp.md) audits
- [SVM phase-guess results](final_solution/open_3sat/svm_phase_results.md)
- [Merge-sort base case](final_solution/BASE_CASE_merge_sort/README.md)
- [Short paper](final_solution/IEEE_paper.pdf)
- [Short statement](final_solution/statement.md)
- [MCSP hardness magnification (LOWER lane)](final_solution/magnification/README.md): Lean formalization that a weak one-tape N^1.01 lower bound for MCSP would imply strong class separations, with [formula/DAG probes](final_solution/magnification/probe_results.md), a 6-gate-DAG / 7-gate-formula sharing witness at n=4, an [independent proof review](final_solution/magnification/proof_review.md), a [13-attack vacuity re-test](final_solution/magnification/vacuity_test.lean), and an [IEEE paper](final_solution/magnification/IEEE_magnification.pdf)
- [Fourier/Walsh companion](final_solution/fourier/README.md): Walsh-Hadamard transform and Parseval in Lean, plus a probe

![SAT solver flow](final_solution/diagrams/sat-search.svg)

## Run

```sh
cargo run --manifest-path final_solution/Cargo.toml -- final_solution/open_3sat/example_3sat.cnf
cargo run --manifest-path final_solution/Cargo.toml --bin sat-dpll -- final_solution/open_3sat/example_3sat.cnf
cargo run --manifest-path final_solution/Cargo.toml --bin clique-search -- final_solution/open_3sat/example_3sat.cnf
lean final_solution/proof.lean
lean final_solution/complexity_transfer.lean
lean final_solution/open_3sat/dpll.lean
lean final_solution/open_3sat/affine_factor_elimination.lean
lean final_solution/open_3sat/symmetry_orbits.lean
lean final_solution/BASE_CASE_merge_sort/proof.lean
lean final_solution/open_clique/proof.lean
lean final_solution/open_clique/omegaMAX_counterexample.lean
lean final_solution/open_hamiltonian_path/proof.lean
lean final_solution/open_knapsack/proof.lean
lean final_solution/open_tsp/proof.lean
lean final_solution/open_tsp/assignment_attack.lean
lean final_solution/magnification/magnification.lean
lean final_solution/fourier/fourier.lean
```

For `example_3sat.cnf`, `SAT` with `v -1 -2 3 0` means x1=false, x2=false, x3=true. This makes clause 1 and 3 true with x3, and clause 2 true with not-x1. The DPLL solver checks its model before printing it. `UNSAT` means its full search found no satisfying assignment.

## License

GNU Affero General Public License v3.0 (AGPL-3.0). See [LICENSE](LICENSE) or the [official text](https://www.gnu.org/licenses/agpl-3.0.txt).
