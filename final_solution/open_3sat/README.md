# SAT baseline

SAT asks whether a Boolean formula can be made true by choosing true or false for each variable. A proposed assignment is quick to check.

`solution.rs` tries every assignment. With `n` variables, it may try `2^n` choices. The program is exact, but this is not a polynomial-time algorithm.

`dpll.rs` first tries the exact affine prepass for units and complete 2- and 3-variable XOR groups. It can change affine coordinates for residual 2-CNF, then use factor elimination if min-fill finds logarithmic width. If no prepass route settles it, DPLL continues. The full method is exact, but its worst case is still exponential.

The solver compacts variables that occur in clauses and prints only their values. Declared but unused variables can be set false later, so a large binary-encoded variable count does not force a huge assignment vector.

The example files include a satisfiable 3-SAT formula and an unsatisfiable formula. 3-SAT limits each clause to at most three literals.

Run DPLL with `cargo run --manifest-path final_solution/Cargo.toml --bin sat-dpll -- final_solution/open_3sat/example_3sat.cnf`. The fixed random comparison is in `dpll_results.md`.

`dpll.lean` checks pure-literal assignment, unit propagation, both branch values, and the full-tree count `2^(n+1)-1`.

`xor_clause_family.lean` checks the unit and XOR clause encodings. `affine_basis_change.lean` checks the small coordinate-change example.

`affine_factor_elimination.lean` checks the exact Boolean projection and saved-choice rule used by factor elimination.

`mixed_xor_2cnf.lean` checks the finite relation facts behind the known NP-complete boundary for mixed XOR and 2-CNF.

`notes.md` records certificate-size and input bit-cost checks.

`../complexity_transfer.lean` also checks the conditional complete-witness-set bridge. `../agent_reports/complete_witness_set_bridge.md` states the exact polynomial-cost conditions and tries a non-assignment certificate on 2-SAT; unrestricted 3-SAT still has no such generator.

`../agent_reports/vv_modular_rsa.md` checks the Valiant–Vazirani/modular-count route. `vv_modular_unique.lean` checks the zero-or-one count lemma; `../agent_reports/rsa_factor_scale_probe.md` records the 4/16/32/64-bit multiplier-CNF benchmark.

`sparse_hash_coverage.lean` checks a support limit for sparse homogeneous parity hashes. `../agent_reports/sparse_vv_isolation.md` compares that limit with the published sparse-isolation result.

`nonlinear_filter_core.lean` checks a finite nonlinear hash core and its exact gate and size bounds. `../agent_reports/nonlinear_masked_hash.md` gives the bit-cost and the still-missing polynomial contractor.

`local_nonlinear_isolation.lean` checks every two-bit nonlinear mask, local CNF size, and preservation of the zero-or-one promise. `../agent_reports/local_nonlinear_isolation.md` gives the isolation bound, bit cost, and Unique-SAT contractor reduction.

`vv_hash_factor_probe.rs` measures raw min-fill widths for dense and weight-three parity rows; `../agent_reports/vv_hash_width_sweep.md` gives the results and limits.

`vv_nullspace_scale_probe.rs` scales the unique-hash generator through 44 pairs; `../agent_reports/vv_nullspace_scale.md` records its exponential nullity and where the current prepass hands off to DPLL.

`small_backdoor.md` records a componentwise capped route through formulas that become 2-SAT after a small variable set is assigned.

`renamable_horn.md` records a componentwise route for formulas that become Horn after variable sign flips. Other formulas still fall through to DPLL.

`ie_nilpotent_collapse.md` checks that a square-zero conflict marker collapses under the idempotent force rules used by the inclusion–exclusion circuit.

`xor_residual_route.md` gives an exact polynomial-time route when the post-parity factor graph has logarithmic treewidth. General SAT remains open.

`basis_change_route.md` records a non-unit family where a different affine basis shrinks the residual graph from width `d-1` to width 2.

`product_symmetry_route.md` counts a high-treewidth family by fixed-class orbits. `symmetry_prepass.rs` finds direct swap classes for the DPLL solver. `symmetry_partition_attack.md` records which symmetries this misses, and `symmetry_orbits.lean` checks the one- and two-class orbit rule.

`polynomial_calculus_route.md` checks a low-degree algebraic refutation route against random 3-CNF lower bounds.

`asher_3sat_claim_audit.md` records a Lean-checked counterexample to a claimed polynomial 3-SAT descent lemma. It does not prove P ≠ NP.

`flint_full_comparison_audit.md` records a test where a claimed 3-SAT method says UNSAT for a formula with solutions. Some rule details need review; P = NP stays open.

`flint_formula_count.lean` checks the witness formula has 188 satisfying assignments.

`flint_petersen_tseitin.lean` checks an unsatisfiable Tseitin formula where the tested Flint variant reports SAT. `flint_phi_preservation_contract.lean` states the local preservation condition for the stronger Phi rule.

`flint_tseitin_family.md` records the small cubic-graph probes; `rh_method_transfer.md` records the RH-to-SAT transfer attempt, `rh_cover_lift.lean` checks the cover counterexample, and `rh_count_modulus.lean` checks the count bound. The oriented charge version is checked by `rh_oriented_lift_probe.rs` and `rh_oriented_lift_bound.lean`.

`rsa_50digit_known_prime_probe.rs` tests small-prime trial division on two 50-digit products. `rsa_50digit_check.lean` checks their arithmetic and the finite divisor bound. This is a factoring probe, not a SAT result.

`bounded_flip_local_search.md` and `parity_radius2_trap.md` check limits of strict local descent.

`prism_fixed_radius_descent.md` extends that trap to every fixed move radius. `res_xor_bit_php_audit.md` checks the scope of a recent parity-proof lower bound.

`symmetry_quotient_dp.md` eliminates true-count factors when the symmetry classes interact through low-width links.

`count_quotient_complexity.md` gives a conservative polynomial work bound for that prepass. Inputs it cannot handle return to DPLL, which still has exponential worst-case time.

`symmetry_refinement_filter.md` explains the safe color filter now used before the exact variable-swap checks.

`symmetry_padding_attack.md` proves that a fresh forced tag can preserve SAT while redundant clauses make the current quotient reject a high-width formula; the full solver's affine prepass still solves the example with zero search nodes.

`residual_symmetry.lean` proves that simplifying a formula under a partial assignment keeps exactly the same satisfying extensions. It proves this reduction step, not the Rust prepass or a general SAT runtime bound.

`signed_flip_orbits.lean` proves that even sign flips connect exactly the rows with matching true-count parity, and unrestricted flips connect every two equal-length rows.

`positive_triples_affine_width.md` shows one easy formula that stays high-width under affine changes.

`affine_bipolar_counterexample.lean` checks a no-pure, asymmetric version of that affine-width limit.

`dpll.rs` also tries `symmetry_prepass.rs` after the affine prepass and after DPLL branches. It checks direct swaps and class sign flips, then uses exact count factors when the orbit list is too large. Elimination stops at a polynomial table cap; unsupported cases continue to DPLL, whose worst case is exponential.

`svm_phase.rs` is a small synthetic experiment that tries an SVM phase guess before exact fallback. Run it with `rustc --edition=2024 final_solution/open_3sat/svm_phase.rs -o probes/legacy/svm_phase && probes/legacy/svm_phase`. The learned guess did worse than the simple occurrence-count rule in this run.
`svm_worst_case.md` checks the exhaustive fallback; `obdd_frontier_expander.md` limits one frontier representation, not SAT decision.

The Lean proof covers finite search. It does not prove P = NP or show that this search is fast.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.

local_lp_unique_contractor.lean checks that the direct clause LP stays feasible on an unsatisfiable zero-solution output of the local nonlinear filter. local_lp_unique_contractor.md gives the exact scope; stronger relaxations remain unchecked.

local_marginal_odd_cycle.lean checks a stronger local-marginal LP that accepts an unsatisfiable odd-cycle formula. local_marginal_odd_cycle.md shows the local distributions and the global cycle cut they miss.

k4_local_marginal.lean checks that uniform local distributions for the K4 odd-charge Tseitin CNF agree on all one- and two-variable marginals despite having no global assignment. k4_local_marginal.md records the scope and the global XOR cut.
