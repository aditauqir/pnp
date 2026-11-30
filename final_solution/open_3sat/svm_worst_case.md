<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# SVM guess worst case

The SVM in `svm_phase.rs` proposes one full assignment, checks it, then uses
exhaustive search if the guess fails. The Lean file `svm_worst_case.lean` proves the exhaustive scan has exactly `2^n` assignments. A rejected guess does not lower that worst-case count: on an unsatisfiable formula every guess fails and every assignment is checked.

For a concrete 3-CNF family, use `n` declared variables and the two unit
clauses `(x₁)` and `(¬x₁)`. This is unsatisfiable for every setting of the
other `n−1` variables, so the prototype's candidate-first exhaustive checker
checks all `2^n` assignments. A Rust helper outside the repo confirmed the
exact count for `n=8, 12, 16, 20`.

I also checked the natural adaptive idea of testing assignments by increasing
Hamming distance from the SVM guess. For any supplied guess `g`, the unit
clauses that force every bit to `¬g` have one model, at distance `n`. That
particular radius search checks all `2^n` assignments before finding it. This
shows the distance order alone has no better worst-case bound; it does not
show that the trained SVM predicts badly on that formula. Unit propagation
would solve this example quickly, so it is only an attack on blind distance
enumeration.

The useful adaptive improvement is exact branching: use SVM phases to choose
which value to try first, propagate unit clauses, and explore the other value
when needed. The current `dpll.rs` already adds adaptive pruning: it retries
the affine and symmetry prepasses on each residual formula. `dpll.lean`
checks that trying both branch values preserves completeness. A branch can be
pruned when propagation finds a false clause or a prepass proves the residual
unsatisfiable. Every other branch still has to be covered.

This can improve the order or prove a conflict early on some inputs. The
Lean tree bound in `dpll.lean` is still `2^(n+1)-1` nodes, and the existing
`tseitin_dpll_stress.md` records up to 65,535 nodes at 40 variables for a
parity-derived contradiction. That finite probe does not prove an asymptotic
lower bound for this solver. A learned score or a short unsatisfied-clause
list is not an unsatisfiability certificate. A polynomial solver would need
to prove that broad sets of assignments have no satisfying completion, with
only polynomially many proof steps for every formula. This route has not
supplied that rule.

## Checks

- `lean final_solution/open_3sat/svm_worst_case.lean` proves the full-scan
  count, an explicit unsatisfiable predicate, and the deduplicated candidate
  plus fallback count. Its axiom reports have no `sorryAx`.
- `/Users/aditauqir/Code/pnp-check/svm_worst_case.rs` checks the formula above
  and the unique-far-model radius search with Rust, outside the repository.
- These checks show the SVM wrapper and distance-only ordering remain
  exponential in the worst case. They do not prove a lower bound for other SAT
  algorithms or for P versus NP.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
