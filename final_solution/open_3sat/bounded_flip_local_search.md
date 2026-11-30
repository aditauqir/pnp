<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Two-flip local search check

This is a check of one idea, not a SAT solver. Maybe counting false clauses and taking a one- or two-variable flip only when it strictly lowers the count is enough to always find a satisfying assignment. This formula shows that rule can get stuck.

The formula has four variables and seven clauses:

```text
(¬x0 ∨ x2 ∨ x3) ∧ (x0 ∨ x2 ∨ x3)
∧ (¬x0 ∨ ¬x2 ∨ x3) ∧ (x0 ∨ ¬x2 ∨ x3)
∧ (x0 ∨ x1 ∨ x2) ∧ (¬x0 ∨ ¬x1 ∨ x2)
∧ (x0 ∨ ¬x1 ∨ ¬x3)
```

At `x1=true` and the other bits false, one clause is false. Lean checks that every assignment up to two flips away still has a false clause. Setting all bits true satisfies the formula, three flips away.

There is a path that keeps the false-clause count flat once, then reaches the solution. So this only rules out strict descent. A solver allowed to walk across plateaus may still escape. The folder stays open.

`parity_radius2_trap.md` has a larger parity-based construction that extends the same local-search issue beyond this single formula.

`bounded_flip_local_search.lean` contains the formula and finite proof. The only reported axiom is `propext`.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
