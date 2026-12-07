/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C3 compiled attack: p = 4m-1 satisfies the buggy quantifier but lies outside
the repaired regime p <= 2m (at m = 4).
-/
theorem c3_boundary_attack :
    (4 * 4 - 1 < 4 * 4) ∧ ¬ (4 * 4 - 1 <= 2 * 4) := by
  decide
