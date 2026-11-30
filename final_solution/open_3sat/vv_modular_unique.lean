-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

namespace VValiantUnique

/-- On the zero-or-one promise, any modulus above one detects existence. -/
theorem nonzero_residue_iff_unique (count modulus : Nat)
    (modulus_gt_one : 1 < modulus) (count_at_most_one : count ≤ 1) :
    count % modulus ≠ 0 ↔ count = 1 := by
  cases count with
  | zero => simp
  | succ count =>
      have count_zero : count = 0 := by omega
      subst count
      rw [Nat.mod_eq_of_lt modulus_gt_one]
      simp

/-- The unique-solution residue is exactly one, independent of the modulus. -/
theorem unique_residue_is_one (modulus : Nat) (modulus_gt_one : 1 < modulus) :
    1 % modulus = 1 := by
  exact Nat.mod_eq_of_lt modulus_gt_one

#print axioms nonzero_residue_iff_unique
#print axioms unique_residue_is_one

end VValiantUnique
