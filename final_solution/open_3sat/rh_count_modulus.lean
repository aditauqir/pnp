-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

namespace RhCountModulus

-- If a count is at most the number of assignments, modulus 2^n + 1
-- distinguishes zero from every positive count. This is an arithmetic fact,
-- not a method for computing the count from a 3-CNF.
theorem zero_modulus_iff_zero (n count : Nat) (hcount : count ≤ 2 ^ n) :
    count % (2 ^ n + 1) = 0 ↔ count = 0 := by
  have hlt : count < 2 ^ n + 1 := by omega
  rw [Nat.mod_eq_of_lt hlt]

end RhCountModulus

#print axioms RhCountModulus.zero_modulus_iff_zero
