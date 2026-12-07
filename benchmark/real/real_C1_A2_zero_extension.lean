/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C1, REAL case from paper2/ATTACK1.lean: the single-tape start configuration
cannot see trailing zeros, so the zero-extension pair T16/T17 breaks the
implied invariance.  This module binds to the actual corpus definitions.
-/
import paper2.ATTACK1

namespace BenchRealC1

open Classical

theorem T16_smaller_than_T17 : Attack1.T16.size < Attack1.T17.size := by
  rw [Attack1.T16_size, Attack1.T17_size]
  decide

theorem B3_pair_real : ¬ MCSP 16 16 Attack1.T16 ∧ MCSP 17 32 Attack1.T17 :=
  Attack1.B3_pair

end BenchRealC1
