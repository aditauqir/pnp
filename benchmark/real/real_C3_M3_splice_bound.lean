/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C3, REAL case from paper2/M3.lean (round 13): the McspSpliceHard quantifier
was narrowed after the p < 4m collapse.  We exercise the real M3 arithmetic
at the corrected regime.
-/
import paper2.M3

namespace BenchRealC3

theorem threshold_real : 64 ≤ 2 ^ ((64 + 4 - 1) / 4) :=
  M3.le_two_pow_of_threshold 4 64 (by decide) (by decide)

theorem inactive_real :
    max 64 (2 ^ ((64 + 4 - 1) / 4)) = 2 ^ ((64 + 4 - 1) / 4) :=
  M3.sRat_max_inactive 4 64 (by decide) (by decide)

end BenchRealC3
