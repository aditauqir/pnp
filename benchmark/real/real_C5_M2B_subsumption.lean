/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C5, REAL case from paper2/M2B.lean (round 9): the exponential pigeonhole
bound is subsumed by the proved T >= 3m; the real witness premises are
non-vacuous at m = 2 with mm2 and T = 8.
-/
import paper2.M2B

namespace BenchRealC5

theorem premises_nonvacuous_real :
    ∃ mm m T,
      2 ≤ m ∧
        (∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧
          M2B.AcceptsAt2 mm (M2B.initConfig (M2B.palTape m x)) tf) ∧
        ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
          ¬ ∃ t, (mm.runK (M2B.initConfig
            (M2B.splice (M2B.palTape m x) (M2B.palTape m y) (2 * m))) t).ctrl = 1 :=
  M2B.premises_nonvacuous_m2

end BenchRealC5
