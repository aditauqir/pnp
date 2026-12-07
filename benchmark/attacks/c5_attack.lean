/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C5 compiled attack: the exponential upper bound is subsumed by the proved
linear lower bound T >= 3m, so its apparent strength is illusory.
-/
import benchmark.modules.c5_1_buggy

theorem c5_subsumption_attack :
    3 * 3 <= c5_1_buggy.time 3 ∧ 2 ^ 3 <= Bench.paddedBound 11 := by
  decide
