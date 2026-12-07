/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C1 compiled attack: the dropped-context spec holds at n = 0, where the
intended premise (visibility of a positive input length) fails.
-/
import benchmark.modules.c1_1_buggy

theorem c1_vacuity_attack :
    c1_1_buggy.visible 0 ∧ ¬ (0 < 0) := by
  constructor
  · trivial
  · decide
