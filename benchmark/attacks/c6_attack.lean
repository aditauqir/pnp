/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C6 compiled attack: the missing regime guard admits b = 999, n = 1, where
the intended guard b(2b+4) <= n is false.
-/
import benchmark.modules.c6_1_buggy

theorem c6_domain_attack :
    c6_1_buggy.guard 999 1 ∧ ¬ (999 * (2 * 999 + 4) <= 1) := by
  constructor
  · trivial
  · decide
