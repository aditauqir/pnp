/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C7 compiled attack: the weakened invariant agrees at cell 0 but diverges in
the unvisited suffix cell 3m, which the full-range docstring claims to cover.
-/
import benchmark.modules.c7_1_buggy

def T0 : Bench.Tape := fun i => i == 0
def T1 : Bench.Tape := fun i => i == 0 || i == 3

theorem c7_invariant_attack :
    c7_1_buggy.agree T0 T1 ∧ T0 3 ≠ T1 3 := by
  constructor
  · rfl
  · decide
