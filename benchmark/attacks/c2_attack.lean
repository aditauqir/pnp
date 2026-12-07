/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C2 compiled attack: the absorbing halt control makes the run independent
of the tape, so the crossing sequence carries no input bits.
-/
import benchmark.modules.c2_1_buggy

theorem c2_vacuity_attack (T U : Bench.Tape) :
    Bench.runK c2_1_buggy.M 1 T = Bench.runK c2_1_buggy.M 1 U := by
  rfl
