/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C7 | DEFECT | c7_2_buggy

Controlled Operational Invariant Drift mutation, variant 2: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c7_2_buggy

open Bench

-- DEFECT: the invariant is stated over the full 4m range, but only 0..3m
-- is actually established; the docstring claims the wider range.
def agree (T U : Tape) : Prop := T 0 = U 0

theorem compiled_claim (T U : Tape) : agree T U -> T 0 = U 0 := by
  intro h; exact h


end c7_2_buggy
