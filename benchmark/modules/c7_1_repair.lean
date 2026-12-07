/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C7 | SOUND | c7_1_repair

Controlled Operational Invariant Drift mutation, variant 1: sound repaired specification.
-/
import benchmark.Model

namespace c7_1_repair

open Bench

-- REPAIR: the invariant is narrowed to the prefix 0..3m-1.
def agree (T U : Tape) : Prop := ∀ i < 3 * 2, T i = U i

theorem compiled_claim (T U : Tape) : agree T U -> T 0 = U 0 := by
  intro h; exact h 0 (by omega)


end c7_1_repair
