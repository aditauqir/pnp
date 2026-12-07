/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C1 | SOUND | c1_1_repair

Controlled Dropped-Context Contradiction mutation, variant 1: sound repaired specification.
-/
import benchmark.Model

namespace c1_1_repair

open Bench

-- REPAIR: the auxiliary read-only input tape is represented by n > 0.
def visible (n : Nat) : Prop := 0 < n

theorem compiled_claim : visible 3 := by unfold visible; omega


end c1_1_repair
