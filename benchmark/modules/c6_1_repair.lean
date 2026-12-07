/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C6 | SOUND | c6_1_repair

Controlled Missing Regime Guard / Domain Leak mutation, variant 1: sound repaired specification.
-/
import benchmark.Model

namespace c6_1_repair

open Bench

-- REPAIR: the regime guard b(2b+4) <= n is explicit.
def guard (b n : Nat) : Prop := b * (2 * b + 4) <= n

theorem compiled_claim : guard 3 40 := by unfold guard; decide


end c6_1_repair
