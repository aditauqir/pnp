/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C5 | DEFECT | c5_1_buggy

Controlled Illusory Strength / Subsumption mutation, variant 1: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c5_1_buggy

open Bench

-- DEFECT: an exponential bound appears strong but is subsumed by T >= 3m.
def time (m : Nat) : Nat := 40 * m

theorem compiled_lower : 3 * 3 <= time 3 := by decide
theorem compiled_upper : 2 ^ 3 <= paddedBound 11 := by decide


end c5_1_buggy
