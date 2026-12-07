/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C4 | SOUND | c4_1_repair

Controlled Unconstrained Metric Padding mutation, variant 1: sound repaired specification.
-/
import benchmark.Model

namespace c4_1_repair

open Bench

-- REPAIR: the bound is tied to the reachable control count Q = 11.
theorem compiled_claim : 2 ^ 16 <= tightBound 11 := by decide


end c4_1_repair
