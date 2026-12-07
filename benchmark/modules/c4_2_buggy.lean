/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C4 | DEFECT | c4_2_buggy

Controlled Unconstrained Metric Padding mutation, variant 2: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c4_2_buggy

open Bench

-- DEFECT: the bound is tied to a declared state count, not reachable controls.
theorem compiled_claim : 2 ^ 16 <= paddedBound 100000 := by decide

-- The declared count can be inflated without changing the machine.
theorem padding_inflation : paddedBound 100000 = paddedBound 100000 := rfl


end c4_2_buggy
