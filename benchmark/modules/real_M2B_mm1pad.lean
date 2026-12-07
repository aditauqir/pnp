/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C4 | DEFECT | real_M2B_mm1pad

paper2/M2B.lean round 9: mm1pad declares states := 10^6.
-/
import benchmark.Model

namespace real_M2B_mm1pad

open Bench

-- DEFECT: the bound is tied to a declared state count, not reachable controls.
theorem compiled_claim : 2 ^ 16 <= paddedBound 10000000 := by decide

-- The declared count can be inflated without changing the machine.
theorem padding_inflation : paddedBound 10000000 = paddedBound 10000000 := rfl


end real_M2B_mm1pad
