/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C2 | SOUND | control_16

Sound negative control 16 (Absorbing-State Premise Vacuity): the stated claim is intact.
-/
import benchmark.Model

namespace control_16

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 35 <= n) : 25 <= n := by omega


end control_16
