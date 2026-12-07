/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C2 | SOUND | control_23

Sound negative control 23 (Absorbing-State Premise Vacuity): the stated claim is intact.
-/
import benchmark.Model

namespace control_23

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 42 <= n) : 32 <= n := by omega


end control_23
