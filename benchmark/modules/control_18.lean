/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C4 | SOUND | control_18

Sound negative control 18 (Unconstrained Metric Padding): the stated claim is intact.
-/
import benchmark.Model

namespace control_18

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 37 <= n) : 27 <= n := by omega


end control_18
