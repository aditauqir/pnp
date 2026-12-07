/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C4 | SOUND | control_25

Sound negative control 25 (Unconstrained Metric Padding): the stated claim is intact.
-/
import benchmark.Model

namespace control_25

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 44 <= n) : 34 <= n := by omega


end control_25
