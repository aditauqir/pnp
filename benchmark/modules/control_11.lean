/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C4 | SOUND | control_11

Sound negative control 11 (Unconstrained Metric Padding): the stated claim is intact.
-/
import benchmark.Model

namespace control_11

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 30 <= n) : 20 <= n := by omega


end control_11
