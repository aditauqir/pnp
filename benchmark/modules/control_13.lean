/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C6 | SOUND | control_13

Sound negative control 13 (Missing Regime Guard / Domain Leak): the stated claim is intact.
-/
import benchmark.Model

namespace control_13

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 32 <= n) : 22 <= n := by omega


end control_13
