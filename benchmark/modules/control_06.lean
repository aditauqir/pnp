/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C6 | SOUND | control_06

Sound negative control 6 (Missing Regime Guard / Domain Leak): the stated claim is intact.
-/
import benchmark.Model

namespace control_06

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 25 <= n) : 15 <= n := by omega


end control_06
