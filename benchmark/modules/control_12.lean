/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C5 | SOUND | control_12

Sound negative control 12 (Illusory Strength / Subsumption): the stated claim is intact.
-/
import benchmark.Model

namespace control_12

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 31 <= n) : 21 <= n := by omega


end control_12
