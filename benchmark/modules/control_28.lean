/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C7 | SOUND | control_28

Sound negative control 28 (Operational Invariant Drift): the stated claim is intact.
-/
import benchmark.Model

namespace control_28

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 47 <= n) : 37 <= n := by omega


end control_28
