/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C7 | SOUND | control_14

Sound negative control 14 (Operational Invariant Drift): the stated claim is intact.
-/
import benchmark.Model

namespace control_14

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 33 <= n) : 23 <= n := by omega


end control_14
