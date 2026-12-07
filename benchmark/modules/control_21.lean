/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C7 | SOUND | control_21

Sound negative control 21 (Operational Invariant Drift): the stated claim is intact.
-/
import benchmark.Model

namespace control_21

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 40 <= n) : 30 <= n := by omega


end control_21
