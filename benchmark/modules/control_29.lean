/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C1 | SOUND | control_29

Sound negative control 29 (Dropped-Context Contradiction): the stated claim is intact.
-/
import benchmark.Model

namespace control_29

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 48 <= n) : 38 <= n := by omega


end control_29
