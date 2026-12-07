/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C3 | SOUND | control_31

Sound negative control 31 (Quantifier Boundary Collapse): the stated claim is intact.
-/
import benchmark.Model

namespace control_31

open Bench

-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : 50 <= n) : 40 <= n := by omega


end control_31
