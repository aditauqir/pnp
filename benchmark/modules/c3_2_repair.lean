/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C3 | SOUND | c3_2_repair

Controlled Quantifier Boundary Collapse mutation, variant 2: sound repaired specification.
-/
import benchmark.Model

namespace c3_2_repair

open Bench

-- REPAIR: splice-hard regime is p <= 2m.
theorem compiled_claim (p : Nat) (h : p <= 2 * 5) : p <= 2 * 5 := by omega


end c3_2_repair
