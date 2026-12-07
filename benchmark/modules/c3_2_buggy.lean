/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C3 | DEFECT | c3_2_buggy

Controlled Quantifier Boundary Collapse mutation, variant 2: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c3_2_buggy

open Bench

-- DEFECT: the boundary is quantified with p < 4m instead of p <= 2m.
theorem compiled_claim (p : Nat) (h : p < 4 * 5) : p <= 4 * 5 - 1 := by omega


end c3_2_buggy
