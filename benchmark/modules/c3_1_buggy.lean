/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C3 | DEFECT | c3_1_buggy

Controlled Quantifier Boundary Collapse mutation, variant 1: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c3_1_buggy

open Bench

-- DEFECT: the boundary is quantified with p < 4m instead of p <= 2m.
theorem compiled_claim (p : Nat) (h : p < 4 * 4) : p <= 4 * 4 - 1 := by omega


end c3_1_buggy
