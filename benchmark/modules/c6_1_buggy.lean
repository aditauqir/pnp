/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C6 | DEFECT | c6_1_buggy

Controlled Missing Regime Guard / Domain Leak mutation, variant 1: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c6_1_buggy

open Bench

-- DEFECT: the max-inactivity guard is omitted, so the domain leaks.
def guard (_b _n : Nat) : Prop := True

theorem compiled_claim : guard 3 40 := by trivial


end c6_1_buggy
