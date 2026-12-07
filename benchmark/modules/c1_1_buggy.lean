/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C1 | DEFECT | c1_1_buggy

Controlled Dropped-Context Contradiction mutation, variant 1: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c1_1_buggy

open Bench

-- DEFECT: the auxiliary input tape is dropped, so visibility is trivial.
def visible (_n : Nat) : Prop := True

theorem compiled_claim : visible 3 := by trivial

-- The dropped premise would be n > 0; the module never mentions it.


end c1_1_buggy
