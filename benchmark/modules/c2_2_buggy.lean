/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C2 | DEFECT | c2_2_buggy

Controlled Absorbing-State Premise Vacuity mutation, variant 2: weakened specification (compiled defect).
-/
import benchmark.Model

namespace c2_2_buggy

open Bench

-- DEFECT: an absorbing halt control makes the run independent of the tape.
def M : Mach :=
  { states := 3, pos := by decide, halt := 2, hlt := by decide,
    step := fun _ _ => 2, absorb := by decide }

theorem compiled_claim (T : Tape) : runK M 1 T = 2 := by rfl


end c2_2_buggy
