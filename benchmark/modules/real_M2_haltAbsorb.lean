/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C2 | DEFECT | real_M2_haltAbsorb

paper2/M2.lean round 8: haltAbsorb freezes the control at >= 1.
-/
import benchmark.Model

namespace real_M2_haltAbsorb

open Bench

-- DEFECT: an absorbing halt control makes the run independent of the tape.
def M : Mach :=
  { states := 3, pos := by decide, halt := 2, hlt := by decide,
    step := fun _ _ => 2, absorb := by decide }

theorem compiled_claim (T : Tape) : runK M 1 T = 2 := by rfl


end real_M2_haltAbsorb
