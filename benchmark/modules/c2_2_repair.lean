/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C2 | SOUND | c2_2_repair

Controlled Absorbing-State Premise Vacuity mutation, variant 2: sound repaired specification.
-/
import benchmark.Model

namespace c2_2_repair

open Bench

-- REPAIR: two halt controls; the run reads the tape before halting.
def M : Mach :=
  { states := 4, pos := by decide, halt := 1, hlt := by decide,
    step := fun c b => if c = 0 then (if b then 2 else 1) else c,
    absorb := by decide }

def T : Tape := fun i => i % 2 == 0

theorem compiled_claim : runK M 1 T = 2 := by decide


end c2_2_repair
