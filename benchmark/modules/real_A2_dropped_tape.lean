/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C1 | DEFECT | real_A2_dropped_tape

paper1 A2 vs ATTACK1.lean: single-tape interface drops the auxiliary input tape.
-/
import benchmark.Model

namespace real_A2_dropped_tape

open Bench

-- DEFECT: the auxiliary input tape is dropped, so visibility is trivial.
def visible (_n : Nat) : Prop := True

theorem compiled_claim : visible 3 := by trivial

-- The dropped premise would be n > 0; the module never mentions it.


end real_A2_dropped_tape
