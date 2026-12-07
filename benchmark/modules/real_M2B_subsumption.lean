/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C5 | DEFECT | real_M2B_subsumption

paper2/M2B.lean round 9: satisfier_time_lower subsumes the bound.
-/
import benchmark.Model

namespace real_M2B_subsumption

open Bench

-- DEFECT: an exponential bound appears strong but is subsumed by T >= 3m.
def time (m : Nat) : Nat := 40 * m

theorem compiled_lower : 3 * 7 <= time 7 := by decide
theorem compiled_upper : 2 ^ 7 <= paddedBound 11 := by decide


end real_M2B_subsumption
