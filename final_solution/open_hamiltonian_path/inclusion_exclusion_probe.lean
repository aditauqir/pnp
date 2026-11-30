/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite check of the inclusion-exclusion cancellation for three vertices.
-/
import Std

namespace HamiltonianPathInclusionExclusion

def bitCount3 (mask : Nat) : Nat :=
  (mask % 2) + ((mask / 2) % 2) + ((mask / 4) % 2)

def sign3 (mask : Nat) : Int :=
  if (3 - bitCount3 mask) % 2 = 0 then 1 else -1

def weight3 (visited : Nat) : Int :=
  (List.range 8).foldl (fun sum candidate =>
    if Nat.land visited candidate == visited then sum + sign3 candidate else sum) 0

theorem inclusion_exclusion_three_bits :
    weight3 0 = 0 ∧ weight3 1 = 0 ∧ weight3 2 = 0 ∧ weight3 3 = 0 ∧
    weight3 4 = 0 ∧ weight3 5 = 0 ∧ weight3 6 = 0 ∧ weight3 7 = 1 := by
  decide

end HamiltonianPathInclusionExclusion
