/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite exact-DP check for a 2-connected no-path graph K2,4.
-/
import Std

namespace HamiltonianPathCutCondition

def edge (left right : Nat) : Bool :=
  decide ((left < 2 ∧ 2 ≤ right ∧ right < 6) ∨
    (right < 2 ∧ 2 ≤ left ∧ left < 6))

def bitSet (mask vertex : Nat) : Bool :=
  Nat.land mask (2 ^ vertex) != 0

def canEndFuel : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, mask, last =>
      if !bitSet mask last then false
      else if mask == 2 ^ last then true
      else
        (List.range 6).any fun previous =>
          bitSet mask previous && previous != last && edge previous last &&
            canEndFuel fuel (Nat.xor mask (2 ^ last)) previous

def hasHamiltonianPath : Bool :=
  (List.range 6).any fun last => canEndFuel 6 63 last

theorem k_two_four_has_min_degree_two :
    (List.range 6).all (fun vertex =>
      decide (((List.range 6).filter fun other => edge vertex other).length >= 2)) = true := by
  decide

theorem k_two_four_has_no_hamilton_path : hasHamiltonianPath = false := by decide

end HamiltonianPathCutCondition
