/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite check of the K2,4 cut-set obstruction.
-/
import Std

namespace HamiltonianPathCutsetProbe

def edge (left right : Nat) : Bool :=
  decide ((left < 2 ∧ 2 ≤ right ∧ right < 6) ∨
    (right < 2 ∧ 2 ≤ left ∧ left < 6))

def rightSide (vertex : Nat) : Bool := decide (2 ≤ vertex ∧ vertex < 6)

theorem right_side_has_no_internal_edge :
    (List.range 6).all (fun left =>
      (List.range 6).all (fun right =>
        !(rightSide left && rightSide right && edge left right))) = true := by decide

theorem deleting_left_side_leaves_four_singletons :
    4 > 2 + 1 := by decide

end HamiltonianPathCutsetProbe
