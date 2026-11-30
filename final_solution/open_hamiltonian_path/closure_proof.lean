/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite check that the closure rule stalls on an augmented yes instance.
-/
import Std

namespace HamiltonianPathClosureProbe

def pathEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5),
    (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5)]

def edge (left right : Nat) : Bool :=
  pathEdges.any fun pair =>
    (pair.1 == left && pair.2 == right) || (pair.1 == right && pair.2 == left)

def degree (vertex : Nat) : Nat :=
  ((List.range 7).filter fun other => edge vertex other).length

def canAddClosureEdge : Bool :=
  (List.range 7).any fun left =>
    (List.range 7).any fun right =>
      decide (left < right) && !(edge left right) &&
        decide (degree left + degree right >= 7)

def pathWitness : List Nat := [0, 1, 2, 3, 4, 5]

theorem p6_is_a_hamilton_path :
    pathWitness.Nodup ∧ pathWitness.length = 6 ∧
      pathWitness.zipWith (fun left right => edge left right)
        [1, 2, 3, 4, 5, 0] = [true, true, true, true, true, false] := by
  decide

theorem closure_stalls_on_augmented_p6 : canAddClosureEdge = false := by decide

end HamiltonianPathClosureProbe
