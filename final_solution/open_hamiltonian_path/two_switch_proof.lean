/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite checked example where 2-switch cycle merging gets stuck on a yes graph.
-/
import Std

namespace HamiltonianPathTwoSwitch

def graphEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
    (5, 6), (6, 7), (7, 8), (8, 9), (9, 5),
    (1, 4), (6, 9), (0, 5), (2, 7)]

def edge (left right : Nat) : Bool :=
  graphEdges.any fun pair =>
    (pair.1 == left && pair.2 == right) || (pair.1 == right && pair.2 == left)

def cycleA : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
def cycleB : List (Nat × Nat) := [(5, 6), (6, 7), (7, 8), (8, 9), (9, 5)]
def pathWitness : List Nat := [0, 5, 6, 9, 8, 7, 2, 3, 4, 1]

def hasEdge (left right : Nat) : Bool := edge left right

def canTwoSwitch : Bool :=
  cycleA.any fun first => cycleB.any fun second =>
    let a := first.1
    let b := first.2
    let c := second.1
    let d := second.2
    (hasEdge a c && hasEdge b d) || (hasEdge a d && hasEdge b c)

def pathEdgeCheck : Bool :=
  pathWitness.zipWith (fun left right => edge left right)
    [5, 6, 9, 8, 7, 2, 3, 4, 1, 0] |>.all id

def factorDegree (vertex : Nat) : Nat :=
  ((List.range 10).filter fun other =>
    cycleA.any (fun pair => (pair.1 == vertex && pair.2 == other) ||
      (pair.2 == vertex && pair.1 == other)) ||
    cycleB.any (fun pair => (pair.1 == vertex && pair.2 == other) ||
      (pair.2 == vertex && pair.1 == other))).length

theorem path_is_hamiltonian :
    pathWitness.Nodup ∧ pathWitness.length = 10 ∧ pathEdgeCheck = true := by decide

theorem initial_factor_is_two_regular :
    (List.range 10).all (fun vertex => decide (factorDegree vertex = 2)) = true := by
  decide

theorem no_direct_two_switch : canTwoSwitch = false := by decide

end HamiltonianPathTwoSwitch
