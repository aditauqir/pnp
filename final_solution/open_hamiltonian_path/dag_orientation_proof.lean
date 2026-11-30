/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite check that a fixed acyclic orientation can lose an undirected path.
-/
import Std

namespace HamiltonianPathDagOrientation

def graphEdges : List (Nat × Nat) := [(0, 2), (1, 2), (1, 3)]

def undirectedEdge (left right : Nat) : Bool :=
  graphEdges.any fun pair =>
    (pair.1 == left && pair.2 == right) || (pair.1 == right && pair.2 == left)

def lowToHigh (left right : Nat) : Bool :=
  undirectedEdge left right && decide (left < right)

def pathWitness : List Nat := [0, 2, 1, 3]

def pathCheck : Bool :=
  pathWitness.zipWith undirectedEdge [2, 1, 3] |>.all id

def bitSet (mask vertex : Nat) : Bool :=
  Nat.land mask (2 ^ vertex) != 0

def canEndFuel (edge : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, mask, last =>
      if !bitSet mask last then false
      else if mask == 2 ^ last then true
      else
        (List.range 4).any fun previous =>
          bitSet mask previous && previous != last && edge previous last &&
            canEndFuel edge fuel (Nat.xor mask (2 ^ last)) previous

def directedHamiltonPath (edge : Nat → Nat → Bool) : Bool :=
  (List.range 4).any fun last => canEndFuel edge 4 15 last

def lowToHighOrderWorks : Bool :=
  [lowToHigh 0 1, lowToHigh 1 2, lowToHigh 2 3].all id

theorem undirected_yes_witness :
    pathWitness.Nodup ∧ pathWitness.length = 4 ∧ pathCheck = true := by decide

theorem fixed_orientation_discards_path :
    directedHamiltonPath lowToHigh = false ∧ lowToHighOrderWorks = false := by decide

end HamiltonianPathDagOrientation
