/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite checks for the two six-vertex adjacency matrices and a path witness.
-/
import Std

namespace HamiltonianPathSpectrumProbe

def noPathEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (2, 3)]

def yesPathEdges : List (Nat × Nat) :=
  [(0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (2, 3)]

def edgeFrom (edges : List (Nat × Nat)) (left right : Nat) : Bool :=
  edges.any fun pair =>
    (pair.1 == left && pair.2 == right) || (pair.1 == right && pair.2 == left)

def matrixFrom (edges : List (Nat × Nat)) : List (List Nat) :=
  (List.range 6).map fun left =>
    (List.range 6).map fun right => if edgeFrom edges left right then 1 else 0

def multiply (left right : List (List Nat)) : List (List Nat) :=
  (List.range 6).map fun row =>
    (List.range 6).map fun column =>
      (List.range 6).foldl (fun sum middle =>
        sum + left[row]![middle]! * right[middle]![column]!) 0

def trace (matrix : List (List Nat)) : Nat :=
  (List.range 6).foldl (fun sum index => sum + matrix[index]![index]!) 0

def tracePowersAux (base current : List (List Nat)) (fuel : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel + 1 => trace current :: tracePowersAux base (multiply current base) fuel

def tracePowers (matrix : List (List Nat)) (fuel : Nat) : List Nat :=
  tracePowersAux matrix matrix fuel

def bitSet (mask vertex : Nat) : Bool :=
  Nat.land mask (2 ^ vertex) != 0

def canEndFuel (edge : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, mask, last =>
      if !bitSet mask last then false
      else if mask == 2 ^ last then true
      else
        (List.range 6).any fun previous =>
          bitSet mask previous && previous != last && edge previous last &&
            canEndFuel edge fuel (Nat.xor mask (2 ^ last)) previous

def hasHamiltonianPath (edge : Nat → Nat → Bool) : Bool :=
  (List.range 6).any fun last => canEndFuel edge 6 63 last

def witness : List Nat := [4, 1, 3, 2, 0, 5]

def witnessEdgesCheck (edges : List (Nat × Nat)) : Bool :=
  witness.zipWith (fun left right => edgeFrom edges left right)
    [1, 3, 2, 0, 5] |>.all id

theorem equal_adjacency_power_traces :
    tracePowers (matrixFrom noPathEdges) 6 =
      tracePowers (matrixFrom yesPathEdges) 6 := by decide

theorem one_graph_no_path_by_subset_recurrence :
    hasHamiltonianPath (edgeFrom noPathEdges) = false := by decide

theorem other_graph_has_path_witness :
    witness.Nodup ∧ witness.length = 6 ∧ witnessEdgesCheck yesPathEdges = true := by decide

end HamiltonianPathSpectrumProbe
