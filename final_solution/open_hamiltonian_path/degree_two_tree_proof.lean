/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite check showing a spanning-tree choice can miss a Hamilton path.
-/
import Std

namespace HamiltonianPathDegreeTwoTree

def edge (left right : Nat) : Bool :=
  decide (left < 4 ∧ right < 4 ∧ left ≠ right)

def hamiltonPath : List Nat := [0, 1, 2, 3]
def greedyTree : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3)]

def pathEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3)]

def degreeAt (vertex : Nat) : Nat :=
  (greedyTree.filter fun pair => pair.1 == vertex || pair.2 == vertex).length

def incident (vertex : Nat) : Bool :=
  greedyTree.any fun pair => pair.1 == vertex || pair.2 == vertex

theorem complete_graph_path_exists :
    pathEdges.all (fun pair => edge pair.1 pair.2) = true ∧
      hamiltonPath.Nodup ∧ hamiltonPath.length = 4 := by decide

theorem greedy_tree_edges_valid :
    greedyTree.all (fun pair => edge pair.1 pair.2) = true := by decide

theorem greedy_tree_has_three_edges : greedyTree.length = 3 := by decide

theorem greedy_center_degree_three : degreeAt 0 = 3 := by decide

theorem greedy_tree_touches_all_vertices :
    (List.range 4).all incident = true := by decide

end HamiltonianPathDegreeTwoTree
