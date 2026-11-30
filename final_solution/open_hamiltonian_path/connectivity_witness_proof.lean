/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Small checked positive example for a polynomial-size connectivity witness.
-/
import Std

namespace HamiltonianPathConnectivityWitness

def edge (left right : Nat) : Bool :=
  decide ((left = 4 ∧ right = 0) ∨ (left = 0 ∧ right = 4) ∨
    (left = 0 ∧ right = 1) ∨ (left = 1 ∧ right = 0) ∨
    (left = 1 ∧ right = 2) ∨ (left = 2 ∧ right = 1) ∨
    (left = 2 ∧ right = 3) ∨ (left = 3 ∧ right = 2) ∨
    (left = 3 ∧ right = 4) ∨ (left = 4 ∧ right = 3))

def cycleCover : List (Nat × Nat) :=
  [(4, 0), (0, 1), (1, 2), (2, 3), (3, 4)]

def treeWitness : List (Nat × Nat) :=
  [(4, 0), (0, 1), (1, 2), (2, 3)]

theorem cycle_edges_exist :
    cycleCover.all (fun pair => edge pair.1 pair.2) = true := by decide

theorem one_in_and_out_each :
    cycleCover.map Prod.fst = [4, 0, 1, 2, 3] ∧
      cycleCover.map Prod.snd = [0, 1, 2, 3, 4] := by decide

theorem tree_witness_uses_selected_edges :
    treeWitness.all (fun wanted => cycleCover.contains wanted) = true := by decide

theorem tree_witness_has_n_minus_one_edges : treeWitness.length + 1 = 5 := by decide

theorem tree_edges_exist :
    treeWitness.all (fun pair => edge pair.1 pair.2) = true := by decide

end HamiltonianPathConnectivityWitness
