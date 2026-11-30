/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite GF(2) check for the d=4 affine-basis change example.
-/
import Std

namespace AffineBasisChange

def mRows : List Nat := [14, 13, 11, 7]

def bitSet (mask index : Nat) : Bool :=
  Nat.land mask (2 ^ index) != 0

def transformRow (basisRows : List Nat) (row : Nat) : Nat :=
  (List.range 4).foldl (fun result index =>
    if bitSet row index then Nat.xor result basisRows[index]! else result) 0

def transformRows (basisRows rows : List Nat) : List Nat :=
  rows.map (transformRow basisRows)

def coOccurs (rows : List Nat) (left right : Nat) : Bool :=
  rows.any fun row => bitSet row left && bitSet row right

def primalAdjacency (rows : List Nat) (vertex : Nat) : Bool :=
  (List.range 4).all fun other =>
    if other == vertex then true else coOccurs rows vertex other

def graphHasNoEdges (rows : List Nat) : Bool :=
  (List.range 4).all fun left =>
    (List.range 4).all fun right =>
      if left == right then true else !(coOccurs rows left right)

theorem m_is_its_own_inverse : transformRows mRows mRows = [1, 2, 4, 8] := by decide

theorem canonical_residual_graph_is_complete :
    (List.range 4).all (primalAdjacency mRows) = true := by decide

theorem transformed_residual_graph_has_no_edges :
    graphHasNoEdges (transformRows mRows mRows) = true := by decide

theorem every_canonical_unit_factor_uses_three_parameters :
    mRows.all (fun row =>
      (((List.range 4).filter fun index => bitSet row index).length == 3)) = true := by
  decide

end AffineBasisChange

#print axioms AffineBasisChange.m_is_its_own_inverse
#print axioms AffineBasisChange.canonical_residual_graph_is_complete
#print axioms AffineBasisChange.transformed_residual_graph_has_no_edges
