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

/-! ## A non-unit residual formula

This finite check replaces the old residual units by a 2-CNF cycle on the
parity outputs. In canonical `t` coordinates each pair scope is all four
parameters. In `y = M t` coordinates the scopes are the edges of a 4-cycle.
The negative endpoint is unsatisfiable; flipping that endpoint gives a
one-model satisfiable partner. -/

def parityValue (row assignment : Nat) : Bool :=
  (List.range 4).foldl (fun value index =>
    value != (bitSet row index && bitSet assignment index)) false

def yValues (assignment : Nat) : List Bool :=
  mRows.map (fun row => parityValue row assignment)

def literalHolds (values : List Bool) (literal : Nat × Bool) : Bool :=
  values[literal.1]! == literal.2

def clauseHolds (values : List Bool) (clause : List (Nat × Bool)) : Bool :=
  clause.any (literalHolds values)

def residualUnsat : List (List (Nat × Bool)) :=
  [[(0, true), (1, true)],
   [(0, true), (1, false)],
   [(0, false), (1, true)],
   [(1, false), (2, true)],
   [(2, false), (3, true)],
   [(3, false), (0, false)]]

def residualSat : List (List (Nat × Bool)) :=
  [[(0, true), (1, true)],
   [(0, true), (1, false)],
   [(0, false), (1, true)],
   [(1, false), (2, true)],
   [(2, false), (3, true)],
   [(3, false), (0, true)]]

def formulaHolds (clauses : List (List (Nat × Bool))) (assignment : Nat) : Bool :=
  clauses.all (clauseHolds (yValues assignment))

def canonicalPairScopes : List Nat :=
  [Nat.lor mRows[0]! mRows[1]!, Nat.lor mRows[0]! mRows[1]!,
   Nat.lor mRows[0]! mRows[1]!, Nat.lor mRows[1]! mRows[2]!,
   Nat.lor mRows[2]! mRows[3]!, Nat.lor mRows[3]! mRows[0]!]

def transformedPairScopes : List Nat := [3, 3, 3, 6, 12, 9]

theorem every_canonical_nonunit_scope_is_complete :
    canonicalPairScopes.all (fun scope => scope == 15) = true := by
  decide

theorem transformed_nonunit_scopes_form_a_cycle :
    (List.range 4).all (fun vertex =>
      ((List.range 4).filter fun other =>
        other != vertex && coOccurs transformedPairScopes vertex other).length == 2) = true := by
  decide

theorem nonunit_cycle_formula_is_unsatisfiable :
    (List.range 16).all (fun assignment =>
      !(formulaHolds residualUnsat assignment)) = true := by
  decide

theorem nonunit_cycle_partner_has_one_model :
    ((List.range 16).filter (formulaHolds residualSat)).length = 1 := by
  decide

end AffineBasisChange

#print axioms AffineBasisChange.m_is_its_own_inverse
#print axioms AffineBasisChange.canonical_residual_graph_is_complete
#print axioms AffineBasisChange.transformed_residual_graph_has_no_edges
#print axioms AffineBasisChange.every_canonical_nonunit_scope_is_complete
#print axioms AffineBasisChange.transformed_nonunit_scopes_form_a_cycle
#print axioms AffineBasisChange.nonunit_cycle_formula_is_unsatisfiable
#print axioms AffineBasisChange.nonunit_cycle_partner_has_one_model
