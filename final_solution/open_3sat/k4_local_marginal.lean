-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Finite local-marginal check for the odd-charge Tseitin formula on K4.

Every parity factor has a uniform distribution on its four satisfying
assignments. Unary and pair marginals match, but the whole CNF is unsat.
This rejects this local relaxation; it is not a SAT lower bound.
-/

namespace K4LocalMarginals

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Equation := List Nat × Bool

def bitAt (mask varId : Nat) : Bool :=
  Nat.land mask (2 ^ varId) != 0

def parityAt (mask : Nat) (variables : List Nat) : Bool :=
  variables.foldl (fun parity varId => parity != bitAt mask varId) false

def baseEquations : List Equation :=
  [ ([0, 1, 2], true)
  , ([0, 3, 4], false)
  , ([1, 3, 5], false)
  , ([2, 4, 5], false) ]

def equationSatisfied (assignment : Nat) (equation : Equation) : Bool :=
  parityAt assignment equation.1 == equation.2

def equationsSatisfied (assignment : Nat) : Bool :=
  baseEquations.all (equationSatisfied assignment)

def incidenceCount (edge : Nat) : Nat :=
  baseEquations.foldl
    (fun count equation =>
      count + (equation.1.filter fun varId => varId == edge).length) 0

def allEdgesOccurTwice : Bool :=
  (List.range 6).all fun edge => incidenceCount edge == 2

theorem all_six_edges_occur_twice : allEdgesOccurTwice = true := by
  decide

def vertexScope (vertex : Nat) : List Nat :=
  if vertex == 0 then [0, 1, 2]
  else if vertex == 1 then [0, 3, 4]
  else if vertex == 2 then [1, 3, 5]
  else [2, 4, 5]

def sharedEdges (left right : Nat) : List Nat :=
  (vertexScope left).filter fun edge => (vertexScope right).contains edge

def allDistinctVertexPairsShareOneEdge : Bool :=
  (List.range 4).all fun left =>
    (List.range 4).all fun right =>
      if left != right then (sharedEdges left right).length == 1 else true

theorem distinct_vertices_share_one_edge :
    allDistinctVertexPairsShareOneEdge = true := by
  decide

theorem total_charge_is_odd :
    baseEquations.foldl (fun parity equation => parity != equation.2) false = true := by
  decide

theorem parity_system_is_unsat :
    ∀ assignment, assignment < 64 → equationsSatisfied assignment = false := by
  decide

def clauseFor : List Nat → Nat → Clause
  | [], _ => []
  | varId :: rest, localMask =>
      (varId, !(bitAt localMask 0)) :: clauseFor rest (localMask / 2)

def equationClauses (equation : Equation) : List Clause :=
  (List.range 8).filterMap fun localMask =>
    if parityAt localMask [0, 1, 2] != equation.2 then
      some (clauseFor equation.1 localMask)
    else none

def formula : List Clause := baseEquations.flatMap equationClauses

theorem formula_has_sixteen_clauses : formula.length = 16 := by
  decide

theorem every_equation_uses_three_variables :
    baseEquations.all (fun equation => equation.1.length == 3) = true := by
  decide

def literalValue (assignment : Nat) (literal : Lit) : Bool :=
  let value := bitAt assignment literal.1
  if literal.2 then value else !value

def clauseValue (assignment : Nat) (clause : Clause) : Bool :=
  clause.any (literalValue assignment)

def formulaSat (assignment : Nat) : Bool :=
  formula.all (clauseValue assignment)

theorem cnf_matches_parity_system :
    (List.range 64).all
      (fun assignment => formulaSat assignment == equationsSatisfied assignment) = true := by
  decide

theorem cnf_is_unsat :
    ∀ assignment, assignment < 64 → formulaSat assignment = false := by
  decide

def localParity (assignment : Nat) : Bool :=
  (bitAt assignment 0 != bitAt assignment 1) != bitAt assignment 2

def localSupport (charge : Bool) : List Nat :=
  (List.range 8).filter fun assignment => localParity assignment == charge

def localFormulaSat (charge assignment : Nat) : Bool :=
  (equationClauses ([0, 1, 2], charge == 1)).all (clauseValue assignment)

theorem local_support_satisfies_its_three_cnf :
    ∀ charge : Bool, ∀ assignment,
      assignment ∈ localSupport charge →
      localFormulaSat (if charge then 1 else 0) assignment = true := by
  decide

theorem every_local_support_model_has_requested_charge :
    ∀ charge assignment, assignment ∈ localSupport charge →
      localParity assignment = charge := by
  decide

theorem each_charge_has_four_local_models :
    ∀ charge, (localSupport charge).length = 4 := by
  decide

def localTrueMass (charge : Bool) (coordinate : Fin 3) : Nat :=
  (localSupport charge).filter
    (fun assignment => bitAt assignment coordinate.val) |>.length

def localFalseMass (charge : Bool) (coordinate : Fin 3) : Nat :=
  (localSupport charge).filter
    (fun assignment => !bitAt assignment coordinate.val) |>.length

theorem each_local_variable_is_balanced :
    ∀ charge : Bool, ∀ coordinate : Fin 3,
      localTrueMass charge coordinate = 2 ∧
      localFalseMass charge coordinate = 2 := by
  decide

def localPairMass (charge : Bool) (left right : Fin 3)
    (leftValue rightValue : Bool) : Nat :=
  ((localSupport charge).filter fun assignment =>
    bitAt assignment left.val == leftValue &&
    bitAt assignment right.val == rightValue).length

theorem every_local_pair_is_uniform :
    ∀ charge : Bool, ∀ left right : Fin 3, left ≠ right →
      ∀ leftValue rightValue : Bool,
      localPairMass charge left right leftValue rightValue = 1 := by
  decide

end K4LocalMarginals

#print axioms K4LocalMarginals.cnf_is_unsat
#print axioms K4LocalMarginals.distinct_vertices_share_one_edge
#print axioms K4LocalMarginals.cnf_matches_parity_system
#print axioms K4LocalMarginals.local_support_satisfies_its_three_cnf
#print axioms K4LocalMarginals.each_local_variable_is_balanced
#print axioms K4LocalMarginals.every_local_pair_is_uniform
