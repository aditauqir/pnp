-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FlintCubeTseitin

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def bitAt (mask varId : Nat) : Bool :=
  Nat.land mask (2 ^ varId) != 0

def parityAt (mask : Nat) (variables : List Nat) : Bool :=
  variables.foldl (fun parity varId => parity != bitAt mask varId) false

-- Cube edges are indexed by the twelve pairs in the order stated in the note.
-- One vertex has odd charge; the other seven have even charge.
def equations : List (List Nat × Bool) :=
  [ ([0, 3, 8], true)
  , ([0, 1, 9], false)
  , ([1, 2, 10], false)
  , ([2, 3, 11], false)
  , ([4, 7, 8], false)
  , ([4, 5, 9], false)
  , ([5, 6, 10], false)
  , ([6, 7, 11], false) ]

def localParity (mask : Nat) : Bool :=
  (bitAt mask 0 != bitAt mask 1) != bitAt mask 2

-- This clause is false on exactly the supplied three-bit assignment.
def clauseFor : List Nat → Nat → Clause
  | [], _ => []
  | varId :: rest, localMask =>
      (varId, !(bitAt localMask 0)) :: clauseFor rest (localMask / 2)

-- Each equation is encoded by forbidding the four assignments with wrong parity.
def equationClauses (equation : List Nat × Bool) : List Clause :=
  (List.range 8).filterMap fun localMask =>
    if localParity localMask != equation.2 then
      some (clauseFor equation.1 localMask)
    else none

def formula : List Clause := equations.flatMap equationClauses

def equationSatisfied (assignment : Nat) (equation : List Nat × Bool) : Bool :=
  parityAt assignment equation.1 == equation.2

def equationsSatisfied (assignment : Nat) : Bool :=
  equations.all (equationSatisfied assignment)

def equationAssignments : List Nat :=
  (List.range (2 ^ 12)).filter equationsSatisfied

def incidenceCount (edgeId : Nat) : Nat :=
  equations.foldl
    (fun count equation => count + (equation.1.filter fun item => item == edgeId).length) 0

def everyEdgeOccursTwice : Bool :=
  (List.range 12).all fun edgeId => incidenceCount edgeId == 2

def totalCharge : Bool :=
  equations.foldl (fun parity equation => parity != equation.2) false

def literalValue (assignment : Nat) (literal : Lit) : Bool :=
  let value := bitAt assignment literal.1
  if literal.2 then value else !value

def clauseValue (assignment : Nat) (clause : Clause) : Bool :=
  clause.any (literalValue assignment)

def satisfies (assignment : Nat) : Bool :=
  formula.all (clauseValue assignment)

def satisfyingAssignments : List Nat :=
  (List.range (2 ^ 12)).filter satisfies

def occurs (literal : Lit) : Bool :=
  formula.any (fun clause => clause.any (fun item => item == literal))

def everyVariableBipolar : Bool :=
  (List.range 12).all fun varId =>
    occurs (varId, true) && occurs (varId, false)

def clauseHasThreeDistinctVariables (clause : Clause) : Bool :=
  match clause with
  | [a, b, c] => a.1 != b.1 && a.1 != c.1 && b.1 != c.1
  | _ => false

theorem formula_has_32_clauses : formula.length = 32 := by decide

theorem every_edge_occurs_at_two_vertices : everyEdgeOccursTwice = true := by decide

theorem total_vertex_charge_is_odd : totalCharge = true := by decide

theorem cnf_matches_vertex_equations :
    (List.range (2 ^ 12)).all
      (fun assignment => satisfies assignment == equationsSatisfied assignment) = true := by decide

theorem vertex_equations_have_no_model : equationAssignments = [] := by decide

theorem all_variables_appear_in_both_signs : everyVariableBipolar = true := by decide

theorem all_clauses_have_three_distinct_variables :
    formula.all clauseHasThreeDistinctVariables = true := by decide

theorem clauses_are_unique : formula.Nodup := by decide

-- Summing the eight vertex equations counts every cube edge twice, but the
-- right sides sum to one. Exhaustive kernel reduction checks the CNF itself.
theorem odd_charge_cube_formula_is_unsat : satisfyingAssignments = [] := by decide

end FlintCubeTseitin

#print axioms FlintCubeTseitin.odd_charge_cube_formula_is_unsat
#print axioms FlintCubeTseitin.every_edge_occurs_at_two_vertices
#print axioms FlintCubeTseitin.total_vertex_charge_is_odd
#print axioms FlintCubeTseitin.cnf_matches_vertex_equations
#print axioms FlintCubeTseitin.vertex_equations_have_no_model
#print axioms FlintCubeTseitin.all_variables_appear_in_both_signs
