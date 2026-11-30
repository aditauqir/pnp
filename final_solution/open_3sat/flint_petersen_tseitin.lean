-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FlintPetersenTseitin

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def bitAt (mask varId : Nat) : Bool :=
  Nat.land mask (2 ^ varId) != 0

def parityAt (mask : Nat) (variables : List Nat) : Bool :=
  variables.foldl (fun parity varId => parity != bitAt mask varId) false

-- Petersen edges: outer cycle, spokes, then inner star.
-- Vertex 0 has odd charge; every other vertex has even charge.
def equations : List (List Nat × Bool) :=
  [ ([0, 4, 5], true)
  , ([0, 1, 6], false)
  , ([1, 2, 7], false)
  , ([2, 3, 8], false)
  , ([3, 4, 9], false)
  , ([5, 10, 14], false)
  , ([6, 12, 13], false)
  , ([7, 10, 11], false)
  , ([8, 13, 14], false)
  , ([9, 11, 12], false) ]

def localParity (mask : Nat) : Bool :=
  (bitAt mask 0 != bitAt mask 1) != bitAt mask 2

-- A clause is false on exactly the local assignment used to construct it.
def clauseFor : List Nat → Nat → Clause
  | [], _ => []
  | varId :: rest, localMask =>
      (varId, !(bitAt localMask 0)) :: clauseFor rest (localMask / 2)

def equationClauses (equation : List Nat × Bool) : List Clause :=
  (List.range 8).filterMap fun localMask =>
    if localParity localMask != equation.2 then
      some (clauseFor equation.1 localMask)
    else none

def formula : List Clause := equations.flatMap equationClauses

def literalValue (assignment : Nat) (literal : Lit) : Bool :=
  let value := bitAt assignment literal.1
  if literal.2 then value else !value

def clauseValue (assignment : Nat) (clause : Clause) : Bool :=
  clause.any (literalValue assignment)

def satisfies (assignment : Nat) : Bool :=
  formula.all (clauseValue assignment)

def satisfyingAssignments : List Nat :=
  (List.range (2 ^ 15)).filter satisfies

def occurs (literal : Lit) : Bool :=
  formula.any (fun clause => clause.any (fun item => item == literal))

def everyVariableBipolar : Bool :=
  (List.range 15).all fun varId =>
    occurs (varId, true) && occurs (varId, false)

def clauseHasThreeDistinctVariables (clause : Clause) : Bool :=
  match clause with
  | [a, b, c] => a.1 != b.1 && a.1 != c.1 && b.1 != c.1
  | _ => false

theorem formula_has_40_clauses : formula.length = 40 := by decide

theorem all_variables_appear_in_both_signs : everyVariableBipolar = true := by decide

theorem all_clauses_have_three_distinct_variables :
    formula.all clauseHasThreeDistinctVariables = true := by decide

theorem clauses_are_unique : formula.Nodup := by decide

theorem odd_charge_petersen_formula_is_unsat : satisfyingAssignments = [] := by decide

end FlintPetersenTseitin

#print axioms FlintPetersenTseitin.odd_charge_petersen_formula_is_unsat
#print axioms FlintPetersenTseitin.all_variables_appear_in_both_signs
