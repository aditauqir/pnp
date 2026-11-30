-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RhCoverLift

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Equation := List Nat × Bool

def bitAt (mask varId : Nat) : Bool :=
  Nat.land mask (2 ^ varId) != 0

def parityAt (mask : Nat) (variables : List Nat) : Bool :=
  variables.foldl (fun parity varId => parity != bitAt mask varId) false

-- The base graph is K4. Each edge variable is listed at its two endpoints.
-- One vertex has odd charge, so summing all four equations gives 0 = 1.
def baseEquations : List Equation :=
  [ ([0, 1, 2], true)
  , ([0, 3, 4], false)
  , ([1, 3, 5], false)
  , ([2, 4, 5], false) ]

-- Connected two-sheet cover of K4, switching sheets on edge (0,1).
-- The charge at base vertex 0 is copied to both lifts of that vertex.
def liftedEquations : List Equation :=
  [ ([0, 2, 4], true)
  , ([1, 3, 5], true)
  , ([1, 6, 8], false)
  , ([0, 7, 9], false)
  , ([2, 6, 10], false)
  , ([3, 7, 11], false)
  , ([4, 8, 10], false)
  , ([5, 9, 11], false) ]

def localParity (mask : Nat) : Bool :=
  (bitAt mask 0 != bitAt mask 1) != bitAt mask 2

-- This clause is false on exactly the supplied three-bit assignment.
def clauseFor : List Nat → Nat → Clause
  | [], _ => []
  | varId :: rest, localMask =>
      (varId, !(bitAt localMask 0)) :: clauseFor rest (localMask / 2)

-- Encode each odd/even three-variable parity constraint by four clauses.
def equationClauses (equation : Equation) : List Clause :=
  (List.range 8).filterMap fun localMask =>
    if localParity localMask != equation.2 then
      some (clauseFor equation.1 localMask)
    else none

def cnf (equations : List Equation) : List Clause :=
  equations.flatMap equationClauses

def equationSatisfied (assignment : Nat) (equation : Equation) : Bool :=
  parityAt assignment equation.1 == equation.2

def equationsSatisfied (equations : List Equation) (assignment : Nat) : Bool :=
  equations.all (equationSatisfied assignment)

def literalValue (assignment : Nat) (literal : Lit) : Bool :=
  let value := bitAt assignment literal.1
  if literal.2 then value else !value

def clauseValue (assignment : Nat) (clause : Clause) : Bool :=
  clause.any (literalValue assignment)

def cnfSatisfied (equations : List Equation) (assignment : Nat) : Bool :=
  (cnf equations).all (clauseValue assignment)

def incidenceCount (equations : List Equation) (edgeId : Nat) : Nat :=
  equations.foldl
    (fun count equation => count + (equation.1.filter fun item => item == edgeId).length) 0

def everyEdgeOccursTwice (equations : List Equation) (edgeCount : Nat) : Bool :=
  (List.range edgeCount).all fun edgeId => incidenceCount equations edgeId == 2

def totalChargeIsOdd (equations : List Equation) : Bool :=
  equations.foldl (fun parity equation => parity != equation.2) false

theorem base_has_16_clauses : (cnf baseEquations).length = 16 := by decide
theorem lift_has_32_clauses : (cnf liftedEquations).length = 32 := by decide

theorem base_edges_occur_twice : everyEdgeOccursTwice baseEquations 6 = true := by decide
theorem lifted_edges_occur_twice : everyEdgeOccursTwice liftedEquations 12 = true := by decide
theorem base_charge_is_odd : totalChargeIsOdd baseEquations = true := by decide
theorem lifted_charge_is_even : totalChargeIsOdd liftedEquations = false := by decide

theorem base_cnf_matches_parity_system :
    (List.range (2 ^ 6)).all
      (fun assignment =>
        cnfSatisfied baseEquations assignment ==
          equationsSatisfied baseEquations assignment) = true := by decide

theorem lifted_cnf_matches_parity_system :
    (List.range (2 ^ 12)).all
      (fun assignment =>
        cnfSatisfied liftedEquations assignment ==
          equationsSatisfied liftedEquations assignment) = true := by decide

theorem base_system_is_unsat :
    (List.range (2 ^ 6)).all (fun assignment =>
      !(equationsSatisfied baseEquations assignment)) = true := by decide

-- Bits 1, 2 and 6 are set: this gives a model of the lifted system and CNF.
theorem lifted_model_satisfies_parities :
    equationsSatisfied liftedEquations 70 = true := by decide

theorem lifted_model_satisfies_cnf :
    cnfSatisfied liftedEquations 70 = true := by decide

end RhCoverLift

#print axioms RhCoverLift.base_system_is_unsat
#print axioms RhCoverLift.lifted_model_satisfies_cnf
