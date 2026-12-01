-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RhLiftCharge

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Equation := List Nat × Bool

def bitAt (mask varId : Nat) : Bool :=
  Nat.land mask (2 ^ varId) != 0

def parityAt (mask : Nat) (variables : List Nat) : Bool :=
  variables.foldl (fun parity varId => parity != bitAt mask varId) false

-- k-sheet permutation covers of K4.  Base edges are (0,1),(0,2),(0,3),(1,2),(1,3),(2,3);
-- edge 0 carries the k-cycle i -> i+1 (all other edges identity), so the cover is connected.
-- The single odd base charge at vertex 0 is copied to every sheet.
-- Total charge parity is k mod 2, so the lifted parity system is solvable exactly for even k.

def lift3Equations : List Equation :=
  [ ([0, 3, 6], true)
  , ([1, 4, 7], true)
  , ([2, 5, 8], true)
  , ([2, 9, 12], false)
  , ([0, 10, 13], false)
  , ([1, 11, 14], false)
  , ([3, 9, 15], false)
  , ([4, 10, 16], false)
  , ([5, 11, 17], false)
  , ([6, 12, 15], false)
  , ([7, 13, 16], false)
  , ([8, 14, 17], false)
  ]

def lift4Equations : List Equation :=
  [ ([0, 4, 8], true)
  , ([1, 5, 9], true)
  , ([2, 6, 10], true)
  , ([3, 7, 11], true)
  , ([3, 12, 16], false)
  , ([0, 13, 17], false)
  , ([1, 14, 18], false)
  , ([2, 15, 19], false)
  , ([4, 12, 20], false)
  , ([5, 13, 21], false)
  , ([6, 14, 22], false)
  , ([7, 15, 23], false)
  , ([8, 16, 20], false)
  , ([9, 17, 21], false)
  , ([10, 18, 22], false)
  , ([11, 19, 23], false)
  ]

-- Each lifted 3-variable parity equation is encoded by the four 3-clauses that exclude
-- the three-bit assignments of the wrong parity.
def localParity (mask : Nat) : Bool :=
  (bitAt mask 0 != bitAt mask 1) != bitAt mask 2

def clauseFor : List Nat → Nat → Clause
  | [], _ => []
  | varId :: rest, localMask =>
      (varId, !(bitAt localMask 0)) :: clauseFor rest (localMask / 2)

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

theorem lift3_has_48_clauses : (cnf lift3Equations).length = 48 := by decide
theorem lift4_has_64_clauses : (cnf lift4Equations).length = 64 := by decide
theorem lift3_edges_occur_twice : everyEdgeOccursTwice lift3Equations 18 = true := by decide
theorem lift4_edges_occur_twice : everyEdgeOccursTwice lift4Equations 24 = true := by decide
theorem lift3_charge_is_odd : totalChargeIsOdd lift3Equations = true := by decide
theorem lift4_charge_is_even : totalChargeIsOdd lift4Equations = false := by decide

-- The CNF encoding is parity-faithful on every assignment of the 18 lifted edge bits.
theorem lift3_cnf_matches_parity_system :
    (List.range (2 ^ 18)).all
      (fun assignment =>
        cnfSatisfied lift3Equations assignment ==
          equationsSatisfied lift3Equations assignment) = true := by
  native_decide

-- Three-sheet lift: every edge occurs twice, total charge is odd, so UNSAT.
theorem lift3_system_is_unsat :
    (List.range (2 ^ 18)).all
      (fun assignment => !(equationsSatisfied lift3Equations assignment)) = true := by
  native_decide

-- Four-sheet lift: mask 20570 satisfies the lifted parity equations and the CNF.
theorem lift4_model_satisfies_parities :
    equationsSatisfied lift4Equations 20570 = true := by decide

theorem lift4_model_satisfies_cnf :
    cnfSatisfied lift4Equations 20570 = true := by decide

end RhLiftCharge

#print axioms RhLiftCharge.lift3_system_is_unsat
#print axioms RhLiftCharge.lift4_model_satisfies_cnf
