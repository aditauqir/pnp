-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std
set_option maxRecDepth 100000

namespace FlintFormulaCount

-- x y z w a b c s t use bit positions 0 through 8.
abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def pos (v : Nat) : Lit := (v, true)
def neg (v : Nat) : Lit := (v, false)

def litValue (mask : Nat) (lit : Lit) : Bool :=
  let value := Nat.land mask (2 ^ lit.1) != 0
  if lit.2 then value else !value

def clauseValue (mask : Nat) (clause : Clause) : Bool :=
  clause.any (litValue mask)

def formula : List Clause :=
  [ [pos 0, pos 2, pos 4]
  , [pos 1, pos 5, pos 6]
  , [pos 2, neg 0, neg 1]
  , [neg 2, pos 7, pos 8]
  , [pos 3, neg 0, neg 1]
  , [neg 3, pos 0, pos 1]
  , [neg 4, pos 0, pos 1]
  , [neg 5, pos 0, pos 1]
  , [neg 6, pos 0, pos 1]
  , [neg 7, pos 0, pos 1]
  , [neg 8, pos 0, pos 1] ]

def satisfies (mask : Nat) : Bool :=
  formula.all (clauseValue mask)

def allMasks : List Nat := List.range 512
def satisfyingMasks : List Nat := allMasks.filter satisfies

theorem formula_has_188_models : satisfyingMasks.length = 188 := by decide

theorem mask_143_satisfies : satisfies 143 = true := by decide

theorem mask_143_is_in_model_list : 143 ∈ satisfyingMasks := by decide

-- The witness sets x,y,z,w,s true and a,b,c,t false.
theorem mask_143_has_requested_bits :
    litValue 143 (pos 0) && litValue 143 (pos 1) &&
    litValue 143 (pos 2) && litValue 143 (pos 3) &&
    litValue 143 (pos 7) && !litValue 143 (pos 4) &&
    !litValue 143 (pos 5) && !litValue 143 (pos 6) &&
    !litValue 143 (pos 8) = true := by decide

end FlintFormulaCount

#print axioms FlintFormulaCount.formula_has_188_models
#print axioms FlintFormulaCount.mask_143_satisfies
