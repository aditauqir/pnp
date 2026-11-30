import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/

/-!
Copyright (C) 2026 Adi (Noor Tauqir).
AGPL-3.0.

This checks a small limit of local search by counting unsatisfied clauses.
The formula has a satisfying assignment, but every assignment within two
variable flips of `trap` still leaves at least one clause false.
-/

namespace BoundedFlipLocalSearch

-- An assignment is its four low-order bits. Bit i is variable xi.
abbrev Assignment := Fin 16
abbrev Literal := Fin 4 × Bool

-- The Bool in a literal is true for a positive literal.
def formula : List (List Literal) :=
  [ [(0, false), (2, true),  (3, true)]
  , [(0, true),  (2, true),  (3, true)]
  , [(0, false), (2, false), (3, true)]
  , [(0, true),  (2, false), (3, true)]
  , [(0, true),  (1, true),  (2, true)]
  , [(0, false), (1, false), (2, true)]
  , [(0, true),  (1, false), (3, false)]
  ]

def literalSatisfied (assignment : Assignment) (literal : Literal) : Bool :=
  Nat.testBit assignment.val literal.1.val == literal.2

def clauseSatisfied (assignment : Assignment) (clause : List Literal) : Bool :=
  clause.any (literalSatisfied assignment)

def unsatisfiedCount (assignment : Assignment) : Nat :=
  (formula.filter (fun clause => !(clauseSatisfied assignment clause))).length

def validClause (clause : List Literal) : Bool :=
  decide (clause.length = 3 ∧ (clause.map Prod.fst).Nodup)

def trap : Assignment := 2
def plateauStep : Assignment := 6
def allTrue : Assignment := 15

def hammingDistance (left right : Assignment) : Nat :=
  (if Nat.testBit left.val 0 = Nat.testBit right.val 0 then 0 else 1) +
  (if Nat.testBit left.val 1 = Nat.testBit right.val 1 then 0 else 1) +
  (if Nat.testBit left.val 2 = Nat.testBit right.val 2 then 0 else 1) +
  (if Nat.testBit left.val 3 = Nat.testBit right.val 3 then 0 else 1)

theorem trap_has_one_unsatisfied_clause : unsatisfiedCount trap = 1 := by
  decide

theorem every_clause_has_three_distinct_variables :
    formula.all validClause = true := by
  decide

theorem every_assignment_within_two_flips_stays_unsatisfied :
    ∀ assignment : Assignment,
      hammingDistance trap assignment ≤ 2 → 1 ≤ unsatisfiedCount assignment := by
  decide

theorem all_true_satisfies_formula : unsatisfiedCount allTrue = 0 := by
  decide

theorem satisfying_assignment_is_three_flips_away :
    hammingDistance trap allTrue = 3 := by
  decide

theorem a_flat_step_can_leave_the_trap :
    hammingDistance trap plateauStep = 1 ∧
    unsatisfiedCount plateauStep = 1 ∧
    hammingDistance plateauStep allTrue = 2 ∧
    unsatisfiedCount allTrue = 0 := by
  decide

end BoundedFlipLocalSearch

#print axioms BoundedFlipLocalSearch.every_assignment_within_two_flips_stays_unsatisfied
