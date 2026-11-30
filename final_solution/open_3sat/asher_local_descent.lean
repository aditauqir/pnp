import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir).
AGPL-3.0.

Finite check for the local-descent claim in the 2025 "P=NP Unified Torsion
Proof" preprint. The four clauses have a satisfying assignment, but at 000
every single variable flip leaves the paper's stated potential unchanged.
-/

namespace AsherLocalDescent

abbrev Assignment := Fin 3 → Bool
abbrev Literal := Fin 3 × Bool

-- The Boolean records whether a literal is positive.
def formula : List (List Literal) :=
  [ [(0, true),  (1, true),  (2, true)]
  , [(0, false), (1, true),  (2, true)]
  , [(0, true),  (1, false), (2, true)]
  , [(0, true),  (1, true),  (2, false)]
  ]

def literalSatisfied (assignment : Assignment) (literal : Literal) : Bool :=
  assignment literal.1 == literal.2

def clauseSatisfied (assignment : Assignment) (clause : List Literal) : Bool :=
  clause.any (literalSatisfied assignment)

def unsatisfiedClauses (assignment : Assignment) : List (List Literal) :=
  formula.filter (fun clause => !(clauseSatisfied assignment clause))

def unsatisfiedCount (assignment : Assignment) : Nat :=
  (unsatisfiedClauses assignment).length

def fineTerm (assignment : Assignment) : Nat :=
  -- Each unsatisfied 3-clause has all three literals false. Its weights are
  -- 1, 2, 3 in some order, so its summed fine term is always 6.
  6 * unsatisfiedCount assignment

def fineTermMinimum (assignment : Assignment) : Nat :=
  -- The earlier displayed formula uses the minimum instead of the sum. For
  -- these three distinct weights, that minimum is 1 per unsatisfied clause.
  unsatisfiedCount assignment

def scale : Nat := 3 ^ 4

-- This is B * Φ, an integer representation of Φ = U + F/B.
def scaledPotential (assignment : Assignment) : Nat :=
  scale * unsatisfiedCount assignment + fineTerm assignment

def scaledPotentialMinimum (assignment : Assignment) : Nat :=
  scale * unsatisfiedCount assignment + fineTermMinimum assignment

def allFalse : Assignment := fun _ => false
def allTrue : Assignment := fun _ => true

def flipAssignment (assignment : Assignment) (v : Fin 3) : Assignment :=
  fun index => if index = v then !(assignment index) else assignment index

theorem initial_has_one_unsatisfied_clause : unsatisfiedCount allFalse = 1 := by
  decide

theorem each_single_flip_keeps_one_unsatisfied_clause :
    ∀ v : Fin 3, unsatisfiedCount (flipAssignment allFalse v) = 1 := by
  decide

theorem initial_scaled_potential_is_87 : scaledPotential allFalse = 87 := by
  decide

theorem every_single_flip_keeps_the_potential :
    ∀ v : Fin 3,
      scaledPotential (flipAssignment allFalse v) = scaledPotential allFalse := by
  decide

theorem every_single_flip_keeps_the_minimum_variant :
    ∀ v : Fin 3,
      scaledPotentialMinimum (flipAssignment allFalse v) =
        scaledPotentialMinimum allFalse := by
  decide

theorem all_true_satisfies_the_formula : unsatisfiedCount allTrue = 0 := by
  decide

-- Multiplying a claimed decrease of at least 1/B by B would decrease B*Φ
-- by at least one. The equality above rules that out for every candidate flip.
theorem no_single_flip_has_the_claimed_decrease :
    ¬ ∀ v : Fin 3,
      scaledPotential (flipAssignment allFalse v) + 1 ≤ scaledPotential allFalse := by
  intro h
  have hZero := h 0
  have hEqual : scaledPotential (flipAssignment allFalse 0) = scaledPotential allFalse := by
    decide
  rw [hEqual] at hZero
  exact Nat.not_succ_le_self _ hZero

theorem no_single_flip_has_the_claimed_decrease_for_minimum_variant :
    ¬ ∀ v : Fin 3,
      scaledPotentialMinimum (flipAssignment allFalse v) + 1 ≤
        scaledPotentialMinimum allFalse := by
  intro h
  have hZero := h 0
  have hEqual :
      scaledPotentialMinimum (flipAssignment allFalse 0) =
        scaledPotentialMinimum allFalse := by
    decide
  rw [hEqual] at hZero
  exact Nat.not_succ_le_self _ hZero

end AsherLocalDescent

#print axioms AsherLocalDescent.no_single_flip_has_the_claimed_decrease
#print axioms AsherLocalDescent.no_single_flip_has_the_claimed_decrease_for_minimum_variant
