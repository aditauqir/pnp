-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

/-!
Finite check of the local-marginal LP on a three-edge odd cycle.

Each edge gets a distribution on its two satisfying assignments. The
distributions agree on every shared one-variable marginal, but the whole
formula has no assignment. A global cycle inequality separates this point.
This rejects this local LP model; it is not a SAT lower bound.
-/

namespace OddCycleLocalMarginals

def xorOnePair (left right : Bool) : Bool :=
  (left || right) && (!left || !right)

def bit (assignment coordinate : Nat) : Bool :=
  Nat.testBit assignment coordinate

theorem xorOnePair_iff_unequal (left right : Bool) :
    xorOnePair left right = true ↔ left != right := by
  cases left <;> cases right <;> decide

def triangleFormula (assignment : Nat) : Bool :=
  xorOnePair (bit assignment 0) (bit assignment 1) &&
  xorOnePair (bit assignment 1) (bit assignment 2) &&
  xorOnePair (bit assignment 2) (bit assignment 0)

theorem odd_cycle_has_no_boolean_model :
    ∀ assignment, assignment < 8 → triangleFormula assignment = false := by
  decide

/-- Each edge constraint stores unit mass on its two satisfying patterns. -/
def localSupport : List Nat := [1, 2]

def pairConstraint (assignment : Nat) : Bool :=
  xorOnePair (bit assignment 0) (bit assignment 1)

theorem every_local_support_pattern_satisfies_edge :
    ∀ assignment, assignment ∈ localSupport →
      pairConstraint assignment = true := by
  decide

def trueMarginalMass (coordinate : Nat) : Nat :=
  (localSupport.filter fun assignment => bit assignment coordinate).length

def falseMarginalMass (coordinate : Nat) : Nat :=
  (localSupport.filter fun assignment => !bit assignment coordinate).length

theorem each_endpoint_has_half_mass :
    ∀ coordinate, coordinate < 2 →
      trueMarginalMass coordinate = 1 ∧
      falseMarginalMass coordinate = 1 := by
  decide

/-- All three edge constraints use this same local distribution. -/
def edgeSupport (_edge : Fin 3) : List Nat := localSupport

theorem each_edge_uses_a_satisfying_local_distribution :
    ∀ edge : Fin 3, edgeSupport edge = [1, 2] ∧
      (edgeSupport edge).length = 2 := by
  decide

theorem shared_vertex_marginals_agree :
    trueMarginalMass 0 = trueMarginalMass 1 ∧
    falseMarginalMass 0 = falseMarginalMass 1 := by
  decide

def triangleDisagreementCount (assignment : Nat) : Nat :=
  (if bit assignment 0 != bit assignment 1 then 1 else 0) +
  (if bit assignment 1 != bit assignment 2 then 1 else 0) +
  (if bit assignment 2 != bit assignment 0 then 1 else 0)

theorem every_global_assignment_has_at_most_two_disagreements :
    ∀ assignment, assignment < 8 →
      triangleDisagreementCount assignment ≤ 2 := by
  decide

def localDisagreementMass : Nat :=
  (localSupport.filter pairConstraint).length

theorem each_local_edge_has_unit_disagreement_mass :
    localDisagreementMass = 2 := by
  decide

def localCycleCutLeft : Nat :=
  localDisagreementMass + localDisagreementMass + localDisagreementMass

/-- The local marginals violate the valid scaled global cycle inequality. -/
theorem local_marginals_break_the_global_cycle_cut :
    ¬ (localCycleCutLeft ≤ 4) := by
  decide

#print axioms odd_cycle_has_no_boolean_model
#print axioms xorOnePair_iff_unequal
#print axioms every_local_support_pattern_satisfies_edge
#print axioms each_endpoint_has_half_mass
#print axioms each_edge_uses_a_satisfying_local_distribution
#print axioms shared_vertex_marginals_agree
#print axioms every_global_assignment_has_at_most_two_disagreements
#print axioms each_local_edge_has_unit_disagreement_mass
#print axioms local_marginals_break_the_global_cycle_cut

end OddCycleLocalMarginals
