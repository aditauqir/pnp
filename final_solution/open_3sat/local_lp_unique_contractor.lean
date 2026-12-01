-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

/-!
A finite counterexample for one exact contractor candidate.

The base CNF has all eight clauses on three bits, with one clause falsified
by each assignment. A fourth variable occurs only in a tautology so the
four-variable filter does not take its small-input direct branch.

The formula is unsatisfiable. At the scaled fractional point x_i = 1/2,
each ordinary clause inequality is still feasible. The filter's q = 0
branch adds a negative two-literal clause, which is also feasible there.
This refutes the basic clause LP as a contractor for this output family.
-/

namespace LocalLpUniqueContractor

def clauseSat (falsifier assignment : Nat) : Bool :=
  (List.range 3).any fun i =>
    Nat.testBit falsifier i != Nat.testBit assignment i

def paddedBaseSat (assignment : Nat) : Bool :=
  (List.range 8).all (fun falsifier => clauseSat falsifier assignment) &&
    (Nat.testBit assignment 3 || !(Nat.testBit assignment 3))

def zeroMaskSat (left right : Fin 3) (assignment : Nat) : Bool :=
  !(Nat.testBit assignment left.val && Nat.testBit assignment right.val)

def filteredOutputSat (left right : Fin 3) (assignment : Nat) : Bool :=
  paddedBaseSat assignment && zeroMaskSat left right assignment

theorem padded_formula_is_unsat :
    ∀ assignment, assignment < 16 → paddedBaseSat assignment = false := by
  decide

theorem filtered_zero_branch_is_unsat :
    ∀ left right : Fin 3, left ≠ right →
      ∀ assignment, assignment < 16 →
        filteredOutputSat left right assignment = false := by
  decide

/-- The LP coordinates are scaled by 2, so the value 1 means one half. -/
def scaledLiteralScore (falsifier index : Nat) : Nat :=
  if Nat.testBit falsifier index then 2 - 1 else 1

def scaledBaseClauseScore (falsifier : Nat) : Nat :=
  (List.range 3).foldl
    (fun total index => total + scaledLiteralScore falsifier index) 0

theorem half_point_satisfies_every_base_lp_clause :
    ∀ falsifier, falsifier < 8 →
      scaledBaseClauseScore falsifier ≥ 2 := by
  decide

def scaledPaddingTautologyScore : Nat := 1 + (2 - 1)

theorem half_point_satisfies_padding_tautology_lp :
    scaledPaddingTautologyScore ≥ 2 := by
  decide

def scaledZeroMaskLpScore : Nat := (2 - 1) + (2 - 1)

theorem half_point_satisfies_zero_mask_lp_clause :
    scaledZeroMaskLpScore ≥ 2 := by
  decide

/-- The actual truth-table encoding has width four, since n = 4. -/
def scaledTruthTableLiteralScore (falsifier index : Nat) : Nat :=
  if Nat.testBit falsifier index then 2 - 1 else 1

def scaledTruthTableRowClauseScore (falsifier : Nat) : Nat :=
  (List.range 4).foldl
    (fun total index => total + scaledTruthTableLiteralScore falsifier index) 0

theorem half_point_satisfies_every_emitted_row_clause :
    ∀ falsifier, falsifier < 16 →
      scaledTruthTableRowClauseScore falsifier ≥ 2 := by
  decide

theorem half_point_satisfies_variable_bounds : 0 ≤ 1 ∧ 1 ≤ 2 := by
  omega

#print axioms padded_formula_is_unsat
#print axioms filtered_zero_branch_is_unsat
#print axioms half_point_satisfies_every_base_lp_clause
#print axioms half_point_satisfies_padding_tautology_lp
#print axioms half_point_satisfies_zero_mask_lp_clause
#print axioms half_point_satisfies_every_emitted_row_clause

end LocalLpUniqueContractor
