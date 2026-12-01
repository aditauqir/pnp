-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

/-!
Finite core for a local nonlinear isolation row. The formula-picked mask is
the AND of two variables from a clause. This file checks every Boolean mask
on two bits against every pair of distinct inputs and all affine seeds. It
also checks truth-table CNF size and that conjoining rows preserves a
zero-or-one model count. There is no SAT contractor here.
-/

namespace LocalNonlinearIsolation

def xor (a b : Bool) : Bool := Bool.xor a b

def affineTwo (assignment seed : Nat) : Bool :=
  xor (Nat.testBit seed 2)
    (xor (Nat.testBit seed 0 && Nat.testBit assignment 0)
      (Nat.testBit seed 1 && Nat.testBit assignment 1))

/-- An arbitrary two-bit truth table; AND is one table in this family. -/
def localMask (table assignment : Nat) : Bool :=
  Nat.testBit table assignment

def maskedHash (table assignment seed : Nat) : Bool :=
  xor (affineTwo assignment seed) (localMask table assignment)

def pairCode (table left right seed : Nat) : Nat :=
  (if maskedHash table left seed then 2 else 0) +
    (if maskedHash table right seed then 1 else 0)

def pairCount (table left right output : Nat) : Nat :=
  ((List.range 8).filter
    (fun seed => pairCode table left right seed == output)).length

/-- Every fixed two-bit mask preserves pairwise uniform outputs. -/
theorem two_bit_local_mask_hash_is_pairwise_uniform :
    ∀ table : Fin 16, ∀ left right output : Fin 4,
      left.val ≠ right.val →
      pairCount table.val left.val right.val output.val = 2 := by
  decide

def twoRowPairCount
    (leftTable rightTable left right leftOutput rightOutput : Nat) : Nat :=
  pairCount leftTable left right leftOutput *
    pairCount rightTable left right rightOutput

/-- Independent row seeds remain uniform with row-specific fixed local masks. -/
theorem two_rows_with_row_specific_masks_are_pairwise_uniform :
    ∀ leftTable rightTable : Fin 16, ∀ left right : Fin 4,
      left.val ≠ right.val → ∀ leftOutput rightOutput : Fin 4,
        twoRowPairCount leftTable.val rightTable.val left.val right.val
          leftOutput.val rightOutput.val = 4 := by
  intro leftTable rightTable left right hDistinct leftOutput rightOutput
  have hLeft := two_bit_local_mask_hash_is_pairwise_uniform
    leftTable left right leftOutput hDistinct
  have hRight := two_bit_local_mask_hash_is_pairwise_uniform
    rightTable left right rightOutput hDistinct
  simp [twoRowPairCount, hLeft, hRight]

/-- A constant row keeps exactly the inputs with the chosen mask bit. -/
theorem constant_row_keeps_mask_value :
    ∀ table assignment : Nat, ∀ constant : Bool,
      xor constant (localMask table assignment) = false ↔
        localMask table assignment = constant := by
  intro table assignment constant
  cases constant <;> cases h : localMask table assignment <;>
    simp [xor]

def forbiddenRowCount (table width : Nat) : Nat :=
  ((List.range (2 ^ width)).filter
    (fun assignment => !(Nat.testBit table assignment))).length

theorem forbidden_row_count_bound (table width : Nat) :
    forbiddenRowCount table width ≤ 2 ^ width := by
  unfold forbiddenRowCount
  have h := List.length_filter_le
    (fun assignment => !(Nat.testBit table assignment)) (List.range (2 ^ width))
  simpa using h

def forbiddenLiteralCount (table width : Nat) : Nat :=
  width * forbiddenRowCount table width

theorem forbidden_literal_count_bound (table width : Nat) :
    forbiddenLiteralCount table width ≤ width * 2 ^ width := by
  unfold forbiddenLiteralCount
  exact Nat.mul_le_mul_left width (forbidden_row_count_bound table width)

/-- The added row selects a subset of the original satisfying assignments. -/
def models (width : Nat) (formula : Nat → Bool) : List Nat :=
  (List.range (2 ^ width)).filter formula

theorem adding_a_row_cannot_add_models (width : Nat)
    (formula row : Nat → Bool) :
    (models width (fun x => formula x && row x)).length ≤
      (models width formula).length := by
  unfold models
  have h := List.length_filter_le row ((List.range (2 ^ width)).filter formula)
  have eq : (List.range (2 ^ width)).filter (fun x => formula x && row x) =
      ((List.range (2 ^ width)).filter formula).filter row := by
    simp [List.filter_filter, Bool.and_comm]
  rw [eq]
  exact h

theorem rows_preserve_zero_or_one_promise (width : Nat)
    (formula row : Nat → Bool)
    (h : (models width formula).length ≤ 1) :
    (models width (fun x => formula x && row x)).length ≤ 1 := by
  exact Nat.le_trans (adding_a_row_cannot_add_models width formula row) h

#print axioms two_bit_local_mask_hash_is_pairwise_uniform
#print axioms two_rows_with_row_specific_masks_are_pairwise_uniform
#print axioms constant_row_keeps_mask_value
#print axioms forbidden_row_count_bound
#print axioms forbidden_literal_count_bound
#print axioms adding_a_row_cannot_add_models
#print axioms rows_preserve_zero_or_one_promise

end LocalNonlinearIsolation
