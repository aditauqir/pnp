-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

/-!
Finite core for one scoped candidate, not a SAT solver.

For a formula F with at least two active variables, choose a pair (u,v)
from its clause co-occurrences (or the first two active variables). Let
q_F(x) = x_u AND x_v. A random filter row is

  c XOR dot(a,x) XOR q_F(x) = 0.

The fixed quadratic mask makes the row nonlinear. Random c and a still make
the hash values on any two distinct assignments uniform. The proof below
checks the exact two-variable core and the gate truth tables. The general
pairwise-independence and Valiant-Vazirani claims are stated in the report;
the report keeps the polynomial contraction and derandomization duties open.
-/

namespace NonlinearFilterCore

def xor (left right : Bool) : Bool := Bool.xor left right

def quadraticMask (assignment : Nat) : Bool :=
  Nat.testBit assignment 0 && Nat.testBit assignment 1

def affinePart (assignment seed : Nat) : Bool :=
  xor (Nat.testBit seed 2)
    (xor (Nat.testBit seed 0 && Nat.testBit assignment 0)
      (Nat.testBit seed 1 && Nat.testBit assignment 1))

def maskedHash (assignment seed : Nat) : Bool :=
  xor (affinePart assignment seed) (quadraticMask assignment)

def affineTwo (constant first second : Bool) (assignment : Nat) : Bool :=
  xor constant
    (xor (first && Nat.testBit assignment 0)
      (second && Nat.testBit assignment 1))

def pairCode (left right seed : Nat) : Nat :=
  (if maskedHash left seed then 2 else 0) +
    (if maskedHash right seed then 1 else 0)

def pairCount (left right output : Fin 4) : Nat :=
  ((List.range 8).filter
    (fun seed => pairCode left.val right.val seed == output.val)).length

theorem nonlinear_mask_has_odd_truth_table_parity :
    xor (xor (quadraticMask 0) (quadraticMask 1))
      (xor (quadraticMask 2) (quadraticMask 3)) = true := by
  decide

theorem every_two_bit_affine_mask_has_even_truth_table_parity :
    ∀ constant first second : Bool,
      xor (xor (affineTwo constant first second 0)
        (affineTwo constant first second 1))
        (xor (affineTwo constant first second 2)
          (affineTwo constant first second 3)) = false := by
  decide

theorem quadratic_mask_is_not_affine_on_two_bits :
    ∀ constant first second : Bool,
      ∃ assignment, assignment < 4 ∧
        quadraticMask assignment ≠
          affineTwo constant first second assignment := by
  decide

/-- For n=2, every distinct input pair has all four output pairs twice. -/
theorem two_bit_masked_hash_is_pairwise_uniform :
    ∀ left right output : Fin 4, left.val ≠ right.val →
      pairCount left right output = 2 := by
  decide

def andGateSatisfied (left right output : Bool) : Bool :=
  (¬ left || ¬ right || output) &&
    (left || ¬ output) && (right || ¬ output)

def xorGateSatisfied (left right output : Bool) : Bool :=
  (¬ left || ¬ right || ¬ output) &&
    (left || right || ¬ output) &&
    (left || ¬ right || output) &&
    (¬ left || right || output)

theorem and_gate_encoding_is_exact :
    ∀ left right output,
      andGateSatisfied left right output = true ↔
        output = (left && right) := by
  decide

theorem xor_gate_encoding_is_exact :
    ∀ left right output,
      xorGateSatisfied left right output = true ↔
        output = xor left right := by
  decide

def quadraticFeatureVariables (n edgeCount rowCount : Nat) : Nat :=
  n + edgeCount + rowCount * n

def quadraticFeatureClauses (clauseCount edgeCount rowCount width : Nat) : Nat :=
  clauseCount + 3 * edgeCount + rowCount * (4 * width + 1)

def quadraticFeatureLiterals (literalCount edgeCount rowCount width : Nat) : Nat :=
  literalCount + 7 * edgeCount + rowCount * (12 * width + 1)

theorem feature_variables_bound (n edgeCount rowCount : Nat)
    (rows_le_width : rowCount ≤ n) :
    quadraticFeatureVariables n edgeCount rowCount ≤
      n + edgeCount + n * n := by
  have product_bound := Nat.mul_le_mul_right n rows_le_width
  simpa [quadraticFeatureVariables] using
    Nat.add_le_add_left product_bound (n + edgeCount)

theorem feature_clause_bound (clauseCount edgeCount rowCount width : Nat)
    (rows_le_width : rowCount ≤ width) :
    quadraticFeatureClauses clauseCount edgeCount rowCount width ≤
      clauseCount + 3 * edgeCount + 4 * (width * width) + width := by
  have product_bound := Nat.mul_le_mul_right (4 * width + 1) rows_le_width
  have expanded : width * (4 * width + 1) =
      4 * (width * width) + width := by
    calc
      width * (4 * width + 1) = width * (4 * width) + width := by
        rw [Nat.mul_add, Nat.mul_one]
      _ = 4 * (width * width) + width := by
        simp [Nat.mul_assoc, Nat.mul_comm]
  calc
    quadraticFeatureClauses clauseCount edgeCount rowCount width ≤
        clauseCount + 3 * edgeCount + width * (4 * width + 1) := by
      dsimp [quadraticFeatureClauses]
      omega
    _ = clauseCount + 3 * edgeCount + 4 * (width * width) + width := by
      simp [expanded, Nat.add_assoc]

theorem feature_literal_bound (literalCount edgeCount rowCount width : Nat)
    (rows_le_width : rowCount ≤ width) :
    quadraticFeatureLiterals literalCount edgeCount rowCount width ≤
      literalCount + 7 * edgeCount + 12 * (width * width) + width := by
  have product_bound := Nat.mul_le_mul_right (12 * width + 1) rows_le_width
  have expanded : width * (12 * width + 1) =
      12 * (width * width) + width := by
    calc
      width * (12 * width + 1) = width * (12 * width) + width := by
        rw [Nat.mul_add, Nat.mul_one]
      _ = 12 * (width * width) + width := by
        simp [Nat.mul_assoc, Nat.mul_comm]
  calc
    quadraticFeatureLiterals literalCount edgeCount rowCount width ≤
        literalCount + 7 * edgeCount + width * (12 * width + 1) := by
      dsimp [quadraticFeatureLiterals]
      omega
    _ = literalCount + 7 * edgeCount + 12 * (width * width) + width := by
      simp [expanded, Nat.add_assoc]

#print axioms two_bit_masked_hash_is_pairwise_uniform
#print axioms and_gate_encoding_is_exact
#print axioms xor_gate_encoding_is_exact

end NonlinearFilterCore
