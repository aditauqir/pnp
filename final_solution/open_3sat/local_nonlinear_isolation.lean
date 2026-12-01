-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

/-!
Finite core for a local nonlinear isolation row. The general construction
uses a formula-picked pair of variables and a random local affine row. The
pair's AND is a fixed nonlinear mask. This file checks every Boolean mask on
two bits, not only AND, against every pair of distinct two-bit inputs. It also
checks the worst-case truth-table CNF size. There is no SAT contractor here.
-/

namespace LocalNonlinearIsolation

def xor (a b : Bool) : Bool := Bool.xor a b

def affineTwo (assignment seed : Nat) : Bool :=
  xor (Nat.testBit seed 2)
    (xor (Nat.testBit seed 0 && Nat.testBit assignment 0)
      (Nat.testBit seed 1 && Nat.testBit assignment 1))

/-- A four-entry truth table, represented by its four bits. -/
def truthTableMask (table assignment : Nat) : Bool :=
  Nat.testBit table assignment

def maskedHash (table assignment seed : Nat) : Bool :=
  xor (affineTwo assignment seed) (truthTableMask table assignment)

def pairCode (table left right seed : Nat) : Nat :=
  (if maskedHash table left seed then 2 else 0) +
    (if maskedHash table right seed then 1 else 0)

def pairCount (table left right output : Nat) : Nat :=
  ((List.range 8).filter
    (fun seed => pairCode table left right seed == output)).length

/-- Every fixed two-bit mask preserves exact pairwise uniformity. -/
theorem two_bit_local_nonlinear_hash_is_pairwise_uniform :
    ∀ table : Fin 16, ∀ left right output : Fin 4,
      left.val ≠ right.val →
      pairCount table.val left.val right.val output.val = 2 := by
  decide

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

#print axioms two_bit_local_nonlinear_hash_is_pairwise_uniform
#print axioms forbidden_row_count_bound
#print axioms forbidden_literal_count_bound

end LocalNonlinearIsolation
