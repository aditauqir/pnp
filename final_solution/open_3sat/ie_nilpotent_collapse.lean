-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

namespace IEConflict

class CommutativeMul (R : Type) extends Mul R where
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a

theorem product_of_idempotents_is_idempotent
    {R : Type} [CommutativeMul R] (a b : R)
    (ha : a * a = a) (hb : b * b = b) :
    (a * b) * (a * b) = a * b := by
  calc
    (a * b) * (a * b) = a * (b * (a * b)) := CommutativeMul.mul_assoc a b (a * b)
    _ = a * ((b * a) * b) := by
      congr 1
      exact (CommutativeMul.mul_assoc b a b).symm
    _ = a * ((a * b) * b) := by rw [CommutativeMul.mul_comm b a]
    _ = a * (a * (b * b)) := by rw [CommutativeMul.mul_assoc a b b]
    _ = (a * a) * (b * b) := (CommutativeMul.mul_assoc a a (b * b)).symm
    _ = a * b := by rw [ha, hb]

theorem nilpotent_product_is_zero
    {R : Type} [CommutativeMul R] (a b e zero : R)
    (ha : a * a = a) (hb : b * b = b) (hab : a * b = e)
    (hnil : e * e = zero) : e = zero := by
  have he_idem : e * e = e := by
    calc
      e * e = (a * b) * (a * b) := by rw [hab]
      _ = a * b := product_of_idempotents_is_idempotent a b ha hb
      _ = e := hab
  exact he_idem.symm.trans hnil

#print axioms nilpotent_product_is_zero

end IEConflict
