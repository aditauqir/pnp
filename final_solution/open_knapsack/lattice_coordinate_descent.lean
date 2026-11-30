/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

The weights [8, 3, 4] have target 7. The exact vector is (0,1,1), but
(1,0,0) is a strict local minimum against every one-coordinate integer move.
-/
import Std

namespace LatticeCoordinateTrap

def distance4 (heavy itemA itemB : Int) : Int :=
  (2 * heavy - 1) * (2 * heavy - 1) +
    (2 * itemA - 1) * (2 * itemA - 1) +
    (2 * itemB - 1) * (2 * itemB - 1) +
    16 * ((8 * heavy + 3 * itemA + 4 * itemB - 7) *
      (8 * heavy + 3 * itemA + 4 * itemB - 7))

theorem square_nonnegative (value : Int) : 0 ≤ value * value := by
  by_cases h : 0 ≤ value
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem square_ge_positive (value lower : Int) (hlower : 0 ≤ lower)
    (hbound : lower ≤ value) : lower * lower ≤ value * value :=
  Int.mul_self_le_mul_self hlower hbound

theorem square_ge_negative (value lower : Int) (hlower : 0 ≤ lower)
    (hbound : value ≤ -lower) : lower * lower ≤ value * value := by
  have hpos : lower ≤ -value := by omega
  have hsq := Int.mul_self_le_mul_self hlower hpos
  rw [Int.neg_mul_neg] at hsq
  exact hsq

theorem exact_subset_is_closest : distance4 0 1 1 = 3 := by
  decide

theorem start_is_one_flip_local_minimum :
    distance4 1 0 0 = 19 ∧
      (∀ x : Int, 19 ≤ distance4 x 0 0) ∧
      (∀ x : Int, 19 ≤ distance4 1 x 0) ∧
      (∀ x : Int, 19 ≤ distance4 1 0 x) := by
  constructor
  · decide
  constructor
  · intro x
    by_cases h : x = 1
    · subst x
      decide
    · have hcases : x ≤ 0 ∨ 2 ≤ x := by omega
      rcases hcases with hneg | hpos
      · have hres : 8 * x - 7 ≤ -7 := by omega
        have hsq := square_ge_negative (8 * x - 7) 7 (by decide) hres
        have hscaled := Int.mul_le_mul_of_nonneg_left hsq
          (by decide : 0 ≤ (16 : Int))
        have hcoord1 := square_nonnegative (2 * x - 1)
        simp [distance4]
        omega
      · have hres : 7 ≤ 8 * x - 7 := by omega
        have hsq := square_ge_positive (8 * x - 7) 7 (by decide) hres
        have hscaled := Int.mul_le_mul_of_nonneg_left hsq
          (by decide : 0 ≤ (16 : Int))
        have hcoord1 := square_nonnegative (2 * x - 1)
        simp [distance4]
        omega
  constructor
  · intro x
    by_cases hzero : x = 0
    · subst x
      decide
    · have hcases : 1 ≤ x ∨ x ≤ -1 := by omega
      rcases hcases with hpos | hneg
      · have hres : 4 ≤ 3 * x + 1 := by omega
        have hsq := square_ge_positive (3 * x + 1) 4 (by decide) hres
        have hscaled := Int.mul_le_mul_of_nonneg_left hsq
          (by decide : 0 ≤ (16 : Int))
        have hcoord := square_nonnegative (2 * x - 1)
        have hreq : 8 + 3 * x - 7 = 3 * x + 1 := by omega
        simp [distance4, hreq]
        omega
      · have hres : 3 * x + 1 ≤ -2 := by omega
        have hsq := square_ge_negative (3 * x + 1) 2 (by decide) hres
        have hscaled := Int.mul_le_mul_of_nonneg_left hsq
          (by decide : 0 ≤ (16 : Int))
        have hcoord := square_nonnegative (2 * x - 1)
        have hreq : 8 + 3 * x - 7 = 3 * x + 1 := by omega
        simp [distance4, hreq]
        omega
  · intro x
    by_cases hzero : x = 0
    · subst x
      decide
    · have hcases : 1 ≤ x ∨ x ≤ -1 := by omega
      rcases hcases with hpos | hneg
      · have hres : 5 ≤ 4 * x + 1 := by omega
        have hsq := square_ge_positive (4 * x + 1) 5 (by decide) hres
        have hscaled := Int.mul_le_mul_of_nonneg_left hsq
          (by decide : 0 ≤ (16 : Int))
        have hcoord := square_nonnegative (2 * x - 1)
        have hreq : 8 + 4 * x - 7 = 4 * x + 1 := by omega
        simp [distance4, hreq]
        omega
      · have hres : 4 * x + 1 ≤ -3 := by omega
        have hsq := square_ge_negative (4 * x + 1) 3 (by decide) hres
        have hscaled := Int.mul_le_mul_of_nonneg_left hsq
          (by decide : 0 ≤ (16 : Int))
        have hcoord := square_nonnegative (2 * x - 1)
        have hreq : 8 + 4 * x - 7 = 4 * x + 1 := by omega
        simp [distance4, hreq]
        omega

end LatticeCoordinateTrap

#print axioms LatticeCoordinateTrap.start_is_one_flip_local_minimum
#print axioms LatticeCoordinateTrap.exact_subset_is_closest
