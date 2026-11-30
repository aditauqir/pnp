-- Copyright (C) 2026 Adi (Noor Tauqir).
-- SPDX-License-Identifier: AGPL-3.0-only

import Std

namespace LatticeSubsetSum

def baseDistance (coefficients : List Int) : Int :=
  (coefficients.map fun z => (2 * z - 1) * (2 * z - 1)).sum

def weightedSum : List Nat → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | weight :: weights, coefficient :: coefficients =>
      Int.ofNat weight * coefficient + weightedSum weights coefficients

def cvpDistance4 (weights : List Nat) (target : Nat) (coefficients : List Int) : Int :=
  baseDistance coefficients +
    16 * ((weightedSum weights coefficients - Int.ofNat target) *
      (weightedSum weights coefficients - Int.ofNat target))

def binaryCoefficient (z : Int) : Prop := z = 0 ∨ z = 1

def allBinary : List Int → Prop
  | [] => True
  | coefficient :: coefficients =>
      binaryCoefficient coefficient ∧ allBinary coefficients

theorem cast_add_one (count : Nat) :
    Int.ofNat (count + 1) = 1 + Int.ofNat count := by
  calc
    Int.ofNat (count + 1) = Int.ofNat (1 + count) := by
      congr 1
      exact Nat.add_comm _ _
    _ = 1 + Int.ofNat count :=
      (Int.ofNat_add_ofNat 1 count).symm

theorem integer_square_nonnegative (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem nonzero_integer_square_ge_one (z : Int) (hzero : z ≠ 0) :
    1 ≤ z * z := by
  have h : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases h with h | h
  · have hpos : 1 ≤ -z := by omega
    have hsq := Int.mul_self_le_mul_self (by decide : 0 ≤ (1 : Int)) hpos
    rw [Int.neg_mul_neg] at hsq
    exact hsq
  · exact Int.mul_self_le_mul_self (by decide : 0 ≤ (1 : Int)) h

theorem half_integer_square_ge_one (z : Int) :
    1 ≤ (2 * z - 1) * (2 * z - 1) := by
  let y := 2 * z - 1
  have hy : y ≤ -1 ∨ 1 ≤ y := by dsimp [y]; omega
  rcases hy with h | h
  · have hpos : 1 ≤ -y := by omega
    have hsq := Int.mul_self_le_mul_self (by decide : 0 ≤ (1 : Int)) hpos
    have hneg : (-y) * (-y) = y * y := Int.neg_mul_neg y y
    rw [hneg] at hsq
    simpa [y] using hsq
  · have hsq := Int.mul_self_le_mul_self (by decide : 0 ≤ (1 : Int)) h
    simpa [y] using hsq

theorem nonbinary_half_integer_square_ge_nine (z : Int)
    (hzero : z ≠ 0) (hone : z ≠ 1) :
    9 ≤ (2 * z - 1) * (2 * z - 1) := by
  let y := 2 * z - 1
  have hy : y ≤ -3 ∨ 3 ≤ y := by dsimp [y]; omega
  rcases hy with h | h
  · have hpos : 3 ≤ -y := by omega
    have hsq := Int.mul_self_le_mul_self (by decide : 0 ≤ (3 : Int)) hpos
    have hneg : (-y) * (-y) = y * y := Int.neg_mul_neg y y
    rw [hneg] at hsq
    simpa [y] using hsq
  · have hsq := Int.mul_self_le_mul_self (by decide : 0 ≤ (3 : Int)) h
    simpa [y] using hsq

theorem baseDistance_ge_length (coefficients : List Int) :
    Int.ofNat coefficients.length ≤ baseDistance coefficients := by
  induction coefficients with
  | nil => simp [baseDistance]
  | cons z rest ih =>
      have hz := half_integer_square_ge_one z
      change Int.ofNat (rest.length + 1) ≤
        (2 * z - 1) * (2 * z - 1) + baseDistance rest
      calc
        Int.ofNat (rest.length + 1) = 1 + Int.ofNat rest.length :=
          cast_add_one rest.length
        _ ≤ (2 * z - 1) * (2 * z - 1) + baseDistance rest := by
          exact Int.add_le_add hz ih

theorem baseDistance_eq_length_of_binary (coefficients : List Int)
    (hbinary : allBinary coefficients) :
    baseDistance coefficients = Int.ofNat coefficients.length := by
  induction coefficients with
  | nil => simp [baseDistance]
  | cons z rest ih =>
      simp only [allBinary] at hbinary
      rcases hbinary with ⟨hz, hrest⟩
      have hterm : (2 * z - 1) * (2 * z - 1) = 1 := by
        rcases hz with hz | hz <;> simp [hz]
      have htail := ih hrest
      change (2 * z - 1) * (2 * z - 1) + baseDistance rest =
        Int.ofNat (rest.length + 1)
      rw [hterm, htail, cast_add_one]

theorem baseDistance_ge_length_plus_eight_of_not_binary
    (coefficients : List Int)
    (hnot : ¬ allBinary coefficients) :
    Int.ofNat coefficients.length + 8 ≤ baseDistance coefficients := by
  induction coefficients with
  | nil => simp [allBinary] at hnot
  | cons z rest ih =>
      simp only [allBinary] at hnot
      by_cases hz : binaryCoefficient z
      · have hrest : ¬ allBinary rest := by
          intro hrest
          exact hnot ⟨hz, hrest⟩
        have htail := ih hrest
        have hterm := half_integer_square_ge_one z
        change Int.ofNat (rest.length + 1) + 8 ≤
          (2 * z - 1) * (2 * z - 1) + baseDistance rest
        rw [cast_add_one]
        omega
      · have hterm := nonbinary_half_integer_square_ge_nine z
          (by intro h; exact hz (Or.inl h))
          (by intro h; exact hz (Or.inr h))
        have htail := baseDistance_ge_length rest
        change Int.ofNat (rest.length + 1) + 8 ≤
          (2 * z - 1) * (2 * z - 1) + baseDistance rest
        rw [cast_add_one]
        omega

theorem cvp_threshold_iff_binary_exact
    (weights : List Nat) (target : Nat) (coefficients : List Int)
    (_hlen : coefficients.length = weights.length) :
    cvpDistance4 weights target coefficients ≤ Int.ofNat coefficients.length ↔
      allBinary coefficients ∧
        weightedSum weights coefficients = Int.ofNat target := by
  constructor
  · intro hdist
    have hbase := baseDistance_ge_length coefficients
    have hresnonneg := integer_square_nonnegative
      (weightedSum weights coefficients - Int.ofNat target)
    by_cases hbinary : allBinary coefficients
    · by_cases hsum : weightedSum weights coefficients = Int.ofNat target
      · exact ⟨hbinary, hsum⟩
      ·
        have hres : weightedSum weights coefficients - Int.ofNat target ≠ 0 := by omega
        have hsq := nonzero_integer_square_ge_one
          (weightedSum weights coefficients - Int.ofNat target) hres
        have hscaled : 16 ≤ 16 *
            ((weightedSum weights coefficients - Int.ofNat target) *
              (weightedSum weights coefficients - Int.ofNat target)) := by
          have hmul := Int.mul_le_mul_of_nonneg_left hsq (by decide : 0 ≤ (16 : Int))
          simpa using hmul
        have hbound : Int.ofNat coefficients.length + 16 ≤
            cvpDistance4 weights target coefficients := by
          exact Int.add_le_add hbase hscaled
        dsimp [cvpDistance4] at hbound hdist
        omega
    · have hlarge := baseDistance_ge_length_plus_eight_of_not_binary
        coefficients hbinary
      have hextra := Int.mul_nonneg (by decide : 0 ≤ (16 : Int)) hresnonneg
      have hbound := Int.add_le_add hlarge hextra
      dsimp [cvpDistance4] at hbound hdist
      exact False.elim (by omega)
  · intro h
    rcases h with ⟨hbinary, hsum⟩
    have hbase := baseDistance_eq_length_of_binary coefficients hbinary
    dsimp [cvpDistance4]
    simp [hbase, hsum]

def subsetSumYes (weights : List Nat) (target : Nat) : Prop :=
  ∃ coefficients, coefficients.length = weights.length ∧
    allBinary coefficients ∧
      weightedSum weights coefficients = Int.ofNat target

def cvpThresholdYes (weights : List Nat) (target : Nat) : Prop :=
  ∃ coefficients, coefficients.length = weights.length ∧
    cvpDistance4 weights target coefficients ≤ Int.ofNat coefficients.length

theorem cvp_threshold_iff_subset_sum (weights : List Nat) (target : Nat) :
    cvpThresholdYes weights target ↔ subsetSumYes weights target := by
  constructor
  · intro h
    rcases h with ⟨coefficients, hlen, hdist⟩
    have hexact :=
      (cvp_threshold_iff_binary_exact weights target coefficients hlen).mp hdist
    exact ⟨coefficients, hlen, hexact.1, hexact.2⟩
  · intro h
    rcases h with ⟨coefficients, hlen, hbinary, hsum⟩
    have hclose :=
      (cvp_threshold_iff_binary_exact weights target coefficients hlen).mpr
        ⟨hbinary, hsum⟩
    exact ⟨coefficients, hlen, hclose⟩

end LatticeSubsetSum

#print axioms LatticeSubsetSum.half_integer_square_ge_one
#print axioms LatticeSubsetSum.nonbinary_half_integer_square_ge_nine
#print axioms LatticeSubsetSum.baseDistance_ge_length
#print axioms LatticeSubsetSum.cvp_threshold_iff_binary_exact
#print axioms LatticeSubsetSum.cvp_threshold_iff_subset_sum
