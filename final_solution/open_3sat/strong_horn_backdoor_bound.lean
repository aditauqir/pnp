import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

The Rust prepass branches on at most three choices per added core variable,
then tries every core assignment. With a core cap of floor(log2 m), these
finite counts are polynomial in the input measure m. This file checks the
count bounds, not the Rust implementation or unrestricted 3-SAT.
-/

def hornSearchNodes : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + 3 * hornSearchNodes k

theorem hornSearchNodes_le_four_pow (k : Nat) : hornSearchNodes k ≤ 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      calc
        hornSearchNodes (k + 1) = 1 + 3 * hornSearchNodes k := rfl
        _ ≤ 1 + 3 * 4 ^ k := Nat.add_le_add_left (Nat.mul_le_mul_left 3 ih) 1
        _ ≤ 4 ^ (k + 1) := by
          rw [Nat.pow_succ]
          have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
          omega

theorem four_pow_log2_le_square (m : Nat) (hm : m ≠ 0) :
    4 ^ Nat.log2 m ≤ m ^ 2 := by
  have hfour : 4 ^ Nat.log2 m = (2 ^ Nat.log2 m) ^ 2 := by
    calc
      4 ^ Nat.log2 m = (2 ^ 2) ^ Nat.log2 m := rfl
      _ = 2 ^ (2 * Nat.log2 m) := by rw [← Nat.pow_mul]
      _ = 2 ^ (Nat.log2 m + Nat.log2 m) := by congr 1 <;> omega
      _ = 2 ^ Nat.log2 m * 2 ^ Nat.log2 m := by rw [Nat.pow_add]
      _ = (2 ^ Nat.log2 m) ^ 2 := by rw [Nat.pow_succ]; simp
  rw [hfour]
  exact Nat.pow_le_pow_left (Nat.log2_self_le hm) 2

theorem two_pow_log2_le (m : Nat) (hm : m ≠ 0) : 2 ^ Nat.log2 m ≤ m :=
  Nat.log2_self_le hm

theorem capped_horn_search_polynomial (m : Nat) (hm : m ≠ 0) :
    hornSearchNodes (Nat.log2 m) ≤ m ^ 2 := by
  calc
    hornSearchNodes (Nat.log2 m) ≤ 4 ^ Nat.log2 m :=
      hornSearchNodes_le_four_pow (Nat.log2 m)
    _ ≤ m ^ 2 := four_pow_log2_le_square m hm

theorem capped_assignments_polynomial (m : Nat) (hm : m ≠ 0) :
    2 ^ Nat.log2 m ≤ m :=
  two_pow_log2_le m hm

#print axioms hornSearchNodes_le_four_pow
#print axioms four_pow_log2_le_square
#print axioms capped_horn_search_polynomial
#print axioms capped_assignments_polynomial
