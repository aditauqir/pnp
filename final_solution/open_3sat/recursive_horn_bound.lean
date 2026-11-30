import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

The Rust route branches to depth floor(log2 m). At one branch-history node,
there are at most m connected components because each has a clause. This file
checks that coarse call-count bound. It does not verify the Rust recursion or
prove a polynomial bound for general SAT.
-/

def binaryBranchNodes : Nat → Nat
  | 0 => 1
  | depth + 1 => 1 + 2 * binaryBranchNodes depth

theorem binaryBranchNodes_plus_one (depth : Nat) :
    binaryBranchNodes depth + 1 = 2 ^ (depth + 1) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      rw [binaryBranchNodes]
      calc
        1 + 2 * binaryBranchNodes depth + 1 =
            2 * (binaryBranchNodes depth + 1) := by omega
        _ = 2 * 2 ^ (depth + 1) := by rw [ih]
        _ = 2 ^ (depth + 2) := by
          have exponent : depth + 2 = (depth + 1) + 1 := by omega
          rw [exponent, Nat.pow_succ]
          omega

theorem binaryBranchNodes_le_pow (depth : Nat) :
    binaryBranchNodes depth ≤ 2 ^ (depth + 1) := by
  have h := binaryBranchNodes_plus_one depth
  omega

theorem two_pow_log2_succ_le (m : Nat) (hm : m ≠ 0) :
    2 ^ (Nat.log2 m + 1) ≤ 2 * m := by
  calc
    2 ^ (Nat.log2 m + 1) = 2 ^ Nat.log2 m * 2 := by rw [Nat.pow_succ]
    _ ≤ m * 2 := Nat.mul_le_mul_right 2 (Nat.log2_self_le hm)
    _ = 2 * m := Nat.mul_comm m 2

def componentCallBound (m depth : Nat) : Nat :=
  m * binaryBranchNodes depth

theorem componentwise_calls_le_two_sq (m : Nat) (hm : m ≠ 0) :
    componentCallBound m (Nat.log2 m) ≤ 2 * m ^ 2 := by
  calc
    componentCallBound m (Nat.log2 m) ≤ m * 2 ^ (Nat.log2 m + 1) :=
      Nat.mul_le_mul_left m (binaryBranchNodes_le_pow (Nat.log2 m))
    _ ≤ m * (2 * m) :=
      Nat.mul_le_mul_left m (two_pow_log2_succ_le m hm)
    _ = 2 * m ^ 2 := by
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

#print axioms binaryBranchNodes_plus_one
#print axioms componentwise_calls_le_two_sq
