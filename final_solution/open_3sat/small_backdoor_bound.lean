import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

The strong 2-CNF backdoor search picks an uncovered 3-clause and tries its
three variables. `searchNodes k` is an upper bound on all visited nodes when
the remaining depth is `k`. The logarithmic input cap makes this a polynomial
search. This checks the tree bound, not the Rust implementation or all of SAT.
-/

def searchNodes : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + 3 * searchNodes k

theorem searchNodes_le_four_pow (k : Nat) : searchNodes k ≤ 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      calc
        searchNodes (k + 1) = 1 + 3 * searchNodes k := rfl
        _ ≤ 1 + 3 * 4 ^ k := Nat.add_le_add_left (Nat.mul_le_mul_left 3 ih) 1
        _ ≤ 4 ^ (k + 1) := by
          rw [Nat.pow_succ]
          have hpow : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
          omega

theorem assignment_count_le_four_pow (k : Nat) : 2 ^ k ≤ 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      calc
        2 ^ (k + 1) = 2 * 2 ^ k := by
          rw [Nat.pow_succ]
          exact Nat.mul_comm (2 ^ k) 2
        _ ≤ 2 * 4 ^ k := Nat.mul_le_mul_left 2 ih
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_right (4 ^ k) (by decide)
        _ = 4 ^ (k + 1) := by
          rw [Nat.pow_succ]
          exact Nat.mul_comm 4 (4 ^ k)

theorem four_pow_log2_le_square (m : Nat) (hm : m ≠ 0) :
    4 ^ Nat.log2 m ≤ m ^ 2 := by
  calc
    4 ^ Nat.log2 m = (2 * 2) ^ Nat.log2 m := by
      rw [show 4 = 2 * 2 by decide]
    _ = 2 ^ Nat.log2 m * 2 ^ Nat.log2 m :=
      Nat.mul_pow 2 2 (Nat.log2 m)
    _ ≤ m * m :=
      Nat.mul_le_mul (Nat.log2_self_le hm) (Nat.log2_self_le hm)
    _ = m ^ 2 := by
      rw [show 2 = 1 + 1 by decide, Nat.pow_succ]
      simp

theorem capped_search_nodes_le_square (m : Nat) (hm : m ≠ 0) :
    searchNodes (Nat.log2 m) ≤ m ^ 2 := by
  calc
    searchNodes (Nat.log2 m) ≤ 4 ^ Nat.log2 m :=
      searchNodes_le_four_pow (Nat.log2 m)
    _ ≤ m ^ 2 := four_pow_log2_le_square m hm

theorem capped_assignments_le_square (m : Nat) (hm : m ≠ 0) :
    2 ^ Nat.log2 m ≤ m ^ 2 := by
  calc
    2 ^ Nat.log2 m ≤ 4 ^ Nat.log2 m :=
      assignment_count_le_four_pow (Nat.log2 m)
    _ ≤ m ^ 2 := four_pow_log2_le_square m hm

theorem componentwise_calls_le_cube (m componentCount : Nat)
    (hCount : componentCount ≤ m) :
    componentCount * m ^ 2 ≤ m ^ 3 := by
  calc
    componentCount * m ^ 2 ≤ m * m ^ 2 :=
      Nat.mul_le_mul_right (m ^ 2) hCount
    _ = m ^ 2 * m := Nat.mul_comm _ _
    _ = m ^ 3 := by
      rw [← Nat.pow_succ]

#print axioms searchNodes_le_four_pow
#print axioms assignment_count_le_four_pow
#print axioms capped_search_nodes_le_square
#print axioms capped_assignments_le_square
#print axioms componentwise_calls_le_cube
