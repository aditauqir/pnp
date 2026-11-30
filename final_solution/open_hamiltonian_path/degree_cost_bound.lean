import Std

-- Sum of squared degrees for a finite degree list.
def sqSum : List Nat → Nat
  | [] => 0
  | d :: ds => d * d + sqSum ds

theorem degree_term_bound (d : Nat) : 3 * d ≤ d * d + 2 := by
  cases d with
  | zero => omega
  | succ d =>
    cases d with
    | zero => omega
    | succ d =>
      cases d with
      | zero => omega
      | succ d =>
        have hd : 3 ≤ d + 3 := by omega
        have hm := Nat.mul_le_mul_left (d + 3) hd
        have hrep : d + 1 + 1 + 1 = d + 3 := by omega
        rw [hrep] at hm ⊢
        have hm' : 3 * (d + 3) ≤ (d + 3) * (d + 3) := by simpa [Nat.mul_comm] using hm
        omega

theorem degree_term_equality_iff (d : Nat) :
    d * d + 2 = 3 * d ↔ d = 1 ∨ d = 2 := by
  cases d with
  | zero => simp
  | succ d =>
    cases d with
    | zero => simp
    | succ d =>
      cases d with
      | zero => simp
      | succ d =>
        have hbase : 3 ≤ d + 3 := by omega
        have hmul := Nat.mul_le_mul_left (d + 3) hbase
        have hmul' : 3 * (d + 3) ≤ (d + 3) * (d + 3) := by
          simpa [Nat.mul_comm] using hmul
        have hstrict : 3 * (d + 3) < (d + 3) * (d + 3) + 2 := by omega
        constructor
        · intro heq
          have hnormalized : (d + 3) * (d + 3) + 2 = 3 * (d + 3) := by
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using heq
          omega
        · intro heq
          rcases heq with h | h <;> omega

theorem degree_sum_bound (ds : List Nat) :
    3 * ds.sum ≤ sqSum ds + 2 * ds.length := by
  induction ds with
  | nil => simp [sqSum]
  | cons d ds ih =>
    simp [sqSum, List.sum_cons, List.length_cons]
    have ht := degree_term_bound d
    omega

theorem path_tree_square_bound (n : Nat) (ds : List Nat)
    (hsum : ds.sum + 2 = 2 * n) (hlen : ds.length = n) :
    4 * n ≤ sqSum ds + 6 := by
  have h := degree_sum_bound ds
  rw [hlen] at h
  omega
