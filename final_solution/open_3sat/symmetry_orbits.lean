import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/
/- Adjacent-swap invariance lets each class use one assignment per true-count. -/

namespace SymmetryOrbits

def trueCount : List Bool → Nat
  | [] => 0
  | false :: xs => trueCount xs
  | true :: xs => trueCount xs + 1

def canonical : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, 0 => false :: canonical n 0
  | n + 1, k + 1 => true :: canonical n k

theorem trueCount_le_length (xs : List Bool) : trueCount xs ≤ xs.length := by
  induction xs with
  | nil => simp [trueCount]
  | cons bit xs ih => cases bit <;> simp [trueCount] <;> omega

theorem canonical_length (n k : Nat) : (canonical n k).length = n := by
  induction n generalizing k with
  | zero => simp [canonical]
  | succ n ih => cases k <;> simp [canonical, ih]

theorem trueCount_canonical (n k : Nat) (hk : k ≤ n) :
    trueCount (canonical n k) = k := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [canonical, trueCount]
  | succ n ih =>
      cases k with
      | zero =>
          have h := ih 0 (Nat.zero_le n)
          simpa [canonical, trueCount] using h
      | succ k =>
          have hk' : k ≤ n := by omega
          have h := ih k hk'
          simpa [canonical, trueCount] using congrArg Nat.succ h

theorem count_true_eq (xs : List Bool) : List.count true xs = trueCount xs := by
  induction xs with
  | nil => simp [trueCount]
  | cons bit xs ih => cases bit <;> simp [trueCount, ih]

theorem count_false_add_true (xs : List Bool) :
    List.count false xs + List.count true xs = xs.length := by
  induction xs with
  | nil => simp
  | cons bit xs ih => cases bit <;> simp [List.length_cons] <;> omega

theorem perm_of_same_true_count {xs ys : List Bool}
    (hLength : xs.length = ys.length) (hCount : trueCount xs = trueCount ys) :
    xs.Perm ys := by
  apply (List.perm_iff_count).2
  intro bit
  cases bit with
  | true => simpa [count_true_eq] using hCount
  | false =>
      have hFalseX := count_false_add_true xs
      have hFalseY := count_false_add_true ys
      have hTrue : List.count true xs = List.count true ys := by
        simpa [count_true_eq] using hCount
      omega

def AdjacentSwapInvariant (f : List Bool → Bool) : Prop :=
  ∀ pref x y tail, f (pref ++ y :: x :: tail) = f (pref ++ x :: y :: tail)

theorem eq_of_perm {xs ys : List Bool} (permutation : xs.Perm ys) :
    ∀ f, AdjacentSwapInvariant f → f xs = f ys := by
  induction permutation with
  | nil => intro f _; rfl
  | cons x permutation ih =>
      intro f hSwap
      apply ih (fun rest => f (x :: rest))
      intro pref a b tail
      simpa [List.cons_append] using hSwap (x :: pref) a b tail
  | swap x y tail =>
      intro f hSwap
      exact hSwap [] x y tail
  | trans first second ihFirst ihSecond =>
      intro f hSwap
      exact (ihFirst f hSwap).trans (ihSecond f hSwap)

theorem perm_to_canonical (n : Nat) (xs : List Bool) (hLength : xs.length = n) :
    xs.Perm (canonical n (trueCount xs)) := by
  apply perm_of_same_true_count
  · simp [hLength, canonical_length]
  · symm
    apply trueCount_canonical
    rw [← hLength]
    exact trueCount_le_length xs

theorem one_class_sat_iff_representative (n : Nat) (f : List Bool → Bool)
    (swapInvariant : AdjacentSwapInvariant f) :
    (∃ xs, xs.length = n ∧ f xs = true) ↔
      (∃ k, k ≤ n ∧ f (canonical n k) = true) := by
  constructor
  · rintro ⟨xs, hLength, hSat⟩
    refine ⟨trueCount xs, ?_, ?_⟩
    · have hCount := trueCount_le_length xs
      omega
    · have hEq := eq_of_perm (perm_to_canonical n xs hLength) f swapInvariant
      calc
        f (canonical n (trueCount xs)) = f xs := hEq.symm
        _ = true := hSat
  · rintro ⟨k, hk, hSat⟩
    exact ⟨canonical n k, canonical_length n k, hSat⟩

theorem two_class_sat_iff_representative (m n : Nat)
    (f : List Bool → List Bool → Bool)
    (swapX : ∀ pref x y tail ys,
      f (pref ++ y :: x :: tail) ys = f (pref ++ x :: y :: tail) ys)
    (swapY : ∀ xs pref x y tail,
      f xs (pref ++ y :: x :: tail) = f xs (pref ++ x :: y :: tail)) :
    (∃ xs ys, xs.length = m ∧ ys.length = n ∧ f xs ys = true) ↔
      (∃ a b, a ≤ m ∧ b ≤ n ∧
        f (canonical m a) (canonical n b) = true) := by
  constructor
  · rintro ⟨xs, ys, hXLength, hYLength, hSat⟩
    refine ⟨trueCount xs, trueCount ys, ?_, ?_, ?_⟩
    · have hCount := trueCount_le_length xs
      omega
    · have hCount := trueCount_le_length ys
      omega
    · have hX := eq_of_perm (perm_to_canonical m xs hXLength) (fun xs => f xs ys)
        (by intro pref x y tail; exact swapX pref x y tail ys)
      have hY := eq_of_perm (perm_to_canonical n ys hYLength)
        (fun ys => f (canonical m (trueCount xs)) ys)
        (by intro pref x y tail; exact swapY (canonical m (trueCount xs)) pref x y tail)
      calc
        f (canonical m (trueCount xs)) (canonical n (trueCount ys)) = f xs ys := (hX.trans hY).symm
        _ = true := hSat
  · rintro ⟨a, b, hA, hB, hSat⟩
    exact ⟨canonical m a, canonical n b,
      canonical_length m a, canonical_length n b, hSat⟩

#print axioms SymmetryOrbits.one_class_sat_iff_representative
#print axioms SymmetryOrbits.two_class_sat_iff_representative

end SymmetryOrbits
