-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

/-!
For a parity row, its support is the set of variables that occur in it.
If all rows together mention fewer than n - 1 variables, at least two
variables are absent. The unit assignments on those variables both satisfy
every homogeneous parity equation. So this small-row construction cannot
isolate the family of all unit assignments.

This is only a coverage bound. It says nothing about rows with random right
hand sides, large total support, or general SAT algorithms.
-/

namespace SparseHashCoverage

def supportCount : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, row => (if row 0 then 1 else 0) + supportCount n (fun i => row i.succ)

def anyRows {n : Nat} : List (Fin n → Bool) → Fin n → Bool
  | [], _ => false
  | row :: rows, i => row i || anyRows rows i

def rowIncidences {n : Nat} : List (Fin n → Bool) → Nat
  | [] => 0
  | row :: rows => supportCount n row + rowIncidences rows

theorem hasFalse (n : Nat) (row : Fin n → Bool)
    (h : supportCount n row < n) : ∃ i, row i = false := by
  induction n with
  | zero => simp [supportCount] at h
  | succ n ih =>
    cases hb : row 0 with
    | false => exact ⟨0, hb⟩
    | true =>
      have ht : supportCount n (fun i => row i.succ) < n := by
        simp [supportCount, hb] at h
        omega
      obtain ⟨i, hi⟩ := ih (fun i => row i.succ) ht
      exact ⟨i.succ, hi⟩

theorem hasTwoFalse (n : Nat) (row : Fin n → Bool)
    (h : supportCount n row + 2 ≤ n) :
    ∃ i j, i ≠ j ∧ row i = false ∧ row j = false := by
  cases n with
  | zero => simp [supportCount] at h
  | succ n =>
    cases hb : row 0 with
    | false =>
      have ht : supportCount n (fun i => row i.succ) < n := by
        simp [supportCount, hb] at h
        omega
      obtain ⟨j, hj⟩ := hasFalse n (fun i => row i.succ) ht
      have hne : (0 : Fin (n + 1)) ≠ j.succ := by
        intro heq
        have hval := congrArg Fin.val heq
        simp at hval
      exact ⟨0, j.succ, hne, hb, hj⟩
    | true =>
      have ht : supportCount n (fun i => row i.succ) + 2 ≤ n := by
        simp [supportCount, hb] at h
        omega
      obtain ⟨i, j, hij, hi, hj⟩ := hasTwoFalse n (fun i => row i.succ) ht
      exact ⟨i.succ, j.succ, by simpa using hij, hi, hj⟩

theorem supportOrBound (n : Nat) (left right : Fin n → Bool) :
    supportCount n (fun i => left i || right i) ≤
      supportCount n left + supportCount n right := by
  induction n with
  | zero => simp [supportCount]
  | succ n ih =>
    have ht := ih (fun i => left i.succ) (fun i => right i.succ)
    cases hl : left 0 <;> cases hr : right 0 <;>
      simp [supportCount, hl, hr] at * <;> omega

theorem rowIncidencesBound (n d : Nat) (rows : List (Fin n → Bool))
    (hrow : ∀ row ∈ rows, supportCount n row ≤ d) :
    rowIncidences rows ≤ rows.length * d := by
  induction rows with
  | nil => simp [rowIncidences]
  | cons row rows ih =>
    have hhead := hrow row (by simp)
    have htail : ∀ r ∈ rows, supportCount n r ≤ d := by
      intro r hr
      exact hrow r (by simp [hr])
    have hrest := ih htail
    simp only [rowIncidences, List.length_cons]
    calc
      supportCount n row + rowIncidences rows ≤ d + rows.length * d :=
        Nat.add_le_add hhead hrest
      _ = (rows.length + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem supportCountFalse (n : Nat) : supportCount n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [supportCount, ih]

theorem totalSupportBound (n : Nat) (rows : List (Fin n → Bool)) :
    supportCount n (anyRows rows) ≤ rowIncidences rows := by
  induction rows with
  | nil => simpa [anyRows, rowIncidences] using supportCountFalse n
  | cons row rows ih =>
    have hor := supportOrBound n row (anyRows rows)
    calc
      supportCount n (anyRows (row :: rows)) ≤
          supportCount n row + supportCount n (anyRows rows) := hor
      _ ≤ supportCount n row + rowIncidences rows := Nat.add_le_add_left ih _
      _ = rowIncidences (row :: rows) := rfl

theorem twoVariablesUnmentioned (n d : Nat) (rows : List (Fin n → Bool))
    (hrow : ∀ row ∈ rows, supportCount n row ≤ d)
    (hbudget : rows.length * d + 2 ≤ n) :
    ∃ i j, i ≠ j ∧ anyRows rows i = false ∧ anyRows rows j = false := by
  have htotal := totalSupportBound n rows
  have hrows := rowIncidencesBound n d rows hrow
  have hsmall : supportCount n (anyRows rows) + 2 ≤ n := by omega
  exact hasTwoFalse n (anyRows rows) hsmall

#print axioms twoVariablesUnmentioned

end SparseHashCoverage
