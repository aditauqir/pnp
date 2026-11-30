import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

General subset-cancellation core used by Hamilton-cycle inclusion-exclusion.
Each free vertex has two choices: include it (+) or omit it (-). The sum is
one when there are no free vertices and zero otherwise. The number of choices
is 2^n.
-/

def subsetSigns : Nat → List Int
  | 0 => [1]
  | n + 1 => subsetSigns n ++ (subsetSigns n).map (fun sign => -sign)

def intListSum : List Int → Int
  | [] => 0
  | value :: rest => value + intListSum rest

theorem intListSum_append (left right : List Int) :
    intListSum (left ++ right) = intListSum left + intListSum right := by
  induction left with
  | nil => simp [intListSum]
  | cons value rest ih => simp [intListSum, ih, Int.add_assoc]

theorem intListSum_map_neg (values : List Int) :
    intListSum (values.map (fun value => -value)) = -intListSum values := by
  induction values with
  | nil => rfl
  | cons value rest ih => simp [intListSum, ih, Int.neg_add]

theorem subset_signs_sum (n : Nat) :
    intListSum (subsetSigns n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => rfl
  | succ n =>
      simp [subsetSigns, intListSum_append, intListSum_map_neg, Int.add_right_neg]

def subsetChoiceCount : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * subsetChoiceCount n

theorem subset_choice_count_eq_pow (n : Nat) :
    subsetChoiceCount n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [subsetChoiceCount, ih, Nat.pow_succ, Nat.mul_comm]

theorem subset_sign_list_has_two_pow_n_entries (n : Nat) :
    (subsetSigns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [subsetSigns, ih, Nat.pow_succ]
      omega
