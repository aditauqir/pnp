import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/

/-!
Finite counterexample for independent residue witnesses, plus the exact
uniqueness fact supplied by one combined modulus larger than the sum range.
-/

namespace KnapsackCrtRoute

def chosenSum (take60 take43 take45 : Bool) : Nat :=
  (if take60 then 60 else 0) +
    (if take43 then 43 else 0) +
    (if take45 then 45 else 0)

theorem no_subset_sums_to_100 :
    ¬ ∃ take60 take43 take45 : Bool, chosenSum take60 take43 take45 = 100 := by
  decide

theorem separate_residue_checks_pass :
    chosenSum true true false % 3 = 100 % 3 ∧
      chosenSum true false true % 5 = 100 % 5 ∧
      chosenSum false false true % 11 = 100 % 11 ∧
      3 * 5 * 11 > 148 := by
  decide

theorem residue_collision_below_modulus_implies_equal
    {left right modulus : Nat}
    (hleft : left < modulus)
    (hright : right < modulus)
    (hresidue : left % modulus = right % modulus) :
    left = right := by
  rw [Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright] at hresidue
  exact hresidue

theorem bounded_sums_are_unique_modulo
    {left right bound modulus : Nat}
    (hbound : bound < modulus)
    (hleft : left ≤ bound)
    (hright : right ≤ bound)
    (hresidue : left % modulus = right % modulus) :
    left = right := by
  apply residue_collision_below_modulus_implies_equal
  · exact Nat.lt_of_le_of_lt hleft hbound
  · exact Nat.lt_of_le_of_lt hright hbound
  · exact hresidue

end KnapsackCrtRoute

#print axioms KnapsackCrtRoute.separate_residue_checks_pass
#print axioms KnapsackCrtRoute.residue_collision_below_modulus_implies_equal
#print axioms KnapsackCrtRoute.bounded_sums_are_unique_modulo
