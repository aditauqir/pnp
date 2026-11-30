import Std

/-!
Independent modular reachability checks do not certify one exact subset.
The first residue hit and second residue hit below use different subsets.
-/

def chosenSum (take60 take43 take45 : Bool) : Nat :=
  (if take60 then 60 else 0) +
    (if take43 then 43 else 0) +
    (if take45 then 45 else 0)

theorem no_subset_sums_to_100 :
    ¬ ∃ take60 take43 take45 : Bool, chosenSum take60 take43 take45 = 100 := by
  decide

theorem modulo_3_has_a_false_residue_hit :
    chosenSum true true false % 3 = 100 % 3 := by
  decide

theorem modulo_5_has_a_false_residue_hit :
    chosenSum true false true % 5 = 100 % 5 := by
  decide

theorem residue_hits_use_different_subsets :
    chosenSum true true false ≠ chosenSum true false true := by
  decide
