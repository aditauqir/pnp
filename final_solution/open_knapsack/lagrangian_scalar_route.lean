import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/

namespace ScalarLagrangianSubsetSum

/-- The binary coordinate cost after scaling a rational multiplier p/q by q. -/
def itemCost (p q : Int) (weight : Nat) (take : Bool) : Int :=
  if take then q + p * Int.ofNat weight else q

def score (p q : Int) (take3 take4 : Bool) : Int :=
  itemCost p q 3 take3 + itemCost p q 4 take4

/-- The unique target witness for weights [3,4] and target 3. -/
theorem target_subset_exists :
    (if true then 3 else 0) + (if false then 4 else 0) = 3 := by
  decide

theorem target_subset_unique (take3 take4 : Bool)
    (h : (if take3 then 3 else 0) + (if take4 then 4 else 0) = 3) :
    take3 = true ∧ take4 = false := by
  cases take3 <;> cases take4 <;> simp at h ⊢ <;> omega

theorem positive_multiplier_empty_minimizer (p q : Int) (hp : 0 < p)
    (take3 take4 : Bool) :
    score p q false false ≤ score p q take3 take4 := by
  cases take3 <;> cases take4 <;>
    simp [score, itemCost] <;> omega

theorem positive_multiplier_empty_unique (p q : Int) (hp : 0 < p)
    (take3 take4 : Bool)
    (h : score p q take3 take4 = score p q false false) :
    take3 = false ∧ take4 = false := by
  cases take3 <;> cases take4 <;>
    simp [score, itemCost] at h ⊢ <;> omega

theorem negative_multiplier_full_minimizer (p q : Int) (hp : p < 0)
    (take3 take4 : Bool) :
    score p q true true ≤ score p q take3 take4 := by
  cases take3 <;> cases take4 <;>
    simp [score, itemCost] <;> omega

theorem negative_multiplier_full_unique (p q : Int) (hp : p < 0)
    (take3 take4 : Bool)
    (h : score p q take3 take4 = score p q true true) :
    take3 = true ∧ take4 = true := by
  cases take3 <;> cases take4 <;>
    simp [score, itemCost] at h ⊢ <;> omega

theorem zero_multiplier_all_tie (q : Int) (take3 take4 : Bool) :
    score 0 q take3 take4 = score 0 q false false := by
  cases take3 <;> cases take4 <;> simp [score, itemCost]

/-- At zero, choose false for every tied coordinate; elsewhere choose the unique minimum. -/
def tieToFalseChoice (p : Int) : Bool × Bool :=
  if p < 0 then (true, true) else (false, false)

theorem fixed_tie_break_never_returns_target (p : Int) :
    tieToFalseChoice p ≠ (true, false) := by
  by_cases h : p < 0 <;> simp [tieToFalseChoice, h]

/-- The target witness is never a unique minimizer of this scalarized objective. -/
theorem target_never_unique_minimizer (p q : Int) :
    ∃ take3 take4 : Bool,
      (take3, take4) ≠ (true, false) ∧
      score p q take3 take4 ≤ score p q true false := by
  by_cases hp : 0 < p
  · exact ⟨false, false, by decide,
      by
        have h := positive_multiplier_empty_minimizer p q hp true false
        simpa [score, itemCost] using h⟩
  · by_cases hn : p < 0
    · exact ⟨true, true, by decide,
        by
          have h := negative_multiplier_full_minimizer p q hn true false
          simpa [score, itemCost] using h⟩
    · have hz : p = 0 := by omega
      subst p
      exact ⟨false, false, by decide,
        by simp [score, itemCost]⟩

#print axioms target_never_unique_minimizer
#print axioms fixed_tie_break_never_returns_target

end ScalarLagrangianSubsetSum
