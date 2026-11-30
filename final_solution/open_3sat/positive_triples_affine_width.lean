import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/
/- Combinatorial check: if every affine coordinate occurs in some input-variable row,
then every pair occurs together in the scope of some three-row clause. This only
limits union-of-support treewidth after an affine change; it is not a SAT hardness result. -/

namespace PositiveTriples

def thirdIndex (i j : Nat) : Nat :=
  if i = 0 ∨ j = 0 then
    if i = 1 ∨ j = 1 then 2 else 1
  else 0

theorem thirdIndex_lt (n i j : Nat) (hn : 3 ≤ n) :
    thirdIndex i j < n := by
  unfold thirdIndex
  by_cases h0 : i = 0 ∨ j = 0
  · simp [h0]
    by_cases h1 : i = 1 ∨ j = 1 <;> simp [h1] <;> omega
  · simp [h0]
    omega

theorem thirdIndex_ne_left (i j : Nat) :
    thirdIndex i j ≠ i := by
  unfold thirdIndex
  by_cases h0 : i = 0 ∨ j = 0
  · simp [h0]
    by_cases h1 : i = 1 ∨ j = 1 <;> simp [h1] <;> omega
  · simp [h0]
    omega

theorem thirdIndex_ne_right (i j : Nat) :
    thirdIndex i j ≠ j := by
  unfold thirdIndex
  by_cases h0 : i = 0 ∨ j = 0
  · simp [h0]
    by_cases h1 : i = 1 ∨ j = 1 <;> simp [h1] <;> omega
  · simp [h0]
    omega

def otherFirst (i : Nat) : Nat := if i = 0 then 1 else 0
def otherSecond (i : Nat) : Nat := if i = 0 then 2 else if i = 1 then 2 else 1

theorem otherFirst_lt (n i : Nat) (hn : 3 ≤ n) : otherFirst i < n := by
  unfold otherFirst
  by_cases h : i = 0 <;> simp [h] <;> omega

theorem otherFirst_ne (i : Nat) : otherFirst i ≠ i := by
  unfold otherFirst
  by_cases h : i = 0 <;> simp [h] <;> omega

theorem otherSecond_lt (n i : Nat) (hn : 3 ≤ n) : otherSecond i < n := by
  unfold otherSecond
  by_cases h0 : i = 0
  · simp [h0]; omega
  · by_cases h1 : i = 1 <;> simp [h0, h1] <;> omega

theorem otherSecond_ne (i : Nat) : otherSecond i ≠ i := by
  unfold otherSecond
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : i = 1 <;> simp [h0, h1] <;> omega

theorem otherFirst_ne_otherSecond (i : Nat) : otherFirst i ≠ otherSecond i := by
  unfold otherFirst otherSecond
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h1 : i = 1 <;> simp [h0, h1]

theorem same_row_scope (n : Nat) (rows : Nat → List Nat) (p q i : Nat)
    (hn : 3 ≤ n) (hi : i < n) (hp : p ∈ rows i) (hq : q ∈ rows i) :
    ∃ a b c, a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      p ∈ rows a ++ rows b ++ rows c ∧ q ∈ rows a ++ rows b ++ rows c := by
  let b := otherFirst i
  let c := otherSecond i
  refine ⟨i, b, c, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact otherFirst_lt n i hn
  · exact otherSecond_lt n i hn
  · intro h
    exact (otherFirst_ne i) h.symm
  · exact otherFirst_ne_otherSecond i
  · intro h
    exact (otherSecond_ne i) h.symm
  · simp [hp]
  · simp [hq]

theorem different_rows_scope (n : Nat) (rows : Nat → List Nat) (p q i j : Nat)
    (hn : 3 ≤ n) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (hp : p ∈ rows i) (hq : q ∈ rows j) :
    ∃ a b c, a < n ∧ b < n ∧ c < n ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      p ∈ rows a ++ rows b ++ rows c ∧ q ∈ rows a ++ rows b ++ rows c := by
  let c := thirdIndex i j
  refine ⟨i, j, c, hi, hj, ?_, hij, ?_, ?_, ?_, ?_⟩
  · exact thirdIndex_lt n i j hn
  · simpa [c] using (thirdIndex_ne_right i j).symm
  · simpa [c] using (thirdIndex_ne_left i j).symm
  · simp [hp]
  · simp [hq]

theorem all_triple_scopes_complete (n d : Nat) (rows : Nat → List Nat)
    (hn : 3 ≤ n) (hcover : ∀ p, p < d → ∃ i, i < n ∧ p ∈ rows i)
    (p q : Nat) (hpBound : p < d) (hqBound : q < d) :
    ∃ i j k, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      p ∈ rows i ++ rows j ++ rows k ∧ q ∈ rows i ++ rows j ++ rows k := by
  obtain ⟨i, hi, hp⟩ := hcover p hpBound
  obtain ⟨j, hj, hq⟩ := hcover q hqBound
  by_cases hij : i = j
  · subst j
    exact same_row_scope n rows p q i hn hi hp hq
  · exact different_rows_scope n rows p q i j hn hi hj hij hp hq

end PositiveTriples
