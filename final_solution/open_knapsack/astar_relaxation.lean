import Std

/-!
Lean checks for an A* upper bound and a small adversarial knapsack instance.
The instance has weight = value for every item, so the fractional-knapsack
upper bound at state (used, remaining) is used + min(capacity-used, sum remaining).
-/

def subsetWeight : List Nat → Nat → Prop
  | [], weight => weight = 0
  | item :: rest, weight =>
      subsetWeight rest weight ∨
        ∃ tailWeight, subsetWeight rest tailWeight ∧ weight = item + tailWeight

theorem subsetWeight_le_sum (items : List Nat) (weight : Nat)
    (h : subsetWeight items weight) : weight ≤ items.sum := by
  induction items generalizing weight with
  | nil => simp [subsetWeight] at h; simp [h]
  | cons item rest ih =>
      simp only [subsetWeight] at h
      rcases h with skip | ⟨tailWeight, htail, rfl⟩
      · have htail := ih weight skip
        simp only [List.sum_cons]
        omega
      · have htail := ih tailWeight htail
        simp only [List.sum_cons]
        omega

def lpUpperBound (capacity usedValue usedWeight : Nat) (remaining : List Nat) : Nat :=
  usedValue + min (capacity - usedWeight) remaining.sum

/-- Any integer completion is covered by the fractional bound when future
profits equal future weights. -/
theorem lpUpperBound_admissible_equal_density (capacity usedValue usedWeight : Nat)
    (remaining : List Nat) (completionWeight : Nat)
    (_hused : usedWeight ≤ capacity)
    (hcompletion : subsetWeight remaining completionWeight)
    (hfits : completionWeight ≤ capacity - usedWeight) :
    usedValue + completionWeight ≤
      lpUpperBound capacity usedValue usedWeight remaining := by
  have hremaining := subsetWeight_le_sum remaining completionWeight hcompletion
  have hmin : completionWeight ≤ min (capacity - usedWeight) remaining.sum :=
    Nat.le_min.mpr ⟨hfits, hremaining⟩
  exact Nat.add_le_add_left hmin usedValue

def pickEight (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : Nat :=
  (if x0 then 32 else 0) + (if x1 then 64 else 0) +
    (if x2 then 128 else 0) + (if x3 then 256 else 0) +
    (if x4 then 1 else 0) + (if x5 then 2 else 0) +
    (if x6 then 4 else 0) + (if x7 then 8 else 0)

theorem no_integral_yes_at_272 :
    ¬ ∃ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
      pickEight x0 x1 x2 x3 x4 x5 x6 x7 ≤ 272 ∧
        272 ≤ pickEight x0 x1 x2 x3 x4 x5 x6 x7 := by
  decide

def prefix0 : List Nat := [0]
def prefix1 : List Nat := [0, 32]
def prefix2 : List Nat := [0, 32, 64, 96]
def prefix3 : List Nat := [0, 32, 64, 96, 128, 160, 192, 224]

def remainderAt : Nat → List Nat
  | 0 => [32, 64, 128, 256, 1, 2, 4, 8]
  | 1 => [64, 128, 256, 1, 2, 4, 8]
  | 2 => [128, 256, 1, 2, 4, 8]
  | 3 => [256, 1, 2, 4, 8]
  | _ => []

def prefixStates : List (Nat × Nat) :=
  (prefix0.map fun weight => (0, weight)) ++
  (prefix1.map fun weight => (1, weight)) ++
  (prefix2.map fun weight => (2, weight)) ++
  (prefix3.map fun weight => (3, weight))

def liveStates : List (Nat × Nat) :=
  prefixStates.filter fun state =>
    decide (272 ≤ lpUpperBound 272 state.2 state.2 (remainderAt state.1))

theorem lp_keeps_fourteen_distinct_prefix_states :
    liveStates.length = 14 ∧ liveStates.Nodup := by
  decide

def smallSuffixSum (x0 x1 x2 x3 : Bool) : Nat :=
  (if x0 then 1 else 0) + (if x1 then 2 else 0) +
    (if x2 then 4 else 0) + (if x3 then 8 else 0)

theorem small_suffix_makes_every_remainder (remainder : Nat) (h : remainder ≤ 15) :
    ∃ x0 x1 x2 x3 : Bool, smallSuffixSum x0 x1 x2 x3 = remainder := by
  have hrange : remainder = 0 ∨ remainder = 1 ∨ remainder = 2 ∨
      remainder = 3 ∨ remainder = 4 ∨ remainder = 5 ∨ remainder = 6 ∨
      remainder = 7 ∨ remainder = 8 ∨ remainder = 9 ∨ remainder = 10 ∨
      remainder = 11 ∨ remainder = 12 ∨ remainder = 13 ∨ remainder = 14 ∨
      remainder = 15 := by omega
  rcases hrange with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst remainder <;> decide

theorem any_residue_mod_q_is_reachable_by_small_suffix
    (target q : Nat) (hq : 0 < q) (hq16 : q ≤ 16) :
    ∃ x0 x1 x2 x3 : Bool,
      smallSuffixSum x0 x1 x2 x3 % q = target % q := by
  have hmod : target % q ≤ 15 := by
    have hlt := Nat.mod_lt target hq
    omega
  obtain ⟨x0, x1, x2, x3, hsum⟩ := small_suffix_makes_every_remainder (target % q) hmod
  refine ⟨x0, x1, x2, x3, ?_⟩
  rw [hsum]
  exact Nat.mod_eq_of_lt (Nat.mod_lt target hq)
