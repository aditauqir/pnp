import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This proves the capacity-indexed 0/1 knapsack recurrence returns the greatest
achievable value. Its bound is proportional to the numeric capacity, so this
is a pseudo-polynomial algorithm, not a proof that KNAPSACK is in P.
-/

structure Item where
  weight : Nat
  value : Nat
  deriving Repr, DecidableEq

/-- For each item, either skip it or take it once if it fits. -/
def bestValue : List Item → Nat → Nat
  | [], _ => 0
  | item :: rest, capacity =>
      let skip := bestValue rest capacity
      if item.weight ≤ capacity then
        max skip (item.value + bestValue rest (capacity - item.weight))
      else
        skip

/-- The values obtainable from subsets that fit within the capacity. -/
def achievable : List Item → Nat → Nat → Prop
  | [], _, value => value = 0
  | item :: rest, capacity, value =>
      achievable rest capacity value ∨
        (item.weight ≤ capacity ∧
          ∃ tailValue, achievable rest (capacity - item.weight) tailValue ∧
            value = item.value + tailValue)

/-- The recurrence's own result is achievable. -/
theorem bestValue_achievable (items : List Item) (capacity : Nat) :
    achievable items capacity (bestValue items capacity) := by
  induction items generalizing capacity with
  | nil => simp [bestValue, achievable]
  | cons item rest ih =>
      by_cases fits : item.weight ≤ capacity
      · simp [bestValue, fits]
        by_cases choose : bestValue rest capacity ≤
            item.value + bestValue rest (capacity - item.weight)
        · rw [Nat.max_eq_right choose]
          exact Or.inr ⟨fits, bestValue rest (capacity - item.weight),
            ih (capacity - item.weight), rfl⟩
        · rw [Nat.max_eq_left (Nat.le_of_not_ge choose)]
          exact Or.inl (ih capacity)
      · simp [bestValue, fits]
        exact Or.inl (ih capacity)

/-- Every achievable value is bounded by the recurrence's result. -/
theorem achievable_le_bestValue (items : List Item) (capacity value : Nat)
    (h : achievable items capacity value) : value ≤ bestValue items capacity := by
  induction items generalizing capacity value with
  | nil =>
      simp [achievable, bestValue] at h ⊢
      exact h
  | cons item rest ih =>
      by_cases fits : item.weight ≤ capacity
      · simp only [achievable] at h
        simp [bestValue, fits]
        rcases h with skip | ⟨_, tailValue, tailOk, rfl⟩
        · exact Nat.le_trans (ih capacity value skip) (Nat.le_max_left _ _)
        · exact Nat.le_trans
            (Nat.add_le_add_left (ih (capacity - item.weight) tailValue tailOk) _)
            (Nat.le_max_right _ _)
      · simp [achievable, fits] at h
        simp [bestValue, fits]
        exact ih capacity value h

/-- YES exactly when some fitting subset reaches the target value. -/
theorem decision_iff (items : List Item) (capacity target : Nat) :
    target ≤ bestValue items capacity ↔
      ∃ value, achievable items capacity value ∧ target ≤ value := by
  constructor
  · intro h
    exact ⟨bestValue items capacity, bestValue_achievable items capacity, h⟩
  · rintro ⟨value, hAchievable, hTarget⟩
    exact Nat.le_trans hTarget
      (achievable_le_bestValue items capacity value hAchievable)

/-!
Exact gcd scaling: dividing every weight and the capacity by a common
positive divisor preserves every feasible subset and its value.
-/

def scaleItems (g : Nat) : List Item → List Item
  | [] => []
  | item :: rest =>
      { weight := item.weight / g, value := item.value } :: scaleItems g rest

def subsetOutcome : List Item → Nat → Nat → Prop
  | [], weight, value => weight = 0 ∧ value = 0
  | item :: rest, weight, value =>
      subsetOutcome rest weight value ∨
        ∃ tailWeight tailValue,
          subsetOutcome rest tailWeight tailValue ∧
            weight = item.weight + tailWeight ∧
            value = item.value + tailValue

/-- Items above capacity cannot occur in any feasible subset. -/
def eligibleItems (capacity : Nat) (items : List Item) : List Item :=
  items.filter (fun item => decide (item.weight ≤ capacity))

theorem subsetOutcome_filter_fits_iff (items : List Item)
    (capacity weight value : Nat) (hweight : weight ≤ capacity) :
    subsetOutcome items weight value ↔
      subsetOutcome (eligibleItems capacity items) weight value := by
  induction items generalizing weight value with
  | nil => simp [subsetOutcome, eligibleItems]
  | cons item rest ih =>
      by_cases hitem : item.weight ≤ capacity
      · simp only [eligibleItems, List.filter_cons, decide_eq_true_eq, hitem]
        constructor
        · intro hout
          rcases hout with skip | ⟨tailWeight, tailValue, htail, rfl, rfl⟩
          · exact Or.inl ((ih weight value hweight).mp skip)
          · apply Or.inr
            refine ⟨tailWeight, tailValue, (ih tailWeight tailValue (by omega)).mp htail, rfl, rfl⟩
        · intro hout
          rcases hout with skip | ⟨tailWeight, tailValue, htail, rfl, rfl⟩
          · exact Or.inl ((ih weight value hweight).mpr skip)
          · apply Or.inr
            refine ⟨tailWeight, tailValue, (ih tailWeight tailValue (by omega)).mpr htail, rfl, rfl⟩
      · simp only [eligibleItems, List.filter_cons, decide_eq_true_eq, hitem]
        constructor
        · intro hout
          rcases hout with skip | ⟨tailWeight, tailValue, htail, rfl, rfl⟩
          · exact (ih weight value hweight).mp skip
          · have hbad : item.weight ≤ capacity := by omega
            exact False.elim (hitem hbad)
        · intro hout
          exact Or.inl ((ih weight value hweight).mpr hout)

theorem mul_div_eq_of_dvd {g weight : Nat} (hdiv : g ∣ weight) :
    g * (weight / g) = weight := by
  have h := Nat.div_add_mod weight g
  rw [Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero] at h
  exact h

theorem scaleOutcome_iff (g : Nat) (items : List Item)
    (hdiv : ∀ item ∈ items, g ∣ item.weight)
    (weight value : Nat) :
    subsetOutcome items weight value ↔
      ∃ scaledWeight, subsetOutcome (scaleItems g items) scaledWeight value ∧
        g * scaledWeight = weight := by
  induction items generalizing weight value with
  | nil =>
      simp only [subsetOutcome, scaleItems]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, ⟨rfl, rfl⟩, by simp⟩
      · rintro ⟨scaledWeight, ⟨hsw, hv⟩, heq⟩
        subst scaledWeight
        subst weight
        exact ⟨rfl, hv⟩
  | cons item rest ih =>
      have itemDiv : g ∣ item.weight := hdiv item (by simp)
      have restDiv : ∀ other ∈ rest, g ∣ other.weight := by
        intro other member
        exact hdiv other (by simp [member])
      constructor
      · intro h
        rcases h with skip | ⟨tailWeight, tailValue, tailOk, rfl, rfl⟩
        · obtain ⟨scaledWeight, hscaled, heq⟩ :=
            (ih restDiv weight value).mp skip
          exact ⟨scaledWeight, Or.inl hscaled, heq⟩
        · obtain ⟨scaledTail, hscaled, heq⟩ :=
            (ih restDiv tailWeight tailValue).mp tailOk
          refine ⟨item.weight / g + scaledTail, Or.inr ?_, ?_⟩
          · exact ⟨scaledTail, tailValue, hscaled, rfl, rfl⟩
          · calc
              g * (item.weight / g + scaledTail) =
                  g * (item.weight / g) + g * scaledTail := Nat.mul_add _ _ _
              _ = item.weight + tailWeight := by rw [mul_div_eq_of_dvd itemDiv, heq]
      · rintro ⟨scaledWeight, hscaled, heq⟩
        rcases hscaled with skip | ⟨scaledTail, tailValue, htail, rfl, rfl⟩
        · exact Or.inl ((ih restDiv weight value).mpr ⟨scaledWeight, skip, heq⟩)
        · have hOrig : subsetOutcome rest (g * scaledTail) tailValue :=
            (ih restDiv (g * scaledTail) tailValue).mpr
              ⟨scaledTail, htail, rfl⟩
          have hweight : weight = item.weight + (g * scaledTail) := by
            calc
              weight = g * (item.weight / g + scaledTail) := heq.symm
              _ = g * (item.weight / g) + g * scaledTail := Nat.mul_add _ _ _
              _ = item.weight + (g * scaledTail) := by rw [mul_div_eq_of_dvd itemDiv]
          exact Or.inr ⟨g * scaledTail, tailValue, hOrig, hweight, rfl⟩

theorem fits_iff_scaled (g weight capacity : Nat)
    (hdiv : g ∣ weight) :
    weight ≤ capacity ↔ weight / g ≤ capacity / g := by
  constructor
  · exact Nat.div_le_div_right
  · intro h
    have hmul : g * (weight / g) ≤ g * (capacity / g) :=
      Nat.mul_le_mul_left g h
    have hw : g * (weight / g) = weight := mul_div_eq_of_dvd hdiv
    have hc : g * (capacity / g) ≤ capacity := by
      have hdivmod := Nat.div_add_mod capacity g
      have hnonneg : g * (capacity / g) ≤
          g * (capacity / g) + capacity % g := Nat.le_add_right _ _
      exact Nat.le_trans hnonneg (Nat.le_of_eq hdivmod)
    rw [hw] at hmul
    exact Nat.le_trans hmul hc

def subsetFeasible (items : List Item) (capacity target : Nat) : Prop :=
  ∃ weight value, subsetOutcome items weight value ∧
    weight ≤ capacity ∧ target ≤ value

theorem overweight_items_preserve_decision (items : List Item)
    (capacity target : Nat) :
    subsetFeasible items capacity target ↔
      subsetFeasible (eligibleItems capacity items) capacity target := by
  unfold subsetFeasible
  constructor
  · rintro ⟨weight, value, hout, hweight, htarget⟩
    exact ⟨weight, value,
      (subsetOutcome_filter_fits_iff items capacity weight value hweight).mp hout,
      hweight, htarget⟩
  · rintro ⟨weight, value, hout, hweight, htarget⟩
    exact ⟨weight, value,
      (subsetOutcome_filter_fits_iff items capacity weight value hweight).mpr hout,
      hweight, htarget⟩

theorem scaling_preserves_decision (g : Nat) (items : List Item)
    (hpos : 0 < g)
    (hdiv : ∀ item ∈ items, g ∣ item.weight)
    (capacity target : Nat) :
    subsetFeasible items capacity target ↔
      subsetFeasible (scaleItems g items) (capacity / g) target := by
  constructor
  · rintro ⟨weight, value, hchosen, hfits, htarget⟩
    obtain ⟨scaledWeight, hscaled, hscale⟩ :=
      (scaleOutcome_iff g items hdiv weight value).mp hchosen
    have hweightDiv : g ∣ weight := ⟨scaledWeight, hscale.symm⟩
    have hfitsScaled := (fits_iff_scaled g weight capacity hweightDiv).mp hfits
    have hquotient : weight / g = scaledWeight := by
      rw [← hscale, Nat.mul_div_cancel_left scaledWeight hpos]
    rw [hquotient] at hfitsScaled
    exact ⟨scaledWeight, value, hscaled, hfitsScaled, htarget⟩
  · rintro ⟨scaledWeight, value, hscaled, hfitsScaled, htarget⟩
    have hchosen : subsetOutcome items (g * scaledWeight) value :=
      (scaleOutcome_iff g items hdiv (g * scaledWeight) value).mpr
        ⟨scaledWeight, hscaled, rfl⟩
    have hweightDiv : g ∣ g * scaledWeight := ⟨scaledWeight, rfl⟩
    have hfits : g * scaledWeight ≤ capacity := by
      have hquotient : (g * scaledWeight) / g ≤ capacity / g := by
        rw [Nat.mul_div_cancel_left scaledWeight hpos]
        exact hfitsScaled
      exact (fits_iff_scaled g (g * scaledWeight) capacity hweightDiv).mpr hquotient
    exact ⟨g * scaledWeight, value, hchosen, hfits, htarget⟩

/-!
Exact baseline-plus-deviation representation. If every item weight is at
least `base`, a chosen subset has weight `count * base + deviation`.
-/

def shiftedStats (base : Nat) : List Item → Nat → Nat → Nat → Prop
  | [], count, deviation, value => count = 0 ∧ deviation = 0 ∧ value = 0
  | item :: rest, count, deviation, value =>
      shiftedStats base rest count deviation value ∨
        ∃ tailCount tailDeviation tailValue,
          shiftedStats base rest tailCount tailDeviation tailValue ∧
            count = tailCount + 1 ∧
            deviation = (item.weight - base) + tailDeviation ∧
            value = item.value + tailValue

theorem shift_decompose (base weight count deviation : Nat) (hfit : base ≤ weight) :
    weight + (count * base + deviation) =
      (count + 1) * base + ((weight - base) + deviation) := by
  have hweight : base + (weight - base) = weight := by
    calc
      base + (weight - base) = (weight - base) + base := Nat.add_comm _ _
      _ = weight := Nat.sub_add_cancel hfit
  rw [← hweight, Nat.add_mul]
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem subset_shifted_iff (base : Nat) (items : List Item)
    (hfit : ∀ item ∈ items, base ≤ item.weight)
    (weight value : Nat) :
    subsetOutcome items weight value ↔
      ∃ count deviation,
        shiftedStats base items count deviation value ∧
          weight = count * base + deviation := by
  induction items generalizing weight value with
  | nil =>
      simp only [subsetOutcome, shiftedStats]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, 0, ⟨rfl, rfl, rfl⟩, by simp⟩
      · rintro ⟨count, deviation, ⟨hc, hd, hv⟩, hweight⟩
        subst count
        subst deviation
        have hw0 : weight = 0 := by simpa using hweight
        subst weight
        exact ⟨by simp, hv⟩
  | cons item rest ih =>
      have itemFit := hfit item (by simp)
      have restFit : ∀ other ∈ rest, base ≤ other.weight := by
        intro other member
        exact hfit other (by simp [member])
      constructor
      · intro h
        rcases h with skip | ⟨tailWeight, tailValue, tailOk, rfl, rfl⟩
        · obtain ⟨count, deviation, hstats, hweight⟩ :=
            (ih restFit weight value).mp skip
          exact ⟨count, deviation, Or.inl hstats, hweight⟩
        · obtain ⟨count, deviation, hstats, htailWeight⟩ :=
            (ih restFit tailWeight tailValue).mp tailOk
          refine ⟨count + 1, (item.weight - base) + deviation,
            Or.inr ?_, ?_⟩
          · exact ⟨count, deviation, tailValue, hstats, rfl, rfl, rfl⟩
          · rw [htailWeight]
            exact shift_decompose base item.weight count deviation itemFit
      · rintro ⟨count, deviation, hstats, hweight⟩
        rcases hstats with skip | ⟨tailCount, tailDeviation, tailValue, htail, rfl, rfl, rfl⟩
        · exact Or.inl ((ih restFit weight value).mpr ⟨count, deviation, skip, hweight⟩)
        · have hchosen :
              subsetOutcome rest (tailCount * base + tailDeviation) tailValue :=
            (ih restFit (tailCount * base + tailDeviation) tailValue).mpr
              ⟨tailCount, tailDeviation, htail, rfl⟩
          refine Or.inr ⟨tailCount * base + tailDeviation, tailValue, hchosen, ?_, rfl⟩
          calc
            weight = (tailCount + 1) * base + ((item.weight - base) + tailDeviation) := hweight
            _ = item.weight + (tailCount * base + tailDeviation) := by
              symm
              exact shift_decompose base item.weight tailCount tailDeviation itemFit

/-!
For one fixed count/deviation cell, the greatest reachable value is enough
for a threshold decision. This states the semantic pruning rule; it does not
verify how the Rust table computes that greatest value.
-/

def isMaximumShiftedValue (base : Nat) (items : List Item)
    (count deviation maximum : Nat) : Prop :=
  shiftedStats base items count deviation maximum ∧
    ∀ value, shiftedStats base items count deviation value → value ≤ maximum

theorem keeping_maximum_preserves_threshold (base : Nat) (items : List Item)
    (count deviation maximum target : Nat)
    (hmax : isMaximumShiftedValue base items count deviation maximum) :
    (∃ value, shiftedStats base items count deviation value ∧ target ≤ value) ↔
      target ≤ maximum := by
  constructor
  · rintro ⟨value, hstate, htarget⟩
    exact Nat.le_trans htarget (hmax.2 value hstate)
  · intro htarget
    exact ⟨maximum, hmax.1, htarget⟩
