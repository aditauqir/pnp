/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

The search uses a proper coloring of each candidate graph. A clique can take
at most one vertex of each color. This file proves that finite counting bound
in Lean core. It does not verify the Rust coloring routine or its search.
-/

import Lean

/- Remove one natural number from an ordered range, closing the resulting gap. -/
def skipValue (removed value : Nat) : Nat :=
  if value < removed then value else value - 1

theorem skipValue_lt {q removed value : Nat}
    (hremoved : removed < q + 1) (hvalue : value < q + 1)
    (hne : value ≠ removed) :
    skipValue removed value < q := by
  unfold skipValue
  by_cases hlt : value < removed
  · simp [hlt]
    omega
  · simp [hlt]
    omega

theorem skipValue_injective_away {removed left right : Nat}
    (hleft : left ≠ removed) (hright : right ≠ removed)
    (heq : skipValue removed left = skipValue removed right) :
    left = right := by
  unfold skipValue at heq
  by_cases hl : left < removed <;> by_cases hr : right < removed
  · simpa [hl, hr] using heq
  · simp [hl, hr] at heq
    omega
  · simp [hl, hr] at heq
    omega
  · simp [hl, hr] at heq
    omega

theorem nodup_map_of_injective_on {α β : Type} (f : α → β) :
    ∀ xs : List α, xs.Nodup →
      (∀ x, x ∈ xs → ∀ y, y ∈ xs → f x = f y → x = y) →
      (xs.map f).Nodup := by
  intro xs
  induction xs with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro hnd hinj
    rcases List.nodup_cons.mp hnd with ⟨hxNot, htail⟩
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
      have hxy := hinj y (by simp [hy]) x (by simp) heq
      subst y
      exact hxNot hy
    · apply ih htail
      intro a ha b hb hab
      exact hinj a (by simp [ha]) b (by simp [hb]) hab

/- A list of distinct naturals below q has length at most q. The induction
   removes its head value and compresses every other value around that gap. -/
theorem nodup_bounded_length_le :
    ∀ q : Nat, ∀ xs : List Nat, xs.Nodup →
      (∀ x, x ∈ xs → x < q) → xs.length ≤ q := by
  intro q
  induction q with
  | zero =>
    intro xs hnd hlt
    cases xs with
    | nil => simp
    | cons x xs =>
      have hx := hlt x (by simp)
      omega
  | succ q ih =>
    intro xs hnd hlt
    cases xs with
    | nil => simp
    | cons removed tail =>
      rcases List.nodup_cons.mp hnd with ⟨hremovedNotTail, htailNodup⟩
      have hremovedLt : removed < q + 1 := by simpa using hlt removed (by simp)
      let compress := skipValue removed
      have compressedNodup : (tail.map compress).Nodup := by
        apply nodup_map_of_injective_on compress tail htailNodup
        intro left hleftMem right hrightMem heq
        have hleftNe : left ≠ removed := by
          intro hleftEq
          exact hremovedNotTail (hleftEq ▸ hleftMem)
        have hrightNe : right ≠ removed := by
          intro hrightEq
          exact hremovedNotTail (hrightEq ▸ hrightMem)
        exact skipValue_injective_away (removed := removed) hleftNe hrightNe heq
      have compressedBound : ∀ x, x ∈ tail.map compress → x < q := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        have hyBound : y < q + 1 := by
          apply hlt y
          simp [hy]
        have hyNotRemoved : y ≠ removed := by
          intro heq
          subst y
          exact hremovedNotTail hy
        exact skipValue_lt hremovedLt hyBound hyNotRemoved
      have hlength := ih (tail.map compress) compressedNodup compressedBound
      simp only [List.length_map] at hlength
      simp only [List.length_cons]
      omega

theorem ofFn_nodup_of_injective {α : Type} :
    ∀ {n : Nat} (f : Fin n → α), Function.Injective f →
      (List.ofFn f).Nodup := by
  intro n
  induction n with
  | zero =>
    intro f _
    simp [List.ofFn]
  | succ n ih =>
    intro f hinj
    have split :
        List.ofFn f = f 0 :: List.ofFn (fun i : Fin n => f i.succ) := by
      simp [List.ofFn, Fin.foldr_succ]
    rw [split]
    apply List.nodup_cons.mpr
    constructor
    · intro hmem
      rcases List.mem_ofFn.mp hmem with ⟨i, hi⟩
      exact Fin.succ_ne_zero i (hinj hi)
    · apply ih
      intro i j hij
      apply Fin.ext
      have hval := congrArg Fin.val (hinj hij)
      simpa using hval

theorem fin_injective_implies_le {k q : Nat}
    (f : Fin k → Fin q) (hinj : Function.Injective f) : k ≤ q := by
  let values : Fin k → Nat := fun i => (f i).val
  have valuesInjective : Function.Injective values := by
    intro i j h
    apply hinj
    exact Fin.ext h
  let valuesList := List.ofFn values
  have valuesNodup : valuesList.Nodup :=
    ofFn_nodup_of_injective values valuesInjective
  have valuesBounded : ∀ x, x ∈ valuesList → x < q := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i, hi⟩
    rw [← hi]
    exact (f i).isLt
  have hlength := nodup_bounded_length_le q valuesList valuesNodup valuesBounded
  simpa [valuesList, List.length_ofFn] using hlength

theorem clique_colors_injective
    {n q k : Nat}
    (adjacent : Fin n → Fin n → Prop)
    (color : Fin n → Fin q)
    (vertices : Fin k → Fin n)
    (clique : ∀ i j, i ≠ j → adjacent (vertices i) (vertices j))
    (proper : ∀ x y, adjacent x y → color x ≠ color y) :
    Function.Injective (fun i : Fin k => color (vertices i)) := by
  intro i j sameColor
  by_cases sameIndex : i = j
  · exact sameIndex
  · exact False.elim
      ((proper (vertices i) (vertices j) (clique i j sameIndex)) sameColor)

theorem clique_size_le_color_count
    {n q k : Nat}
    (adjacent : Fin n → Fin n → Prop)
    (color : Fin n → Fin q)
    (vertices : Fin k → Fin n)
    (clique : ∀ i j, i ≠ j → adjacent (vertices i) (vertices j))
    (proper : ∀ x y, adjacent x y → color x ≠ color y) :
    k ≤ q := by
  apply fin_injective_implies_le
  exact clique_colors_injective adjacent color vertices clique proper

/- The intervals of a clique in a path decomposition pairwise overlap.
   This finite interval fact says they all share one bag index. -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem member_le_listMax : ∀ {xs : List Nat} {x : Nat},
    x ∈ xs → x ≤ listMax xs := by
  intro xs
  induction xs with
  | nil =>
      intro x hx
      simp at hx
  | cons a as ih =>
      intro x hx
      rcases List.mem_cons.mp hx with hhead | htail
      · subst x
        simp [listMax, Nat.le_max_left]
      · have h := ih htail
        simp [listMax]
        exact Nat.le_trans h (Nat.le_max_right _ _)

theorem listMax_mem_of_ne_nil : ∀ {xs : List Nat},
    xs ≠ [] → listMax xs ∈ xs := by
  intro xs hne
  cases xs with
  | nil => contradiction
  | cons x xs =>
      by_cases h : listMax xs ≤ x
      · simp [listMax, Nat.max_eq_left h]
      · have htailNe : xs ≠ [] := by
          intro he
          subst xs
          simp [listMax] at h
        have htail := listMax_mem_of_ne_nil htailNe
        have hlt : x < listMax xs := by omega
        have hmax : max x (listMax xs) = listMax xs :=
          Nat.max_eq_right (Nat.le_of_lt hlt)
        rw [listMax, hmax]
        exact List.mem_cons_of_mem x htail

theorem pairwise_intervals_have_common_point {n : Nat}
    (lo hi : Fin n → Nat) (hpair : ∀ i j, lo i ≤ hi j) :
    ∃ t, ∀ i, lo i ≤ t ∧ t ≤ hi i := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, fun i => Fin.elim0 i⟩
  · let lows : List Nat := List.ofFn lo
    have hne : lows ≠ [] := by
      intro he
      have hlen := congrArg List.length he
      simp [lows] at hlen
      omega
    let t := listMax lows
    have htmem : t ∈ lows := listMax_mem_of_ne_nil hne
    obtain ⟨imax, himax⟩ := List.mem_ofFn.mp (by simpa [lows] using htmem)
    refine ⟨t, ?_⟩
    intro i
    constructor
    · have hmem : lo i ∈ lows := by
        apply List.mem_ofFn.mpr
        exact ⟨i, rfl⟩
      exact member_le_listMax hmem
    · rw [← himax]
      exact hpair imax i

theorem clique_fits_path_bag {v k : Nat}
    (adjacent : Fin v → Fin v → Prop)
    (lo hi : Fin v → Nat) (vertices : Fin k → Fin v)
    (valid : ∀ x, lo x ≤ hi x)
    (edge_overlap : ∀ x y, adjacent x y → lo x ≤ hi y)
    (clique : ∀ i j, i ≠ j → adjacent (vertices i) (vertices j)) :
    ∃ t, ∀ i, lo (vertices i) ≤ t ∧ t ≤ hi (vertices i) := by
  apply pairwise_intervals_have_common_point
  intro i j
  by_cases h : i = j
  · subst j
    exact valid (vertices i)
  · exact edge_overlap _ _ (clique i j h)
