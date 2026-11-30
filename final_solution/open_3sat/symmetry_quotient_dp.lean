import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/
/- Check the count-factor core for the 3-CNF chain family. -/

namespace SymmetryQuotientDP

def projectCountDomain {α : Type} (domain : List α)
    (body : List α → Bool) (rest : List α) : Bool :=
  domain.any fun value => body (value :: rest)

theorem projectCountDomain_iff_exists {α : Type} (domain : List α)
    (body : List α → Bool) (rest : List α) :
    projectCountDomain domain body rest = true ↔
      ∃ value, value ∈ domain ∧ body (value :: rest) = true := by
  simp [projectCountDomain]

def eliminateCountDomains {α : Type} : Nat → List α → (List α → Bool) → Bool
  | 0, _, body => body []
  | n + 1, domain, body => eliminateCountDomains n domain (projectCountDomain domain body)

theorem eliminateCountDomains_iff_exists {α : Type} (n : Nat) (domain : List α)
    (body : List α → Bool) :
    eliminateCountDomains n domain body = true ↔
      ∃ assignment : List α, assignment.length = n ∧ body assignment = true ∧
        ∀ value, value ∈ assignment → value ∈ domain := by
  induction n generalizing body with
  | zero =>
      constructor
      · intro h
        refine ⟨[], rfl, h, ?_⟩
        intro value hvalue
        simp at hvalue
      · rintro ⟨assignment, hlength, hbody, _⟩
        cases assignment with
        | nil => exact hbody
        | cons value rest => simp at hlength
  | succ n ih =>
      rw [eliminateCountDomains, ih]
      constructor
      · rintro ⟨rest, hlength, hprojected, hrestDomain⟩
        rcases (projectCountDomain_iff_exists domain body rest).1 hprojected with
          ⟨value, hvalueDomain, hbody⟩
        refine ⟨value :: rest, by simp [hlength], hbody, ?_⟩
        intro item hitem
        simp only [List.mem_cons] at hitem
        rcases hitem with hhead | htail
        · simpa [hhead] using hvalueDomain
        · exact hrestDomain item htail
      · rintro ⟨assignment, hlength, hbody, hdomain⟩
        cases assignment with
        | nil => simp at hlength
        | cons value rest =>
            have hrestLength : rest.length = n := by simp at hlength; exact hlength
            have hvalueDomain : value ∈ domain := hdomain value (by simp)
            have hrestDomain : ∀ item, item ∈ rest → item ∈ domain := by
              intro item hitem
              exact hdomain item (by simp [hitem])
            refine ⟨rest, hrestLength, ?_, hrestDomain⟩
            exact (projectCountDomain_iff_exists domain body rest).2
              ⟨value, hvalueDomain, hbody⟩

def bitListCount : List Bool → Nat
  | [] => 0
  | false :: rest => bitListCount rest
  | true :: rest => bitListCount rest + 1

def bitCanonical : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, 0 => false :: bitCanonical n 0
  | n + 1, k + 1 => true :: bitCanonical n k

theorem bitListCount_le_length (values : List Bool) : bitListCount values ≤ values.length := by
  induction values with
  | nil => simp [bitListCount]
  | cons bit rest ih => cases bit <;> simp [bitListCount] <;> omega

theorem bitCanonical_length (n k : Nat) : (bitCanonical n k).length = n := by
  induction n generalizing k with
  | zero => simp [bitCanonical]
  | succ n ih => cases k <;> simp [bitCanonical, ih]

theorem bitListCount_canonical (n k : Nat) (hk : k ≤ n) :
    bitListCount (bitCanonical n k) = k := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [bitCanonical, bitListCount]
  | succ n ih =>
      cases k with
      | zero =>
          have h := ih 0 (Nat.zero_le n)
          simpa [bitCanonical, bitListCount] using h
      | succ k =>
          have hk' : k ≤ n := by omega
          have h := ih k hk'
          simpa [bitCanonical, bitListCount] using congrArg Nat.succ h

theorem list_count_true_eq (values : List Bool) :
    List.count true values = bitListCount values := by
  induction values with
  | nil => simp [bitListCount]
  | cons bit rest ih => cases bit <;> simp [bitListCount, ih]

theorem list_count_false_add_true (values : List Bool) :
    List.count false values + List.count true values = values.length := by
  induction values with
  | nil => simp
  | cons bit rest ih => cases bit <;> simp [List.length_cons] <;> omega

theorem bit_lists_perm_of_same_count {left right : List Bool}
    (hLength : left.length = right.length)
    (hCount : bitListCount left = bitListCount right) : left.Perm right := by
  apply (List.perm_iff_count).2
  intro bit
  cases bit with
  | true => simpa [list_count_true_eq] using hCount
  | false =>
      have hFalseLeft := list_count_false_add_true left
      have hFalseRight := list_count_false_add_true right
      have hTrue : List.count true left = List.count true right := by
        simpa [list_count_true_eq] using hCount
      omega

theorem bit_list_perm_to_canonical (values : List Bool) :
    values.Perm (bitCanonical values.length (bitListCount values)) := by
  apply bit_lists_perm_of_same_count
  · simp [bitCanonical_length]
  · symm
    exact bitListCount_canonical values.length (bitListCount values)
      (bitListCount_le_length values)

def RowwisePerm : List (List Bool) → List (List Bool) → Prop
  | [], [] => True
  | left :: lefts, right :: rights => left.Perm right ∧ RowwisePerm lefts rights
  | _, _ => False

def canonicalRows (rows : List (List Bool)) : List (List Bool) :=
  rows.map fun row => bitCanonical row.length (bitListCount row)

theorem rowwise_perm_to_canonical (rows : List (List Bool)) :
    RowwisePerm rows (canonicalRows rows) := by
  induction rows with
  | nil => trivial
  | cons row rest ih =>
      change row.Perm (bitCanonical row.length (bitListCount row)) ∧
        RowwisePerm rest (canonicalRows rest)
      exact ⟨bit_list_perm_to_canonical row, ih⟩

def RowwiseInvariant (predicate : List (List Bool) → Bool) : Prop :=
  ∀ left right, RowwisePerm left right → predicate left = predicate right

theorem sat_iff_class_count_representative
    (predicate : List (List Bool) → Bool) (invariant : RowwiseInvariant predicate) :
    (∃ rows, predicate rows = true) ↔
      ∃ rows, predicate (canonicalRows rows) = true := by
  constructor
  · rintro ⟨rows, hSat⟩
    refine ⟨rows, ?_⟩
    have hEqual := invariant rows (canonicalRows rows) (rowwise_perm_to_canonical rows)
    calc
      predicate (canonicalRows rows) = predicate rows := hEqual.symm
      _ = true := hSat
  · rintro ⟨rows, hSat⟩
    exact ⟨canonicalRows rows, hSat⟩

theorem bitListCount_complement (values : List Bool) :
    bitListCount (values.map not) = values.length - bitListCount values := by
  induction values with
  | nil => simp [bitListCount]
  | cons bit rest ih =>
      cases bit with
      | false =>
          simp only [List.map_cons, Bool.not_false, bitListCount, List.length_cons]
          rw [ih]
          have hcount := bitListCount_le_length rest
          omega
      | true =>
          simp only [List.map_cons, Bool.not_true, bitListCount, List.length_cons]
          rw [ih]
          have hcount := bitListCount_le_length rest
          omega

theorem bit_list_perm_or_complement_to_global_canonical (values : List Bool) :
    values.Perm (bitCanonical values.length
      (Nat.min (bitListCount values) (values.length - bitListCount values))) ∨
    (values.map not).Perm (bitCanonical values.length
      (Nat.min (bitListCount values) (values.length - bitListCount values))) := by
  by_cases h : bitListCount values ≤ values.length - bitListCount values
  · left
    have hmin : Nat.min (bitListCount values)
        (values.length - bitListCount values) = bitListCount values := Nat.min_eq_left h
    simpa [hmin] using bit_list_perm_to_canonical values
  · right
    have hweight : values.length - bitListCount values < bitListCount values := by omega
    have hmin : Nat.min (bitListCount values)
        (values.length - bitListCount values) = values.length - bitListCount values :=
      Nat.min_eq_right (Nat.le_of_lt hweight)
    simpa [List.length_map, bitListCount_complement, hmin] using
      bit_list_perm_to_canonical (values.map not)

theorem global_count_representative_le_half (n k : Nat) (hk : k ≤ n) :
    Nat.min k (n - k) ≤ n / 2 := by
  by_cases h : k ≤ n - k
  · have hhalf : k ≤ n / 2 := by omega
    simpa [Nat.min_eq_left h] using hhalf
  · have hweight : n - k < k := by omega
    have hhalf : n - k ≤ n / 2 := by omega
    simpa [Nat.min_eq_right (Nat.le_of_lt hweight)] using hhalf

def GlobalRowwise : List (List Bool) → List (List Bool) → Prop
  | [], [] => True
  | left :: lefts, right :: rights =>
      (left.Perm right ∨ (left.map not).Perm right) ∧ GlobalRowwise lefts rights
  | _, _ => False

def globalCanonicalRows (rows : List (List Bool)) : List (List Bool) :=
  rows.map fun row =>
    bitCanonical row.length (Nat.min (bitListCount row) (row.length - bitListCount row))

theorem rowwise_global_to_canonical (rows : List (List Bool)) :
    GlobalRowwise rows (globalCanonicalRows rows) := by
  induction rows with
  | nil => trivial
  | cons row rest ih =>
      simp only [globalCanonicalRows, List.map_cons, GlobalRowwise]
      exact ⟨bit_list_perm_or_complement_to_global_canonical row, ih⟩

def GlobalRowwiseInvariant (predicate : List (List Bool) → Bool) : Prop :=
  ∀ left right, GlobalRowwise left right → predicate left = predicate right

theorem sat_iff_global_complement_count_representative
    (predicate : List (List Bool) → Bool) (invariant : GlobalRowwiseInvariant predicate) :
    (∃ rows, predicate rows = true) ↔
      ∃ rows, predicate (globalCanonicalRows rows) = true := by
  constructor
  · rintro ⟨rows, hSat⟩
    refine ⟨rows, ?_⟩
    have hEqual := invariant rows (globalCanonicalRows rows) (rowwise_global_to_canonical rows)
    calc
      predicate (globalCanonicalRows rows) = predicate rows := hEqual.symm
      _ = true := hSat
  · rintro ⟨rows, hSat⟩
    exact ⟨globalCanonicalRows rows, hSat⟩

abbrev Triple := Bool × Bool × Bool

def bitCount (value : Bool) : Nat := if value then 1 else 0

def trueCount (values : Triple) : Nat :=
  bitCount values.1 + bitCount values.2.1 + bitCount values.2.2

def positiveClause (values : Triple) : Bool :=
  values.1 || values.2.1 || values.2.2

def negativeClause (values : Triple) : Bool :=
  !values.1 || !values.2.1 || !values.2.2

def crossImplications (left right : Triple) : Bool :=
  (!left.1 || right.1) && (!left.1 || right.2.1) && (!left.1 || right.2.2) &&
  (!left.2.1 || right.1) && (!left.2.1 || right.2.1) && (!left.2.1 || right.2.2) &&
  (!left.2.2 || right.1) && (!left.2.2 || right.2.1) && (!left.2.2 || right.2.2)

theorem positive_clause_count (values : Triple) :
    positiveClause values = true ↔ 1 ≤ trueCount values := by
  rcases values with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem negative_clause_count (values : Triple) :
    negativeClause values = true ↔ trueCount values ≤ 2 := by
  rcases values with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem cross_implications_count (left right : Triple) :
    crossImplications left right = true ↔
      trueCount left = 0 ∨ trueCount right = 3 := by
  rcases left with ⟨a, b, c⟩
  rcases right with ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;>
    cases d <;> cases e <;> cases f <;> decide

theorem width_three_chain_unsat (left right : Triple)
    (hPositive : positiveClause left = true)
    (hCross : crossImplications left right = true)
    (hNegative : negativeClause right = true) : False := by
  rcases (cross_implications_count left right).1 hCross with hEmpty | hFull
  · have hCount := (positive_clause_count left).1 hPositive
    omega
  · have hCount := (negative_clause_count right).1 hNegative
    omega

theorem width_three_chain_sat_partner :
    ∃ left right : Triple,
      positiveClause left = true ∧ crossImplications left right = true := by
  refine ⟨(true, false, false), (true, true, true), ?_, ?_⟩ <;> decide

def positiveTriplesHold (m count : Nat) : Prop := m - 2 ≤ count

def implicationFactor (left right m : Nat) : Prop := left = 0 ∨ right = m

def negativeTriplesHold (count : Nat) : Prop := count ≤ 2

theorem endpoint_conflict (m left right : Nat) (hm : 3 ≤ m)
    (hPositive : positiveTriplesHold m left)
    (hImplication : implicationFactor left right m)
    (hNegative : negativeTriplesHold right) : False := by
  rcases hImplication with hEmpty | hFull
  · unfold positiveTriplesHold at hPositive
    omega
  · unfold negativeTriplesHold at hNegative
    omega

theorem no_bad_two_class_counts (m : Nat) (hm : 3 ≤ m) :
    ¬ ∃ left right,
      positiveTriplesHold m left ∧
      implicationFactor left right m ∧
      negativeTriplesHold right := by
  rintro ⟨left, right, hPositive, hImplication, hNegative⟩
  exact endpoint_conflict m left right hm hPositive hImplication hNegative

theorem no_endpoint_model (m : Nat) (hm : 3 ≤ m) :
    ∃ left right,
      positiveTriplesHold m left ∧
      implicationFactor left right m := by
  refine ⟨m, m, ?_, ?_⟩
  · unfold positiveTriplesHold
    omega
  · right
    rfl

example : ∀ left right : Fin 4,
    ¬ (2 ≤ left.val ∧ (left.val = 0 ∨ right.val = 3) ∧ right.val ≤ 2) := by
  decide

#print axioms SymmetryQuotientDP.endpoint_conflict
#print axioms SymmetryQuotientDP.no_bad_two_class_counts
#print axioms SymmetryQuotientDP.eliminateCountDomains_iff_exists
#print axioms SymmetryQuotientDP.sat_iff_class_count_representative
#print axioms SymmetryQuotientDP.sat_iff_global_complement_count_representative
#print axioms SymmetryQuotientDP.width_three_chain_unsat

end SymmetryQuotientDP
