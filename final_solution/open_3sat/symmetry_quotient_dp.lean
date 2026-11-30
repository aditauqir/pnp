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
#print axioms SymmetryQuotientDP.width_three_chain_unsat

end SymmetryQuotientDP
