import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/
/- A fresh unit-forced tag makes every added positive-tag clause redundant. -/

namespace SymmetryPadding

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev Formula := List Clause

def literalSatisfied (assignment : Nat → Bool) (literal : Literal) : Prop :=
  assignment literal.1 = literal.2

def clauseSatisfied (assignment : Nat → Bool) (clause : Clause) : Prop :=
  ∃ literal ∈ clause, literalSatisfied assignment literal

def formulaSatisfied (assignment : Nat → Bool) (formula : Formula) : Prop :=
  ∀ clause ∈ formula, clauseSatisfied assignment clause

def paddingClauses (tag : Nat) (edges : List (Nat × Nat)) : Formula :=
  edges.map fun (left, right) => [(tag, true), (left, true), (right, true)]

def paddedFormula (tag : Nat) (base : Formula) (edges : List (Nat × Nat)) : Formula :=
  base ++ ([[(tag, true)]] ++ paddingClauses tag edges)

def FreshTag (tag : Nat) (base : Formula) : Prop :=
  ∀ clause, clause ∈ base → ∀ literal, literal ∈ clause → literal.1 ≠ tag

def forceTag (assignment : Nat → Bool) (tag : Nat) : Nat → Bool :=
  fun index => if index = tag then true else assignment index

theorem formulaSatisfied_append_iff (assignment : Nat → Bool) (left right : Formula) :
    formulaSatisfied assignment (left ++ right) ↔
      formulaSatisfied assignment left ∧ formulaSatisfied assignment right := by
  constructor
  · intro h
    constructor
    · intro clause hClause
      exact h clause (by simp [hClause])
    · intro clause hClause
      exact h clause (by simp [hClause])
  · rintro ⟨hLeft, hRight⟩ clause hClause
    have hMembership : clause ∈ left ∨ clause ∈ right := by
      simpa using hClause
    cases hMembership with
    | inl h => exact hLeft clause h
    | inr h => exact hRight clause h

theorem unitTag_satisfied_iff (assignment : Nat → Bool) (tag : Nat) :
    formulaSatisfied assignment [[(tag, true)]] ↔ assignment tag = true := by
  simp [formulaSatisfied, clauseSatisfied, literalSatisfied]

theorem padding_satisfied_of_tag (assignment : Nat → Bool) (tag : Nat)
    (edges : List (Nat × Nat)) (hTag : assignment tag = true) :
    formulaSatisfied assignment (paddingClauses tag edges) := by
  intro clause hClause
  rcases List.mem_map.mp hClause with ⟨edge, hEdge, hEq⟩
  subst clause
  refine ⟨(tag, true), ?_, hTag⟩
  simp

theorem tag_and_padding_satisfied_iff (assignment : Nat → Bool) (tag : Nat)
    (edges : List (Nat × Nat)) :
    formulaSatisfied assignment ([[ (tag, true) ]] ++ paddingClauses tag edges) ↔
      assignment tag = true := by
  rw [formulaSatisfied_append_iff, unitTag_satisfied_iff]
  constructor
  · rintro ⟨hTag, _⟩
    exact hTag
  · intro hTag
    exact ⟨hTag, padding_satisfied_of_tag assignment tag edges hTag⟩

theorem formulaSatisfied_forceTag_iff (assignment : Nat → Bool) (tag : Nat)
    (base : Formula) (hFresh : FreshTag tag base) :
    formulaSatisfied (forceTag assignment tag) base ↔ formulaSatisfied assignment base := by
  constructor
  · intro h clause hClause
    rcases h clause hClause with ⟨literal, hLiteral, hSat⟩
    have hVar := hFresh clause hClause literal hLiteral
    have hEval : forceTag assignment tag literal.1 = assignment literal.1 := by
      simp [forceTag, hVar]
    refine ⟨literal, hLiteral, ?_⟩
    change assignment literal.1 = literal.2
    change forceTag assignment tag literal.1 = literal.2 at hSat
    exact hEval.symm.trans hSat
  · intro h clause hClause
    rcases h clause hClause with ⟨literal, hLiteral, hSat⟩
    have hVar := hFresh clause hClause literal hLiteral
    have hEval : forceTag assignment tag literal.1 = assignment literal.1 := by
      simp [forceTag, hVar]
    refine ⟨literal, hLiteral, ?_⟩
    change forceTag assignment tag literal.1 = literal.2
    change assignment literal.1 = literal.2 at hSat
    exact hEval.trans hSat

theorem padded_formula_satisfied_iff (assignment : Nat → Bool) (tag : Nat)
    (base : Formula) (edges : List (Nat × Nat)) :
    formulaSatisfied assignment (paddedFormula tag base edges) ↔
      formulaSatisfied assignment base ∧ assignment tag = true := by
  unfold paddedFormula
  rw [formulaSatisfied_append_iff, tag_and_padding_satisfied_iff]

theorem sat_padding_iff (tag : Nat) (base : Formula) (edges : List (Nat × Nat))
    (hFresh : FreshTag tag base) :
    (∃ assignment, formulaSatisfied assignment base) ↔
      ∃ assignment, formulaSatisfied assignment (paddedFormula tag base edges) := by
  constructor
  · rintro ⟨assignment, hBase⟩
    let tagged := forceTag assignment tag
    have hBaseTagged : formulaSatisfied tagged base :=
      (formulaSatisfied_forceTag_iff assignment tag base hFresh).mpr hBase
    have hTag : tagged tag = true := by simp [tagged, forceTag]
    refine ⟨tagged, ?_⟩
    exact (padded_formula_satisfied_iff tagged tag base edges).2 ⟨hBaseTagged, hTag⟩
  · rintro ⟨assignment, hPadded⟩
    have hParts := (padded_formula_satisfied_iff assignment tag base edges).1 hPadded
    exact ⟨assignment, hParts.1⟩

#print axioms sat_padding_iff

end SymmetryPadding
