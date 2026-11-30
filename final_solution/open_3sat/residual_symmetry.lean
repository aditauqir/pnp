/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

After a partial assignment, deleting satisfied clauses and assigned-false
literals preserves exactly the satisfying extensions. This is the semantic
step used before retrying the symmetry prepass inside DPLL.
-/

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev Formula := List Clause

def literalSatisfied (assignment : Nat → Bool) (literal : Literal) : Prop :=
  assignment literal.1 = literal.2

def clauseSatisfied (assignment : Nat → Bool) (clause : Clause) : Prop :=
  ∃ literal ∈ clause, literalSatisfied assignment literal

def formulaSatisfied (assignment : Nat → Bool) (formula : Formula) : Prop :=
  ∀ clause ∈ formula, clauseSatisfied assignment clause

theorem formulaSatisfied_cons_iff (assignment : Nat → Bool) (clause : Clause)
    (rest : Formula) :
    formulaSatisfied assignment (clause :: rest) ↔
      clauseSatisfied assignment clause ∧ formulaSatisfied assignment rest := by
  simp [formulaSatisfied]

theorem clauseSatisfied_cons_iff (assignment : Nat → Bool) (literal : Literal)
    (rest : Clause) :
    clauseSatisfied assignment (literal :: rest) ↔
      literalSatisfied assignment literal ∨ clauseSatisfied assignment rest := by
  simp [clauseSatisfied]

def extendsPartial (known : Nat → Option Bool) (assignment : Nat → Bool) : Prop :=
  ∀ varIndex value, known varIndex = some value → assignment varIndex = value

def reduceClause (known : Nat → Option Bool) : Clause → Option Clause
  | [] => some []
  | literal :: rest =>
      match known literal.1 with
      | some value =>
          if value = literal.2 then none else reduceClause known rest
      | none =>
          (reduceClause known rest).map (fun remainder => literal :: remainder)

def residualFormula (known : Nat → Option Bool) : Formula → Formula
  | [] => []
  | clause :: rest =>
      match reduceClause known clause with
      | none => residualFormula known rest
      | some remainder => remainder :: residualFormula known rest

theorem reduceClause_correct (known : Nat → Option Bool) (assignment : Nat → Bool)
    (clause : Clause) (hExt : extendsPartial known assignment) :
    clauseSatisfied assignment clause ↔
      match reduceClause known clause with
      | none => True
      | some remainder => clauseSatisfied assignment remainder := by
  induction clause with
  | nil => simp [reduceClause, clauseSatisfied]
  | cons literal rest ih =>
      cases hPartial : known literal.1 with
      | none =>
          cases hReduced : reduceClause known rest with
          | none =>
              have hIh : clauseSatisfied assignment rest ↔ True := by
                simpa [hReduced] using ih
              have hRest : clauseSatisfied assignment rest := by
                exact hIh.mpr True.intro
              simp only [reduceClause, hPartial, hReduced, Option.map]
              simp only [clauseSatisfied_cons_iff]
              constructor
              · intro _
                exact True.intro
              · intro _
                exact Or.inr hRest
          | some remainder =>
              have hTail : clauseSatisfied assignment rest ↔
                  clauseSatisfied assignment remainder := by
                simpa [hReduced] using ih
              simp only [reduceClause, hPartial, hReduced, Option.map]
              simp only [clauseSatisfied_cons_iff]
              constructor
              · intro h
                cases h with
                | inl hLiteral => exact Or.inl hLiteral
                | inr hRest => exact Or.inr (hTail.mp hRest)
              · intro h
                cases h with
                | inl hLiteral => exact Or.inl hLiteral
                | inr hRest => exact Or.inr (hTail.mpr hRest)
      | some value =>
          by_cases hValue : value = literal.2
          · have hAssignment := hExt literal.1 value hPartial
            subst value
            simp only [reduceClause, hPartial]
            simp only [clauseSatisfied_cons_iff]
            constructor
            · intro _
              exact True.intro
            · intro _
              exact Or.inl (by simpa [literalSatisfied] using hAssignment)
          · have hAssignment : assignment literal.1 ≠ literal.2 := by
              rw [hExt literal.1 value hPartial]
              exact hValue
            have hTail : clauseSatisfied assignment rest ↔
                match reduceClause known rest with
                | none => True
                | some remainder => clauseSatisfied assignment remainder := ih
            have hLiteral : ¬ literalSatisfied assignment literal := by
              simpa [literalSatisfied] using hAssignment
            simp only [reduceClause, hPartial, ite_eq_right hValue]
            simp only [clauseSatisfied_cons_iff]
            constructor
            · intro h
              cases h with
              | inl hHead => exact False.elim (hLiteral hHead)
              | inr hRest => exact hTail.mp hRest
            · intro hRest
              exact Or.inr (hTail.mpr hRest)

theorem residualFormula_correct (known : Nat → Option Bool) (assignment : Nat → Bool)
    (formula : Formula) (hExt : extendsPartial known assignment) :
    formulaSatisfied assignment formula ↔
      formulaSatisfied assignment (residualFormula known formula) := by
  induction formula with
  | nil => simp [formulaSatisfied, residualFormula]
  | cons clause rest ih =>
      cases hReduced : reduceClause known clause with
      | none =>
          have hClause : clauseSatisfied assignment clause := by
            have h := reduceClause_correct known assignment clause hExt
            exact h.mpr (by simp [hReduced])
          simp only [formulaSatisfied_cons_iff, residualFormula, hReduced]
          simp [hClause, ih]
      | some remainder =>
          have hClause : clauseSatisfied assignment clause ↔
              clauseSatisfied assignment remainder := by
            simpa [hReduced] using reduceClause_correct known assignment clause hExt
          simp only [formulaSatisfied_cons_iff, residualFormula, hReduced]
          simp [hClause, ih]

theorem residualFormula_satisfiability_iff (known : Nat → Option Bool)
    (formula : Formula) :
    (∃ assignment, extendsPartial known assignment ∧ formulaSatisfied assignment formula) ↔
      ∃ assignment, extendsPartial known assignment ∧
        formulaSatisfied assignment (residualFormula known formula) := by
  constructor
  · rintro ⟨assignment, hExt, hSat⟩
    exact ⟨assignment, hExt, (residualFormula_correct known assignment formula hExt).mp hSat⟩
  · rintro ⟨assignment, hExt, hSat⟩
    exact ⟨assignment, hExt, (residualFormula_correct known assignment formula hExt).mpr hSat⟩

#print axioms residualFormula_satisfiability_iff
