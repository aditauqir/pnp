/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

These lemmas check DPLL rules: assigning a pure literal preserves
satisfiability, a unit clause forces its literal value, and trying both values
of a branch variable preserves completeness.
They do not formalize the Rust program or prove a polynomial runtime.
-/

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev Formula := List Clause

def setValue (assignment : Nat → Bool) (varIndex : Nat) (value : Bool) : Nat → Bool :=
  fun queriedIndex => if queriedIndex = varIndex then value else assignment queriedIndex

def literalTrue (assignment : Nat → Bool) (literal : Literal) : Prop :=
  assignment literal.1 = literal.2

def satisfiesFormula (assignment : Nat → Bool) (formula : Formula) : Prop :=
  ∀ clause ∈ formula, ∃ literal ∈ clause, literalTrue assignment literal

def pureFor (formula : Formula) (varIndex : Nat) (value : Bool) : Prop :=
  ∀ clause ∈ formula, ∀ literal ∈ clause,
    literal.1 = varIndex → literal.2 = value

/- Setting a variable to its only polarity cannot break a satisfied formula. -/
theorem pureUpdatePreserves (formula : Formula) (assignment : Nat → Bool)
    (varIndex : Nat) (value : Bool)
    (pure : pureFor formula varIndex value)
    (satisfied : satisfiesFormula assignment formula) :
    satisfiesFormula (setValue assignment varIndex value) formula := by
  intro clause inFormula
  obtain ⟨literal, inClause, truth⟩ := satisfied clause inFormula
  by_cases sameVariable : literal.1 = varIndex
  · refine ⟨literal, inClause, ?_⟩
    have literalValue := pure clause inFormula literal inClause sameVariable
    change (if literal.1 = varIndex then value else assignment literal.1) = literal.2
    simp [sameVariable, literalValue]
  · refine ⟨literal, inClause, ?_⟩
    change (if literal.1 = varIndex then value else assignment literal.1) = literal.2
    simp [sameVariable]
    change assignment literal.1 = literal.2 at truth
    exact truth

/- Therefore the formula has a model exactly when it has one after the update. -/
theorem pureUpdatePreservesSatisfiability (formula : Formula)
    (varIndex : Nat) (value : Bool)
    (pure : pureFor formula varIndex value) :
    (∃ assignment, satisfiesFormula assignment formula) ↔
      (∃ assignment,
        satisfiesFormula (setValue assignment varIndex value) formula) := by
  constructor
  · rintro ⟨assignment, satisfied⟩
    exact ⟨assignment, pureUpdatePreserves formula assignment varIndex value pure satisfied⟩
  · rintro ⟨assignment, satisfied⟩
    exact ⟨setValue assignment varIndex value, satisfied⟩

/- A satisfied singleton clause fixes the value of its variable. -/
theorem unitClauseForcesValue (formula : Formula) (assignment : Nat → Bool)
    (literal : Literal) (unitClause : [literal] ∈ formula)
    (satisfied : satisfiesFormula assignment formula) :
    assignment literal.1 = literal.2 := by
  obtain ⟨found, inUnitClause, truth⟩ := satisfied [literal] unitClause
  simp only [List.mem_singleton] at inUnitClause
  subst found
  exact truth

/- Updating a forced unit value leaves the satisfying assignment unchanged. -/
theorem unitUpdatePreserves (formula : Formula) (assignment : Nat → Bool)
    (literal : Literal) (unitClause : [literal] ∈ formula)
    (satisfied : satisfiesFormula assignment formula) :
    satisfiesFormula (setValue assignment literal.1 literal.2) formula := by
  have forced := unitClauseForcesValue formula assignment literal unitClause satisfied
  have sameAssignment : setValue assignment literal.1 literal.2 = assignment := by
    funext queriedIndex
    by_cases sameVariable : queriedIndex = literal.1
    · subst queriedIndex
      simp [setValue, forced]
    · change (if queriedIndex = literal.1 then literal.2 else assignment queriedIndex) =
        assignment queriedIndex
      simp [sameVariable]
  rw [sameAssignment]
  exact satisfied

/- Trying both Boolean values of a branch variable preserves completeness. -/
theorem branchPreservesSatisfiability (formula : Formula) (varIndex : Nat) :
    (∃ assignment, satisfiesFormula assignment formula) ↔
      (∃ assignment, assignment varIndex = false ∧
        satisfiesFormula assignment formula) ∨
      (∃ assignment, assignment varIndex = true ∧
        satisfiesFormula assignment formula) := by
  constructor
  · rintro ⟨assignment, satisfied⟩
    cases value : assignment varIndex with
    | false => exact Or.inl ⟨assignment, value, satisfied⟩
    | true => exact Or.inr ⟨assignment, value, satisfied⟩
  · rintro (⟨assignment, _, satisfied⟩ | ⟨assignment, _, satisfied⟩)
    · exact ⟨assignment, satisfied⟩
    · exact ⟨assignment, satisfied⟩

/- A full binary branch tree over n variables has 2^(n+1)-1 nodes. -/
def fullBranchNodes : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + 2 * fullBranchNodes n

theorem fullBranchNodes_plus_one (n : Nat) :
    fullBranchNodes n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
      rw [fullBranchNodes]
      calc
        1 + 2 * fullBranchNodes n + 1 = 2 * (fullBranchNodes n + 1) := by omega
        _ = 2 * 2 ^ (n + 1) := by rw [inductionHypothesis]
        _ = 2 ^ (n + 2) := by
          have exponent : n + 2 = (n + 1) + 1 := by omega
          rw [exponent, Nat.pow_succ]
          omega
