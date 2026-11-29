/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This proves the choice form of the 3-SAT to CLIQUE reduction. A clique picks
one literal occurrence from every clause, and picked literals do not conflict.
It does not prove that CLIQUE has a fast solver.
-/

abbrev Literal := Nat × Bool
abbrev Vertex (n : Nat) := Fin n × Literal

def formulaSat {n : Nat} (clauses : Fin n → List Literal) : Prop :=
  ∃ assignment : Nat → Bool,
    ∀ index, ∃ literal, literal ∈ clauses index ∧
      assignment literal.1 = literal.2

def adjacent {n : Nat} (left right : Vertex n) : Prop :=
  left.1 ≠ right.1 ∧
    (left.2.1 ≠ right.2.1 ∨ left.2.2 = right.2.2)

def cliqueWitness {n : Nat} (clauses : Fin n → List Literal) : Prop :=
  ∃ picked : Fin n → Vertex n,
    (∀ index, (picked index).1 = index) ∧
    (∀ index, (picked index).2 ∈ clauses index) ∧
    (∀ i j, i ≠ j → adjacent (picked i) (picked j))

theorem cliqueWitness_iff_formulaSat {n : Nat}
    (clauses : Fin n → List Literal) :
    cliqueWitness clauses ↔ formulaSat clauses := by
  classical
  constructor
  · rintro ⟨picked, aligned, valid, edges⟩
    let sameVariableSameValue : ∀ i j,
        (picked i).2.1 = (picked j).2.1 →
        (picked i).2.2 = (picked j).2.2 := by
      intro i j sameVariable
      by_cases sameIndex : i = j
      · subst j
        rfl
      · have compatible := (edges i j sameIndex).2
        rcases compatible with differentVariables | sameValue
        · exact False.elim (differentVariables sameVariable)
        · exact sameValue
    let assignment : Nat → Bool := fun varIdx =>
      if found : ∃ index, (picked index).2.1 = varIdx then
        (picked (Classical.choose found)).2.2
      else false
    refine ⟨assignment, ?_⟩
    intro index
    let varIdx := (picked index).2.1
    have found : ∃ other, (picked other).2.1 = varIdx := ⟨index, rfl⟩
    have chosenValue :
        (picked (Classical.choose found)).2.2 = (picked index).2.2 :=
      sameVariableSameValue (Classical.choose found) index (Classical.choose_spec found)
    refine ⟨(picked index).2, valid index, ?_⟩
    simp [assignment, varIdx, found, chosenValue]
  · rintro ⟨assignment, satisfies⟩
    let picked : Fin n → Vertex n := fun index =>
      (index, Classical.choose (satisfies index))
    have chosenValid : ∀ index, (picked index).2 ∈ clauses index := by
      intro index
      simpa [picked] using (Classical.choose_spec (satisfies index)).1
    refine ⟨picked, ?_, chosenValid, ?_⟩
    · intro index
      rfl
    · intro i j differentIndices
      have leftValue : assignment (picked i).2.1 = (picked i).2.2 := by
        simpa [picked] using (Classical.choose_spec (satisfies i)).2
      have rightValue : assignment (picked j).2.1 = (picked j).2.2 := by
        simpa [picked] using (Classical.choose_spec (satisfies j)).2
      refine ⟨differentIndices, ?_⟩
      by_cases sameVariable : (picked i).2.1 = (picked j).2.1
      · right
        calc
          (picked i).2.2 = assignment (picked i).2.1 := leftValue.symm
          _ = assignment (picked j).2.1 := by rw [sameVariable]
          _ = (picked j).2.2 := rightValue
      · exact Or.inl sameVariable
