import Std

namespace AffineFactorElimination

def bucketSat {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) (value : Bool) : Bool :=
  factors.all fun factor => factor separator value

def eliminateOne {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) : Bool :=
  bucketSat factors separator false || bucketSat factors separator true

def chooseOne {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) : Option Bool :=
  if bucketSat factors separator false then some false
  else if bucketSat factors separator true then some true
  else none

def projectHead (body : List Bool → Bool) (rest : List Bool) : Bool :=
  body (false :: rest) || body (true :: rest)

def eliminateAll : Nat → (List Bool → Bool) → Bool
  | 0, body => body []
  | n + 1, body => eliminateAll n (projectHead body)

def satisfiesFactors (factors : List (List Bool → Bool))
    (assignment : List Bool) : Bool :=
  factors.all fun factor => factor assignment

/-- An isolated coordinate has an empty, therefore satisfied, bucket. -/
theorem empty_bucket_is_satisfied {σ : Type} (separator : σ) :
    bucketSat ([] : List (σ → Bool → Bool)) separator false = true := rfl

/-- The false-first back-pointer gives unused coordinates a stable value. -/
theorem empty_bucket_chooses_false {σ : Type} (separator : σ) :
    chooseOne ([] : List (σ → Bool → Bool)) separator = some false := rfl

theorem empty_bucket_cannot_reject {σ : Type} (separator : σ) :
    eliminateOne ([] : List (σ → Bool → Bool)) separator = true := rfl

theorem eliminateOne_iff_exists {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) :
    eliminateOne factors separator = true ↔
      ∃ value : Bool, bucketSat factors separator value = true := by
  simp [eliminateOne, bucketSat]

theorem chooseOne_sound {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) (value : Bool)
    (chosen : chooseOne factors separator = some value) :
    bucketSat factors separator value = true := by
  unfold chooseOne at chosen
  split at chosen
  · cases chosen
    assumption
  · split at chosen
    · cases chosen
      assumption
    · contradiction

theorem chooseOne_complete {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ)
    (feasible : ∃ value : Bool, bucketSat factors separator value = true) :
    ∃ value : Bool, chooseOne factors separator = some value := by
  rcases feasible with ⟨value, hvalue⟩
  cases value with
  | false =>
      unfold chooseOne
      simp [hvalue]
  | true =>
      unfold chooseOne
      by_cases hfalse : bucketSat factors separator false
      · simp [hfalse]
      · simp [hfalse, hvalue]

theorem chooseOne_false_iff {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) :
    chooseOne factors separator = some false ↔
      bucketSat factors separator false = true := by
  cases hfalse : bucketSat factors separator false <;>
    cases htrue : bucketSat factors separator true <;>
      simp [chooseOne, hfalse, htrue]

theorem chooseOne_true_iff {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) :
    chooseOne factors separator = some true ↔
      bucketSat factors separator false = false ∧
        bucketSat factors separator true = true := by
  cases hfalse : bucketSat factors separator false <;>
    cases htrue : bucketSat factors separator true <;>
      simp [chooseOne, hfalse, htrue]

theorem chooseOne_none_iff {σ : Type} (factors : List (σ → Bool → Bool))
    (separator : σ) :
    chooseOne factors separator = none ↔
      bucketSat factors separator false = false ∧
        bucketSat factors separator true = false := by
  cases hfalse : bucketSat factors separator false <;>
    cases htrue : bucketSat factors separator true <;>
      simp [chooseOne, hfalse, htrue]

theorem projectHead_iff_exists (body : List Bool → Bool) (rest : List Bool) :
    projectHead body rest = true ↔
      ∃ bit : Bool, body (bit :: rest) = true := by
  cases hfalse : body (false :: rest) <;>
    cases htrue : body (true :: rest) <;>
      simp [projectHead, hfalse, htrue]

theorem eliminateAll_iff_exists (n : Nat) (body : List Bool → Bool) :
    eliminateAll n body = true ↔
      ∃ assignment : List Bool, assignment.length = n ∧ body assignment = true := by
  induction n generalizing body with
  | zero =>
      constructor
      · intro h
        exact ⟨[], rfl, h⟩
      · rintro ⟨assignment, hlength, hbody⟩
        cases assignment with
        | nil => exact hbody
        | cons bit rest => simp at hlength
  | succ n ih =>
      rw [eliminateAll, ih]
      constructor
      · rintro ⟨rest, hlength, hprojected⟩
        change body (false :: rest) || body (true :: rest) = true at hprojected
        by_cases hfalse : body (false :: rest) = true
        · exact ⟨false :: rest, by simp [hlength], hfalse⟩
        · have htrue : body (true :: rest) = true := by
            simp [hfalse] at hprojected
            exact hprojected
          exact ⟨true :: rest, by simp [hlength], htrue⟩
      · rintro ⟨assignment, hlength, hbody⟩
        cases assignment with
        | nil => simp at hlength
        | cons bit rest =>
            simp at hlength
            cases bit with
            | false =>
                refine ⟨rest, hlength, ?_⟩
                simp [projectHead, hbody]
            | true =>
                refine ⟨rest, hlength, ?_⟩
                simp [projectHead, hbody]

theorem eliminateAll_factors_iff (n : Nat)
    (factors : List (List Bool → Bool)) :
    eliminateAll n (satisfiesFactors factors) = true ↔
      ∃ assignment : List Bool,
        assignment.length = n ∧ satisfiesFactors factors assignment = true := by
  exact eliminateAll_iff_exists n (satisfiesFactors factors)

theorem logarithmic_table_bound (size width : Nat) (positive : 0 < size)
    (bounded : width ≤ Nat.log2 size) :
    2 ^ (width + 1) ≤ 2 * size := by
  have hpower : 2 ^ Nat.log2 size ≤ size :=
    (Nat.le_log2 (Nat.ne_of_gt positive)).mp (Nat.le_refl _)
  calc
    2 ^ (width + 1) ≤ 2 ^ (Nat.log2 size + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right bounded 1)
    _ = 2 * 2 ^ Nat.log2 size := by
      rw [Nat.pow_succ]
      omega
    _ ≤ 2 * size := Nat.mul_le_mul_left 2 hpower

end AffineFactorElimination

#print axioms AffineFactorElimination.eliminateOne_iff_exists
#print axioms AffineFactorElimination.empty_bucket_is_satisfied
#print axioms AffineFactorElimination.empty_bucket_chooses_false
#print axioms AffineFactorElimination.empty_bucket_cannot_reject
#print axioms AffineFactorElimination.chooseOne_sound
#print axioms AffineFactorElimination.chooseOne_complete
#print axioms AffineFactorElimination.chooseOne_false_iff
#print axioms AffineFactorElimination.chooseOne_true_iff
#print axioms AffineFactorElimination.chooseOne_none_iff
#print axioms AffineFactorElimination.projectHead_iff_exists
#print axioms AffineFactorElimination.eliminateAll_iff_exists
#print axioms AffineFactorElimination.eliminateAll_factors_iff
#print axioms AffineFactorElimination.logarithmic_table_bound
