/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This file checks the reduction step: if SAT has a correct polynomial-time
decider, any language with a polynomial-time reduction to SAT also has one.
The reduction theorem for all NP languages is an explicit assumption here.
Cost functions are abstract; this file does not model Turing-machine steps or
the encoding and parser for SAT formulas.
-/

def PolynomialBound (cost : Nat → Nat) : Prop :=
  ∃ coefficient degree, ∀ size, cost size ≤ coefficient * (size + 1) ^ degree

def PolynomialInputBound (cost : List Bool → Nat) : Prop :=
  ∃ coefficient degree, ∀ input,
    cost input ≤ coefficient * (input.length + 1) ^ degree

theorem polynomialBound_add {left right : Nat → Nat}
    (leftBound : PolynomialBound left) (rightBound : PolynomialBound right) :
    PolynomialBound (fun size => left size + right size) := by
  obtain ⟨leftCoefficient, leftDegree, leftLimit⟩ := leftBound
  obtain ⟨rightCoefficient, rightDegree, rightLimit⟩ := rightBound
  let degree := max leftDegree rightDegree
  refine ⟨leftCoefficient + rightCoefficient, degree, ?_⟩
  intro size
  have basePositive : 0 < size + 1 := by omega
  have leftPower : (size + 1) ^ leftDegree ≤ (size + 1) ^ degree :=
    Nat.pow_le_pow_right (n := size + 1) basePositive
      (i := leftDegree) (j := degree) (Nat.le_max_left _ _)
  have rightPower : (size + 1) ^ rightDegree ≤ (size + 1) ^ degree :=
    Nat.pow_le_pow_right (n := size + 1) basePositive
      (i := rightDegree) (j := degree) (Nat.le_max_right _ _)
  calc
    left size + right size ≤
        leftCoefficient * (size + 1) ^ leftDegree +
          rightCoefficient * (size + 1) ^ rightDegree :=
      Nat.add_le_add (leftLimit size) (rightLimit size)
    _ ≤ leftCoefficient * (size + 1) ^ degree +
          rightCoefficient * (size + 1) ^ degree :=
      Nat.add_le_add
        (Nat.mul_le_mul_left leftCoefficient leftPower)
        (Nat.mul_le_mul_left rightCoefficient rightPower)
    _ = (leftCoefficient + rightCoefficient) * (size + 1) ^ degree := by
      rw [Nat.add_mul]

theorem polynomialBound_comp {inner outer : Nat → Nat}
    (innerBound : PolynomialBound inner) (outerBound : PolynomialBound outer) :
    PolynomialBound (fun size => outer (inner size)) := by
  obtain ⟨innerCoefficient, innerDegree, innerLimit⟩ := innerBound
  obtain ⟨outerCoefficient, outerDegree, outerLimit⟩ := outerBound
  let coefficient := innerCoefficient + 1
  refine ⟨outerCoefficient * coefficient ^ outerDegree,
    innerDegree * outerDegree, ?_⟩
  intro size
  let base := size + 1
  let innerPower := base ^ innerDegree
  have basePositive : 1 ≤ base := by dsimp [base]; omega
  have innerPowerPositive : 1 ≤ innerPower := by
    calc
      1 = 1 ^ innerDegree := by simp
      _ ≤ base ^ innerDegree := Nat.pow_le_pow_left basePositive innerDegree
  have increasedInnerBound : inner size + 1 ≤ coefficient * innerPower := by
    calc
      inner size + 1 ≤ innerCoefficient * innerPower + 1 :=
        Nat.add_le_add_right (innerLimit size) 1
      _ ≤ innerCoefficient * innerPower + innerPower :=
        Nat.add_le_add_left innerPowerPositive _
      _ = coefficient * innerPower := by
        dsimp [coefficient]
        simp [Nat.add_mul]
  have powerBound := Nat.pow_le_pow_left increasedInnerBound outerDegree
  calc
    outer (inner size) ≤ outerCoefficient * (inner size + 1) ^ outerDegree :=
      outerLimit (inner size)
    _ ≤ outerCoefficient * (coefficient * innerPower) ^ outerDegree :=
      Nat.mul_le_mul_left outerCoefficient powerBound
    _ = outerCoefficient * (coefficient ^ outerDegree * innerPower ^ outerDegree) := by
      rw [Nat.mul_pow]
    _ = outerCoefficient * coefficient ^ outerDegree *
          (size + 1) ^ (innerDegree * outerDegree) := by
      dsimp [innerPower, base]
      rw [← Nat.pow_mul]
      simp [Nat.mul_assoc]

theorem polynomialInputBound_add {left right : List Bool → Nat}
    (leftBound : PolynomialInputBound left)
    (rightBound : PolynomialInputBound right) :
    PolynomialInputBound (fun input => left input + right input) := by
  obtain ⟨leftCoefficient, leftDegree, leftLimit⟩ := leftBound
  obtain ⟨rightCoefficient, rightDegree, rightLimit⟩ := rightBound
  let degree := max leftDegree rightDegree
  refine ⟨leftCoefficient + rightCoefficient, degree, ?_⟩
  intro input
  have basePositive : 0 < input.length + 1 := by omega
  have leftPower : (input.length + 1) ^ leftDegree ≤
      (input.length + 1) ^ degree :=
    Nat.pow_le_pow_right (n := input.length + 1) basePositive
      (i := leftDegree) (j := degree) (Nat.le_max_left _ _)
  have rightPower : (input.length + 1) ^ rightDegree ≤
      (input.length + 1) ^ degree :=
    Nat.pow_le_pow_right (n := input.length + 1) basePositive
      (i := rightDegree) (j := degree) (Nat.le_max_right _ _)
  calc
    left input + right input ≤
        leftCoefficient * (input.length + 1) ^ leftDegree +
          rightCoefficient * (input.length + 1) ^ rightDegree :=
      Nat.add_le_add (leftLimit input) (rightLimit input)
    _ ≤ leftCoefficient * (input.length + 1) ^ degree +
          rightCoefficient * (input.length + 1) ^ degree :=
      Nat.add_le_add
        (Nat.mul_le_mul_left leftCoefficient leftPower)
        (Nat.mul_le_mul_left rightCoefficient rightPower)
    _ = (leftCoefficient + rightCoefficient) *
          (input.length + 1) ^ degree := by
      rw [Nat.add_mul]

theorem polynomialInputBound_after_map (map : List Bool → List Bool)
    (cost : List Bool → Nat)
    (mapBound : PolynomialInputBound (fun input => (map input).length))
    (costBound : PolynomialInputBound cost) :
    PolynomialInputBound (fun input => cost (map input)) := by
  obtain ⟨mapCoefficient, mapDegree, mapLimit⟩ := mapBound
  obtain ⟨costCoefficient, costDegree, costLimit⟩ := costBound
  let inner := fun size => mapCoefficient * (size + 1) ^ mapDegree
  let outer := fun size => costCoefficient * (size + 1) ^ costDegree
  have innerBound : PolynomialBound inner :=
    ⟨mapCoefficient, mapDegree, fun _ => Nat.le_refl _⟩
  have outerBound : PolynomialBound outer :=
    ⟨costCoefficient, costDegree, fun _ => Nat.le_refl _⟩
  obtain ⟨coefficient, degree, composedLimit⟩ :=
    polynomialBound_comp innerBound outerBound
  refine ⟨coefficient, degree, ?_⟩
  intro input
  have mappedSize := mapLimit input
  have targetCost := costLimit (map input)
  have sizePlusBound := Nat.add_le_add_right mappedSize 1
  have poweredSizeBound := Nat.pow_le_pow_left sizePlusBound costDegree
  calc
    cost (map input) ≤ costCoefficient * ((map input).length + 1) ^ costDegree :=
      targetCost
    _ ≤ costCoefficient * (inner input.length + 1) ^ costDegree :=
      Nat.mul_le_mul_left costCoefficient poweredSizeBound
    _ = outer (inner input.length) := by rfl
    _ ≤ coefficient * (input.length + 1) ^ degree := composedLimit input.length

structure PolynomialDecider (language : List Bool → Bool) where
  run : List Bool → Bool
  cost : List Bool → Nat
  correct : ∀ input, run input = language input
  costBound : PolynomialInputBound cost

structure PolynomialReduction (source target : List Bool → Bool) where
  map : List Bool → List Bool
  reductionCost : List Bool → Nat
  correct : ∀ input, source input = target (map input)
  costBound : PolynomialInputBound reductionCost
  outputSizeBound : PolynomialInputBound (fun input => (map input).length)

/- A correct polynomial SAT solver transfers through a polynomial reduction. -/
def satDeciderTransfers (source target : List Bool → Bool)
    (reduction : PolynomialReduction source target)
    (solver : PolynomialDecider target) :
    PolynomialDecider source := by
  let run := fun input => solver.run (reduction.map input)
  let cost := fun input =>
    reduction.reductionCost input + solver.cost (reduction.map input)
  have composedCost := polynomialInputBound_after_map
    reduction.map solver.cost reduction.outputSizeBound solver.costBound
  have totalCost := polynomialInputBound_add reduction.costBound composedCost
  refine ⟨run, cost, ?_, totalCost⟩
  intro input
  simp [run, solver.correct, reduction.correct]

/- For NP this theorem still needs Cook-Levin's reduction for every language. -/
theorem npToP_of_satInP (npLanguage : (List Bool → Bool) → Prop)
    (sat : List Bool → Bool)
    (cookLevin : ∀ language, npLanguage language →
      Nonempty (PolynomialReduction language sat))
    (satSolver : PolynomialDecider sat) :
    ∀ language, npLanguage language → Nonempty (PolynomialDecider language) := by
  intro language isNp
  obtain ⟨reduction⟩ := cookLevin language isNp
  exact ⟨satDeciderTransfers language sat reduction satSolver⟩
