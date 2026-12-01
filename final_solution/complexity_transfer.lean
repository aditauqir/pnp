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

namespace CompleteWitnessBridge

/-- Total serialized size of a list of candidate bit strings. -/
def candidateEncodingBits : List (List Bool) → Nat
  | [] => 0
  | witness :: rest => witness.length + 1 + candidateEncodingBits rest

theorem candidate_count_le_encoding_bits (candidates : List (List Bool)) :
    candidates.length ≤ candidateEncodingBits candidates := by
  induction candidates with
  | nil => simp [candidateEncodingBits]
  | cons witness rest ih =>
      simp only [List.length_cons, candidateEncodingBits]
      omega

theorem candidate_length_le_encoding_bits
    {candidates : List (List Bool)} {witness : List Bool}
    (member : witness ∈ candidates) :
    witness.length ≤ candidateEncodingBits candidates := by
  induction candidates with
  | nil => simp at member
  | cons head rest ih =>
      simp only [candidateEncodingBits]
      simp at member
      rcases member with same | member
      · subst witness
        omega
      · have restBound := ih member
        omega

/-- Boolean search over a finite candidate list. -/
def acceptsCandidateList (verify : List Bool → List Bool → Bool)
    (input : List Bool) : List (List Bool) → Bool
  | [] => false
  | witness :: rest =>
      verify input witness || acceptsCandidateList verify input rest

theorem acceptsCandidateList_true_iff
    (verify : List Bool → List Bool → Bool) (input : List Bool)
    (candidates : List (List Bool)) :
    acceptsCandidateList verify input candidates = true ↔
      ∃ witness, witness ∈ candidates ∧ verify input witness = true := by
  induction candidates with
  | nil => simp [acceptsCandidateList]
  | cons witness rest ih =>
      simp [acceptsCandidateList, ih]

/-- Sum of checker work over every generated candidate. -/
def candidateScanCost (verifyCost : List Bool → List Bool → Nat)
    (input : List Bool) : List (List Bool) → Nat
  | [] => 0
  | witness :: rest =>
      verifyCost input witness + candidateScanCost verifyCost input rest

theorem candidateScanCost_le
    (verifyCost : List Bool → List Bool → Nat) (input : List Bool)
    (candidates : List (List Bool)) (unitBound : Nat)
    (eachBound : ∀ witness, witness ∈ candidates →
      verifyCost input witness ≤ unitBound) :
    candidateScanCost verifyCost input candidates ≤
      candidates.length * unitBound := by
  induction candidates with
  | nil => simp [candidateScanCost]
  | cons witness rest ih =>
      simp only [candidateScanCost, List.length_cons]
      have headBound := eachBound witness (by simp)
      have tailBound : ∀ candidate, candidate ∈ rest →
          verifyCost input candidate ≤ unitBound := by
        intro candidate member
        exact eachBound candidate (by simp [member])
      have restCost := ih tailBound
      calc
        verifyCost input witness + candidateScanCost verifyCost input rest ≤
            unitBound + rest.length * unitBound :=
          Nat.add_le_add headBound restCost
        _ = (rest.length + 1) * unitBound := by
          simp [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem polynomialInputBound_mul
    {left right : List Bool → Nat}
    (leftBound : PolynomialInputBound left)
    (rightBound : PolynomialInputBound right) :
    PolynomialInputBound (fun input => left input * right input) := by
  obtain ⟨leftCoefficient, leftDegree, leftLimit⟩ := leftBound
  obtain ⟨rightCoefficient, rightDegree, rightLimit⟩ := rightBound
  refine ⟨leftCoefficient * rightCoefficient,
    leftDegree + rightDegree, ?_⟩
  intro input
  let base := input.length + 1
  calc
    left input * right input ≤
        (leftCoefficient * base ^ leftDegree) *
          (rightCoefficient * base ^ rightDegree) :=
      Nat.mul_le_mul (leftLimit input) (rightLimit input)
    _ = leftCoefficient * rightCoefficient *
          (base ^ leftDegree * base ^ rightDegree) := by ac_rfl
    _ = leftCoefficient * rightCoefficient *
          base ^ (leftDegree + rightDegree) := by
      rw [← Nat.pow_add]

theorem polynomialInputBound_polyEval
    (size : List Bool → Nat)
    (sizeBound : PolynomialInputBound size)
    (coefficient degree : Nat) :
    PolynomialInputBound (fun input => coefficient * (size input + 1) ^ degree) := by
  obtain ⟨sizeCoefficient, sizeDegree, sizeLimit⟩ := sizeBound
  refine ⟨coefficient * (sizeCoefficient + 1) ^ degree,
    sizeDegree * degree, ?_⟩
  intro input
  let base := input.length + 1
  have basePositive : 1 ≤ base := by
    dsimp [base]
    omega
  have basePowerPositive : 1 ≤ base ^ sizeDegree := by
    calc
      1 = 1 ^ sizeDegree := by simp
      _ ≤ base ^ sizeDegree :=
        Nat.pow_le_pow_left basePositive sizeDegree
  have sizePlusBound :
      size input + 1 ≤ (sizeCoefficient + 1) * base ^ sizeDegree := by
    calc
      size input + 1 ≤ sizeCoefficient * base ^ sizeDegree + 1 :=
        Nat.add_le_add_right (sizeLimit input) 1
      _ ≤ sizeCoefficient * base ^ sizeDegree + base ^ sizeDegree :=
        Nat.add_le_add_left basePowerPositive _
      _ = (sizeCoefficient + 1) * base ^ sizeDegree := by
        rw [Nat.add_mul]
        simp
  have poweredBound := Nat.pow_le_pow_left sizePlusBound degree
  calc
    coefficient * (size input + 1) ^ degree ≤
        coefficient *
          ((sizeCoefficient + 1) * base ^ sizeDegree) ^ degree :=
      Nat.mul_le_mul_left coefficient poweredBound
    _ = coefficient * (sizeCoefficient + 1) ^ degree *
          base ^ (sizeDegree * degree) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      ac_rfl

theorem polynomialInputBound_mono
    {left right : List Bool → Nat}
    (pointwise : ∀ input, left input ≤ right input)
    (rightBound : PolynomialInputBound right) :
    PolynomialInputBound left := by
  obtain ⟨coefficient, degree, limit⟩ := rightBound
  exact ⟨coefficient, degree, fun input =>
    Nat.le_trans (pointwise input) (limit input)⟩

def candidatePayloadSize (candidates : List Bool → List (List Bool))
    (input : List Bool) : Nat :=
  input.length + candidateEncodingBits (candidates input)

def completeWitnessRun
    (candidates : List Bool → List (List Bool))
    (verify : List Bool → List Bool → Bool) (input : List Bool) : Bool :=
  acceptsCandidateList verify input (candidates input)

/--
A complete candidate scheme gives a decider when the generator, total
candidate encoding, and checking every candidate have polynomial bit cost.
The candidate need not itself be an assignment.
-/
structure PolynomialCompleteWitnessSet (language : List Bool → Bool) where
  candidates : List Bool → List (List Bool)
  verify : List Bool → List Bool → Bool
  generationCost : List Bool → Nat
  verificationCost : List Bool → List Bool → Nat
  complete : ∀ input, language input = true ↔
    ∃ witness, witness ∈ candidates input ∧ verify input witness = true
  generationCostBound : PolynomialInputBound generationCost
  candidateBitsBound : PolynomialInputBound
    (fun input => candidateEncodingBits (candidates input))
  verifyCostCoefficient : Nat
  verifyCostDegree : Nat
  verificationCostBound : ∀ input witness,
    witness ∈ candidates input →
      verificationCost input witness ≤
        verifyCostCoefficient *
          (candidatePayloadSize candidates input + 1) ^ verifyCostDegree

def completeWitnessDecisionCost
    {language : List Bool → Bool}
    (scheme : PolynomialCompleteWitnessSet language) (input : List Bool) : Nat :=
  scheme.generationCost input +
    candidateEncodingBits (scheme.candidates input) +
    candidateScanCost scheme.verificationCost input (scheme.candidates input)

def polynomialCompleteWitnessSet_decider
    {language : List Bool → Bool}
    (scheme : PolynomialCompleteWitnessSet language) :
    PolynomialDecider language := by
  let verifyCoefficient := scheme.verifyCostCoefficient
  let verifyDegree := scheme.verifyCostDegree
  have inputLengthBound :
      PolynomialInputBound (fun input : List Bool => input.length) := by
    refine ⟨1, 1, ?_⟩
    intro input
    simp
  have payloadBound := polynomialInputBound_add
    inputLengthBound scheme.candidateBitsBound
  have eachCheckBound := polynomialInputBound_polyEval
    (candidatePayloadSize scheme.candidates) payloadBound
    verifyCoefficient verifyDegree
  have totalCheckBound := polynomialInputBound_mul
    scheme.candidateBitsBound eachCheckBound
  have scanPointwise : ∀ input,
      candidateScanCost scheme.verificationCost input
          (scheme.candidates input) ≤
        candidateEncodingBits (scheme.candidates input) *
          (verifyCoefficient *
            (candidatePayloadSize scheme.candidates input + 1) ^ verifyDegree) := by
    intro input
    calc
      candidateScanCost scheme.verificationCost input
          (scheme.candidates input) ≤
          (scheme.candidates input).length *
            (verifyCoefficient *
              (candidatePayloadSize scheme.candidates input + 1) ^ verifyDegree) :=
        candidateScanCost_le scheme.verificationCost input
          (scheme.candidates input)
          (verifyCoefficient *
            (candidatePayloadSize scheme.candidates input + 1) ^ verifyDegree)
          (by
            intro witness member
            exact scheme.verificationCostBound input witness member)
      _ ≤ candidateEncodingBits (scheme.candidates input) *
            (verifyCoefficient *
              (candidatePayloadSize scheme.candidates input + 1) ^ verifyDegree) :=
        Nat.mul_le_mul_right _
          (candidate_count_le_encoding_bits (scheme.candidates input))
  have scanBound : PolynomialInputBound
      (fun input => candidateScanCost scheme.verificationCost input
        (scheme.candidates input)) :=
    polynomialInputBound_mono scanPointwise totalCheckBound
  have firstTwoBound := polynomialInputBound_add
    scheme.generationCostBound scheme.candidateBitsBound
  have fullCostBound := polynomialInputBound_add firstTwoBound scanBound
  refine ⟨completeWitnessRun scheme.candidates scheme.verify,
    completeWitnessDecisionCost scheme, ?_, fullCostBound⟩
  intro input
  have hrun :
      completeWitnessRun scheme.candidates scheme.verify input = true ↔
        language input = true := by
    change acceptsCandidateList scheme.verify input
        (scheme.candidates input) = true ↔ language input = true
    rw [acceptsCandidateList_true_iff]
    exact (scheme.complete input).symm
  cases hresult : completeWitnessRun scheme.candidates scheme.verify input <;>
    cases hlanguage : language input <;> simp_all

/-- A complete candidate set for SAT transfers through Cook-Levin. -/
theorem npToP_of_completeWitnessSet
    (npLanguage : (List Bool → Bool) → Prop)
    (sat : List Bool → Bool)
    (cookLevin : ∀ language, npLanguage language →
      Nonempty (PolynomialReduction language sat))
    (scheme : PolynomialCompleteWitnessSet sat) :
    ∀ language, npLanguage language →
      Nonempty (PolynomialDecider language) :=
  npToP_of_satInP npLanguage sat cookLevin
    (polynomialCompleteWitnessSet_decider scheme)

#print axioms polynomialCompleteWitnessSet_decider
#print axioms npToP_of_completeWitnessSet

end CompleteWitnessBridge
