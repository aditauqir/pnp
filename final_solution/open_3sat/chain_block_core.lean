namespace ChainBlockCore

def boolVectors : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (boolVectors n).map (fun bits => false :: bits) ++
      (boolVectors n).map (fun bits => true :: bits)

theorem boolVectors_succ (n : Nat) :
    boolVectors (n + 1) =
      (boolVectors n).map (fun bits => false :: bits) ++
      (boolVectors n).map (fun bits => true :: bits) := rfl

def zeroTrue : List Bool → Bool
  | [] => true
  | false :: rest => zeroTrue rest
  | true :: _ => false

def oneTrue : List Bool → Bool
  | [] => false
  | false :: rest => oneTrue rest
  | true :: rest => zeroTrue rest

def twoTrue : List Bool → Bool
  | [] => false
  | false :: rest => twoTrue rest
  | true :: rest => oneTrue rest

def assignmentWeight : List Bool → List (Nat × Nat) → Nat
  | [], [] => 1
  | bit :: bits, (weightFalse, weightTrue) :: weights =>
      (if bit then weightTrue else weightFalse) * assignmentWeight bits weights
  | _, _ => 0

def natSum : List Nat → Nat
  | [] => 0
  | value :: rest => value + natSum rest

theorem natSum_append (left right : List Nat) :
    natSum (left ++ right) = natSum left + natSum right := by
  induction left with
  | nil => simp [natSum]
  | cons head tail ih => simp [natSum, ih, Nat.add_assoc]

theorem natSum_map_zero {α : Type} (values : List α) :
    natSum (values.map (fun _ => 0)) = 0 := by
  induction values with
  | nil => rfl
  | cons head tail ih => simp [natSum, ih]

theorem natSum_map_if_mul (bits : List (List Bool)) (predicate : List Bool → Bool)
    (weight : List Bool → Nat) (scale : Nat) :
    natSum (bits.map (fun assignment =>
      if predicate assignment then scale * weight assignment else 0)) =
    scale * natSum (bits.map (fun assignment =>
      if predicate assignment then weight assignment else 0)) := by
  induction bits with
  | nil => simp [natSum]
  | cons head tail ih =>
      cases hp : predicate head <;>
        simp [natSum, ih, hp, Nat.mul_add]

def weightedCount (weights : List (Nat × Nat)) (predicate : List Bool → Bool) : Nat :=
  natSum ((boolVectors weights.length).map (fun assignment =>
    if predicate assignment then assignmentWeight assignment weights else 0))

theorem weightedCount_zero_cons (weightFalse weightTrue : Nat)
    (weights : List (Nat × Nat)) :
    weightedCount ((weightFalse, weightTrue) :: weights) zeroTrue =
      weightFalse * weightedCount weights zeroTrue := by
  unfold weightedCount
  simp only [List.length_cons]
  rw [boolVectors_succ, List.map_append, natSum_append]
  simp only [List.map_map]
  change
    natSum ((boolVectors weights.length).map (fun bits =>
      if zeroTrue (false :: bits) then
        assignmentWeight (false :: bits) ((weightFalse, weightTrue) :: weights)
      else 0)) +
    natSum ((boolVectors weights.length).map (fun bits =>
      if zeroTrue (true :: bits) then
        assignmentWeight (true :: bits) ((weightFalse, weightTrue) :: weights)
      else 0)) = _
  simp [zeroTrue, assignmentWeight]
  rw [natSum_map_if_mul]
  rw [natSum_map_zero]
  simp

theorem weightedCount_one_cons (weightFalse weightTrue : Nat)
    (weights : List (Nat × Nat)) :
    weightedCount ((weightFalse, weightTrue) :: weights) oneTrue =
      weightFalse * weightedCount weights oneTrue +
      weightTrue * weightedCount weights zeroTrue := by
  unfold weightedCount
  simp only [List.length_cons]
  rw [boolVectors_succ, List.map_append, natSum_append]
  simp only [List.map_map]
  change
    natSum ((boolVectors weights.length).map (fun bits =>
      if oneTrue (false :: bits) then
        assignmentWeight (false :: bits) ((weightFalse, weightTrue) :: weights)
      else 0)) +
    natSum ((boolVectors weights.length).map (fun bits =>
      if oneTrue (true :: bits) then
        assignmentWeight (true :: bits) ((weightFalse, weightTrue) :: weights)
      else 0)) = _
  simp [oneTrue, assignmentWeight]
  rw [natSum_map_if_mul, natSum_map_if_mul]

theorem weightedCount_two_cons (weightFalse weightTrue : Nat)
    (weights : List (Nat × Nat)) :
    weightedCount ((weightFalse, weightTrue) :: weights) twoTrue =
      weightFalse * weightedCount weights twoTrue +
      weightTrue * weightedCount weights oneTrue := by
  unfold weightedCount
  simp only [List.length_cons]
  rw [boolVectors_succ, List.map_append, natSum_append]
  simp only [List.map_map]
  change
    natSum ((boolVectors weights.length).map (fun bits =>
      if twoTrue (false :: bits) then
        assignmentWeight (false :: bits) ((weightFalse, weightTrue) :: weights)
      else 0)) +
    natSum ((boolVectors weights.length).map (fun bits =>
      if twoTrue (true :: bits) then
        assignmentWeight (true :: bits) ((weightFalse, weightTrue) :: weights)
      else 0)) = _
  simp [twoTrue, assignmentWeight]
  rw [natSum_map_if_mul, natSum_map_if_mul]

structure Counts where
  zero : Nat
  one : Nat
  two : Nat
  deriving Repr, DecidableEq

def weightedCoreDP : List (Nat × Nat) → Counts
  | [] => ⟨1, 0, 0⟩
  | (weightFalse, weightTrue) :: weights =>
      let rest := weightedCoreDP weights
      ⟨weightFalse * rest.zero,
       weightFalse * rest.one + weightTrue * rest.zero,
       weightFalse * rest.two + weightTrue * rest.one⟩

theorem weightedCoreDP_counting_invariant (weights : List (Nat × Nat)) :
    (weightedCoreDP weights).zero = weightedCount weights zeroTrue ∧
    (weightedCoreDP weights).one = weightedCount weights oneTrue ∧
    (weightedCoreDP weights).two = weightedCount weights twoTrue := by
  induction weights with
  | nil => simp [weightedCoreDP, weightedCount, boolVectors, natSum, assignmentWeight,
      zeroTrue, oneTrue, twoTrue]
  | cons head tail ih =>
      rcases head with ⟨weightFalse, weightTrue⟩
      rcases ih with ⟨h0, h1, h2⟩
      simp only [weightedCoreDP]
      rw [weightedCount_zero_cons, weightedCount_one_cons, weightedCount_two_cons]
      exact ⟨by rw [h0], by rw [h1, h0], by rw [h2, h1]⟩

#print axioms weightedCoreDP_counting_invariant

end ChainBlockCore
