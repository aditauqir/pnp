/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
-/

namespace UnrestrictedAggregation

def allAssignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (allAssignments n).map (fun assignment => false :: assignment) ++
      (allAssignments n).map (fun assignment => true :: assignment)

theorem allAssignments_succ (n : Nat) :
    allAssignments (n + 1) =
      (allAssignments n).map (fun assignment => false :: assignment) ++
      (allAssignments n).map (fun assignment => true :: assignment) := rfl

def sumInt : List Int → Int
  | [] => 0
  | value :: rest => value + sumInt rest

theorem sumInt_append (xs ys : List Int) :
    sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih, Int.add_assoc]

theorem sumInt_map_zero {α : Type} (xs : List α) :
    sumInt (xs.map (fun _ => (0 : Int))) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumInt, ih]

def zeroVector : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeroVector n

theorem deltaWeightedSum (n : Nat) (g : List Bool → Int) :
    sumInt ((allAssignments n).map
      (fun assignment => if assignment.any id then 0 else g assignment)) =
        g (zeroVector n) := by
  induction n generalizing g with
  | zero => simp [allAssignments, zeroVector, sumInt]
  | succ n ih =>
      rw [allAssignments_succ, List.map_append, sumInt_append]
      simp only [List.map_map]
      change
        sumInt ((allAssignments n).map
          (fun assignment => if (false :: assignment).any id then 0 else g (false :: assignment))) +
        sumInt ((allAssignments n).map
          (fun assignment => if (true :: assignment).any id then 0 else g (true :: assignment))) =
        g (zeroVector (n + 1))
      have hfalse :
          sumInt ((allAssignments n).map
            (fun assignment => if (false :: assignment).any id then 0 else g (false :: assignment))) =
            g (zeroVector (n + 1)) := by
        simpa [zeroVector] using ih (fun assignment => g (false :: assignment))
      have htrue :
          sumInt ((allAssignments n).map
            (fun assignment => if (true :: assignment).any id then 0 else g (true :: assignment))) = 0 := by
        simp [List.any, sumInt_map_zero]
      rw [hfalse, htrue]
      simp [zeroVector]

def dotParity : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => (a && b) != dotParity as bs

def walshSign (frequency assignment : List Bool) : Int :=
  if dotParity frequency assignment then -1 else 1

/-- The CNF consisting of one negative unit clause for every variable. -/
def negativeUnitFormulaSat (assignment : List Bool) : Bool := !(assignment.any id)

def walshDeltaCoefficient (n : Nat) (frequency : List Bool) : Int :=
  sumInt ((allAssignments n).map
    (fun assignment =>
      if negativeUnitFormulaSat assignment then walshSign frequency assignment else 0))

theorem dotParity_zero : ∀ n frequency, dotParity frequency (zeroVector n) = false := by
  intro n
  induction n with
  | zero => intro frequency; cases frequency <;> rfl
  | succ n ih =>
      intro frequency
      cases frequency with
      | nil => rfl
      | cons bit rest => simp [dotParity, zeroVector, ih]

theorem walsh_delta_coefficient_eq_one (n : Nat) (frequency : List Bool) :
    walshDeltaCoefficient n frequency = 1 := by
  unfold walshDeltaCoefficient
  calc
    sumInt ((allAssignments n).map (fun assignment =>
      if negativeUnitFormulaSat assignment then walshSign frequency assignment else 0)) =
        walshSign frequency (zeroVector n) := by
          simpa [negativeUnitFormulaSat] using deltaWeightedSum n (walshSign frequency)
    _ = 1 := by simp [walshSign, dotParity_zero]

#print axioms walsh_delta_coefficient_eq_one

end UnrestrictedAggregation



namespace UnrestrictedAggregation.Components

def natSum : List Nat → Nat
  | [] => 0
  | value :: rest => value + natSum rest

def countPred {α : Type} (values : List α) (p : α → Bool) : Nat :=
  natSum (values.map (fun value => if p value then 1 else 0))

theorem natSum_append (xs ys : List Nat) :
    natSum (xs ++ ys) = natSum xs + natSum ys := by
  induction xs with
  | nil => simp [natSum]
  | cons x xs ih => simp [natSum, ih, Nat.add_assoc]

theorem natSum_map_zero {α : Type} (xs : List α) :
    natSum (xs.map (fun _ => 0)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [natSum, ih]

theorem countPred_append {α : Type} (xs ys : List α) (p : α → Bool) :
    countPred (xs ++ ys) p = countPred xs p + countPred ys p := by
  unfold countPred
  rw [List.map_append, natSum_append]

def cartesian {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ cartesian xs ys

/-- Independent finite factors multiply their satisfying-assignment counts. -/
theorem countPred_cartesian {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    countPred (cartesian xs ys) (fun pair => p pair.1 && q pair.2) =
      countPred xs p * countPred ys q := by
  induction xs with
  | nil => simp [cartesian, countPred, natSum]
  | cons x xs ih =>
      rw [cartesian, countPred_append]
      have hleft :
          countPred (ys.map (fun y => (x, y))) (fun pair => p pair.1 && q pair.2) =
            (if p x then 1 else 0) * countPred ys q := by
        unfold countPred
        simp only [List.map_map]
        change natSum (ys.map (fun y => if p x && q y then 1 else 0)) =
          (if p x then 1 else 0) * countPred ys q
        cases hp : p x with
        | false => simp [countPred, natSum_map_zero]
        | true => simp [countPred]
      rw [hleft, ih]
      cases hp : p x <;> simp [countPred, natSum, hp, Nat.add_mul, Nat.zero_mul]

def assignmentHasNoTrue (assignment : List Bool) : Bool := !(assignment.any id)

def assignmentHasAtMostOneTrue : List Bool → Bool
  | [] => true
  | false :: rest => assignmentHasAtMostOneTrue rest
  | true :: rest => !(rest.any id)

theorem countNoTrueAssignments (n : Nat) :
    countPred (UnrestrictedAggregation.allAssignments n) assignmentHasNoTrue = 1 := by
  induction n with
  | zero => simp [UnrestrictedAggregation.allAssignments, countPred, natSum, assignmentHasNoTrue]
  | succ n ih =>
      rw [UnrestrictedAggregation.allAssignments_succ, countPred_append]
      have hfalse : countPred
          ((UnrestrictedAggregation.allAssignments n).map (fun assignment => false :: assignment))
          assignmentHasNoTrue = countPred (UnrestrictedAggregation.allAssignments n) assignmentHasNoTrue := by
        unfold countPred
        simp only [List.map_map]
        change natSum ((UnrestrictedAggregation.allAssignments n).map
          (fun assignment => if assignmentHasNoTrue (false :: assignment) then 1 else 0)) = _
        simp [assignmentHasNoTrue]
      have htrue : countPred
          ((UnrestrictedAggregation.allAssignments n).map (fun assignment => true :: assignment))
          assignmentHasNoTrue = 0 := by
        unfold countPred
        simp only [List.map_map]
        change natSum ((UnrestrictedAggregation.allAssignments n).map
          (fun assignment => if assignmentHasNoTrue (true :: assignment) then 1 else 0)) = 0
        simp [assignmentHasNoTrue, natSum_map_zero]
      rw [hfalse, htrue, ih]

theorem countAtMostOneAssignments (n : Nat) :
    countPred (UnrestrictedAggregation.allAssignments n) assignmentHasAtMostOneTrue = n + 1 := by
  induction n with
  | zero => simp [UnrestrictedAggregation.allAssignments, countPred, natSum, assignmentHasAtMostOneTrue]
  | succ n ih =>
      rw [UnrestrictedAggregation.allAssignments_succ, countPred_append]
      have hfalse : countPred
          ((UnrestrictedAggregation.allAssignments n).map (fun assignment => false :: assignment))
          assignmentHasAtMostOneTrue = countPred (UnrestrictedAggregation.allAssignments n) assignmentHasAtMostOneTrue := by
        unfold countPred
        simp only [List.map_map]
        change natSum ((UnrestrictedAggregation.allAssignments n).map
          (fun assignment => if assignmentHasAtMostOneTrue (false :: assignment) then 1 else 0)) =
          natSum ((UnrestrictedAggregation.allAssignments n).map
            (fun assignment => if assignmentHasAtMostOneTrue assignment then 1 else 0))
        simp [assignmentHasAtMostOneTrue]
        rfl
      have htrue : countPred
          ((UnrestrictedAggregation.allAssignments n).map (fun assignment => true :: assignment))
          assignmentHasAtMostOneTrue = countPred (UnrestrictedAggregation.allAssignments n) assignmentHasNoTrue := by
        unfold countPred
        simp only [List.map_map]
        change natSum ((UnrestrictedAggregation.allAssignments n).map
          (fun assignment => if assignmentHasAtMostOneTrue (true :: assignment) then 1 else 0)) =
          natSum ((UnrestrictedAggregation.allAssignments n).map
            (fun assignment => if assignmentHasNoTrue assignment then 1 else 0))
        simp [assignmentHasAtMostOneTrue, assignmentHasNoTrue]
      rw [hfalse, htrue, ih, countNoTrueAssignments]

example : countPred (UnrestrictedAggregation.allAssignments 18) assignmentHasAtMostOneTrue = 19 := by
  simpa using countAtMostOneAssignments 18

#print axioms countAtMostOneAssignments

end UnrestrictedAggregation.Components

#print axioms UnrestrictedAggregation.Components.countPred_cartesian
