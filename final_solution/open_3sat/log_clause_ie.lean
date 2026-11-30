namespace LogClauseIE

def allAssignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (allAssignments n).map (fun assignment => false :: assignment) ++
      (allAssignments n).map (fun assignment => true :: assignment)

theorem allAssignments_succ (n : Nat) :
    allAssignments (n + 1) =
      (allAssignments n).map (fun assignment => false :: assignment) ++
      (allAssignments n).map (fun assignment => true :: assignment) := rfl

theorem nodup_map_prepend (bit : Bool) (assignments : List (List Bool))
    (h : assignments.Nodup) : (assignments.map (fun a => bit :: a)).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  rw [List.pairwise_map]
  exact List.Pairwise.imp (by intro a b hab; simpa using hab)
    (List.nodup_iff_pairwise_ne.mp h)

theorem allAssignments_nodup : ∀ n, (allAssignments n).Nodup
  | 0 => by simp [allAssignments]
  | n + 1 => by
      rw [allAssignments_succ, List.nodup_append]
      constructor
      · exact nodup_map_prepend false (allAssignments n) (allAssignments_nodup n)
      constructor
      · exact nodup_map_prepend true (allAssignments n) (allAssignments_nodup n)
      · intro a ha b hb hab
        rcases List.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
        simp at hab

theorem allAssignments_length : ∀ n, (allAssignments n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp [allAssignments, allAssignments_length n, Nat.pow_succ]
      omega

theorem allAssignments_complete (n : Nat) :
    ∀ assignment : List Bool, assignment.length = n → assignment ∈ allAssignments n := by
  induction n with
  | zero =>
      intro assignment hlen
      cases assignment with
      | nil => simp [allAssignments]
      | cons bit rest => simp at hlen
  | succ n ih =>
      intro assignment hlen
      cases assignment with
      | nil => simp at hlen
      | cons bit rest =>
          have hrest : rest.length = n := by simpa using hlen
          have hmem := ih rest hrest
          cases bit <;> simp [allAssignments, hmem]

theorem allAssignments_has_length (n : Nat) :
    ∀ assignment ∈ allAssignments n, assignment.length = n := by
  induction n with
  | zero =>
      intro assignment hmem
      simp [allAssignments] at hmem
      subst assignment
      rfl
  | succ n ih =>
      intro assignment hmem
      rw [allAssignments_succ] at hmem
      rcases List.mem_append.mp hmem with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨tail, htail, heq⟩
        rw [← heq]
        simp [ih tail htail]
      · rcases List.mem_map.mp hmem with ⟨tail, htail, heq⟩
        rw [← heq]
        simp [ih tail htail]

theorem subset_masks_le_poly (n c m : Nat) (hn : n > 0)
    (hm : m ≤ c * (Nat.log2 n + 1)) : (allAssignments m).length ≤ (2 * n) ^ c := by
  rw [allAssignments_length]
  have hlog : 2 ^ (Nat.log2 n + 1) ≤ n * 2 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.log2_self_le (by omega))
  calc
    2 ^ m ≤ 2 ^ (c * (Nat.log2 n + 1)) := Nat.pow_le_pow_right (by omega) hm
    _ = (2 ^ (Nat.log2 n + 1)) ^ c := by
      rw [Nat.mul_comm c (Nat.log2 n + 1), Nat.pow_mul]
    _ ≤ (n * 2) ^ c := Nat.pow_le_pow_left hlog c
    _ = (2 * n) ^ c := by rw [Nat.mul_comm n 2]

def subsetLiteralBudget (k m : Nat) : Nat :=
  k * m * (allAssignments m).length

theorem subset_literal_budget_le_poly (n c k m : Nat) (hn : n > 0)
    (hm : m ≤ c * (Nat.log2 n + 1)) :
    subsetLiteralBudget k m ≤ k * m * (2 * n) ^ c := by
  unfold subsetLiteralBudget
  exact Nat.mul_le_mul_left (k * m) (subset_masks_le_poly n c m hn hm)

def forceState : Bool → Option Bool
  | false => none
  | true => some false

theorem forceState_injective : Function.Injective forceState := by
  intro a b h
  cases a <;> cases b <;> simp [forceState] at h ⊢

theorem map_injective_of_injective {α β : Type} (f : α → β)
    (hf : Function.Injective f) : Function.Injective (fun xs : List α => xs.map f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp at h
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hxy : x = y := hf h.1
          subst y
          have htail := ih h.2
          simp [htail]

def forcedMask (mask : List Bool) : List (Option Bool) :=
  mask.map forceState

theorem forcedMask_injective : Function.Injective forcedMask :=
  map_injective_of_injective forceState forceState_injective

theorem allAssignments_forced_states_nodup (n : Nat) :
    ((allAssignments n).map forcedMask).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  rw [List.pairwise_map]
  exact List.Pairwise.imp
    (by intro a b hab heq; exact hab (forcedMask_injective heq))
    (List.nodup_iff_pairwise_ne.mp (allAssignments_nodup n))

theorem allAssignments_forced_states_count (n : Nat) :
    ((allAssignments n).map forcedMask).length = 2 ^ n := by
  simp [allAssignments_length]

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

theorem sumInt_map_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt (xs.map (fun x => f x + g x)) =
      sumInt (xs.map f) + sumInt (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, sumInt]
      rw [ih]
      omega

theorem sumInt_map_swap {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Int) :
    sumInt (xs.map (fun x => sumInt (ys.map (fun y => f x y)))) =
      sumInt (ys.map (fun y => sumInt (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
      simpa [sumInt] using (sumInt_map_zero ys).symm
  | cons x xs ih =>
      simp only [List.map_cons, sumInt]
      rw [sumInt_map_add, ih]

theorem sumInt_map_neg {α : Type} (xs : List α) (f : α → Int) :
    sumInt (xs.map (fun x => -f x)) = -sumInt (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, sumInt]
      rw [ih]
      omega

def subsetContribution : List Bool → List Bool → Int
  | [], [] => 1
  | [], _ => 0
  | _ :: _, [] => 0
  | event :: events, selected :: rest =>
      if selected then
        if event then -subsetContribution events rest else 0
      else subsetContribution events rest

def subsetSum (events : List Bool) : Int :=
  sumInt ((allAssignments events.length).map (subsetContribution events))

theorem subsetSum_cons (event : Bool) (events : List Bool) :
    subsetSum (event :: events) =
      subsetSum events + (if event then -subsetSum events else 0) := by
  unfold subsetSum
  rw [show (event :: events).length = events.length + 1 by simp,
      allAssignments_succ, List.map_append, sumInt_append]
  simp only [List.map_map]
  change
    sumInt ((allAssignments events.length).map
      (fun selection => subsetContribution (event :: events) (false :: selection))) +
    sumInt ((allAssignments events.length).map
      (fun selection => subsetContribution (event :: events) (true :: selection))) =
      subsetSum events + (if event then -subsetSum events else 0)
  have hfalse :
      sumInt ((allAssignments events.length).map
        (fun selection => subsetContribution (event :: events) (false :: selection))) =
        subsetSum events := by
    simp [subsetSum, subsetContribution]
  have htrue :
      sumInt ((allAssignments events.length).map
        (fun selection => subsetContribution (event :: events) (true :: selection))) =
        (if event then -subsetSum events else 0) := by
    cases event with
    | false =>
        change sumInt ((allAssignments events.length).map (fun _ => (0 : Int))) = 0
        exact sumInt_map_zero (allAssignments events.length)
    | true =>
        change sumInt ((allAssignments events.length).map
          (fun selection => -subsetContribution events selection)) =
            -sumInt ((allAssignments events.length).map (subsetContribution events))
        exact sumInt_map_neg (allAssignments events.length) (subsetContribution events)
  rw [hfalse, htrue]

def iePoint : List Bool → Int
  | [] => 1
  | event :: rest => iePoint rest + (if event then -iePoint rest else 0)

theorem subsetSum_eq_iePoint (events : List Bool) :
    subsetSum events = iePoint events := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      rw [subsetSum_cons, iePoint, ih]

theorem iePoint_eq_indicator (events : List Bool) :
    iePoint events = if events.any id then 0 else 1 := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
      cases event <;> cases h : rest.any id <;> simp [iePoint, ih, h]

/-- A literal is `(variable, required truth value)`: `true` is positive and
`false` is negated. `Fin n` rules out out-of-range variable indices. -/
def literalSat {n : Nat} (assignment : List Bool) (lit : Fin n × Bool) : Bool :=
  assignment.getD lit.1.val false == lit.2

def clauseSat {n : Nat} (assignment : List Bool)
    (clause : List (Fin n × Bool)) : Bool :=
  clause.any (literalSat assignment)

def badEvents {n : Nat} (assignment : List Bool)
    (clauses : List (List (Fin n × Bool))) : List Bool :=
  clauses.map (fun clause => !(clauseSat assignment clause))

def formulaSat {n : Nat} (assignment : List Bool)
    (clauses : List (List (Fin n × Bool))) : Bool :=
  !(badEvents assignment clauses).any id

theorem iePoint_badEvents {n : Nat} (assignment : List Bool)
    (clauses : List (List (Fin n × Bool))) :
    iePoint (badEvents assignment clauses) =
      if formulaSat assignment clauses then 1 else 0 := by
  rw [iePoint_eq_indicator]
  simp [formulaSat]

def satCount : List (List Bool) → List (List (Fin n × Bool)) → Nat
  | [], _ => 0
  | assignment :: rest, clauses =>
      (if formulaSat assignment clauses then 1 else 0) + satCount rest clauses

def ieCount : List (List Bool) → List (List (Fin n × Bool)) → Int
  | [], _ => 0
  | assignment :: rest, clauses =>
      subsetSum (badEvents assignment clauses) + ieCount rest clauses

def ieBySubsets (assignments : List (List Bool))
    (clauses : List (List (Fin n × Bool))) : Int :=
  sumInt ((allAssignments clauses.length).map (fun selection =>
    sumInt (assignments.map (fun assignment =>
      subsetContribution (badEvents assignment clauses) selection))))

theorem ieCount_eq_mapSum {n : Nat} (assignments : List (List Bool))
    (clauses : List (List (Fin n × Bool))) :
    ieCount assignments clauses =
      sumInt (assignments.map (fun assignment => subsetSum (badEvents assignment clauses))) := by
  induction assignments with
  | nil => rfl
  | cons assignment rest ih => simp [ieCount, sumInt, ih]

theorem ieCount_eq_ieBySubsets {n : Nat} (assignments : List (List Bool))
    (clauses : List (List (Fin n × Bool))) :
    ieCount assignments clauses = ieBySubsets assignments clauses := by
  rw [ieCount_eq_mapSum]
  unfold ieBySubsets subsetSum badEvents
  simpa only [List.length_map] using
    sumInt_map_swap assignments (allAssignments clauses.length)
      (fun assignment selection =>
        subsetContribution (clauses.map (fun clause => !(clauseSat assignment clause))) selection)

theorem satCount_eq_ieCount {n : Nat} (assignments : List (List Bool))
    (clauses : List (List (Fin n × Bool))) :
    (satCount assignments clauses : Int) = ieCount assignments clauses := by
  induction assignments with
  | nil => rfl
  | cons assignment rest ih =>
      cases h : formulaSat assignment clauses <;>
        simp [satCount, ieCount, h, ih, subsetSum_eq_iePoint, iePoint_badEvents]

theorem allAssignments_satCount_eq_ieCount {n : Nat}
    (clauses : List (List (Fin n × Bool))) :
    (satCount (allAssignments n) clauses : Int) =
      ieCount (allAssignments n) clauses :=
  satCount_eq_ieCount (allAssignments n) clauses

theorem allAssignments_satCount_eq_ieBySubsets {n : Nat}
    (clauses : List (List (Fin n × Bool))) :
    (satCount (allAssignments n) clauses : Int) =
      ieBySubsets (allAssignments n) clauses := by
  rw [allAssignments_satCount_eq_ieCount, ieCount_eq_ieBySubsets]

end LogClauseIE
#print axioms LogClauseIE.allAssignments_satCount_eq_ieBySubsets
#print axioms LogClauseIE.allAssignments_forced_states_nodup
#print axioms LogClauseIE.subset_masks_le_poly
#print axioms LogClauseIE.subset_literal_budget_le_poly
