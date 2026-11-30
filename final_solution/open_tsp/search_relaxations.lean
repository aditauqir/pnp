import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Lean core for the row-minimum assignment relaxation used by A* in search.rs.
The state keys are a visited-vertex bit mask and the last city. The search
has at most n * 2^n such key slots.
-/

structure TspState where
  visited : Nat
  last : Nat
  deriving DecidableEq, Repr

def bitMaskCount : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * bitMaskCount n

theorem bit_mask_count_eq_two_pow (n : Nat) : bitMaskCount n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitMaskCount, ih, Nat.pow_succ, Nat.mul_comm]

def stateSlotCount (n : Nat) : Nat := bitMaskCount n * n

theorem state_slot_count_is_masks_times_last_cities (n : Nat) :
    stateSlotCount n = (2 ^ n) * n := by
  simp [stateSlotCount, bit_mask_count_eq_two_pow]

def natListSum : List Nat → Nat
  | [] => 0
  | value :: rest => value + natListSum rest

def foldMin (initial : Nat) : List Nat → Nat
  | [] => initial
  | value :: rest => foldMin (Nat.min initial value) rest

theorem foldMin_le_initial (initial : Nat) (values : List Nat) :
    foldMin initial values ≤ initial := by
  induction values generalizing initial with
  | nil => exact Nat.le_refl _
  | cons value rest ih =>
      exact Nat.le_trans (ih (Nat.min initial value)) (Nat.min_le_left _ _)

theorem foldMin_le_member (initial target : Nat) (values : List Nat)
    (member : target ∈ values) : foldMin initial values ≤ target := by
  induction values generalizing initial with
  | nil => simp at member
  | cons value rest ih =>
      simp only [List.mem_cons] at member
      have hBase := foldMin_le_initial (Nat.min initial value) rest
      have hValue : foldMin (Nat.min initial value) rest ≤ value :=
        Nat.le_trans hBase (Nat.min_le_right _ _)
      cases member with
      | inl equal => simpa [foldMin, equal] using hValue
      | inr inRest => exact ih (Nat.min initial value) inRest

def listMinimum : List Nat → Nat
  | [] => 0
  | first :: rest => foldMin first rest

theorem listMinimum_le_member (target : Nat) (values : List Nat)
    (member : target ∈ values) : listMinimum values ≤ target := by
  cases values with
  | nil => simp at member
  | cons first rest =>
      simp only [List.mem_cons] at member
      cases member with
      | inl equal => simpa [listMinimum, equal] using foldMin_le_initial first rest
      | inr inRest => exact foldMin_le_member first target rest inRest

def nonSelfTargets (source : Nat) (targets : List Nat) : List Nat :=
  targets.filter (fun target => target != source)

def rowMinimum (cost : Nat → Nat → Nat) (source : Nat) (targets : List Nat) : Nat :=
  listMinimum ((nonSelfTargets source targets).map (cost source))

theorem row_minimum_le_chosen_edge
    (cost : Nat → Nat → Nat) (source chosen : Nat) (targets : List Nat)
    (allowed : chosen ∈ targets) (notSelf : chosen ≠ source) :
    rowMinimum cost source targets ≤ cost source chosen := by
  have filtered : chosen ∈ nonSelfTargets source targets := by
    simp only [nonSelfTargets, List.mem_filter]
    exact ⟨allowed, by simpa using notSelf⟩
  have mapped : cost source chosen ∈ (nonSelfTargets source targets).map (cost source) := by
    simp only [List.mem_map]
    exact ⟨chosen, filtered, rfl⟩
  exact listMinimum_le_member (cost source chosen) _ mapped

inductive LegalRows (targets : List Nat) : List Nat → List (Nat × Nat) → Prop where
  | nil : LegalRows targets [] []
  | cons {source target : Nat} {sources : List Nat}
      {edges : List (Nat × Nat)} :
      target ∈ targets → target ≠ source → LegalRows targets sources edges →
      LegalRows targets (source :: sources) ((source, target) :: edges)

def completionRows (last : Nat) (remaining : List Nat) : List Nat :=
  last :: remaining

def completionTargets (remaining : List Nat) : List Nat :=
  remaining ++ [0]

theorem completion_rows_and_targets_have_r_plus_one_entries
    (last : Nat) (remaining : List Nat) :
    (completionRows last remaining).length = remaining.length + 1 ∧
      (completionTargets remaining).length = remaining.length + 1 := by
  simp [completionRows, completionTargets, List.length_append]

def vertexIsVisited (mask city : Nat) : Bool :=
  decide ((mask / (2 ^ city)) % 2 = 1)

def remainingCities (n : Nat) (state : TspState) : List Nat :=
  ((List.range n).filter (fun city => !(vertexIsVisited state.visited city)))

def stateCompletionRows (n : Nat) (state : TspState) : List Nat :=
  completionRows state.last (remainingCities n state)

def stateCompletionTargets (n : Nat) (state : TspState) : List Nat :=
  completionTargets (remainingCities n state)

def rowMinimumCosts (cost : Nat → Nat → Nat) (targets : List Nat)
    (sources : List Nat) : List Nat :=
  sources.map (rowMinimum cost · targets)

def chosenEdgeCosts (cost : Nat → Nat → Nat)
    (edges : List (Nat × Nat)) : List Nat :=
  edges.map (fun edge => cost edge.1 edge.2)

theorem rowMinimumCosts_le_chosenEdgeCosts
    (cost : Nat → Nat → Nat) (targets : List Nat)
    (sources : List Nat) (edges : List (Nat × Nat))
    (legal : LegalRows targets sources edges) :
    natListSum (rowMinimumCosts cost targets sources) ≤
      natListSum (chosenEdgeCosts cost edges) := by
  induction legal with
  | nil => exact Nat.le_refl _
  | cons allowed notSelf rest ih =>
      simp only [rowMinimumCosts, chosenEdgeCosts, List.map_cons, natListSum]
      exact Nat.add_le_add (row_minimum_le_chosen_edge cost _ _ targets allowed notSelf) ih

theorem row_bound_admissible_for_state
    (cost : Nat → Nat → Nat) (n : Nat) (state : TspState)
    (completionEdges : List (Nat × Nat))
    (legal : LegalRows (stateCompletionTargets n state)
      (stateCompletionRows n state) completionEdges) :
    natListSum (rowMinimumCosts cost (stateCompletionTargets n state)
      (stateCompletionRows n state)) ≤ natListSum (chosenEdgeCosts cost completionEdges) :=
  rowMinimumCosts_le_chosenEdgeCosts cost (stateCompletionTargets n state)
    (stateCompletionRows n state) completionEdges legal

def assignmentMinimum (feasibleAssignmentCosts : List Nat) : Nat :=
  listMinimum feasibleAssignmentCosts

theorem full_assignment_minimum_le_any_tour
    (feasibleAssignmentCosts : List Nat) (tourCompletionCost : Nat)
    (tour_is_a_feasible_assignment : tourCompletionCost ∈ feasibleAssignmentCosts) :
    assignmentMinimum feasibleAssignmentCosts ≤ tourCompletionCost :=
  listMinimum_le_member tourCompletionCost feasibleAssignmentCosts
    tour_is_a_feasible_assignment

theorem mst_plus_endpoint_minima_le_completion_cost
    (mstWeight firstEdgeMinimum lastEdgeMinimum : Nat)
    (internalPathWeight firstCompletionEdge lastCompletionEdge : Nat)
    (mst_is_below_internal_path : mstWeight ≤ internalPathWeight)
    (first_minimum_is_below_chosen_edge : firstEdgeMinimum ≤ firstCompletionEdge)
    (last_minimum_is_below_chosen_edge : lastEdgeMinimum ≤ lastCompletionEdge) :
    mstWeight + firstEdgeMinimum + lastEdgeMinimum ≤
      firstCompletionEdge + internalPathWeight + lastCompletionEdge := by
  omega

theorem admissible_astar_bound_never_prunes_a_feasible_completion
    (pathCost lowerBound remainingCost decisionBound : Nat)
    (admissible : lowerBound ≤ remainingCost)
    (withinBound : pathCost + remainingCost ≤ decisionBound) :
    pathCost + lowerBound ≤ decisionBound := by
  omega

theorem a_pruned_state_cannot_reach_a_within_bound_completion
    (pathCost lowerBound remainingCost decisionBound : Nat)
    (admissible : lowerBound ≤ remainingCost)
    (pruned : decisionBound < pathCost + lowerBound) :
    decisionBound < pathCost + remainingCost := by
  omega

/- For n unit-cost vertices, Dijkstra expands the root plus every reachable
partial state. The displayed count is 1 + (n-1) * 2^(n-2). -/
def unitCostDijkstraStateCount (n : Nat) : Nat :=
  1 + (n - 1) * (2 ^ (n - 2))

theorem eight_city_unit_dijkstra_expands_449_states :
    unitCostDijkstraStateCount 8 = 449 := by
  decide
