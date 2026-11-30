/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This is a checked counterexample to using a cycle cover as a Hamiltonian path.
-/
import Std

namespace MatchingDeterminantProbe

def edge (left right : Nat) : Bool :=
  decide ((left < 3 ∧ right < 3 ∧ left ≠ right) ∨
    (3 ≤ left ∧ 3 ≤ right ∧ left ≠ right))

def selectedArcs : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]

def sources : List Nat := selectedArcs.map Prod.fst
def targets : List Nat := selectedArcs.map Prod.snd

theorem sources_once : sources = [0, 1, 2, 3, 4, 5] := rfl
theorem targets_once : targets.Nodup := by decide
theorem targets_six_bounded_vertices :
    targets.length = 6 ∧ (∀ vertex, vertex ∈ targets → vertex < 6) := by decide
theorem selected_edges_exist :
    selectedArcs.all (fun pair => edge pair.1 pair.2) = true := by decide

theorem selected_arcs_form_cycle_cover :
    sources = List.range 6 ∧ targets.Nodup ∧ targets.length = 6 ∧
      (∀ vertex, vertex ∈ targets → vertex < 6) ∧
      selectedArcs.all (fun pair => edge pair.1 pair.2) = true := by
  decide

theorem edge_stays_in_half {left right : Nat} (h : edge left right = true) :
    (left < 3) = (right < 3) := by
  by_cases hl : left < 3 <;> by_cases hr : right < 3 <;>
    simp [edge, hl, hr] at h ⊢ <;> omega

def allSameSide : List Nat → Prop
  | [] => True
  | head :: tail => ∀ vertex, vertex ∈ head :: tail → (head < 3) = (vertex < 3)

def edgesAlong : List Nat → Bool
  | [] => true
  | [_] => true
  | left :: right :: rest => edge left right && edgesAlong (right :: rest)

theorem edge_path_stays_in_half : ∀ path,
    edgesAlong path = true → allSameSide path
  | [], _ => trivial
  | [head], _ => by
      intro vertex member
      simp at member
      subst vertex
      rfl
  | head :: next :: rest, h => by
      simp only [edgesAlong, Bool.and_eq_true] at h
      rcases h with ⟨firstEdge, remainingEdges⟩
      have sameFirst := edge_stays_in_half firstEdge
      have sameRest := edge_path_stays_in_half (next :: rest) remainingEdges
      intro vertex member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · rfl
      · have tailMember : vertex ∈ next :: rest := by
          simp only [List.mem_cons]
          exact member
        exact sameFirst.trans (sameRest vertex tailMember)

def spanningWalk (path : List Nat) : Prop :=
  (∀ vertex, vertex < 6 → vertex ∈ path) ∧ edgesAlong path = true

theorem no_spanning_walk : ¬ ∃ path, spanningWalk path := by
  rintro ⟨path, ⟨covers, pathEdges⟩⟩
  have containsZero : 0 ∈ path := covers 0 (by decide)
  have containsThree : 3 ∈ path := covers 3 (by decide)
  cases path with
  | nil => simp at containsZero
  | cons head tail =>
      have same := edge_path_stays_in_half (head :: tail) pathEdges
      have zeroSide := same 0 containsZero
      have threeSide := same 3 containsThree
      have impossible : (0 < 3) = (3 < 3) := zeroSide.symm.trans threeSide
      simp at impossible

end MatchingDeterminantProbe
