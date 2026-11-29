/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This is a finite check of the omegaMAX pseudocode on one graph and one valid
degree-sorted order. It is not a proof that every tie order fails, nor a proof
that no other polynomial-time clique algorithm exists.
-/

import Lean

/- The edge list is the relabeling of an 8-vertex counterexample. -/
def omegaEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),
   (1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),
   (3,4),(3,6),(3,7),(4,5)]

def omegaAdjacent (x y : Nat) : Bool :=
  decide ((x, y) ∈ omegaEdges ∨ (y, x) ∈ omegaEdges)

def omegaDegree (x : Nat) : Nat :=
  ((List.range 8).filter (fun y => omegaAdjacent x y)).length

/- The paper's IP/OP loop: choose the first remaining vertex, then keep only
   its later neighbors and repeat. -/
def greedyClique : List Nat → List Nat
  | [] => []
  | x :: rest => x :: greedyClique (rest.filter (fun y => omegaAdjacent x y))
termination_by order => order.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def rotateLeft {α : Type} : List α → List α
  | [] => []
  | x :: rest => rest ++ [x]

def betterClique (best candidate : List Nat) : List Nat :=
  if best.length < candidate.length then candidate else best

/- Test every cyclic rotation of S, as in pseudocode steps (10)-(21). -/
def scanRotations : Nat → List Nat → List Nat → List Nat
  | 0, _, best => best
  | fuel + 1, order, best =>
      scanRotations fuel (rotateLeft order) (betterClique best (greedyClique order))

def lastNonNeighbor (pref : List Nat) (vertex : Nat) : Option Nat :=
  ((pref.filter (fun x => !(omegaAdjacent x vertex))).getLast?)

def removeVertex (vertices : List Nat) (vertex : Nat) : List Nat :=
  vertices.filter (fun x => decide (x ≠ vertex))

/- Process each longer prefix of the supplied order. -/
def omegaMAXLoop : List Nat → List Nat → List Nat → List Nat
  | _, [], best => best
  | pref, z :: tail, best =>
      let window := pref ++ [z]
      if pref.all (fun x => omegaAdjacent z x) then
        omegaMAXLoop window tail (best ++ [z])
      else
        match lastNonNeighbor pref z with
        | none => omegaMAXLoop window tail best
        | some removed =>
            let candidates := removeVertex window removed
            omegaMAXLoop window tail (scanRotations candidates.length candidates best)

/- This is degree-descending order, with equal degrees sorted by vertex ID. -/
def omegaMAXFixedDegreeOrder : List Nat :=
  omegaMAXLoop [0] [1,2,3,4,5,6,7] [0]

def isClique : List Nat → Bool
  | [] => true
  | x :: rest => rest.all (fun y => omegaAdjacent x y) && isClique rest

theorem omega_degrees_are_sorted :
    List.map omegaDegree [0,1,2,3,4,5,6,7] = [6,5,5,5,4,4,4,3] := by
  decide

theorem omegaMAX_fixed_order_returns :
    omegaMAXFixedDegreeOrder = [0,2,3] := by
  native_decide

theorem larger_clique_exists : isClique [0,2,3,6] = true := by
  decide

theorem omegaMAX_fixed_order_misses_larger_clique :
    omegaMAXFixedDegreeOrder.length < [0,2,3,6].length ∧
      isClique [0,2,3,6] = true := by
  constructor
  · rw [omegaMAX_fixed_order_returns]
    decide
  · exact larger_clique_exists

/- For the branch-selection reduction described in literature_audit.md, h is
   the clique number of H and t is the size of the added disjoint clique. -/
theorem child_comparison_detects_threshold {h t : Nat} :
    max h (t + 1) < max (h + 1) t ↔ t < h := by
  omega
