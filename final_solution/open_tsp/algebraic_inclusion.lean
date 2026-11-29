import Std

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite Lean checks for two four-city examples of the vertex-subset
inclusion-exclusion formula for Hamiltonian cycles. This file does not prove
the formula for arbitrary graphs or give a polynomial-time algorithm.
-/

def fourCities : List Nat := [0, 1, 2, 3]

def bitIsSet (mask bit : Nat) : Bool :=
  decide ((mask / (2 ^ bit)) % 2 = 1)

def fourEdgeIndex (left right : Nat) : Nat :=
  if left == 0 then
    if right == 1 then 0 else if right == 2 then 1 else if right == 3 then 2 else 6
  else if left == 1 then
    if right == 0 then 0 else if right == 2 then 3 else if right == 3 then 4 else 6
  else if left == 2 then
    if right == 0 then 1 else if right == 1 then 3 else if right == 3 then 5 else 6
  else if left == 3 then
    if right == 0 then 2 else if right == 1 then 4 else if right == 2 then 5 else 6
  else 6

def graphHasEdge (graphMask left right : Nat) : Bool :=
  let edgeIndex := fourEdgeIndex left right
  decide (edgeIndex < 6) && bitIsSet graphMask edgeIndex

def vertexMaskHas (vertexMask vertex : Nat) : Bool := bitIsSet vertexMask vertex

def closedWalkCount4 (graphMask vertexMask : Nat) : Nat :=
  fourCities.foldl (fun total a =>
    fourCities.foldl (fun totalB b =>
      fourCities.foldl (fun totalC c =>
        fourCities.foldl (fun totalD d =>
          if vertexMaskHas vertexMask a && vertexMaskHas vertexMask b &&
              vertexMaskHas vertexMask c && vertexMaskHas vertexMask d &&
              graphHasEdge graphMask a b && graphHasEdge graphMask b c &&
              graphHasEdge graphMask c d && graphHasEdge graphMask d a then
            totalD + 1
          else totalD) totalC) totalB) total) 0

def vertexMaskSize4 (vertexMask : Nat) : Nat :=
  fourCities.foldl
    (fun total city => if vertexMaskHas vertexMask city then total + 1 else total) 0

/-- Alternating sum of closed-walk counts on every induced vertex subset. -/
def inclusionExclusionCount4 (graphMask : Nat) : Int :=
  (List.range 16).foldl (fun total vertexMask =>
    let unused := 4 - vertexMaskSize4 vertexMask
    let sign : Int := if unused % 2 = 0 then 1 else -1
    total + sign * Int.ofNat (closedWalkCount4 graphMask vertexMask)) 0

/-- Direct count of closed walks that use all four vertices. -/
def hamiltonWalkCount4 (graphMask : Nat) : Nat :=
  fourCities.foldl (fun total a =>
    fourCities.foldl (fun totalB b =>
      fourCities.foldl (fun totalC c =>
        fourCities.foldl (fun totalD d =>
          if [a, b, c, d].Nodup &&
              graphHasEdge graphMask a b && graphHasEdge graphMask b c &&
              graphHasEdge graphMask c d && graphHasEdge graphMask d a then
            totalD + 1
          else totalD) totalC) totalB) total) 0

/-- Two disjoint cheap pairs: the inclusion-exclusion count correctly returns 0. -/
theorem split_pair_graph_has_no_hamilton_cycle_by_ie :
    inclusionExclusionCount4 33 = 0 := by
  decide

/-- A four-cycle graph: two orientations and four start cities give 8 walks. -/
theorem four_cycle_graph_has_eight_hamilton_walks_by_ie :
    inclusionExclusionCount4 45 = 8 := by
  decide
