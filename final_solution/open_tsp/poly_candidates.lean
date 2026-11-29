import Std

set_option maxRecDepth 10000

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite checks for polynomial relaxations on small 1/2-cost TSP instances.
The 4-city case defeats assignment and ordinary min-plus walk powers. The
9-city case checks a published fractional subtour-LP example.
-/

def city0 : Fin 4 := ⟨0, by decide⟩
def city1 : Fin 4 := ⟨1, by decide⟩
def city2 : Fin 4 := ⟨2, by decide⟩
def city3 : Fin 4 := ⟨3, by decide⟩

/-- Two pairs have cost 1 inside each pair and cost 2 across pairs. -/
def pairCost12 (left right : Fin 4) : Nat :=
  if (left.val < 2) = (right.val < 2) then 1 else 2

def splitPairCover (city : Fin 4) : Fin 4 :=
  if city.val = 0 then city1
  else if city.val = 1 then city0
  else if city.val = 2 then city3
  else city2

def splitPairCoverCost : Nat :=
  pairCost12 city0 (splitPairCover city0) +
  pairCost12 city1 (splitPairCover city1) +
  pairCost12 city2 (splitPairCover city2) +
  pairCost12 city3 (splitPairCover city3)

theorem split_pair_cover_is_a_permutation :
    (∀ left right, splitPairCover left = splitPairCover right → left = right) ∧
      (∀ target, ∃ source, splitPairCover source = target) := by
  decide

theorem split_pair_cover_cost_four : splitPairCoverCost = 4 := by
  decide

/-- Enumerate all 4^4 orders; every order with four distinct cities costs at least 6. -/
def allFourCityOrdersCheck : Bool :=
  [city0, city1, city2, city3].all (fun a =>
    [city0, city1, city2, city3].all (fun b =>
      [city0, city1, city2, city3].all (fun c =>
        [city0, city1, city2, city3].all (fun d =>
          if decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) then
            decide (6 ≤ pairCost12 a b + pairCost12 b c +
              pairCost12 c d + pairCost12 d a)
          else true))))

theorem every_four_city_tour_cost_at_least_six : allFourCityOrdersCheck = true := by
  decide

theorem cheap_four_step_closed_walk_cost_four :
    pairCost12 city0 city1 + pairCost12 city1 city0 +
      pairCost12 city0 city1 + pairCost12 city1 city0 = 4 := by
  decide

/- The above is a 1/2-cost counterexample: at B=4, the assignment relaxation
   and the four-step min-plus walk accept, while no Hamiltonian tour does. -/

def cheapNineEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8),
   (0, 3), (0, 6), (3, 6), (2, 5), (2, 8), (5, 8)]

def solidNineEdges : List (Nat × Nat) :=
  [(0, 1), (1, 2), (3, 4), (4, 5), (6, 7), (7, 8)]

def halfNineEdges : List (Nat × Nat) :=
  [(0, 3), (0, 6), (3, 6), (2, 5), (2, 8), (5, 8)]

def hasUndirectedEdge (edges : List (Nat × Nat)) (left right : Nat) : Bool :=
  edges.contains (left, right) || edges.contains (right, left)

def edgeCostNine (left right : Nat) : Nat :=
  if hasUndirectedEdge cheapNineEdges left right then 1 else 2

/-- Store twice the fractional LP variable, so half-edges have value 1. -/
def lpX2 (left right : Nat) : Nat :=
  if hasUndirectedEdge solidNineEdges left right then 2
  else if hasUndirectedEdge halfNineEdges left right then 1
  else 0

def degreeX2 (city : Nat) : Nat :=
  (List.range 9).foldl (fun total other => total + lpX2 city other) 0

def lpDegreesCheck : Bool :=
  (List.range 9).all (fun city => decide (degreeX2 city = 4))

def maskHas (mask city : Nat) : Bool :=
  decide ((mask / (2 ^ city)) % 2 = 1)

def maskSize (mask : Nat) : Nat :=
  (List.range 9).foldl
    (fun total city => if maskHas mask city then total + 1 else total) 0

def lpCutX2 (mask : Nat) : Nat :=
  (List.range 9).foldl (fun total left =>
    (List.range 9).foldl (fun inner right =>
      if left < right && maskHas mask left != maskHas mask right then
        inner + lpX2 left right
      else inner) total) 0

def lpCutsCheck : Bool :=
  (List.range 512).all (fun mask =>
    let size := maskSize mask
    if 1 ≤ size && size ≤ 8 then decide (4 ≤ lpCutX2 mask) else true)

def lpObjectiveX2 : Nat :=
  (List.range 9).foldl (fun total left =>
    (List.range 9).foldl (fun inner right =>
      if left < right then inner + lpX2 left right * edgeCostNine left right
      else inner) total) 0

theorem nine_city_fractional_solution_has_degree_two : lpDegreesCheck = true := by
  decide

theorem nine_city_fractional_solution_passes_all_subtour_cuts :
    lpCutsCheck = true := by
  decide

theorem nine_city_fractional_solution_cost_is_nine : lpObjectiveX2 = 18 := by
  decide

/-- Index the 12 cost-1 edges, so all 2^12 candidate cheap edge sets can be checked. -/
def cheapNineEdgeAt : Nat → Nat × Nat
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (3, 4)
  | 3 => (4, 5)
  | 4 => (6, 7)
  | 5 => (7, 8)
  | 6 => (0, 3)
  | 7 => (0, 6)
  | 8 => (3, 6)
  | 9 => (2, 5)
  | 10 => (2, 8)
  | 11 => (5, 8)
  | _ => (0, 0)

def selectedDegree (edgeMask city : Nat) : Nat :=
  (List.range 12).foldl (fun total edgeIndex =>
    let edge := cheapNineEdgeAt edgeIndex
    if maskHas edgeMask edgeIndex && (edge.1 = city || edge.2 = city) then
      total + 1
    else total) 0

def isCheapTwoFactor (edgeMask : Nat) : Bool :=
  (List.range 9).all (fun city => decide (selectedDegree edgeMask city = 2))

def anyCheapTwoFactor : Bool :=
  (List.range 4096).any isCheapTwoFactor

theorem nine_city_cost_one_graph_has_no_two_factor : anyCheapTwoFactor = false := by
  decide

def sampleNineTourCost : Nat :=
  edgeCostNine 0 1 + edgeCostNine 1 2 + edgeCostNine 2 5 +
  edgeCostNine 5 4 + edgeCostNine 4 3 + edgeCostNine 3 6 +
  edgeCostNine 6 7 + edgeCostNine 7 8 + edgeCostNine 8 0

theorem sample_nine_city_tour_cost_is_ten : sampleNineTourCost = 10 := by
  decide
