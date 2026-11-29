import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This tiny checked example shows why a minimum assignment (cycle cover) is not
already a TSP tour. The vertices split into two zero-cost pairs.
-/

def city0 : Fin 4 := ⟨0, by decide⟩
def city1 : Fin 4 := ⟨1, by decide⟩
def city2 : Fin 4 := ⟨2, by decide⟩
def city3 : Fin 4 := ⟨3, by decide⟩

/-- Edges inside each pair cost 0; every edge between pairs costs 1. -/
def pairCost (left right : Fin 4) : Nat :=
  if (left.val < 2) = (right.val < 2) then 0 else 1

/-- A feasible cycle cover: two separate 2-cycles. -/
def minimumCover (city : Fin 4) : Fin 4 :=
  if city.val = 0 then city1
  else if city.val = 1 then city0
  else if city.val = 2 then city3
  else city2

def coverCost : Nat :=
  pairCost city0 (minimumCover city0) +
  pairCost city1 (minimumCover city1) +
  pairCost city2 (minimumCover city2) +
  pairCost city3 (minimumCover city3)

theorem minimumCover_is_permutation :
    (∀ left right, minimumCover left = minimumCover right → left = right) ∧
      (∀ target, ∃ source, minimumCover source = target) := by
  decide

theorem minimumCover_cost_is_zero : coverCost = 0 := by
  decide

theorem first_pair_is_two_cycle :
    minimumCover city0 = city1 ∧ minimumCover city1 = city0 := by
  decide

theorem second_pair_is_two_cycle :
    minimumCover city2 = city3 ∧ minimumCover city3 = city2 := by
  decide

theorem the_cycles_are_separate : minimumCover (minimumCover city0) = city0 := by
  decide

theorem crossing_cost_is_one : pairCost city1 city2 = 1 := by
  decide
