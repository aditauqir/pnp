-- Copyright (C) 2026 Adi (Noor Tauqir).
-- SPDX-License-Identifier: AGPL-3.0-only
-- Finite check for the six-rung prism at radius two.

namespace PrismRadiusTwoTrap

set_option maxRecDepth 10000

def edge (index : Nat) : Nat × Nat :=
  if index < 6 then (2 * index, 2 * ((index + 1) % 6))
  else if index < 12 then
    let i := index - 6
    (2 * i + 1, 2 * ((i + 1) % 6) + 1)
  else
    let i := index - 12
    (2 * i, 2 * i + 1)

def selectedDegree (flip vertex : Nat) : Nat :=
  ((List.range 18).filter fun index =>
    Nat.testBit flip index &&
      (((edge index).1 == vertex) || ((edge index).2 == vertex))).length

def boundaryOdd (flip vertex : Nat) : Bool := selectedDegree flip vertex % 2 == 1

def charged (vertex : Nat) : Bool := vertex == 0 || vertex == 6

def violated (flip vertex : Nat) : Bool := boundaryOdd flip vertex != charged vertex

def violationCount (flip : Nat) : Nat :=
  ((List.range 12).filter fun vertex => violated flip vertex).length

def singles : List Nat := (List.range 18).map fun i => 2 ^ i

def doubles : List Nat :=
  (List.range 18).flatMap fun i =>
    ((List.range 18).filter fun j => i < j).map fun j => 2 ^ i + 2 ^ j

def radiusTwoFlips : List Nat := [0] ++ singles ++ doubles

theorem all_radius_two_flips_listed : radiusTwoFlips.length = 172 := by decide

theorem zero_assignment_has_two_violations : violationCount 0 = 2 := by decide

theorem top_path_0_1_2_3_satisfies : violationCount 7 = 0 := by decide

theorem no_radius_two_strict_descent :
    radiusTwoFlips.all (fun flip => decide (violationCount flip ≥ 2)) = true := by
  decide

end PrismRadiusTwoTrap
