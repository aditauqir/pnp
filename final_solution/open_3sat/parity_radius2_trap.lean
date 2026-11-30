-- Copyright (C) 2026 Adi (Noor Tauqir).
-- SPDX-License-Identifier: AGPL-3.0-only
-- Finite check of the Q3 charge-boundary radius-2 local minimum.

namespace ParityRadiusTwoTrap

set_option maxRecDepth 1000000

def edge (index : Nat) : Nat × Nat :=
  match index with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 4)
  | 3 => (1, 3)
  | 4 => (1, 5)
  | 5 => (2, 3)
  | 6 => (2, 6)
  | 7 => (3, 7)
  | 8 => (4, 5)
  | 9 => (4, 6)
  | 10 => (5, 7)
  | 11 => (6, 7)
  | _ => (0, 0)

def selectedDegree (flip vertex : Nat) : Nat :=
  ((List.range 12).filter fun index =>
    Nat.testBit flip index &&
      (((edge index).1 == vertex) || ((edge index).2 == vertex))).length

def boundaryOdd (flip vertex : Nat) : Bool := selectedDegree flip vertex % 2 == 1

def charged (vertex : Nat) : Bool := vertex == 0 || vertex == 7

def violated (flip vertex : Nat) : Bool := boundaryOdd flip vertex != charged vertex

def violationCount (flip : Nat) : Nat :=
  ((List.range 8).filter fun vertex => violated flip vertex).length

def flipSize (flip : Nat) : Nat :=
  ((List.range 12).filter fun index => Nat.testBit flip index).length

theorem zero_assignment_has_two_violations : violationCount 0 = 2 := by decide

theorem path_0_1_3_7_satisfies : violationCount 137 = 0 := by decide

theorem every_radius_two_flip_has_at_least_two_violations :
    ∀ flip : Fin 4096, flipSize flip.val ≤ 2 → violationCount flip.val ≥ 2 := by
  decide

end ParityRadiusTwoTrap
