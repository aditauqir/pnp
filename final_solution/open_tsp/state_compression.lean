import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

A finite counterexample to merging Held-Karp states by only (subset size,
last city). The lower-prefix state has a much worse completion, so keeping
only it loses the best completion represented by this key.
-/

def orderedEdge (left right : Nat) : Nat × Nat :=
  if left ≤ right then (left, right) else (right, left)

def edgeCost5 (left right : Nat) : Nat :=
  match orderedEdge left right with
  | (0, 1) => 5
  | (0, 2) => 100
  | (0, 3) => 1
  | (0, 4) => 1
  | (1, 2) => 5
  | (1, 3) => 100
  | (1, 4) => 100
  | (2, 3) => 1
  | (2, 4) => 100
  | (3, 4) => 1
  | _ => 0

def pathCost5 : List Nat → Nat
  | left :: right :: rest => edgeCost5 left right + pathCost5 (right :: rest)
  | _ => 0

def maskHasCity5 (mask city : Nat) : Bool :=
  decide ((mask / (2 ^ city)) % 2 = 1)

def maskSize5 (mask : Nat) : Nat :=
  (List.range 5).foldl
    (fun count city => if maskHasCity5 mask city then count + 1 else count) 0

def compressedKey (mask last : Nat) : Nat × Nat := (maskSize5 mask, last)

theorem two_states_collide_under_size_and_last_key :
    compressedKey 7 2 = compressedKey 13 2 := by
  decide

theorem the_discarded_prefix_has_the_better_completion :
    pathCost5 [0, 1, 2] = 10 ∧
    pathCost5 [0, 3, 2] = 2 ∧
    pathCost5 [2, 3, 4, 0] = 3 ∧
    pathCost5 [2, 1, 4, 0] = 106 ∧
    pathCost5 [0, 1, 2] + pathCost5 [2, 3, 4, 0] <
      pathCost5 [0, 3, 2] + pathCost5 [2, 1, 4, 0] := by
  decide
