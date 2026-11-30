-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir)
-- Finite check of the fixed-class orbit count for the two-class family.

namespace ProductSymmetry

def allAssignments : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (allAssignments n).map (false :: ·) ++
      (allAssignments n).map (true :: ·)

def trueCount : List Bool → Nat
  | [] => 0
  | false :: xs => trueCount xs
  | true :: xs => trueCount xs + 1

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def allPairs (m : Nat) : List (List Bool × List Bool) :=
  (allAssignments m).flatMap fun xs =>
    (allAssignments m).map fun ys => (xs, ys)

def modelCount (m : Nat) : Nat :=
  ((allPairs m).filter fun p =>
    trueCount p.1 ≤ 1 || trueCount p.2 = 0).length

def orbitCount (m : Nat) : Nat :=
  ((List.range (m + 1)).flatMap fun a =>
    (List.range (m + 1)).map fun b =>
      if a ≤ 1 || b = 0 then chooseNat m a * chooseNat m b else 0).sum

example : modelCount 4 = 91 := by decide
example : orbitCount 4 = 91 := by decide
example : modelCount 4 = orbitCount 4 := by decide

end ProductSymmetry
