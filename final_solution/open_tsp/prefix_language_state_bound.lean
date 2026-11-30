-- Copyright (C) 2026 Adi (Noor Tauqir).
-- SPDX-License-Identifier: AGPL-3.0-only
-- Finite exact check of suffix-language separation for the weighted TSP family.

namespace PrefixLanguageStateBound

def has (mask vertex : Nat) : Bool := Nat.testBit mask vertex

def vertices (n mask : Nat) : List Nat :=
  (List.range n).filter (fun vertex => has mask vertex)

def complement (n mask : Nat) : List Nat :=
  (List.range n).filter (fun vertex => !(has mask vertex))

def size (n mask : Nat) : Nat := (vertices n mask).length

def labelSum (n mask : Nat) : Nat := (vertices n mask).sum

/-- In a complete graph, this is exactly a suffix that visits every unvisited
city once, and does not revisit any city already in the prefix. -/
def validSuffix (n visited : Nat) (suffix : List Nat) : Bool :=
  suffix.Nodup &&
  suffix.all (fun vertex => vertex < n && !(has visited vertex)) &&
  (List.range n).all (fun vertex => has visited vertex || suffix.contains vertex)

theorem six_city_same_cost_states_are_distinguished :
    ∀ s t : Fin 64,
      has s.val 0 = true → has s.val 1 = true →
      has t.val 0 = true → has t.val 1 = true →
      s ≠ t → size 6 s.val = size 6 t.val → labelSum 6 s.val = labelSum 6 t.val →
      validSuffix 6 s.val (complement 6 s.val) = true ∧
      validSuffix 6 t.val (complement 6 s.val) = false := by
  decide

end PrefixLanguageStateBound
