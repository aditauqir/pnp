-- Copyright (C) 2026 Adi (Noor Tauqir).
-- SPDX-License-Identifier: AGPL-3.0-only
-- Finite exact check of suffix-language separation for SAT prefixes.
--
-- Family: clauses (x_i OR y_i), i < n, over 2n variables.
-- A prefix fixes the x bits. A coarse summary can keep only the number of
-- true x bits. Two prefixes with the same weight but different x sets have
-- different continuation languages: a suffix can satisfy the formula from
-- one prefix and falsify it from the other.
--
-- This is the finite core. The general pigeonhole count is stated in
-- prefix_state_sat_bound.md; Lean checks the finite instances here.

namespace PrefixStateSatBound

/-- Bit i of a prefix assignment is the value of x_i. -/
def xVal (p i : Nat) : Bool := Nat.testBit p i

/-- Bit i of a suffix assignment is the value of y_i. -/
def yVal (s i : Nat) : Bool := Nat.testBit s i

/-- Variable 2*i is x_i; variable 2*i+1 is y_i. -/
def fullVal (p s i : Nat) : Bool :=
  if i % 2 = 0 then xVal p (i / 2) else yVal s (i / 2)

def clauseTrue (p s i : Nat) : Bool :=
  fullVal p s (2 * i) || fullVal p s (2 * i + 1)

def formulaTrue (n p s : Nat) : Bool :=
  (List.range n).all (fun i => clauseTrue p s i)

def weight (n p : Nat) : Nat :=
  (List.range n).countP (fun i => xVal p i)

-- n = 4: the weight-2 class has C(4,2) = 6 prefixes, while the coarse
-- weight summary has only 5 values. Every pair in a same-weight class is
-- separated by some suffix.
theorem four_pair_same_weight_prefixes_are_distinguished :
    ∀ p q : Fin 16,
      weight 4 p.val = weight 4 q.val →
      p ≠ q →
      ∃ s : Fin 16,
        formulaTrue 4 p.val s.val = true ∧
        formulaTrue 4 q.val s.val = false := by
  decide

-- n = 5: the weight-2 class has C(5,2) = 10 prefixes against 6 summaries.
theorem five_pair_same_weight_prefixes_are_distinguished :
    ∀ p q : Fin 32,
      weight 5 p.val = weight 5 q.val →
      p ≠ q →
      ∃ s : Fin 32,
        formulaTrue 5 p.val s.val = true ∧
        formulaTrue 5 q.val s.val = false := by
  decide

#print axioms four_pair_same_weight_prefixes_are_distinguished
#print axioms five_pair_same_weight_prefixes_are_distinguished

end PrefixStateSatBound
