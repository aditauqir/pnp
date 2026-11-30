-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std
import positive_triples_affine_width

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-
This fixed 20-variable CNF keeps the positive-triples affine-width witness,
but avoids pure variables and pairwise variable-swap symmetry. It is easy SAT,
not a hard instance or a lower bound for SAT algorithms.
-/
namespace AffineBipolarCounterexample

def variableCount : Nat := 20

structure Lit where
  id : Nat
  positive : Bool
  deriving DecidableEq, Repr

structure Clause where
  first : Lit
  second : Lit
  third : Lit
  deriving DecidableEq, Repr

def pos (v : Nat) : Lit := ⟨v, true⟩
def neg (v : Nat) : Lit := ⟨v, false⟩
def clause (a b c : Lit) : Clause := ⟨a, b, c⟩

-- One positive clause for every unordered three-variable set.
def positiveTriples : List Clause :=
  (List.range variableCount).flatMap fun i =>
    (List.range variableCount).flatMap fun j =>
      (List.range variableCount).filterMap fun k =>
        if decide (i < j ∧ j < k) then
          some (clause (pos i) (pos j) (pos k))
        else none

-- The false variable 0 anchors a path through variables 2 through 19.
def negativePath : List Clause :=
  (List.range 17).map fun i =>
    clause (neg 0) (neg (i + 2)) (neg (i + 3))

-- Variable 1 is the second false variable in the witness.
def negativeTag : Clause := clause (neg 0) (neg 1) (neg 2)

def formula : List Clause := positiveTriples ++ negativePath ++ [negativeTag]

def witness (v : Nat) : Bool := decide (2 ≤ v)

def evalLit (assignment : Nat → Bool) (literal : Lit) : Bool :=
  if literal.positive then assignment literal.id
  else !(assignment literal.id)

def evalClause (assignment : Nat → Bool) (c : Clause) : Bool :=
  evalLit assignment c.first || evalLit assignment c.second || evalLit assignment c.third

def evalFormula (assignment : Nat → Bool) : Bool :=
  formula.all (evalClause assignment)

theorem positive_component_has_1140_clauses : positiveTriples.length = 1140 := by decide

theorem total_clause_count : formula.length = 1158 := by decide

-- Encode each signed literal at a distinct bit, so addition makes a
-- clause-order-independent code for a three-literal clause.
def litCode (literal : Lit) : Nat :=
  2 * literal.id + (if literal.positive then 1 else 0)

def clauseCode (c : Clause) : Nat :=
  2 ^ litCode c.first + 2 ^ litCode c.second + 2 ^ litCode c.third

def swapId (a b v : Nat) : Nat :=
  if v = a then b else if v = b then a else v

def swapClause (a b : Nat) (c : Clause) : Clause :=
  clause
    ⟨swapId a b c.first.id, c.first.positive⟩
    ⟨swapId a b c.second.id, c.second.positive⟩
    ⟨swapId a b c.third.id, c.third.positive⟩

def negativeMarkers : List Clause := negativePath ++ [negativeTag]
def negativeMarkerCodes : List Nat := negativeMarkers.map clauseCode

def pairSwapPreservesMarkers (a b : Nat) : Bool :=
  decide (List.Perm negativeMarkerCodes
    (negativeMarkers.map fun c => clauseCode (swapClause a b c)))

def variablePairs : List (Nat × Nat) :=
  (List.range variableCount).flatMap fun a =>
    (List.range variableCount).filterMap fun b =>
      if decide (a < b) then some (a, b) else none

def noPairSwapSymmetry : Bool :=
  variablePairs.all fun pair => !(pairSwapPreservesMarkers pair.1 pair.2)

-- Every all-positive triple is present, so the positive block is invariant
-- under every variable permutation. Since swaps preserve signs, a full CNF
-- symmetry must also preserve this all-negative marker block.
theorem no_pairwise_variable_swap_preserves_negative_markers :
    noPairSwapSymmetry = true := by decide

theorem fixed_witness_satisfies_formula : evalFormula witness = true := by decide

def occurs (literal : Lit) : Bool :=
  formula.any fun c =>
    decide (c.first = literal) || decide (c.second = literal) || decide (c.third = literal)

def everyVariableHasBothSigns : Bool :=
  (List.range variableCount).all fun v => occurs (pos v) && occurs (neg v)

theorem every_variable_occurs_in_both_signs : everyVariableHasBothSigns = true := by decide

def clauseHasThreeDistinctVariables (c : Clause) : Bool :=
    decide (c.first.id ≠ c.second.id ∧
    c.first.id ≠ c.third.id ∧
    c.second.id ≠ c.third.id)

def allClausesHaveThreeDistinctVariables : Bool :=
  formula.all clauseHasThreeDistinctVariables

theorem every_clause_has_three_distinct_variables :
    allClausesHaveThreeDistinctVariables = true := by decide

def uniformSigns (c : Clause) : Bool :=
  (c.first.positive && c.second.positive && c.third.positive) ||
    (!c.first.positive && !c.second.positive && !c.third.positive)

def everyClauseHasUniformSigns : Bool := formula.all uniformSigns

theorem every_clause_is_uniform_sign : everyClauseHasUniformSigns = true := by decide

def signMask (c : Clause) : Nat :=
  (if c.first.positive then 1 else 0) +
  (if c.second.positive then 2 else 0) +
  (if c.third.positive then 4 else 0)

theorem uniform_clause_has_only_two_sign_masks (c : Clause)
    (h : uniformSigns c = true) : signMask c = 0 ∨ signMask c = 7 := by
  rcases c with ⟨⟨v₁, s₁⟩, ⟨v₂, s₂⟩, ⟨v₃, s₃⟩⟩
  cases s₁ <;> cases s₂ <;> cases s₃ <;>
    simp_all [uniformSigns, signMask]

theorem uniform_formula_clause (c : Clause) (hc : c ∈ formula) :
    uniformSigns c = true := by
  have hAll : formula.all uniformSigns = true := by decide
  exact (List.all_eq_true.mp hAll) c hc

def FourMasksDistinct (a b c d : Clause) : Prop :=
  signMask a ≠ signMask b ∧ signMask a ≠ signMask c ∧
  signMask a ≠ signMask d ∧ signMask b ≠ signMask c ∧
  signMask b ≠ signMask d ∧ signMask c ≠ signMask d

/- A parity group needs four distinct forbidden-pattern masks. This formula has
   only masks 0 and 7, so this stronger global statement excludes such a group. -/
theorem no_four_distinct_clause_patterns
    {a b c d : Clause}
    (ha : a ∈ formula) (hb : b ∈ formula)
    (hc : c ∈ formula) (hd : d ∈ formula) :
    ¬ FourMasksDistinct a b c d := by
  have haMask := uniform_clause_has_only_two_sign_masks a (uniform_formula_clause a ha)
  have hbMask := uniform_clause_has_only_two_sign_masks b (uniform_formula_clause b hb)
  have hcMask := uniform_clause_has_only_two_sign_masks c (uniform_formula_clause c hc)
  have hdMask := uniform_clause_has_only_two_sign_masks d (uniform_formula_clause d hd)
  rcases haMask with haMask | haMask <;>
    rcases hbMask with hbMask | hbMask <;>
    rcases hcMask with hcMask | hcMask <;>
    rcases hdMask with hdMask | hdMask <;>
    simp_all [FourMasksDistinct]

-- The positive factors contain every three-element subset of input rows.
def PositiveFactorTriple (i j k : Nat) : Prop :=
  i < variableCount ∧ j < variableCount ∧ k < variableCount ∧
    i ≠ j ∧ j ≠ k ∧ i ≠ k

theorem affine_coordinates_share_a_positive_factor
    (d : Nat) (rows : Nat → List Nat)
    (cover : ∀ p, p < d → ∃ i, i < variableCount ∧ p ∈ rows i)
    (p q : Nat) (hp : p < d) (hq : q < d) :
    ∃ i j k, PositiveFactorTriple i j k ∧
      p ∈ rows i ++ rows j ++ rows k ∧ q ∈ rows i ++ rows j ++ rows k := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hjk, hik, hpScope, hqScope⟩ :=
    PositiveTriples.all_triple_scopes_complete variableCount d rows (by decide)
      cover p q hp hq
  exact ⟨i, j, k, ⟨hi, hj, hk, hij, hjk, hik⟩, hpScope, hqScope⟩

/- In an invertible affine map, every parameter column appears in some row,
   exactly the cover hypothesis above. The imported theorem then puts every
   parameter pair together in a positive-triple factor scope. Thus the union-
   support primal graph is complete for every such basis. -/

end AffineBipolarCounterexample

#print axioms AffineBipolarCounterexample.fixed_witness_satisfies_formula
#print axioms AffineBipolarCounterexample.every_variable_occurs_in_both_signs
#print axioms AffineBipolarCounterexample.no_four_distinct_clause_patterns
#print axioms AffineBipolarCounterexample.no_pairwise_variable_swap_preserves_negative_markers
#print axioms AffineBipolarCounterexample.affine_coordinates_share_a_positive_factor
