-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

namespace FlintPhiPreservationContract
universe u v

structure Lit where
  var : Nat
  positive : Bool
  deriving DecidableEq, Repr

def opposite (literal : Lit) : Lit := ⟨literal.var, !literal.positive⟩
def positiveLit (varId : Nat) : Lit := ⟨varId, true⟩
def negativeLit (varId : Nat) : Lit := ⟨varId, false⟩

def evalLit (assignment : Nat → Bool) (literal : Lit) : Bool :=
  if literal.positive then assignment literal.var else !assignment literal.var

theorem eval_opposite (assignment : Nat → Bool) (l : Lit) :
    evalLit assignment (opposite l) = !(evalLit assignment l) := by
  cases l with
  | mk x positive => cases positive <;> simp [evalLit, opposite]

abbrev Mask (Cell : Type u) (Pos : Type v) := Cell → Pos → Bool

def meetMask {Cell : Type u} {Pos : Type v}
    (left right : Mask Cell Pos) : Mask Cell Pos :=
  fun cell pos => left cell pos && right cell pos

def outsideFour {Cell : Type u} (i j k l cell : Cell) : Prop :=
  cell ≠ i ∧ cell ≠ j ∧ cell ≠ k ∧ cell ≠ l

def retainsTrueOutside {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit) (assignment : Nat → Bool)
    (i j : Cell) (mask : Mask Cell Pos) : Prop :=
  ∀ cell pos, cell ≠ i → cell ≠ j →
    evalLit assignment (literal cell pos) = true → mask cell pos = true

def zeroOutside {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit) (mask : Mask Cell Pos)
    (outside : Cell → Prop) (target : Lit) : Prop :=
  ∃ cell pos, outside cell ∧ literal cell pos = target ∧ mask cell pos = false

/-- An intersection keeps every true literal outside all four endpoint cells
    if both input sequences preserve true literals outside their own endpoints. -/
theorem meet_keeps_true_outside_four
    {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit) (assignment : Nat → Bool)
    (i j k l : Cell) (left right : Mask Cell Pos)
    (leftPreserves : retainsTrueOutside literal assignment i j left)
    (rightPreserves : retainsTrueOutside literal assignment k l right)
    {cell : Cell} {pos : Pos}
    (outside : outsideFour i j k l cell)
    (literalTrue : evalLit assignment (literal cell pos) = true) :
    meetMask left right cell pos = true := by
  have hLeft := leftPreserves cell pos outside.1 outside.2.1 literalTrue
  have hRight := rightPreserves cell pos outside.2.2.1 outside.2.2.2 literalTrue
  simp [meetMask, hLeft, hRight]

/-- The corrected AND form of Phi cannot reject a satisfying assignment
    when its four endpoint sequences preserve all true outside literals. -/
theorem both_outside_phi_cannot_fire
    {Cell : Type u} {Pos : Type v}
    [DecidableEq Cell] [DecidableEq Pos]
    (literal : Cell → Pos → Lit) (assignment : Nat → Bool)
    (varId : Nat) (i j k l : Cell) (left right : Mask Cell Pos)
    (leftPreserves : retainsTrueOutside literal assignment i j left)
    (rightPreserves : retainsTrueOutside literal assignment k l right) :
    ¬ (zeroOutside literal (meetMask left right) (outsideFour i j k l)
        (positiveLit varId) ∧
       zeroOutside literal (meetMask left right) (outsideFour i j k l)
        (negativeLit varId)) := by
  intro both
  cases hAssignment : assignment varId with
  | true =>
      rcases both.1 with ⟨cell, pos, outside, hLiteral, hZero⟩
      have hTrue : evalLit assignment (literal cell pos) = true := by
        rw [hLiteral]
        simp [evalLit, positiveLit, hAssignment]
      have hLive := meet_keeps_true_outside_four literal assignment
        i j k l left right leftPreserves rightPreserves outside hTrue
      rw [hZero] at hLive
      contradiction
  | false =>
      rcases both.2 with ⟨cell, pos, outside, hLiteral, hZero⟩
      have hTrue : evalLit assignment (literal cell pos) = true := by
        rw [hLiteral]
        simp [evalLit, negativeLit, hAssignment]
      have hLive := meet_keeps_true_outside_four literal assignment
        i j k l left right leftPreserves rightPreserves outside hTrue
      rw [hZero] at hLive
      contradiction

end FlintPhiPreservationContract

#print axioms FlintPhiPreservationContract.both_outside_phi_cannot_fire
