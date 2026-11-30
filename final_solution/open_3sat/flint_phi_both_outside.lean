/-
Copyright (C) 2026 Adi (Noor Tauqir).
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Standalone Lean check for the intended stronger Phi condition.
  Scope: initial edge sequences whose endpoints are selected true literals
  under one assignment, followed only by LCR/KK refinement.
  No cross-S-set comparison or prior global refinement is assumed.
-/
namespace FlintStrongPhi
universe u v

structure Lit where
  var : Nat
  positive : Bool
  deriving DecidableEq, Repr

def opposite (l : Lit) : Lit := ⟨l.var, !l.positive⟩
def positiveLit (x : Nat) : Lit := ⟨x, true⟩
def negativeLit (x : Nat) : Lit := ⟨x, false⟩

def evalLit (assignment : Nat → Bool) (l : Lit) : Bool :=
  if l.positive then assignment l.var else !(assignment l.var)

theorem eval_opposite (assignment : Nat → Bool) (l : Lit) :
    evalLit assignment (opposite l) = !(evalLit assignment l) := by
  cases l with
  | mk x positive =>
      cases positive <;> simp [evalLit, opposite]

abbrev Mask (Cell : Type u) (Pos : Type v) := Cell → Pos → Bool

def singletonAt {Cell : Type u} {Pos : Type v}
    (mask : Mask Cell Pos) (cell : Cell) (pos : Pos) : Prop :=
  mask cell pos = true ∧ ∀ other, other ≠ pos → mask cell other = false

/-- One LCR step only removes bits justified by an opposite singleton. -/
def LCRStep {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit)
    (before after : Mask Cell Pos) : Prop :=
  (∀ cell pos, after cell pos = true → before cell pos = true) ∧
  (∀ cell pos, before cell pos = true → after cell pos = false →
    ∃ otherCell otherPos,
      singletonAt before otherCell otherPos ∧
      literal cell pos = opposite (literal otherCell otherPos))

inductive LCRReach {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit) :
    Mask Cell Pos → Mask Cell Pos → Prop where
  | refl (mask : Mask Cell Pos) : LCRReach literal mask mask
  | one {before after : Mask Cell Pos} :
      LCRStep literal before after → LCRReach literal before after
  | comp {first middle last : Mask Cell Pos} :
      LCRReach literal first middle →
      LCRReach literal middle last →
      LCRReach literal first last

/-- A singleton must be the selected literal when every cell keeps its choice. -/
theorem singleton_eq_pick
    {Cell : Type u} {Pos : Type v}
    (mask : Mask Cell Pos) (pick : Cell → Pos)
    (present : ∀ cell, mask cell (pick cell) = true)
    {cell : Cell} {pos : Pos}
    (hsingle : singletonAt mask cell pos) : pos = pick cell := by
  by_cases h : pos = pick cell
  · exact h
  · have hfalse := hsingle.2 (pick cell) (Ne.symm h)
    rw [present cell] at hfalse
    contradiction

theorem true_literal_not_opposite
    {assignment : Nat → Bool} {left right : Lit}
    (leftTrue : evalLit assignment left = true)
    (rightTrue : evalLit assignment right = true) :
    left ≠ opposite right := by
  intro h
  have hval := congrArg (evalLit assignment) h
  rw [leftTrue, eval_opposite, rightTrue] at hval
  simp at hval

/-- An LCR step cannot delete a live literal true in the assignment. -/
theorem lcr_step_keeps_true_literal
    {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit) (pick : Cell → Pos)
    (assignment : Nat → Bool)
    {before after : Mask Cell Pos}
    (chosenPresent : ∀ cell, before cell (pick cell) = true)
    (chosenTrue : ∀ cell, evalLit assignment (literal cell (pick cell)) = true)
    (step : LCRStep literal before after)
    {cell : Cell} {pos : Pos}
    (wasLive : before cell pos = true)
    (isTrue : evalLit assignment (literal cell pos) = true) :
    after cell pos = true := by
  cases hAfter : after cell pos with
  | true => rfl
  | false =>
      obtain ⟨otherCell, otherPos, hsingle, hOpp⟩ :=
        step.2 cell pos wasLive hAfter
      have hPick := singleton_eq_pick before pick chosenPresent hsingle
      subst otherPos
      have hNoOpp :=
        true_literal_not_opposite isTrue (chosenTrue otherCell)
      exact False.elim (hNoOpp hOpp)

/-- Every finite LCR sequence keeps true literals; its chosen true bit also prevents a K deletion. -/
theorem lcr_reach_keeps_true_literal
    {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit) (pick : Cell → Pos)
    (assignment : Nat → Bool)
    {first last : Mask Cell Pos}
    (reach : LCRReach literal first last)
    (chosenPresent : ∀ cell, first cell (pick cell) = true)
    (chosenTrue : ∀ cell, evalLit assignment (literal cell (pick cell)) = true)
    : ∀ cell pos, first cell pos = true →
        evalLit assignment (literal cell pos) = true → last cell pos = true := by
  induction reach with
  | refl mask =>
      intro cell pos initiallyLive isTrue
      exact initiallyLive
  | one step =>
      intro cell pos initiallyLive isTrue
      exact lcr_step_keeps_true_literal literal pick assignment
        chosenPresent chosenTrue step initiallyLive isTrue
  | @comp first middle last prior next ihPrior ihNext =>
      have middlePresent : ∀ c, middle c (pick c) = true := by
        intro c
        exact ihPrior chosenPresent c (pick c) (chosenPresent c) (chosenTrue c)
      intro cell pos initiallyLive isTrue
      have middleLive := ihPrior chosenPresent cell pos initiallyLive isTrue
      exact ihNext middlePresent cell pos middleLive isTrue

def edgeInit {Cell : Type u} {Pos : Type v}
    [DecidableEq Cell] [DecidableEq Pos]
    (literal : Cell → Pos → Lit)
    (i : Cell) (pi : Pos) (j : Cell) (pj : Pos)
    (cell : Cell) (pos : Pos) : Bool :=
  if cell = i then decide (pos = pi)
  else if cell = j then decide (pos = pj)
  else decide
    (literal cell pos ≠ opposite (literal i pi) ∧
     literal cell pos ≠ opposite (literal j pj))

theorem edgeInit_keeps_choices
    {Cell : Type u} {Pos : Type v}
    [DecidableEq Cell] [DecidableEq Pos]
    (literal : Cell → Pos → Lit) (pick : Cell → Pos)
    (assignment : Nat → Bool)
    (i j : Cell) (pi pj : Pos)
    (_iNej : i ≠ j) (piPicked : pick i = pi) (pjPicked : pick j = pj)
    (chosenTrue : ∀ cell, evalLit assignment (literal cell (pick cell)) = true) :
    ∀ cell, edgeInit literal i pi j pj cell (pick cell) = true := by
  intro cell
  by_cases hi : cell = i
  · subst cell
    simp [edgeInit, piPicked]
  · by_cases hj : cell = j
    · subst cell
      simp [edgeInit, hi, pjPicked]
    · have hNotI :
        literal cell (pick cell) ≠ opposite (literal i pi) := by
          rw [← piPicked]
          exact true_literal_not_opposite (chosenTrue cell) (chosenTrue i)
      have hNotJ :
        literal cell (pick cell) ≠ opposite (literal j pj) := by
          rw [← pjPicked]
          exact true_literal_not_opposite (chosenTrue cell) (chosenTrue j)
      simp [edgeInit, hi, hj, hNotI, hNotJ]

theorem edgeInit_keeps_true_outside
    {Cell : Type u} {Pos : Type v}
    [DecidableEq Cell] [DecidableEq Pos]
    (literal : Cell → Pos → Lit) (pick : Cell → Pos)
    (assignment : Nat → Bool)
    (i j : Cell) (pi pj : Pos)
    (_iNej : i ≠ j) (piPicked : pick i = pi) (pjPicked : pick j = pj)
    (chosenTrue : ∀ cell, evalLit assignment (literal cell (pick cell)) = true)
    {cell : Cell} {pos : Pos}
    (outside : cell ≠ i ∧ cell ≠ j)
    (literalTrue : evalLit assignment (literal cell pos) = true) :
    edgeInit literal i pi j pj cell pos = true := by
  have hNotI :
      literal cell pos ≠ opposite (literal i pi) := by
    rw [← piPicked]
    exact true_literal_not_opposite literalTrue (chosenTrue i)
  have hNotJ :
      literal cell pos ≠ opposite (literal j pj) := by
    rw [← pjPicked]
    exact true_literal_not_opposite literalTrue (chosenTrue j)
  simp [edgeInit, outside.1, outside.2, hNotI, hNotJ]

def outsideFour {Cell : Type u} (i j k l cell : Cell) : Prop :=
  cell ≠ i ∧ cell ≠ j ∧ cell ≠ k ∧ cell ≠ l

def meetMask {Cell : Type u} {Pos : Type v}
    (left right : Mask Cell Pos) : Mask Cell Pos :=
  fun cell pos => left cell pos && right cell pos

theorem meet_keeps_true_outside_literal
    {Cell : Type u} {Pos : Type v}
    [DecidableEq Cell] [DecidableEq Pos]
    (literal : Cell → Pos → Lit) (pick : Cell → Pos)
    (assignment : Nat → Bool)
    (i j k l : Cell) (pi pj pk pl : Pos)
    (ij : i ≠ j) (kl : k ≠ l)
    (piPicked : pick i = pi) (pjPicked : pick j = pj)
    (pkPicked : pick k = pk) (plPicked : pick l = pl)
    (chosenTrue : ∀ cell, evalLit assignment (literal cell (pick cell)) = true)
    {left right : Mask Cell Pos}
    (leftLCR : LCRReach literal (edgeInit literal i pi j pj) left)
    (rightLCR : LCRReach literal (edgeInit literal k pk l pl) right)
    {cell : Cell} {pos : Pos}
    (outside : outsideFour i j k l cell)
    (literalTrue : evalLit assignment (literal cell pos) = true) :
    meetMask left right cell pos = true := by
  have leftInit := edgeInit_keeps_true_outside literal pick assignment i j pi pj
    ij piPicked pjPicked chosenTrue ⟨outside.1, outside.2.1⟩ literalTrue
  have rightInit := edgeInit_keeps_true_outside literal pick assignment k l pk pl
    kl pkPicked plPicked chosenTrue ⟨outside.2.2.1, outside.2.2.2⟩ literalTrue
  have leftLive := lcr_reach_keeps_true_literal literal pick assignment
    leftLCR
    (edgeInit_keeps_choices literal pick assignment i j pi pj
      ij piPicked pjPicked chosenTrue)
    chosenTrue cell pos leftInit literalTrue
  have rightLive := lcr_reach_keeps_true_literal literal pick assignment
    rightLCR
    (edgeInit_keeps_choices literal pick assignment k l pk pl
      kl pkPicked plPicked chosenTrue)
    chosenTrue cell pos rightInit literalTrue
  simp [meetMask, leftLive, rightLive]

def zeroOutside {Cell : Type u} {Pos : Type v}
    (literal : Cell → Pos → Lit) (mask : Mask Cell Pos)
    (outside : Cell → Prop) (target : Lit) : Prop :=
  ∃ cell pos, outside cell ∧ literal cell pos = target ∧ mask cell pos = false

theorem not_both_polarities_zero_outside
    {Cell : Type u} {Pos : Type v}
    [DecidableEq Cell] [DecidableEq Pos]
    (literal : Cell → Pos → Lit) (pick : Cell → Pos)
    (assignment : Nat → Bool)
    (variableId : Nat)
    (i j k l : Cell) (pi pj pk pl : Pos)
    (ij : i ≠ j) (kl : k ≠ l)
    (piPicked : pick i = pi) (pjPicked : pick j = pj)
    (pkPicked : pick k = pk) (plPicked : pick l = pl)
    (chosenTrue : ∀ cell, evalLit assignment (literal cell (pick cell)) = true)
    {left right : Mask Cell Pos}
    (leftLCR : LCRReach literal (edgeInit literal i pi j pj) left)
    (rightLCR : LCRReach literal (edgeInit literal k pk l pl) right) :
    ¬ (zeroOutside literal (meetMask left right) (outsideFour i j k l)
        (positiveLit variableId) ∧
       zeroOutside literal (meetMask left right) (outsideFour i j k l)
        (negativeLit variableId)) := by
  intro hBoth
  cases hAssignment : assignment variableId with
  | true =>
      rcases hBoth.1 with ⟨cell, pos, outside, hLit, hZero⟩
      have hTrue : evalLit assignment (literal cell pos) = true := by
        rw [hLit]
        simp [positiveLit, evalLit, hAssignment]
      have hLive := meet_keeps_true_outside_literal literal pick assignment
        i j k l pi pj pk pl ij kl piPicked pjPicked pkPicked plPicked
        chosenTrue leftLCR rightLCR outside hTrue
      rw [hZero] at hLive
      contradiction
  | false =>
      rcases hBoth.2 with ⟨cell, pos, outside, hLit, hZero⟩
      have hTrue : evalLit assignment (literal cell pos) = true := by
        rw [hLit]
        simp [negativeLit, evalLit, hAssignment]
      have hLive := meet_keeps_true_outside_literal literal pick assignment
        i j k l pi pj pk pl ij kl piPicked pjPicked pkPicked plPicked
        chosenTrue leftLCR rightLCR outside hTrue
      rw [hZero] at hLive
      contradiction

#print axioms not_both_polarities_zero_outside

end FlintStrongPhi
