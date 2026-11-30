/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

An even number of sign flips moves exactly between bit strings with the same
true-count parity. Any number of sign flips can move between any two strings
of the same length. These are the class-local even and full flip quotients.
-/

def flipBit (left right : Bool) : Bool :=
  match left, right with
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

def flipMask : List Bool → List Bool → List Bool
  | left :: lefts, right :: rights => flipBit left right :: flipMask lefts rights
  | _, _ => []

def trueCount : List Bool → Nat
  | [] => 0
  | false :: rest => trueCount rest
  | true :: rest => trueCount rest + 1

theorem flipBit_self_cancel (left right : Bool) :
    flipBit left (flipBit left right) = right := by
  cases left <;> cases right <;> rfl

theorem flipMask_length (left right : List Bool) (hLength : left.length = right.length) :
    (flipMask left right).length = left.length := by
  induction left generalizing right with
  | nil => cases right <;> simp [flipMask] at hLength ⊢
  | cons bit rest ih =>
      cases right with
      | nil => simp at hLength
      | cons other tail =>
          have hTail : rest.length = tail.length := by simpa using hLength
          simpa [flipMask] using congrArg Nat.succ (ih tail hTail)

theorem flipMask_cancel (left right : List Bool) (hLength : left.length = right.length) :
    flipMask left (flipMask left right) = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [flipMask] at hLength ⊢
  | cons bit rest ih =>
      cases right with
      | nil => simp at hLength
      | cons other tail =>
          have hTail : rest.length = tail.length := by simpa using hLength
          simp [flipMask, flipBit_self_cancel, ih tail hTail]

theorem trueCount_flipMask_parity (left right : List Bool)
    (hLength : left.length = right.length) :
    trueCount (flipMask left right) % 2 = (trueCount left + trueCount right) % 2 := by
  induction left generalizing right with
  | nil => cases right <;> simp [flipMask, trueCount] at hLength ⊢
  | cons bit rest ih =>
      cases right with
      | nil => simp at hLength
      | cons other tail =>
          have hTail : rest.length = tail.length := by simpa using hLength
          have hParity := ih tail hTail
          cases bit <;> cases other <;>
            simp [flipMask, flipBit, trueCount] at hParity ⊢ <;> omega

theorem even_flip_reaches_iff_same_parity (left right : List Bool)
    (hLength : left.length = right.length) :
    (∃ mask, mask.length = left.length ∧ trueCount mask % 2 = 0 ∧
      flipMask left mask = right) ↔
      trueCount left % 2 = trueCount right % 2 := by
  constructor
  · rintro ⟨mask, hMaskLength, hEven, hReach⟩
    have hParity := trueCount_flipMask_parity left mask hMaskLength.symm
    rw [hReach] at hParity
    omega
  · intro hParity
    let mask := flipMask left right
    have hMaskLength : mask.length = left.length := flipMask_length left right hLength
    have hReach : flipMask left mask = right := flipMask_cancel left right hLength
    have hEven : trueCount mask % 2 = 0 := by
      have hCountParity := trueCount_flipMask_parity left right hLength
      dsimp [mask]
      omega
    exact ⟨mask, hMaskLength, hEven, hReach⟩

theorem full_flip_reaches (left right : List Bool)
    (hLength : left.length = right.length) :
    ∃ mask, mask.length = left.length ∧ flipMask left mask = right := by
  let mask := flipMask left right
  exact ⟨mask, flipMask_length left right hLength,
    flipMask_cancel left right hLength⟩

#print axioms even_flip_reaches_iff_same_parity
#print axioms full_flip_reaches
