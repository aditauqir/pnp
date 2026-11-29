/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Any predicted assignment is safe to try first when exhaustive search remains
as fallback. This theorem checks that shortcut; it gives no faster bound.
-/

def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

def exhaustiveSat : (n : Nat) → (Bits n → Bool) → Bool
  | 0, predicate => predicate ()
  | n + 1, predicate =>
      exhaustiveSat n (fun rest => predicate (false, rest)) ||
      exhaustiveSat n (fun rest => predicate (true, rest))

theorem exhaustiveSat_correct (n : Nat) (predicate : Bits n → Bool) :
    exhaustiveSat n predicate = true ↔ ∃ bits, predicate bits = true := by
  induction n with
  | zero =>
      simp only [exhaustiveSat]
      constructor
      · intro proof
        exact ⟨(), proof⟩
      · rintro ⟨bits, proof⟩
        cases bits
        exact proof
  | succ n inductionHypothesis =>
      simp only [exhaustiveSat, Bool.or_eq_true, inductionHypothesis]
      constructor
      · intro branches
        rcases branches with leftBranch | rightBranch
        · obtain ⟨rest, proof⟩ := leftBranch
          exact ⟨(false, rest), proof⟩
        · obtain ⟨rest, proof⟩ := rightBranch
          exact ⟨(true, rest), proof⟩
      · rintro ⟨bits, proof⟩
        cases bits with
        | mk bit rest =>
            cases bit with
            | false => exact Or.inl ⟨rest, proof⟩
            | true => exact Or.inr ⟨rest, proof⟩

def tryCandidateThenExhaustive (n : Nat) (predicate : Bits n → Bool)
    (candidate : Bits n) : Bool :=
  if predicate candidate then true else exhaustiveSat n predicate

theorem tryCandidateThenExhaustive_correct (n : Nat)
    (predicate : Bits n → Bool) (candidate : Bits n) :
    tryCandidateThenExhaustive n predicate candidate = true ↔
      ∃ bits, predicate bits = true := by
  unfold tryCandidateThenExhaustive
  split
  · constructor
    · intro _
      exact ⟨candidate, by assumption⟩
    · intro _
      trivial
  · exact exhaustiveSat_correct n predicate
