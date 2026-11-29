/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This file proves a finite statement about checking every Boolean assignment.
It is not a proof of P = NP. It does not define polynomial-time Turing machines.
-/

/- An assignment of width n is built by choosing n Boolean values. -/
def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

/- Search both choices at every bit. Lean's Boolean `||` returns true if
   either smaller search returns true. -/
def exhaustiveSat : (n : Nat) → (Bits n → Bool) → Bool
  | 0, predicate => predicate ()
  | n + 1, predicate =>
      exhaustiveSat n (fun rest => predicate (false, rest)) ||
      exhaustiveSat n (fun rest => predicate (true, rest))

/- For every finite width, exhaustive search succeeds exactly when some
   assignment makes the predicate true. -/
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

/- This theorem is about finite search only. The definition branches twice
   at each level, which is why it does not give a polynomial-time bound. -/

/- CNF formulas are lists of clauses; a literal gives a variable index and
   whether that variable is used positively or negatively. -/
inductive Literal where
  | positive (index : Nat)
  | negative (index : Nat)

abbrev Clause := List Literal
abbrev Cnf := List Clause

def bitAt : (n : Nat) → Bits n → Nat → Bool
  | 0, _, _ => false
  | _ + 1, (head, _), 0 => head
  | n + 1, (_, tail), index + 1 => bitAt n tail index

def literalInRange : (n : Nat) → Literal → Prop
  | n, .positive index => index < n
  | n, .negative index => index < n

def cnfWellFormed (n : Nat) (formula : Cnf) : Prop :=
  ∀ clause ∈ formula, ∀ literal ∈ clause, literalInRange n literal

def evaluateLiteral {n : Nat} (bits : Bits n) : Literal → Bool
  | .positive index => bitAt n bits index
  | .negative index => !(bitAt n bits index)

def evaluateClause {n : Nat} (bits : Bits n) (clause : Clause) : Bool :=
  clause.any (evaluateLiteral bits)

def evaluateCnf {n : Nat} (bits : Bits n) (formula : Cnf) : Bool :=
  formula.all (evaluateClause bits)

def decideCnf (n : Nat) (formula : Cnf) : Bool :=
  exhaustiveSat n (fun bits => evaluateCnf bits formula)

/- In this finite model, search accepts exactly when one assignment satisfies
   every clause. This proves correctness, not a runtime bound. -/
theorem decideCnf_correct (n : Nat) (formula : Cnf) :
    decideCnf n formula = true ↔
      ∃ bits : Bits n, evaluateCnf bits formula = true := by
  unfold decideCnf
  exact exhaustiveSat_correct n (fun bits => evaluateCnf bits formula)
