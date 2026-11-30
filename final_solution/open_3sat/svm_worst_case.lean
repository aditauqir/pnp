/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

An SVM guess can make exact search find easy cases sooner. If the guess fails,
the complete fallback may still inspect every assignment. This file checks the
size of that fallback on an unsatisfiable formula.
-/

def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

def exhaustiveSat : (n : Nat) → (Bits n → Bool) → Bool
  | 0, predicate => predicate ()
  | n + 1, predicate =>
      exhaustiveSat n (fun rest => predicate (false, rest)) ||
      exhaustiveSat n (fun rest => predicate (true, rest))

def fullScanCount : Nat → Nat
  | 0 => 1
  | n + 1 => fullScanCount n + fullScanCount n

theorem fullScanCount_is_two_pow (n : Nat) :
    fullScanCount n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
      calc
        fullScanCount (n + 1) = 2 ^ n + 2 ^ n := by
          simp [fullScanCount, inductionHypothesis]
        _ = 2 ^ n * 2 := (Nat.mul_two _).symm
        _ = 2 ^ (n + 1) := by rw [Nat.pow_succ]

def contradictionOnFirst (n : Nat) : Bits (n + 1) → Bool
  | (first, _) => first && !first

theorem contradictionOnFirst_always_false (n : Nat)
    (bits : Bits (n + 1)) : contradictionOnFirst n bits = false := by
  cases bits with
  | mk first rest => cases first <;> rfl

theorem exhaustiveSat_false_everywhere (n : Nat) :
    exhaustiveSat n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
      simp [exhaustiveSat, inductionHypothesis]

theorem exhaustiveSat_rejects_contradiction (n : Nat) :
    exhaustiveSat (n + 1) (contradictionOnFirst n) = false := by
  have samePredicate : contradictionOnFirst n = fun _ => false := by
    funext bits
    exact contradictionOnFirst_always_false n bits
  rw [samePredicate]
  exact exhaustiveSat_false_everywhere (n + 1)

theorem rejected_candidate_then_deduplicated_scan_cost (n : Nat) :
    1 + (2 ^ n - 1) = 2 ^ n := by
  have positive : 0 < 2 ^ n := by
    induction n with
    | zero => decide
    | succ n inductionHypothesis =>
        rw [Nat.pow_succ]
        exact Nat.mul_pos inductionHypothesis (by decide)
  calc
    1 + (2 ^ n - 1) = (2 ^ n - 1) + 1 := Nat.add_comm _ _
    _ = 2 ^ n := Nat.sub_add_cancel (Nat.succ_le_iff.mpr positive)

#print axioms fullScanCount_is_two_pow
#print axioms exhaustiveSat_false_everywhere
#print axioms exhaustiveSat_rejects_contradiction
#print axioms rejected_candidate_then_deduplicated_scan_cost
