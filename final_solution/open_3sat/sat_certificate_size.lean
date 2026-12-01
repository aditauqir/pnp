import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

For 3-CNF, a simple certificate can store one bit per literal occurrence.
The verifier also checks that repeated occurrences of one variable agree.
This file checks only the size bound, not the verifier or a SAT algorithm.
-/

def literalCount : List (List Nat) → Nat
  | [] => 0
  | clause :: clauses => clause.length + literalCount clauses

def ThreeCNF (formula : List (List Nat)) : Prop :=
  ∀ clause ∈ formula, clause.length ≤ 3

def OccurrenceCertificateSized (formula : List (List Nat))
    (certificate : List Bool) : Prop :=
  certificate.length = literalCount formula

theorem literalCount_le_three_times_clauses (formula : List (List Nat))
    (h : ThreeCNF formula) : literalCount formula ≤ 3 * formula.length := by
  induction formula with
  | nil => simp [literalCount]
  | cons clause clauses ih =>
      have hc : clause.length ≤ 3 := h clause (by simp)
      have ht : ThreeCNF clauses := by
        intro c hc
        exact h c (by simp [hc])
      have rest := ih ht
      simp only [literalCount, List.length_cons]
      omega

theorem occurrence_certificate_bits_le_three_times_clauses
    (formula : List (List Nat)) (h : ThreeCNF formula)
    (certificate : List Bool)
    (hsize : OccurrenceCertificateSized formula certificate) :
    certificate.length ≤ 3 * formula.length := by
  rw [hsize]
  exact literalCount_le_three_times_clauses formula h

#print axioms literalCount_le_three_times_clauses
#print axioms occurrence_certificate_bits_le_three_times_clauses
