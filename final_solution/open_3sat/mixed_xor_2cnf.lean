/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite checks for the constraint language used in the SAT boundary note.
Schaefer's theorem supplies the complexity conclusion; this file checks the
truth-table facts that place the mixed language outside each tractable class.
-/
import Std

namespace MixedXorTwoCnf

def bitSet (mask index : Nat) : Bool :=
  Nat.land mask (2 ^ index) != 0

def xor3Even (mask : Nat) : Bool :=
  !((bitSet mask 0 != bitSet mask 1) != bitSet mask 2)

def positiveOr2 (mask : Nat) : Bool :=
  bitSet mask 0 || bitSet mask 1

def majorityMask (a b c : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land a b) (Nat.land a c)) (Nat.land b c)

theorem positive_or_is_not_zero_valid : positiveOr2 0 = false := by decide
theorem even_xor_is_not_one_valid : xor3Even 7 = false := by decide

theorem even_xor_is_not_horn :
    xor3Even 3 = true ∧ xor3Even 5 = true ∧ xor3Even (Nat.land 3 5) = false := by
  decide

theorem even_xor_is_not_dual_horn :
    xor3Even 3 = true ∧ xor3Even 5 = true ∧ xor3Even (Nat.lor 3 5) = false := by
  decide

theorem even_xor_is_not_bijunctive :
    xor3Even 0 = true ∧ xor3Even 3 = true ∧ xor3Even 5 = true ∧
      xor3Even (majorityMask 0 3 5) = false := by
  decide

theorem positive_or_is_not_affine :
    positiveOr2 1 = true ∧ positiveOr2 2 = true ∧ positiveOr2 3 = true ∧
      positiveOr2 (Nat.xor (Nat.xor 1 2) 3) = false := by
  decide

theorem mixed_language_misses_all_schaefer_classes :
    positiveOr2 0 = false ∧ xor3Even 7 = false ∧
      xor3Even 3 = true ∧ xor3Even 5 = true ∧
      xor3Even (Nat.land 3 5) = false ∧
      xor3Even (Nat.lor 3 5) = false ∧
      xor3Even (majorityMask 0 3 5) = false ∧
      positiveOr2 (Nat.xor (Nat.xor 1 2) 3) = false := by
  decide

end MixedXorTwoCnf

#print axioms MixedXorTwoCnf.mixed_language_misses_all_schaefer_classes
