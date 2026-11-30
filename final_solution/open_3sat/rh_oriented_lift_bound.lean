-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

namespace RhOrientedLiftBound

-- In the copied-charge toy model, k sheets have total charge k modulo m.
def copiedChargeSignal (sheets modulus : Nat) : Nat := sheets % modulus

-- A positive sheet count below the modulus cannot cancel the copied charge.
theorem no_cancellation_before_modulus (sheets modulus : Nat)
    (hbelow : sheets < modulus) :
    copiedChargeSignal sheets modulus = sheets := by
  exact Nat.mod_eq_of_lt hbelow

-- If the copied charge cancels, at least one full modulus of sheets is needed.
theorem cancelling_sheets_are_at_least_modulus (sheets modulus : Nat)
    (_hmodulus : 0 < modulus) (hsheets : 0 < sheets)
    (hcancels : copiedChargeSignal sheets modulus = 0) :
    modulus ≤ sheets := by
  have hcancels' : sheets % modulus = 0 := hcancels
  have hdiv : modulus ∣ sheets := Nat.dvd_iff_mod_eq_zero.mpr hcancels'
  rcases hdiv with ⟨quotient, hfactor⟩
  have hquotient_ne : quotient ≠ 0 := by
    intro hzero
    have hsheets_zero : sheets = 0 := by rw [hfactor, hzero]; simp
    omega
  have hquotient : 0 < quotient := by omega
  have hquotient_one : 1 ≤ quotient := by omega
  calc
    modulus = modulus * 1 := by simp
    _ ≤ modulus * quotient := Nat.mul_le_mul_left modulus hquotient_one
    _ = sheets := hfactor.symm

-- Exactly one modulus of copies is the first positive sheet count with zero signal.
theorem modulus_is_first_cancelling_count (modulus : Nat) (hmodulus : 0 < modulus) :
    modulus % modulus = 0 ∧
    ∀ sheets, 0 < sheets → sheets % modulus = 0 → modulus ≤ sheets := by
  constructor
  · exact Nat.mod_self modulus
  · intro sheets hsheets hcancels
    exact cancelling_sheets_are_at_least_modulus sheets modulus hmodulus hsheets hcancels

end RhOrientedLiftBound

#print axioms RhOrientedLiftBound.modulus_is_first_cancelling_count
