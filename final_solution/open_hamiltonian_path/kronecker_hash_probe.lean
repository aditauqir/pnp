import Std

/- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -/

def pathCode : Nat := 1 + 4 * 2 + 16 * 2 + 64 * 1
def starCode : Nat := 3 + 4 * 1 + 16 * 1 + 64 * 1

theorem path_profile_code : pathCode = 105 := by decide
theorem star_profile_code : starCode = 87 := by decide
theorem small_modulus_collision : pathCode % 18 = starCode % 18 := by decide
