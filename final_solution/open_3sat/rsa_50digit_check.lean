-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Rsa50DigitCheck

def easyP : Nat := 9973
def easyQ : Nat := 8758655229394400098537223077203283479986149777
def balancedP : Nat := 7742593561498641194136629
def balancedQ : Nat := 8985575342160223790208661

def easyN : Nat := easyP * easyQ
def balancedN : Nat := balancedP * balancedQ

def divisorsThroughTenThousand : List Nat := (List.range 9999).map (fun i => i + 2)
def divisorsThroughNinetyNine : List Nat := (List.range 98).map (fun i => i + 2)

def balancedHasNoSmallDivisor : Bool :=
  divisorsThroughTenThousand.all (fun d => balancedN % d != 0)

def easyFactorHasNoSmallDivisor : Bool :=
  divisorsThroughNinetyNine.all (fun d => easyP % d != 0)

theorem easy_product_is_50_digits : 10 ^ 49 ≤ easyN ∧ easyN < 10 ^ 50 := by decide

theorem balanced_product_is_50_digits :
    10 ^ 49 ≤ balancedN ∧ balancedN < 10 ^ 50 := by decide

theorem small_factor_divides_easy_product : easyN % easyP = 0 := by decide

theorem easy_factor_pair_matches : easyN / easyP = easyQ := by decide

theorem balanced_factor_pair_matches : balancedN / balancedP = balancedQ := by decide

theorem balanced_product_has_no_divisor_through_ten_thousand :
    balancedHasNoSmallDivisor = true := by decide

theorem easy_factor_has_no_divisor_from_two_through_ninety_nine :
    easyFactorHasNoSmallDivisor = true := by decide

end Rsa50DigitCheck

#print axioms Rsa50DigitCheck.balanced_product_has_no_divisor_through_ten_thousand
