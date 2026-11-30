import Std

/-!
Lean-checkable facts for exact base packing of subset-sum coefficients.
This verifies the digit rule and the large-number lower bound, not an
implementation of arbitrary-precision polynomial multiplication.
-/

def packDigits (base : Nat) : List Nat → Nat
  | [] => 0
  | digit :: rest => digit + base * packDigits base rest

theorem packed_low_digit (base digit : Nat) (rest : List Nat)
    (hdigit : digit < base) :
    packDigits base (digit :: rest) % base = digit := by
  simp [packDigits, Nat.add_mod, Nat.mod_eq_of_lt hdigit]

theorem packed_tail_quotient (base digit : Nat) (rest : List Nat)
    (hbase : 0 < base) (hdigit : digit < base) :
    packDigits base (digit :: rest) / base = packDigits base rest := by
  simp only [packDigits]
  rw [Nat.add_mul_div_left digit (packDigits base rest) hbase]
  simp [Nat.div_eq_of_lt hdigit]

def unpackDigit (base : Nat) : Nat → Nat → Nat
  | 0, packed => packed % base
  | index + 1, packed => unpackDigit base index (packed / base)

theorem unpackDigit_packDigits (base : Nat) (digits : List Nat)
    (hbase : 0 < base) (hdigits : ∀ digit ∈ digits, digit < base)
    (index : Nat) :
    unpackDigit base index (packDigits base digits) = digits.getD index 0 := by
  induction index generalizing digits with
  | zero =>
      cases digits with
      | nil => simp [unpackDigit, packDigits]
      | cons digit rest =>
          simp [unpackDigit, packed_low_digit, hdigits digit (by simp)]
  | succ index ih =>
      cases digits with
      | nil =>
          simpa [unpackDigit, packDigits] using ih [] (by simp)
      | cons digit rest =>
          have hrest : ∀ value ∈ rest, value < base := by
            intro value hmem
            exact hdigits value (by simp [hmem])
          rw [unpackDigit, packed_tail_quotient base digit rest hbase
            (hdigits digit (by simp))]
          exact ih rest hrest

def packedProduct (base : Nat) : List Nat → Nat
  | [] => 1
  | weight :: rest => (1 + base ^ weight) * packedProduct base rest

theorem packedProduct_ge_power (base : Nat) (weights : List Nat) :
    base ^ weights.sum ≤ packedProduct base weights := by
  induction weights with
  | nil => simp [packedProduct]
  | cons weight rest ih =>
      simp only [List.sum_cons, packedProduct]
      rw [Nat.pow_add]
      have hfactor : base ^ weight ≤ 1 + base ^ weight := by omega
      exact Nat.mul_le_mul hfactor ih

def binaryPowers (n : Nat) : List Nat :=
  (List.range n).map (fun bit => 2 ^ bit)

theorem binaryPowers_sum (n : Nat) : (binaryPowers n).sum + 1 = 2 ^ n := by
  induction n with
  | zero => simp [binaryPowers]
  | succ n ih =>
      simp only [binaryPowers, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.pow_succ]
      change ((List.range n).map (fun bit => 2 ^ bit)).sum + 1 = 2 ^ n at ih
      omega

theorem packed_binary_family_has_many_bits (n : Nat) :
    2 ^ (n * (binaryPowers n).sum) ≤
      packedProduct (2 ^ n + 1) (binaryPowers n) := by
  have hbase : 2 ^ n ≤ 2 ^ n + 1 := by omega
  have hmono : (2 ^ n) ^ (binaryPowers n).sum ≤
      (2 ^ n + 1) ^ (binaryPowers n).sum := by
    exact Nat.pow_le_pow_left hbase _
  have hpower : (2 ^ n) ^ (binaryPowers n).sum =
      2 ^ (n * (binaryPowers n).sum) := by
    rw [Nat.pow_mul]
  calc
    2 ^ (n * (binaryPowers n).sum) = (2 ^ n) ^ (binaryPowers n).sum := hpower.symm
    _ ≤ (2 ^ n + 1) ^ (binaryPowers n).sum := hmono
    _ ≤ packedProduct (2 ^ n + 1) (binaryPowers n) :=
      packedProduct_ge_power (2 ^ n + 1) (binaryPowers n)
