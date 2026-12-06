import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This file is the Gaussian-integer and Fourier companion to the hardness-
magnification formalization in final_solution/magnification/.  It defines the
Gaussian integers Z[i] as pairs of Int, the fourth root i, the 4x4 DFT matrix
F j k = i^(j*k), its conjugate transpose Fᴴ, and proves the two unitarity
identities Fᴴ F = 4I and F Fᴴ = 4I by exhaustive finite computation.  The
2x2 and 4x4 Walsh-Hadamard matrices are the real N=2 cases.  Nothing here
proves a complexity lower bound: this is the exact-arithmetic Fourier skeleton
paired with the empirical spectral probe in fourier_probe.rs.
-/

-- ---------------------------------------------------------------------------
-- Section 1. The Gaussian integers Z[i]
-- ---------------------------------------------------------------------------

/-- The Gaussian integers Z[i] as a pair of integer coordinates a + b*i. -/
structure Gaussian where
  /-- Real coordinate. -/
  re : Int
  /-- Imaginary coordinate. -/
  im : Int
  deriving DecidableEq

/-- Componentwise addition (a+bi) + (c+di) = (a+c) + (b+d)i. -/
def gadd (z w : Gaussian) : Gaussian := ⟨z.re + w.re, z.im + w.im⟩

/-- Additive inverse -(a+bi) = (-a) + (-b)i. -/
def gneg (z : Gaussian) : Gaussian := ⟨-z.re, -z.im⟩

/-- Subtraction as addition of the additive inverse. -/
def gsub (z w : Gaussian) : Gaussian := ⟨z.re - w.re, z.im - w.im⟩

/-- Multiplication (a+bi)(c+di) = (ac-bd) + (ad+bc)i. -/
def gmul (z w : Gaussian) : Gaussian :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Conjugation (a+bi) ↦ (a-bi). -/
def gconj (z : Gaussian) : Gaussian := ⟨z.re, -z.im⟩

/-- The squared modulus norm(a+bi) = a*a + b*b, an Int. -/
def gnorm (z : Gaussian) : Int := z.re * z.re + z.im * z.im

/-- The additive identity 0 + 0i. -/
def zero : Gaussian := ⟨0, 0⟩

/-- The multiplicative identity 1 + 0i. -/
def one : Gaussian := ⟨1, 0⟩

/-- The fourth root of unity i = 0 + 1i. -/
def i : Gaussian := ⟨0, 1⟩

/-- Natural-number powers of a Gaussian integer, by recursion on the exponent. -/
def gpow (z : Gaussian) : Nat → Gaussian
  | 0 => one
  | k + 1 => gmul (gpow z k) z

/-!
Standard notation instances so that `i * i` and the usual symbols are available
while the explicit `g*` names remain the primitives used in the proofs.
-/
instance : Add Gaussian := ⟨gadd⟩
instance : Neg Gaussian := ⟨gneg⟩
instance : Sub Gaussian := ⟨gsub⟩
instance : Mul Gaussian := ⟨gmul⟩
instance : OfNat Gaussian 0 := ⟨zero⟩
instance : OfNat Gaussian 1 := ⟨one⟩

/-- The square of i is -1, i.e. `gneg one`. -/
theorem i_mul_i : i * i = gneg one := by rfl

/-- The second power of i is -1. -/
theorem i_pow_two : gpow i 2 = gneg one := by rfl

/-- The third power of i is -i. -/
theorem i_pow_three : gpow i 3 = gneg i := by rfl

/-- The fourth power of i is 1. -/
theorem i_pow_four : gpow i 4 = one := by rfl

/-- The norm of 1 is 1. -/
theorem gnorm_one : gnorm one = 1 := by rfl

/-- The norm of i is 1. -/
theorem gnorm_i : gnorm i = 1 := by rfl

-- ---------------------------------------------------------------------------
-- Section 1b. Elementary algebra facts used in the matrix computations
-- ---------------------------------------------------------------------------

/-- Adding zero on the right leaves a Gaussian integer unchanged. -/
theorem gadd_zero_right (z : Gaussian) : gadd z zero = z := by
  cases z <;> simp [gadd, zero]

/-- Multiplying by one on the right leaves a Gaussian integer unchanged. -/
theorem gmul_one_right (z : Gaussian) : gmul z one = z := by
  cases z <;> simp [gmul, one]

/-- Multiplying by zero on the right gives zero. -/
theorem gmul_zero_right (z : Gaussian) : gmul z zero = zero := by
  cases z <;> simp [gmul, zero]

/-- Conjugation is an involution. -/
theorem gconj_conj (z : Gaussian) : gconj (gconj z) = z := by
  cases z <;> simp [gconj]

/-- Conjugation preserves the norm. -/
theorem gnorm_conj (z : Gaussian) : gnorm (gconj z) = gnorm z := by
  cases z <;> simp [gnorm, gconj, Int.neg_mul_neg]

/-- Addition is commutative on Gaussian integers. -/
theorem gadd_comm (z w : Gaussian) : gadd z w = gadd w z := by
  cases z <;> cases w <;> simp [gadd, Int.add_comm]

-- ---------------------------------------------------------------------------
-- Section 2. The 4x4 DFT matrix over Z[i]
-- ---------------------------------------------------------------------------

/-- The unnormalised 4-point DFT matrix: entry (j,k) is i^(j.val*k.val). -/
def F (j k : Fin 4) : Gaussian := gpow i (j.val * k.val)

/-- The conjugate transpose Fᴴ: entry (j,k) is conj(F k j). -/
def FH (j k : Fin 4) : Gaussian := gconj (F k j)

/-- Product of two 4x4 Gaussian matrices, written out as four terms. -/
def gmatMul (A B : Fin 4 → Fin 4 → Gaussian) (j k : Fin 4) : Gaussian :=
  gadd (gadd (gadd (gmul (A j 0) (B 0 k)) (gmul (A j 1) (B 1 k)))
    (gmul (A j 2) (B 2 k))) (gmul (A j 3) (B 3 k))

/-- The 4x4 identity matrix scaled by the integer s (zero off the diagonal). -/
def scaledId4 (s : Int) (j k : Fin 4) : Gaussian :=
  if j = k then ⟨s, 0⟩ else ⟨0, 0⟩

/-!
Because Fin 4 is finite and Gaussian equality is decidable, each of the 16
entries is a concrete closed computation.  `decide` therefore discharges the
whole pointwise universal statement, and `funext` lifts it to matrix equality.
-/

/-- Entrywise statement of Fᴴ F = 4I: 4 on the diagonal, 0 elsewhere. -/
theorem fourier_orthogonality_pointwise :
    ∀ j k : Fin 4, gmatMul FH F j k = scaledId4 4 j k := by
  decide

/-- Unitarity of the 4-point DFT: Fᴴ F = 4I. -/
theorem fourier_orthogonality : gmatMul FH F = scaledId4 4 := by
  funext j k
  exact fourier_orthogonality_pointwise j k

/-- Entrywise statement of the dual identity F Fᴴ = 4I. -/
theorem fourier_orthogonality_dual_pointwise :
    ∀ j k : Fin 4, gmatMul F FH j k = scaledId4 4 j k := by
  decide

/-- Dual unitarity F Fᴴ = 4I, the transpose-dual of Fᴴ F = 4I. -/
theorem fourier_orthogonality_dual : gmatMul F FH = scaledId4 4 := by
  funext j k
  exact fourier_orthogonality_dual_pointwise j k

-- ---------------------------------------------------------------------------
-- Section 3. Walsh-Hadamard as the N=2 (and Kronecker N=4) real case
-- ---------------------------------------------------------------------------

/-- The 2x2 Walsh-Hadamard matrix with entries (-1)^(j.val*k.val) = [[1,1],[1,-1]]. -/
def H2 (j k : Fin 2) : Int := (-1 : Int) ^ (j.val * k.val)

/-- Product of two 2x2 integer matrices. -/
def imatMul2 (A B : Fin 2 → Fin 2 → Int) (j k : Fin 2) : Int :=
  A j 0 * B 0 k + A j 1 * B 1 k

/-- The 2x2 identity matrix scaled by the integer s. -/
def scaledId2 (s : Int) (j k : Fin 2) : Int := if j = k then s else 0

/-- Entrywise statement of H2^2 = 2I. -/
theorem H2_mul_H2_pointwise :
    ∀ j k : Fin 2, imatMul2 H2 H2 j k = scaledId2 2 j k := by
  decide

/-- The 2x2 Walsh-Hadamard matrix squares to 2I. -/
theorem H2_mul_H2 : imatMul2 H2 H2 = scaledId2 2 := by
  funext j k
  exact H2_mul_H2_pointwise j k

/-- The 4x4 Walsh-Hadamard matrix H4 = H2 ⊗ H2 (the Sylvester square). -/
def H4 (j k : Fin 4) : Int :=
  H2 ⟨j.val / 2, by omega⟩ ⟨k.val / 2, by omega⟩ *
    H2 ⟨j.val % 2, by omega⟩ ⟨k.val % 2, by omega⟩

/-- Product of two 4x4 integer matrices. -/
def imatMul4 (A B : Fin 4 → Fin 4 → Int) (j k : Fin 4) : Int :=
  A j 0 * B 0 k + A j 1 * B 1 k + A j 2 * B 2 k + A j 3 * B 3 k

/-- The 4x4 identity matrix scaled by the integer s. -/
def scaledIdInt4 (s : Int) (j k : Fin 4) : Int := if j = k then s else 0

/-- Entrywise statement of H4^2 = 4I. -/
theorem H4_mul_H4_pointwise :
    ∀ j k : Fin 4, imatMul4 H4 H4 j k = scaledIdInt4 4 j k := by
  decide

/-- The 4x4 Walsh-Hadamard matrix squares to 4I. -/
theorem H4_mul_H4 : imatMul4 H4 H4 = scaledIdInt4 4 := by
  funext j k
  exact H4_mul_H4_pointwise j k

-- ---------------------------------------------------------------------------
-- Section 4. The 4-point DFT and inversion on delta signals
-- ---------------------------------------------------------------------------

/-!
The full inversion formula x = (1/4) Fᴴ (F x) follows by additivity over the
four-entry sums (the matrix-vector product is additive in x, and Fᴴ F = 4I).
We deliberately avoid developing linearity machinery: instead we verify the
round trip on the four delta signals, which generate every signal additively.
The factor 1/4 is the reason the identity is stated with 4I above: every
coordinate of Fᴴ F x is divisible by 4.
-/

/-- The delta signal at t: one at t, zero at the other three positions. -/
def delta (t : Fin 4) (k : Fin 4) : Gaussian := if k = t then one else zero

/-- The 4-point DFT as a matrix-vector product: xhat(j) = sum_k F j k * x k. -/
def dft4 (x : Fin 4 → Gaussian) (j : Fin 4) : Gaussian :=
  gadd (gadd (gadd (gmul (F j 0) (x 0)) (gmul (F j 1) (x 1)))
    (gmul (F j 2) (x 2))) (gmul (F j 3) (x 3))

/-- The unnormalised inverse: idft4Raw(x)(j) = sum_k Fᴴ j k * x k. -/
def idft4Raw (x : Fin 4 → Gaussian) (j : Fin 4) : Gaussian :=
  gadd (gadd (gadd (gmul (FH j 0) (x 0)) (gmul (FH j 1) (x 1)))
    (gmul (FH j 2) (x 2))) (gmul (FH j 3) (x 3))

/-- Entrywise round trip: Fᴴ (F delta_t) = 4 * e_t. -/
theorem dft_delta_roundtrip_pointwise :
    ∀ t j : Fin 4, idft4Raw (dft4 (delta t)) j = scaledId4 4 j t := by
  decide

/-- The round trip dft4 followed by idft4Raw on each of the four delta signals. -/
theorem dft_delta_roundtrip (t : Fin 4) :
    idft4Raw (dft4 (delta t)) = fun j => scaledId4 4 j t := by
  funext j
  exact dft_delta_roundtrip_pointwise t j

-- ---------------------------------------------------------------------------
-- Axiom audit: these must show only propext, Quot.sound, Classical.choice.
-- ---------------------------------------------------------------------------

#print axioms i_mul_i
#print axioms fourier_orthogonality
#print axioms fourier_orthogonality_dual
#print axioms H2_mul_H2
#print axioms H4_mul_H4
#print axioms dft_delta_roundtrip
