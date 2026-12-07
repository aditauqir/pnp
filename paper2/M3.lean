import paper1.magnification

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Paper 2 — M3 (regime formalization): the sRat slice of the CHMY/MCSP curve.

This file is *model-independent* (only `paper1.magnification`; no OTM2/M2B
dependency).  It formalizes the arithmetic and counting part of Build-2 M3
item 2:

* `sRat 1 b n = max n (2^{ceil(n/b)})`: the max-inactive threshold, the
  exponent sandwich, and the kernel-checked `B3` pair `16/17`;
* the `mu`-dictionary `N = 2^n`, `s = 2^e` with `n <= b*e` and
  `e*b <= n+b-1` (so `s = N^mu` with `mu` in `[1/b, 1/b+1/n]`);
* the counting argument for Paper 1's gate model: `#size-<=s circuits` is
  bounded by `2*(n+s+6)^{3s+1}`, and the pigeonhole `exists_hard_table`
  produces a truth table with no size-`s` circuit whenever this count is
  `< 2^{2^n}`.  It is instantiated unconditionally at `s = sRat 1 b n`
  (`b >= 2`, `n >= 40`) and, conditionally on the explicit counting
  inequality, at the `mu`-slice `s = 2^{floor(mu*n)}`.

Everything below is unconditional in the axiom sense: no `axiom`, `sorry`,
`opaque`, `unsafe`, or `maxHeartbeats`; every theorem's axioms are among
`propext`, `Classical.choice`, `Quot.sound`.
-/

set_option maxRecDepth 4000

namespace M3


theorem base_pow (b : Nat) (hb : 1 ≤ b) :
    b * (2*b + 5) ≤ 2 ^ (2*b + 4) := by
  have hbpow : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : 2*b + 5 ≤ 2 ^ (b + 4) := by
    have h2 : 2*b + 5 ≤ 2 * (b + 3) := by omega
    have h3 : b + 3 < 2 ^ (b + 3) := Nat.lt_two_pow_self
    have h5 : 2 * (b + 3) ≤ 2 * 2 ^ (b + 3) := Nat.mul_le_mul_left 2 (Nat.le_of_lt h3)
    have h6 : 2 * 2 ^ (b + 3) = 2 ^ (b + 4) := by
      rw [show 2 = 2 ^ 1 from rfl, ← Nat.pow_add]
      congr 1
      omega
    exact Nat.le_trans h2 (by rw [← h6]; exact h5)
  have h7 : b * (2*b + 5) ≤ 2 ^ b * 2 ^ (b + 4) := Nat.mul_le_mul hbpow h1
  have h8 : 2 ^ b * 2 ^ (b + 4) = 2 ^ (2*b + 4) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  exact Nat.le_trans h7 (Nat.le_of_eq h8)

theorem step_pow (b q : Nat) (ih : b*(q+1) ≤ 2^q) :
    b*((q+1)+1) ≤ 2^(q+1) := by
  have hqq : (q+1)+1 = q+2 := by omega
  rw [hqq]
  have hq2 : q + 2 ≤ 2*(q+1) := by omega
  have h1 : b*(q+2) ≤ b*(2*(q+1)) := Nat.mul_le_mul_left b hq2
  have h2 : b*(2*(q+1)) = 2*(b*(q+1)) := by ac_rfl
  have h3 : 2*(b*(q+1)) ≤ 2*2^q := Nat.mul_le_mul_left 2 ih
  have h4 : 2*2^q = 2^(q+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  calc b*(q+2) ≤ b*(2*(q+1)) := h1
    _ = 2*(b*(q+1)) := h2
    _ ≤ 2*2^q := h3
    _ = 2^(q+1) := h4

theorem b_mul_succ_le_two_pow (b : Nat) (hb : 1 ≤ b) :
    ∀ q, 2*b + 4 ≤ q → b*(q+1) ≤ 2^q
  | 0, h => by omega
  | q+1, h => by
      by_cases hq : 2*b + 4 ≤ q
      · exact step_pow b q (b_mul_succ_le_two_pow b hb q hq)
      · have hq0 : q + 1 = 2*b + 4 := by omega
        rw [hq0]
        exact base_pow b hb

theorem le_two_pow_of_threshold (b n : Nat) (hb : 1 ≤ b) (hn : b*(2*b+4) ≤ n) :
    n ≤ 2 ^ ((n + b - 1)/b) := by
  have hbpos : 0 < b := by omega
  let q := n / b
  have hq : 2*b + 4 ≤ q := by
    show 2*b + 4 ≤ n / b
    rw [Nat.le_div_iff_mul_le hbpos, Nat.mul_comm]
    exact hn
  have hdom : b*(q+1) ≤ 2^q := b_mul_succ_le_two_pow b hb q hq
  have hdiv := Nat.div_add_mod n b
  have hmod := Nat.mod_lt n hbpos
  have hnb : n ≤ b*(q+1) := by
    show n ≤ b*(n/b + 1)
    have hmul' : b*(n/b + 1) = b*(n/b) + b := by rw [Nat.mul_succ]
    rw [hmul']
    omega
  have hqe : q ≤ (n + b - 1)/b := by
    show n / b ≤ (n + b - 1)/b
    exact Nat.div_le_div_right (by omega)
  have hpow : 2^q ≤ 2 ^ ((n+b-1)/b) := Nat.pow_le_pow_right (by decide : 0 < 2) hqe
  exact Nat.le_trans hnb (Nat.le_trans hdom hpow)

theorem sRat_max_inactive (b n : Nat) (hb : 1 ≤ b) (hn : b*(2*b+4) ≤ n) :
    max n (2 ^ ((n + b - 1)/b)) = 2 ^ ((n + b - 1)/b) :=
  Nat.max_eq_right (le_two_pow_of_threshold b n hb hn)

theorem sRat_one_one (n : Nat) : max n (2 ^ n) = 2 ^ n :=
  Nat.max_eq_right (Nat.le_of_lt Nat.lt_two_pow_self)

theorem ceil_mul_ge (b n : Nat) (hb : 1 ≤ b) :
    n ≤ b * ((n + b - 1)/b) := by
  have hbpos : 0 < b := by omega
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · let q := n / b
    let r := n % b
    have hdiv : b*q + r = n := by
      show b*(n/b) + n%b = n
      exact Nat.div_add_mod n b
    have hr : r < b := by
      show n%b < b
      exact Nat.mod_lt n hbpos
    by_cases hr0 : r = 0
    · have hn' : n = b*q := by omega
      have he : (n+b-1)/b = q := by
        rw [hn']
        exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm b q]; omega)
      rw [he]
      omega
    · have hrge : 1 ≤ r := by omega
      have hnle : n + b - 1 = b*(q+1) + (r-1) := by
        rw [Nat.mul_succ]
        omega
      have he : (n+b-1)/b = q + 1 := by
        rw [hnle]
        have hstep : (b*(q+1) + (r-1))/b = (q+1) + (r-1)/b := by
          rw [Nat.mul_comm b (q+1)]
          rw [show (q+1)*b + (r-1) = (r-1) + (q+1)*b from by omega]
          rw [Nat.add_mul_div_right (r-1) (q+1) hbpos]
          rw [Nat.add_comm]
        rw [hstep]
        have hrz : (r-1)/b = 0 := Nat.div_eq_of_lt (by omega)
        rw [hrz, Nat.add_zero]
      rw [he, Nat.mul_succ]
      omega


theorem sq_step (a : Nat) (ha : 7 ≤ a) : (a+2)*(a+2) ≤ 2*(a*a) := by
  have hexp : (a+2)*(a+2) = a*a + (4*a+4) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h1 : 7*a ≤ a*a := Nat.mul_le_mul_right a ha
  have h2 : 4*a+4 ≤ 7*a := by omega
  have h3 : 4*a+4 ≤ a*a := Nat.le_trans h2 h1
  have h4 : a*a + (4*a+4) ≤ a*a + a*a := Nat.add_le_add_left h3 (a*a)
  have h5 : a*a + a*a = 2*(a*a) := by rw [Nat.two_mul]
  rw [hexp]
  exact Nat.le_trans h4 (Nat.le_of_eq h5)

theorem poly128_aux : ∀ q, 20 ≤ q → 128*(2*q+1)*(2*q+1) ≤ 2^q
  | 0, h => by omega
  | q+1, h => by
      by_cases hq : 20 ≤ q
      · have ih := poly128_aux q hq
        have ih' : 128*((2*q+1)*(2*q+1)) ≤ 2^q := by
          rw [← Nat.mul_assoc]; exact ih
        have hstep := sq_step (2*q+1) (by omega)
        have hconv : 2*(q+1)+1 = 2*q+3 := by omega
        calc 128*(2*(q+1)+1)*(2*(q+1)+1)
            = 128*((2*q+3)*(2*q+3)) := by rw [hconv]; ac_rfl
          _ ≤ 128*(2*((2*q+1)*(2*q+1))) := Nat.mul_le_mul_left 128 hstep
          _ = 2*(128*((2*q+1)*(2*q+1))) := by ac_rfl
          _ ≤ 2*2^q := Nat.mul_le_mul_left 2 ih'
          _ = 2^(q+1) := by rw [Nat.pow_succ, Nat.mul_comm]
      · have hq0 : q+1 = 20 := by omega
        rw [hq0]
        decide

theorem poly128 (n : Nat) (hn : 40 ≤ n) : 128*n*n ≤ 2^(n/2) := by
  let q := n/2
  have hq : 20 ≤ q := by
    show 20 ≤ n/2
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    omega
  have hqn : n ≤ 2*q+1 := by
    have hdiv := Nat.div_add_mod n 2
    have hmod := Nat.mod_lt n (by decide : 0 < 2)
    omega
  have hsq : n*n ≤ (2*q+1)*(2*q+1) := Nat.mul_le_mul hqn hqn
  have h16 : 128*n*n ≤ 128*((2*q+1)*(2*q+1)) := by
    calc 128*n*n = 128*(n*n) := by ac_rfl
      _ ≤ 128*((2*q+1)*(2*q+1)) := Nat.mul_le_mul_left 128 hsq
  have haux := poly128_aux q hq
  have haux' : 128*((2*q+1)*(2*q+1)) ≤ 2^(n/2) := by
    rw [← Nat.mul_assoc]
    rwa [show q = n/2 from rfl] at haux
  exact Nat.le_trans h16 haux'

theorem lin_aux : ∀ q, 5 ≤ q → 4*q+3 ≤ 2^q
  | 0, h => by omega
  | q+1, h => by
      by_cases hq : 5 ≤ q
      · have ih := lin_aux q hq
        have h1 : 4*(q+1)+3 ≤ 2*(4*q+3) := by omega
        calc 4*(q+1)+3 ≤ 2*(4*q+3) := h1
          _ ≤ 2*2^q := Nat.mul_le_mul_left 2 ih
          _ = 2^(q+1) := by rw [Nat.pow_succ, Nat.mul_comm]
      · have hq0 : q+1 = 5 := by omega
        rw [hq0]
        decide

theorem n_le_two_pow_quarter (n : Nat) (hn : 20 ≤ n) : n ≤ 2^(n/4) := by
  let q := n/4
  have hq : 5 ≤ q := by
    show 5 ≤ n/4
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    omega
  have hqn : n ≤ 4*q+3 := by
    have hdiv := Nat.div_add_mod n 4
    have hmod := Nat.mod_lt n (by decide : 0 < 4)
    omega
  have haux := lin_aux q hq
  exact Nat.le_trans hqn (by rwa [show q = n/4 from rfl] at haux)

theorem sRat_bound (b n : Nat) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    sRat 1 b n ≤ n * 2^(n/2+1) := by
  unfold sRat
  simp only [Nat.one_mul]
  have hbpos : 0 < b := by omega
  have he : (n + (b-1))/b ≤ n/2 + 1 := by
    have h1 : n + (b-1) ≤ n + b := by omega
    have h2 : (n+(b-1))/b ≤ (n+b)/b := Nat.div_le_div_right h1
    have h3 : (n+b)/b = n/b + 1 := by
      rw [show n+b = n + 1*b from by omega]
      rw [Nat.add_mul_div_right n 1 hbpos]
    have h4 : n/b ≤ n/2 := Nat.div_le_div_left hb (by decide : 0 < 2)
    omega
  have hmax : max n (2^((n+(b-1))/b)) ≤ n * 2^((n+(b-1))/b) := by
    apply Nat.max_le.mpr
    constructor
    · have h1 : 1 ≤ 2^((n+(b-1))/b) := Nat.one_le_two_pow
      calc n = n*1 := by rw [Nat.mul_one]
        _ ≤ n*2^((n+(b-1))/b) := Nat.mul_le_mul_left n h1
    · have h1 : 1 ≤ n := hn
      calc 2^((n+(b-1))/b) = 1*2^((n+(b-1))/b) := by rw [Nat.one_mul]
        _ ≤ n*2^((n+(b-1))/b) := Nat.mul_le_mul_right _ h1
  have hpow : 2^((n+(b-1))/b) ≤ 2^(n/2+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) he
  exact Nat.le_trans hmax (Nat.mul_le_mul_left n hpow)

theorem counting_ineq_sRat (b n : Nat) (hb : 2 ≤ b) (hn : 40 ≤ n) :
    2 * (n + sRat 1 b n + 6) ^ (3 * sRat 1 b n + 1) < 2 ^ (2 ^ n) := by
  let s := sRat 1 b n
  let D := n + s + 6
  let E := 3*s + 1
  have hn1 : 1 ≤ n := by omega
  have hs : s ≤ n * 2^(n/2+1) := sRat_bound b n hb hn1
  have hnq : n ≤ 2^(n/4) := n_le_two_pow_quarter n (by omega)
  have hnq2 : n ≤ 2^(n/2) :=
    Nat.le_trans hnq (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  -- D bound
  have hD : D ≤ 2^(n+3) := by
    have hA1 : n ≤ n * 2^(n/2+1) := by
      calc n = n*1 := by rw [Nat.mul_one]
        _ ≤ n*2^(n/2+1) := Nat.mul_le_mul_left n Nat.one_le_two_pow
    have hA6 : 6 ≤ n * 2^(n/2+1) := Nat.le_trans (by omega : 6 ≤ n) hA1
    have hD3 : D ≤ 3 * (n * 2^(n/2+1)) := by
      show n + s + 6 ≤ 3 * (n * 2^(n/2+1))
      have h_add : n + s + 6 ≤ (n*2^(n/2+1)) + (n*2^(n/2+1)) + (n*2^(n/2+1)) := by
        have h1 : n + s ≤ (n*2^(n/2+1)) + (n*2^(n/2+1)) := Nat.add_le_add hA1 hs
        exact Nat.add_le_add h1 hA6
      exact Nat.le_trans h_add (by omega)
    have hA2 : n * 2^(n/2+1) ≤ 2^(n/2) * 2^(n/2+1) := Nat.mul_le_mul_right _ hnq2
    have hA3 : 2^(n/2) * 2^(n/2+1) ≤ 2^(n+1) := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have := Nat.mul_div_le n 2
      omega
    have hD2 : 3 * (n * 2^(n/2+1)) ≤ 2^(n+3) := by
      have h1 : 3 * (n * 2^(n/2+1)) ≤ 3 * 2^(n+1) := Nat.mul_le_mul_left 3 (Nat.le_trans hA2 hA3)
      have h2 : 3 * 2^(n+1) ≤ 4 * 2^(n+1) := Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)
      have h3 : 4 * 2^(n+1) = 2^(n+3) := by
        have hp : 2^(n+3) = 2^(n+1) * 4 := by
          rw [show n+3 = (n+2)+1 from by omega, Nat.pow_succ]
          rw [show n+2 = (n+1)+1 from by omega, Nat.pow_succ]
          rw [Nat.mul_assoc]
        rw [hp, Nat.mul_comm]
      exact Nat.le_trans h1 (by rwa [h3] at h2)
    exact Nat.le_trans hD3 hD2
  -- E bound
  have hE : E ≤ n * 2^(n/2+3) := by
    show 3*s + 1 ≤ n * 2^(n/2+3)
    have h1 : 3*s + 1 ≤ 4 * (n * 2^(n/2+1)) := by
      have h4 : 3*s ≤ 3*(n*2^(n/2+1)) := Nat.mul_le_mul_left 3 hs
      have hpos : 1 ≤ n * 2^(n/2+1) := by
        have : 0 < n * 2^(n/2+1) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
        omega
      omega
    have h4eq : 4 * (n * 2^(n/2+1)) = n * 2^(n/2+3) := by
      have hp : 2^(n/2+3) = 2^(n/2+1) * 4 := by
        rw [show n/2+3 = (n/2+2)+1 from by omega, Nat.pow_succ]
        rw [show n/2+2 = (n/2+1)+1 from by omega, Nat.pow_succ]
        rw [Nat.mul_assoc]
      rw [hp]
      ac_rfl
    rwa [h4eq] at h1
  -- exponent bound
  have hDE : D^E ≤ 2^((n+3) * E) := by
    have h1 : D^E ≤ (2^(n+3))^E := Nat.pow_le_pow_left hD E
    calc D^E ≤ (2^(n+3))^E := h1
      _ = 2^((n+3)*E) := (Nat.pow_mul 2 (n+3) E).symm
  have hKE : (n+3)*E ≤ 32*n*n*2^(n/2) := by
    have h1 : (n+3)*E ≤ (n+3)*(n * 2^(n/2+3)) := Nat.mul_le_mul_left (n+3) hE
    have h2 : (n+3)*n ≤ 4*(n*n) := by
      calc (n+3)*n = n*n + 3*n := by rw [Nat.add_mul]
        _ ≤ n*n + 3*(n*n) := by
            have hnle : n ≤ n*n := Nat.le_mul_of_pos_right n (by omega)
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 hnle) (n*n)
        _ = 4*(n*n) := by omega
    have h3 : (n+3)*(n * 2^(n/2+3)) ≤ (4*(n*n)) * 2^(n/2+3) := by
      rw [← Nat.mul_assoc (n+3) n (2^(n/2+3))]
      exact Nat.mul_le_mul_right _ h2
    have h4 : (4*(n*n)) * 2^(n/2+3) = 32*n*n*2^(n/2) := by
      have hp : 2^(n/2+3) = 2^(n/2) * 8 := by
        rw [show n/2+3 = (n/2+2)+1 from by omega, Nat.pow_succ]
        rw [show n/2+2 = (n/2)+2 from by omega]
        rw [Nat.pow_add]
        rw [show 2^2 = 4 from rfl]
        omega
      rw [hp]
      calc (4*(n*n)) * (2^(n/2)*8)
          = (4*8) * (n*n) * 2^(n/2) := by ac_rfl
        _ = 32 * (n*n) * 2^(n/2) := by rw [show (4:Nat)*8 = 32 from rfl]
        _ = 32*n*n*2^(n/2) := by ac_rfl
    exact Nat.le_trans h1 (by rwa [h4] at h3)
  have hX : 32*n*n*2^(n/2) ≤ 2^(n-2) := by
    have h128 := poly128 n hn
    have hmul : 128*n*n*2^(n/2) ≤ 2^(n/2) * 2^(n/2) :=
      Nat.mul_le_mul_right (2^(n/2)) h128
    have h2n : 2^(n/2) * 2^(n/2) = 2^(2*(n/2)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h4a : 4*(32*n*n*2^(n/2)) ≤ 2^(2*(n/2)) := by
      calc 4*(32*n*n*2^(n/2)) = (4*32)*(n*n*2^(n/2)) := by ac_rfl
        _ = 128*(n*n*2^(n/2)) := by rw [show (4:Nat)*32 = 128 from rfl]
        _ = 128*n*n*2^(n/2) := by ac_rfl
        _ ≤ 2^(n/2) * 2^(n/2) := hmul
        _ = 2^(2*(n/2)) := h2n
    have h2le : 2^(2*(n/2)) ≤ 2^n :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by have := Nat.mul_div_le n 2; omega)
    have h4b : 4*(32*n*n*2^(n/2)) ≤ 4*2^(n-2) := by
      have hpow : 2^n = 4 * 2^(n-2) := by
        have hEq : 2^n = 2^((n-2)+2) := congrArg (fun e => 2^e) (by omega)
        rw [hEq, Nat.pow_add]
        rw [show 2^2 = 4 from rfl]
        rw [Nat.mul_comm]
      calc 4*(32*n*n*2^(n/2)) ≤ 2^(2*(n/2)) := h4a
        _ ≤ 2^n := h2le
        _ = 4 * 2^(n-2) := hpow
    exact Nat.le_of_mul_le_mul_left h4b (by decide : 0 < 4)
  have hexp_le : (n+3)*E ≤ 2^(n-2) := Nat.le_trans hKE hX
  have hexp_lt : 2^(n-2)+1 < 2^n := by
    have h2 : 2 ≤ 2^(n-2) := by
      have h1 : 1 ≤ n-2 := by omega
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h1
      simpa using this
    have h3 : 2^(n-1) = 2 * 2^(n-2) := by
      rw [show n-1 = (n-2)+1 from by omega, Nat.pow_succ, Nat.mul_comm]
    have h4 : 2^(n-1) ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hcount_le : 2 * D^E ≤ 2^(2^(n-2)+1) := by
    calc 2 * D^E ≤ 2 * 2^((n+3)*E) := Nat.mul_le_mul_left 2 hDE
      _ = 2^((n+3)*E + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2^(2^(n-2)+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hfin : 2^(2^(n-2)+1) < 2^(2^n) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
  exact Nat.lt_of_le_of_lt hcount_le hfin



-- ===== generic encoding (self-contained) =====

def encList (B : Nat) : List Nat → Nat
  | [] => 1
  | a :: l => a + B * encList B l

theorem encList_nil (B : Nat) : encList B [] = 1 := rfl

theorem encList_cons (B : Nat) (a : Nat) (l : List Nat) :
    encList B (a :: l) = a + B * encList B l := rfl

theorem encList_pos (B : Nat) (hB : 1 ≤ B) : ∀ l : List Nat, 1 ≤ encList B l
  | [] => by simp [encList]
  | a :: l => by
      have h := encList_pos B hB l
      have hmul : 0 < B * encList B l := Nat.mul_pos (by omega) (by omega)
      show 1 ≤ a + B * encList B l
      omega

theorem encList_mod (B : Nat) {a : Nat} (ha : a < B) (l : List Nat) :
    encList B (a :: l) % B = a := by
  show (a + B * encList B l) % B = a
  rw [show a + B * encList B l = B * encList B l + a from Nat.add_comm _ _]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

theorem encList_div (B : Nat) (hB : 0 < B) {a : Nat} (ha : a < B) (l : List Nat) :
    encList B (a :: l) / B = encList B l := by
  show (a + B * encList B l) / B = encList B l
  rw [show a + B * encList B l = B * encList B l + a from Nat.add_comm _ _]
  rw [Nat.mul_add_div hB, Nat.div_eq_of_lt ha, Nat.add_zero]

theorem encList_cons_ge (B : Nat) (hB : 2 ≤ B) (a : Nat) (l : List Nat) :
    2 ≤ encList B (a :: l) := by
  have hpos := encList_pos B (by omega) l
  have hmul : 2 ≤ B * encList B l := by
    have h1 : 2 * 1 ≤ B * encList B l := Nat.mul_le_mul hB hpos
    simpa using h1
  rw [encList_cons]
  omega

theorem encList_inj (B : Nat) (hB : 2 ≤ B) : ∀ (l l' : List Nat),
    (∀ a ∈ l, a < B) → (∀ a ∈ l', a < B) → encList B l = encList B l' → l = l' := by
  intro l
  induction l with
  | nil =>
      intro l' _ hl' h
      cases l' with
      | nil => rfl
      | cons b t =>
          have h1 : 2 ≤ b + B * encList B t := by
            have := encList_cons_ge B hB b t
            rwa [encList_cons] at this
          rw [encList_nil, encList_cons] at h
          omega
  | cons a t ih =>
      intro l' hl hl' h
      cases l' with
      | nil =>
          have h1 : 2 ≤ a + B * encList B t := by
            have := encList_cons_ge B hB a t
            rwa [encList_cons] at this
          rw [encList_nil, encList_cons] at h
          omega
      | cons b t' =>
          have ha : a < B := hl a (by simp)
          have hb : b < B := hl' b (by simp)
          have ht : ∀ x ∈ t, x < B := fun x hx => hl x (by simp [hx])
          have ht' : ∀ x ∈ t', x < B := fun x hx => hl' x (by simp [hx])
          have hmod : a = b := by
            have h1 : encList B (a :: t) % B = encList B (b :: t') % B := by rw [h]
            rwa [encList_mod B ha, encList_mod B hb] at h1
          have hdiv : t = t' := by
            refine ih t' ht ht' ?_
            have h1 : encList B (a :: t) / B = encList B (b :: t') / B := by rw [h]
            rwa [encList_div B (by omega) ha, encList_div B (by omega) hb] at h1
          rw [hmod, hdiv]

theorem encList_lt (B : Nat) (hB : 1 ≤ B) :
    ∀ (l : List Nat), (∀ a ∈ l, a < B) → encList B l + 1 ≤ 2 * B ^ l.length
  | [], _ => by simp [encList]
  | a :: t, hl => by
      have ha : a < B := hl a (by simp)
      have ht : ∀ x ∈ t, x < B := fun x hx => hl x (by simp [hx])
      have ih := encList_lt B hB t ht
      have hBpos : 0 < B := by omega
      have h1 : a + B * encList B t + 1 ≤ B * (encList B t + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have h2 : B * (encList B t + 1) ≤ B * (2 * B ^ t.length) :=
        Nat.mul_le_mul_left B ih
      have h3 : B * (2 * B ^ t.length) = 2 * B ^ (t.length + 1) := by
        rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (B ^ t.length) B]
      have hgoal : a + B * encList B t + 1 ≤ 2 * B ^ (t.length + 1) := by
        exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_of_eq h3))
      simpa [encList, List.length_cons] using hgoal

theorem nodup_nat_le {N : Nat} {S : List Nat} (hnd : S.Nodup)
    (h : ∀ x ∈ S, x < N) : S.length ≤ N := by
  have hsub : List.Subset S (List.range N) := fun x hx => List.mem_range.mpr (h x hx)
  have := hnd.length_le_of_subset hsub
  rwa [List.length_range] at this

theorem nodup_map {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
      (l.map f).Nodup
  | [], _, _ => by simp
  | a :: t, hnd, hinj => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map f t hnd.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
      intro hmem
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hba : b = a := hinj b (by simp [hb]) a (by simp) hfb
      exact hnd.1 (hba ▸ hb)

-- ===== canonicalization =====

def canonGate (n : Nat) (g : Gate) : Gate :=
  match g with
  | .var i => if i < n then .var i else .const false
  | g => g

def canon (n : Nat) (gs : List Gate) : List Gate := gs.map (canonGate n)

theorem canon_length (n : Nat) (gs : List Gate) : (canon n gs).length = gs.length := by
  simp [canon]

theorem Gate.value_canonGate (n : Nat) (g : Gate) (x : Fin n → Bool) (vals : Array Bool) :
    (canonGate n g).value n x vals = g.value n x vals := by
  cases g with
  | const b => rfl
  | var i =>
      simp only [canonGate]
      by_cases h : i < n
      · simp [h, Gate.value]
      · simp [h, Gate.value]
  | and2 a b => rfl
  | or2 a b => rfl
  | not1 a => rfl

theorem foldl_map_canon (n : Nat) (x : Fin n → Bool) :
    ∀ (gs : List Gate) (vals : Array Bool),
      (gs.map (canonGate n)).foldl (fun vs g => vs.push (g.value n x vs)) vals
        = gs.foldl (fun vs g => vs.push (g.value n x vs)) vals
  | [], _ => rfl
  | g :: t, vals => by
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, Gate.value_canonGate]
      exact foldl_map_canon n x t (vals.push (g.value n x vals))

theorem values_canon (n : Nat) (x : Fin n → Bool) (gs : List Gate) :
    (canon n gs).values n x = gs.values n x := by
  unfold List.values canon
  exact foldl_map_canon n x gs #[]

theorem evalCircuit_canon (n : Nat) (gs : List Gate) (x : Fin n → Bool) :
    evalCircuit n (canon n gs) x = evalCircuit n gs x := by
  unfold evalCircuit
  rw [values_canon, canon_length]

-- ===== wf extraction =====

theorem wfAt_and2 {i a b : Nat} (hw : Gate.wfAt (.and2 a b) i = true) : a < i ∧ b < i := by
  simp [Gate.wfAt] at hw
  exact hw

theorem wfAt_or2 {i a b : Nat} (hw : Gate.wfAt (.or2 a b) i = true) : a < i ∧ b < i := by
  simp [Gate.wfAt] at hw
  exact hw

theorem wfAt_not1 {i a : Nat} (hw : Gate.wfAt (.not1 a) i = true) : a < i := by
  simp [Gate.wfAt] at hw
  exact hw

theorem wfCircuitAux_get (j : Nat) (gs : List Gate) (i : Nat) (g : Gate)
    (hw : wfCircuitAux j gs = true) (hget : gs[i]? = some g) :
    Gate.wfAt g (j + i) = true := by
  induction gs generalizing j i with
  | nil => simp at hget
  | cons a t ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp only [wfCircuitAux, Bool.and_eq_true] at hw
          simpa using hw.1
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [wfCircuitAux, Bool.and_eq_true] at hw
          have h := ih (j+1) i hw.2 hget
          rw [show j+(i+1) = (j+1)+i from by omega]
          exact h

-- ===== canonical gate predicate and digits =====

def CanonGate (n s : Nat) : Gate → Prop
  | .const _ => True
  | .var i => i < n
  | .and2 a b => a < s ∧ b < s
  | .or2 a b => a < s ∧ b < s
  | .not1 a => a < s

theorem canonGate_canonical {n s : Nat} {gs : List Gate} {i : Nat} {g : Gate}
    (hwf : gs.wfCircuit = true) (hlen : gs.length ≤ s) (hget : gs[i]? = some g) :
    CanonGate n s (canonGate n g) := by
  have hi : i < gs.length := by
    by_cases h : i < gs.length
    · exact h
    · rw [List.getElem?_eq_none (by omega)] at hget
      simp at hget
  have hw := wfCircuitAux_get 0 gs i g hwf hget
  have his : i < s := by omega
  cases g with
  | const b => simp [CanonGate, canonGate]
  | var v =>
      by_cases hv : v < n
      · simp [CanonGate, canonGate, hv]
      · simp [CanonGate, canonGate, hv]
  | and2 a b =>
      have := wfAt_and2 hw
      simp [CanonGate, canonGate]
      omega
  | or2 a b =>
      have := wfAt_or2 hw
      simp [CanonGate, canonGate]
      omega
  | not1 a =>
      have := wfAt_not1 hw
      simp [CanonGate, canonGate]
      omega

def Gate.digits : Gate → List Nat
  | .const false => [0, 0, 0]
  | .const true => [1, 0, 0]
  | .var i => [2, i, 0]
  | .and2 a b => [3, a, b]
  | .or2 a b => [4, a, b]
  | .not1 a => [5, a, 0]

theorem Gate.digits_length (g : Gate) : (Gate.digits g).length = 3 := by
  cases g with
  | const b => cases b <;> rfl
  | var i => rfl
  | and2 a b => rfl
  | or2 a b => rfl
  | not1 a => rfl

theorem Gate.digits_lt {n s : Nat} {g : Gate} (h : CanonGate n s g) :
    ∀ x ∈ Gate.digits g, x < n + s + 6 := by
  cases g with
  | const b => cases b <;> simp [Gate.digits]
  | var i => simp [Gate.digits, CanonGate] at h ⊢; omega
  | and2 a b => simp [Gate.digits, CanonGate] at h ⊢; omega
  | or2 a b => simp [Gate.digits, CanonGate] at h ⊢; omega
  | not1 a => simp [Gate.digits, CanonGate] at h ⊢; omega

theorem Gate.digits_inj {g g' : Gate} (h : Gate.digits g = Gate.digits g') : g = g' := by
  cases g with
  | const b =>
      cases b
      · cases g' with
        | const b' => cases b' <;> simp [Gate.digits] at h ⊢
        | var i => simp [Gate.digits] at h
        | and2 a b2 => simp [Gate.digits] at h
        | or2 a b2 => simp [Gate.digits] at h
        | not1 a => simp [Gate.digits] at h
      · cases g' with
        | const b' => cases b' <;> simp [Gate.digits] at h ⊢
        | var i => simp [Gate.digits] at h
        | and2 a b2 => simp [Gate.digits] at h
        | or2 a b2 => simp [Gate.digits] at h
        | not1 a => simp [Gate.digits] at h
  | var i =>
      cases g' with
      | const b => cases b <;> simp [Gate.digits] at h
      | var j => simp [Gate.digits] at h; rw [h]
      | and2 a b => simp [Gate.digits] at h
      | or2 a b => simp [Gate.digits] at h
      | not1 a => simp [Gate.digits] at h
  | and2 a b =>
      cases g' with
      | const b' => cases b' <;> simp [Gate.digits] at h
      | var j => simp [Gate.digits] at h
      | and2 a' b' => simp [Gate.digits] at h; obtain ⟨rfl, rfl⟩ := h; rfl
      | or2 a' b' => simp [Gate.digits] at h
      | not1 a' => simp [Gate.digits] at h
  | or2 a b =>
      cases g' with
      | const b' => cases b' <;> simp [Gate.digits] at h
      | var j => simp [Gate.digits] at h
      | and2 a' b' => simp [Gate.digits] at h
      | or2 a' b' => simp [Gate.digits] at h; obtain ⟨rfl, rfl⟩ := h; rfl
      | not1 a' => simp [Gate.digits] at h
  | not1 a =>
      cases g' with
      | const b => cases b <;> simp [Gate.digits] at h
      | var j => simp [Gate.digits] at h
      | and2 a' b' => simp [Gate.digits] at h
      | or2 a' b' => simp [Gate.digits] at h
      | not1 a' => simp [Gate.digits] at h; rw [h]

def circuitDigits (gs : List Gate) : List Nat := gs.flatMap Gate.digits

theorem circuitDigits_cons (g : Gate) (gs : List Gate) :
    circuitDigits (g :: gs) = Gate.digits g ++ circuitDigits gs := by
  simp [circuitDigits, List.flatMap_cons]

theorem circuitDigits_length (gs : List Gate) : (circuitDigits gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g t ih =>
      rw [circuitDigits_cons, List.length_append, Gate.digits_length, ih, List.length_cons]
      omega

theorem circuitDigits_inj : ∀ (gs gs' : List Gate), circuitDigits gs = circuitDigits gs' → gs = gs'
  | [], [], _ => rfl
  | [], g' :: t', h => by
      have hlen := congrArg List.length h
      rw [circuitDigits_length, circuitDigits_length] at hlen
      simp at hlen
  | g :: t, [], h => by
      have hlen := congrArg List.length h
      rw [circuitDigits_length, circuitDigits_length] at hlen
      simp at hlen
  | g :: t, g' :: t', h => by
      rw [circuitDigits_cons, circuitDigits_cons] at h
      have hlen : (Gate.digits g).length = (Gate.digits g').length := by
        rw [Gate.digits_length, Gate.digits_length]
      have h1 : Gate.digits g = Gate.digits g' := List.append_inj_left h hlen
      have h2 : circuitDigits t = circuitDigits t' := List.append_inj_right h hlen
      rw [Gate.digits_inj h1, circuitDigits_inj t t' h2]

-- ===== truth tables and the counting pigeonhole =====

def tableList (n x : Nat) : List Bool :=
  (List.range (2^n)).map (fun r => Nat.testBit x r)

theorem tableList_length (n x : Nat) : (tableList n x).length = 2^n := by
  simp [tableList]

theorem tableList_inj {n x y : Nat} (hx : x < 2^(2^n)) (hy : y < 2^(2^n))
    (h : tableList n x = tableList n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2^n
  · have hb := congrArg (fun l => l[i]?) h
    simp [tableList, List.getElem?_map, List.getElem?_range hi] at hb
    exact hb
  · have h2n : 2^n ≤ i := by omega
    have hxle : x < 2^i :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) h2n)
    have hyle : y < 2^i :=
      Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) h2n)
    rw [Nat.testBit_lt_two_pow hxle, Nat.testBit_lt_two_pow hyle]

def tables (n : Nat) : List (List Bool) :=
  (List.range (2^(2^n))).map (fun x => tableList n x)

theorem tables_length (n : Nat) : (tables n).length = 2^(2^n) := by
  simp [tables]

theorem tables_nodup (n : Nat) : (tables n).Nodup := by
  refine nodup_map (fun x => tableList n x) (List.range (2^(2^n))) List.nodup_range ?_
  intro x hx y hy heq
  exact tableList_inj (List.mem_range.mp hx) (List.mem_range.mp hy) heq

theorem tables_mem_length {n : Nat} {l : List Bool} (ht : l ∈ tables n) :
    l.length = 2^n := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
  exact tableList_length n x

theorem list_getElem!_eq_getD (t : List Bool) (r : Nat) :
    t[r]! = t.getD r false := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl

theorem toArray_getElem! (t : List Bool) (r : Nat) :
    t.toArray[r]! = t.getD r false := by
  rw [List.getElem!_toArray, list_getElem!_eq_getD]

theorem mcsp_toArray_witness {n s : Nat} {t : List Bool} (hm : MCSP n s t.toArray) :
    ∃ gs : List Gate, gs.length ≤ s ∧ gs.wfCircuit = true ∧
      ∀ r < 2^n, evalCircuit n gs (decodeRow n r) = t.getD r false := by
  obtain ⟨_, gs, hlen, hwf, hev⟩ := hm
  refine ⟨gs, hlen, hwf, ?_⟩
  intro r hr
  rw [hev r hr, toArray_getElem!]

theorem num_tables_le_of_all_mcsp (n s : Nat)
    (hall : ∀ t ∈ tables n, MCSP n s t.toArray) :
    (tables n).length ≤ 2 * (n + s + 6) ^ (3*s + 1) := by
  classical
  let D := n + s + 6
  let wit : List Bool → List Gate := fun t =>
    if ht : t ∈ tables n then (mcsp_toArray_witness (hall t ht)).choose else []
  have hwit : ∀ t (ht : t ∈ tables n),
      (wit t).length ≤ s ∧ (wit t).wfCircuit = true ∧
        ∀ r < 2^n, evalCircuit n (wit t) (decodeRow n r) = t.getD r false := by
    intro t ht
    dsimp [wit]
    rw [dif_pos ht]
    exact (mcsp_toArray_witness (hall t ht)).choose_spec
  let codeOf : List Bool → Nat := fun t =>
    encList D (circuitDigits (canon n (wit t)))
  have hdigits : ∀ t ∈ tables n, ∀ x ∈ circuitDigits (canon n (wit t)), x < D := by
    intro t ht x hx
    rw [circuitDigits] at hx
    obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hx
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hg0
    have hwf := (hwit t ht).2.1
    have hlen := (hwit t ht).1
    have hcanon : CanonGate n s (canonGate n g0) :=
      canonGate_canonical (n := n) (s := s) (g := g0) hwf hlen hi
    exact Gate.digits_lt hcanon x hxg
  have hcode_lt : ∀ t ∈ tables n, codeOf t < 2 * D ^ (3*s+1) := by
    intro t ht
    have hlen : (circuitDigits (canon n (wit t))).length ≤ 3*s := by
      rw [circuitDigits_length, canon_length]
      have := (hwit t ht).1
      omega
    have hD1 : 1 ≤ D := by omega
    have hlt := encList_lt D hD1 (circuitDigits (canon n (wit t))) (hdigits t ht)
    have hpow : D ^ (circuitDigits (canon n (wit t))).length ≤ D ^ (3*s+1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have : codeOf t + 1 ≤ 2 * D ^ (3*s+1) :=
      Nat.le_trans hlt (Nat.mul_le_mul_left 2 hpow)
    omega
  have hnodup : ((tables n).map codeOf).Nodup := by
    refine nodup_map codeOf (tables n) (tables_nodup n) ?_
    intro t1 ht1 t2 ht2 heq
    have hl1 := hdigits t1 ht1
    have hl2 := hdigits t2 ht2
    have hcl : circuitDigits (canon n (wit t1)) = circuitDigits (canon n (wit t2)) :=
      encList_inj D (by omega) _ _ hl1 hl2 heq
    have hcanon : canon n (wit t1) = canon n (wit t2) := circuitDigits_inj _ _ hcl
    have hev : ∀ r < 2^n,
        evalCircuit n (wit t1) (decodeRow n r) = evalCircuit n (wit t2) (decodeRow n r) := by
      intro r hr
      rw [← evalCircuit_canon n (wit t1) (decodeRow n r),
        ← evalCircuit_canon n (wit t2) (decodeRow n r), hcanon]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht1
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht2
    have hxy : x = y := by
      apply tableList_inj (List.mem_range.mp hx) (List.mem_range.mp hy)
      apply List.ext_getElem
      · simp [tableList]
      · intro i hi1 hi2
        have hi : i < 2^n := by simpa [tableList] using hi1
        have e1 := (hwit (tableList n x) ht1).2.2 i hi
        have e2 := (hwit (tableList n y) ht2).2.2 i hi
        have hgd : (tableList n x).getD i false = (tableList n y).getD i false := by
          rw [← e1, ← e2]
          exact hev i hi
        rw [List.getElem_eq_getD (fallback := false), List.getElem_eq_getD (fallback := false)]
        exact hgd
    rw [hxy]
  have hbound : ∀ x ∈ (tables n).map codeOf, x < 2 * D ^ (3*s+1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact hcode_lt t ht
  have := nodup_nat_le hnodup hbound
  rwa [List.length_map] at this

theorem exists_hard_table (n s : Nat)
    (hcount : 2 * (n+s+6) ^ (3*s+1) < 2^(2^n)) :
    ∃ T : Array Bool, T.size = 2^n ∧ ¬ MCSP n s T := by
  classical
  by_cases h : ∃ T, T.size = 2^n ∧ ¬ MCSP n s T
  · exact h
  · exfalso
    have hall : ∀ t ∈ tables n, MCSP n s t.toArray := by
      intro t ht
      have hsize : (t.toArray).size = 2^n := by
        rw [List.size_toArray, tables_mem_length ht]
      by_cases hm : MCSP n s t.toArray
      · exact hm
      · exact absurd ⟨t.toArray, hsize, hm⟩ h
    have hle := num_tables_le_of_all_mcsp n s hall
    rw [tables_length] at hle
    omega

/-! ### 2.5 The `sRat` slice: threshold and `mu`-dictionary -/

theorem sRat_max_inactive_S (b n : Nat) (hb : 1 ≤ b) (hn : b*(2*b+4) ≤ n) :
    sRat 1 b n = 2 ^ ((n + b - 1)/b) := by
  unfold sRat
  simp only [Nat.one_mul]
  rw [show n + (b - 1) = n + b - 1 from by omega]
  exact sRat_max_inactive b n hb hn

theorem sRat_one_one_S (n : Nat) : sRat 1 1 n = 2 ^ n := by
  unfold sRat
  simp only [Nat.one_mul, Nat.sub_self, Nat.add_zero, Nat.div_one]
  exact sRat_one_one n

/-- The max-inactive threshold in `exists` form: `n₀(b) = b·(2b+4)`. -/
theorem sRat_max_inactive_exists (b : Nat) (hb : 1 ≤ b) :
    ∃ n0, ∀ n, n0 ≤ n → sRat 1 b n = 2 ^ ((n + b - 1)/b) :=
  ⟨b*(2*b+4), fun n hn => sRat_max_inactive_S b n hb hn⟩

/-- The two sides of the exponent sandwich: `n <= b*e` and `e*b <= n+b-1`
for `e = ceil(n/b)`. -/
theorem sRat_exponent_bounds (b n : Nat) (hb : 1 ≤ b) :
    n ≤ b * ((n + b - 1)/b) ∧ ((n + b - 1)/b) * b ≤ n + b - 1 :=
  ⟨ceil_mul_ge b n hb, Nat.div_mul_le_self (n + b - 1) b⟩

/-- **The `mu`-dictionary in exponent form.**  If `sRat 1 b n = 2^e` with
`e = ceil(n/b)`, then `n ≤ b*e` and `e*b ≤ n+b-1`.  Dividing by `n`:
`mu := e/n` satisfies `1/b ≤ mu ≤ 1/b + 1/n - 1/n^2`, i.e. `s = N^{1/b}`
up to the ceiling. -/
theorem sRat_mu_dictionary (b n e : Nat) (hb : 1 ≤ b)
    (he : e = (n + b - 1)/b) (h : sRat 1 b n = 2 ^ e) :
    n ≤ b * e ∧ e * b ≤ n + b - 1 := by
  subst he
  exact sRat_exponent_bounds b n hb

/-! ### 2.6 Kernel checks for the `sRat` slice -/

theorem sRat_check_16 : sRat 1 4 16 = 16 := by decide

theorem sRat_check_17 : sRat 1 4 17 = 32 := by decide

theorem sRat_check_2_8 : sRat 1 2 8 = 16 := by decide

theorem sRat_check_max_active : sRat 1 4 3 = 3 := by decide

/-- The prompt's `sRat 1 4 1 = 3` is off by the ceiling: `(1+3)/4 = 1`, so
`sRat 1 4 1 = max 1 2 = 2`.  The max is active at `n = 3` instead. -/
theorem sRat_check_one : sRat 1 4 1 = 2 := by decide

theorem sRat_check_one_one : sRat 1 1 8 = 2 ^ 8 := by decide

/-! ### 2.7 The `mu`-slice -/

/-- `s = 2^{floor(mu*n)}` for `mu = a/b`. -/
def muSlice (a b n : Nat) : Nat := 2 ^ ((a*n)/b)

theorem muSlice_half_check : muSlice 1 2 8 = 16 := by decide

theorem muSlice_near_one_check : muSlice 3 4 8 = 64 := by decide

/-- The counting pigeonhole at the `mu`-slice (conditional on the explicit
counting inequality, which holds for `mu <= 1/2 + o(1)` but **fails** near
`mu = 1` — see the report). -/
theorem hard_table_muSlice (a b n : Nat)
    (hcount : 2 * (n + muSlice a b n + 6) ^ (3*muSlice a b n + 1) < 2^(2^n)) :
    ∃ T : Array Bool, T.size = 2^n ∧ ¬ MCSP n (muSlice a b n) T :=
  exists_hard_table n (muSlice a b n) hcount

/-- **The unconditional `sRat` slice**: for `b >= 2` and `n >= 40`, some truth
table has no circuit of size `sRat 1 b n` (i.e. `s = N^{1/b}` up to ceilings). -/
theorem hard_table_sRat (b n : Nat) (hb : 2 ≤ b) (hn : 40 ≤ n) :
    ∃ T : Array Bool, T.size = 2^n ∧ ¬ MCSP n (sRat 1 b n) T :=
  exists_hard_table n (sRat 1 b n) (counting_ineq_sRat b n hb hn)

/-- Kernel check: the counting inequality holds at `n = 8`, `mu = 1/2`
(`s = 16`, `B = 30`, `30^49 < 2^256`). -/
theorem counting_check_mu_half :
    2 * (8 + muSlice 1 2 8 + 6) ^ (3*muSlice 1 2 8 + 1) < 2 ^ (2 ^ 8) := by
  decide

/-- Kernel check: at `n = 8`, `mu = 3/4` (`s = 64`) the counting inequality
**fails** (`78^193 > 2^256`), which is exactly the CHMY obstruction at
`mu` near 1. -/
theorem counting_check_mu_near_one :
    ¬ (2 * (8 + muSlice 3 4 8 + 6) ^ (3*muSlice 3 4 8 + 1) < 2 ^ (2 ^ 8)) := by
  decide

#print axioms sRat_max_inactive
#print axioms sRat_one_one
#print axioms ceil_mul_ge
#print axioms sRat_max_inactive_S
#print axioms sRat_max_inactive_exists
#print axioms sRat_one_one_S
#print axioms sRat_exponent_bounds
#print axioms sRat_mu_dictionary
#print axioms sRat_check_16
#print axioms sRat_check_17
#print axioms sRat_check_2_8
#print axioms sRat_check_max_active
#print axioms sRat_check_one
#print axioms sRat_check_one_one
#print axioms muSlice_half_check
#print axioms muSlice_near_one_check
#print axioms hard_table_muSlice
#print axioms hard_table_sRat
#print axioms counting_check_mu_half
#print axioms counting_check_mu_near_one

-- Counting machinery
#print axioms encList_inj
#print axioms encList_lt
#print axioms nodup_map
#print axioms canonGate_canonical
#print axioms evalCircuit_canon
#print axioms circuitDigits_inj
#print axioms tableList_inj
#print axioms tables_nodup
#print axioms num_tables_le_of_all_mcsp
#print axioms exists_hard_table

-- Regime arithmetic
#print axioms poly128
#print axioms n_le_two_pow_quarter
#print axioms sRat_bound
#print axioms counting_ineq_sRat

end M3
