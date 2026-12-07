import paper1.magnification

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Paper 2 — M1 refutation of A2 (barrier B3: false-extension invariance).

This file formalizes the B3 refutation of Paper 1's external obligation A2
(`streaming_to_one_tape` and its execution-tied form
`streaming_to_one_tape_tied`).

The mechanism (all unconditional, no new axioms):

1. `OTM.startConfig T` reads cell `i` as `T[i]!`, and `T[i]! = false` past the
   end of `T`.  Hence the start configuration is blind to trailing `false`s:
   `startConfig (T ++ false^k) = startConfig T` (`startConfig_congr` below).
2. `OTM.tick` sees only `(ctrl, tape[head])`, so equal start configurations
   give literally equal runs (`runK_congr`).  Therefore the first halt and the
   halt control of any fixed machine are the same for `T` and for any
   `false`-extension of `T`, and `OTM.RunsIn` determines its answer uniquely
   (`runsIn_b_unique`).
3. Consequently `TiedOneTape s` (and `OneTapeAlgorithm s`) force

       MCSP n (s n) T  ↔  MCSP m (s m) That

   for every pair `(T, That)` of pointwise-equal tables with `T.size = 2^n`,
   `That.size = 2^m` (`forced_invariance_tied`, `forced_invariance_oneTape`).
4. That forced invariance is FALSE at `s = sRat 1 4` with
   `n = 16`, `m = 17`: `sRat 1 4 16 = 16`, `sRat 1 4 17 = 32`; take
   `T = T16` (the 16-variable truth table of `OR(x 0, …, x 14)`) and
   `That = T17 = T16 ++ false^(2^16)`.  `T16` needs 29 gates (15 variables and
   14 binary gates), so `¬ MCSP 16 16 T16`, while a 32-gate circuit computes
   `That = OR(x 0, …, x 14) ∧ ¬ x 16`, so `MCSP 17 32 T17`.

Hence A2 (and A2-tied) is false as stated: no one-tape algorithm / tied
one-tape algorithm can simulate an arbitrary streaming algorithm from the
undelimited start configuration `startConfig`.  The defect is the
INITIALIZATION (the machine is not told `N = T.size`), not the cited
simulation theorem, whose machine reads a delimited input.

Honest scope: the attack refutes the UNIVERSAL obligation `∀ s`, which is
exactly what Paper 1's headline consumes.  For the headline's own regime
`s = sRat 1 (200 * max d 1)` (linear, `s(n) ≈ n`) this particular pair does
not violate the invariance (there the threshold is below the 29-gate lower
bound); the refutation is of the axiom as a universally quantified statement.
-/

set_option maxRecDepth 8000

namespace Attack1

/-! ## 1. Arrays: reads past the end, and appending trailing `false`s -/

/-- A `Bool` array read past its end returns `false`.  This is the single
reason `startConfig` cannot distinguish a table from its zero-extension. -/
theorem array_getElem!_eq_false_of_le {a : Array Bool} {i : Nat} (h : a.size ≤ i) :
    a[i]! = false := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]
  rfl

/-- In-bounds reads: `a[i]!` is the element. -/
theorem getElem!_eq_getElem {a : Array Bool} {i : Nat} (h : i < a.size) :
    a[i]! = a[i] := getElem!_pos a i h

/-- The `append`-left read agrees with the left array. -/
theorem getElem!_append_of_lt {T U : Array Bool} {i : Nat} (h : i < T.size) :
    (T ++ U)[i]! = T[i]! :=
  Eq.trans (getElem!_eq_getElem (by rw [Array.size_append]; omega))
    (Eq.trans (Array.getElem_append_left h)
      (Eq.symm (getElem!_eq_getElem h)))

/-- The `append`-right read shifts by the left length. -/
theorem getElem!_append_of_ge {T U : Array Bool} {i : Nat} (h : T.size ≤ i) :
    (T ++ U)[i]! = U[i - T.size]! := by
  by_cases hi : i < (T ++ U).size
  · have hU : i - T.size < U.size := by
      rw [Array.size_append] at hi; omega
    exact Eq.trans (getElem!_eq_getElem hi)
      (Eq.trans (Array.getElem_append_right h)
        (Eq.symm (getElem!_eq_getElem hU)))
  · have hU : U.size ≤ i - T.size := by
      rw [Array.size_append] at hi; omega
    rw [array_getElem!_eq_false_of_le (Nat.le_of_not_lt hi),
      array_getElem!_eq_false_of_le hU]

/-- **The extension identity**: appending `k` `false` cells changes nothing
that the machine can see. -/
theorem getElem!_append_replicate_false {T : Array Bool} {k i : Nat} :
    (T ++ Array.replicate k false)[i]! = T[i]! := by
  by_cases h : i < T.size
  · exact getElem!_append_of_lt h
  · rw [getElem!_append_of_ge (Nat.le_of_not_lt h),
      array_getElem!_eq_false_of_le (Nat.le_of_not_lt h)]
    by_cases h2 : i - T.size < (Array.replicate k false).size
    · have bk : (Array.replicate k false)[i - T.size] = false := Array.getElem_replicate h2
      exact Eq.trans (getElem!_eq_getElem h2) bk
    · exact array_getElem!_eq_false_of_le (Nat.le_of_not_lt h2)

/-- **Pointwise start-configuration invariance.**  If two tables agree on
every cell (past the end included), the canonical start configurations are
the same configuration. -/
theorem startConfig_congr {T T' : Array Bool} (h : ∀ (i : Nat), T[i]! = T'[i]!) :
    OTM.startConfig T = OTM.startConfig T' := by
  have hfun : (fun i => T[i]!) = (fun i => T'[i]!) := funext h
  show ({ ctrl := 0, head := 0, tape := fun i => T[i]! } : OTMConfig)
      = { ctrl := 0, head := 0, tape := fun i => T'[i]! }
  rw [hfun]

/-- **The extension lemma** of barrier B3: a table and its zero-extension
start the same one-tape run. -/
theorem startConfig_append_replicate (T : Array Bool) (k : Nat) :
    OTM.startConfig (T ++ Array.replicate k false) = OTM.startConfig T :=
  startConfig_congr (fun _ => getElem!_append_replicate_false)

/-! ## 2. Runs: congruence, monotonicity, uniqueness of the answer -/

theorem runK_congr {m : OTM} {c c' : OTMConfig} (h : c = c') (j : Nat) :
    OTM.runK m c j = OTM.runK m c' j := by
  rw [h]

theorem runsIn_congr {m : OTM} {c c' : OTMConfig} (h : c = c') (k : Nat) (b : Bool) :
    OTM.RunsIn m c k b ↔ OTM.RunsIn m c' k b := by
  rw [h]

theorem runsIn_mono {m : OTM} {c : OTMConfig} {k k' : Nat} (h : k ≤ k') {b : Bool}
    (hr : OTM.RunsIn m c k b) : OTM.RunsIn m c k' b := by
  obtain ⟨j, hjk, hpre, hne, hans⟩ := hr
  exact ⟨j, Nat.le_trans hjk h, hpre, hne, hans⟩

/-- **`RunsIn` determines its answer.**  The pre condition pins the
witness to the FIRST halt, so two runs of the same machine from the same
configuration (at any budgets) that both satisfy `RunsIn` must read the same
answer.  No `haltAbsorb` is needed for this: the pre condition alone
forces the witness index to be unique. -/
theorem runsIn_b_unique {m : OTM} {c : OTMConfig} {k k' : Nat} {b b' : Bool}
    (h1 : OTM.RunsIn m c k b) (h2 : OTM.RunsIn m c k' b') : b = b' := by
  obtain ⟨j, _, hpre1, hne1, hans1⟩ := h1
  obtain ⟨j', _, hpre2, hne2, hans2⟩ := h2
  have hjj : j = j' := by
    by_cases hlt : j < j'
    · have hzero := hpre2 j hlt
      rw [hzero] at hne1
      exact absurd rfl hne1
    · by_cases hlt' : j' < j
      · have hzero := hpre1 j' hlt'
        rw [hzero] at hne2
        exact absurd rfl hne2
      · omega
  subst hjj
  have htf : (b = true) ↔ (b' = true) := hans1.trans hans2.symm
  cases b <;> cases b' <;> simp_all

/-- The control at any budget past the first halt equals the control at the
first halt (`haltAbsorb`), hence reading "`= 1`" at the budget is the same as
at the first halt. -/
theorem ctrl_budget_eq_first_halt {m : OTM} {c : OTMConfig} (hc : c.ctrl < m.states) :
    ∀ {k j : Nat}, j ≤ k → (∀ j' < j, (OTM.runK m c j').ctrl = 0) →
      (OTM.runK m c j).ctrl ≠ 0 →
      ((OTM.runK m c k).ctrl = 1 ↔ (OTM.runK m c j).ctrl = 1) := by
  intro k j hjk _ hne
  have hpos : 1 ≤ (OTM.runK m c j).ctrl := by omega
  have hlt : (OTM.runK m c j).ctrl < m.states := OTM.runK_ctrl_lt m c hc j
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  rw [hd]
  rw [OTM.runK_ctrl_halt_eq m c j hpos hlt d]

/-- Two halting budgets for the same run share the same first halt. -/
theorem exists_common_first_halt {m : OTM} {c : OTMConfig} {k k' : Nat}
    (h1 : ∃ j ≤ k, (OTM.runK m c j).ctrl ≠ 0)
    (h2 : ∃ j ≤ k', (OTM.runK m c j).ctrl ≠ 0) :
    ∃ j, j ≤ k ∧ j ≤ k' ∧ (∀ j' < j, (OTM.runK m c j').ctrl = 0) ∧
      (OTM.runK m c j).ctrl ≠ 0 := by
  obtain ⟨j1, hj1k, hne1, hpre1⟩ := OTM.exists_first_halt m c k h1
  obtain ⟨j2, hj2k, hne2, hpre2⟩ := OTM.exists_first_halt m c k' h2
  have hle : j1 ≤ j2 := by
    by_cases hlt : j2 < j1
    · have hzero := hpre1 j2 hlt
      rw [hzero] at hne2
      exact absurd rfl hne2
    · omega
  exact ⟨j1, hj1k, Nat.le_trans hle hj2k, hpre1, hne1⟩

/-! ## 3. Forced invariance for the one-tape structures -/

/-- Reading `= 1` at two different halting budgets of the same run agree. -/
theorem haltsIn_ctrl_one_iff {m : OTM} {c c' : OTMConfig} (hconfig : c = c')
    (hc : c.ctrl < m.states) {k k' : Nat}
    (h1 : ∃ j ≤ k, (OTM.runK m c j).ctrl ≠ 0)
    (h2 : ∃ j ≤ k', (OTM.runK m c' j).ctrl ≠ 0) :
    ((OTM.runK m c k).ctrl = 1 ↔ (OTM.runK m c' k').ctrl = 1) := by
  subst hconfig
  obtain ⟨j, hjk, hjk', hpre, hne⟩ := exists_common_first_halt h1 h2
  exact (ctrl_budget_eq_first_halt hc hjk hpre hne).trans
    (ctrl_budget_eq_first_halt hc hjk' hpre hne).symm

/-- **Forced invariance, execution-tied form.**  A `TiedOneTape` at threshold
`s` cannot distinguish a table from a pointwise-equal table of a different
length; in particular `MCSP` at `s` is forced to be invariant under
zero-extension. -/
theorem forced_invariance_tied {s : Nat → Nat} (A : TiedOneTape s)
    {T T' : Array Bool} (hconfig : OTM.startConfig T = OTM.startConfig T')
    {n m : Nat} (hn : T.size = 2 ^ n) (hm : T'.size = 2 ^ m) :
    MCSP n (s n) T ↔ MCSP m (s m) T' := by
  obtain ⟨b, hb, hrun⟩ := A.ties n T hn
  obtain ⟨b', hb', hrun'⟩ := A.ties m T' hm
  have hrun'' : OTM.RunsIn A.m (OTM.startConfig T') (A.steps (2 ^ n) T) b :=
    (runsIn_congr hconfig (A.steps (2 ^ n) T) b).mp hrun
  have h1' : OTM.RunsIn A.m (OTM.startConfig T')
      (max (A.steps (2 ^ n) T) (A.steps (2 ^ m) T')) b :=
    runsIn_mono (Nat.le_max_left _ _) hrun''
  have h2' : OTM.RunsIn A.m (OTM.startConfig T')
      (max (A.steps (2 ^ n) T) (A.steps (2 ^ m) T')) b' :=
    runsIn_mono (Nat.le_max_right _ _) hrun'
  have hbb : b = b' := runsIn_b_unique h1' h2'
  rw [← hb, ← hb', hbb]

/-- **Forced invariance, untied (budget-`steps`) form.**  The same mechanism
for `OneTapeAlgorithm`: the halting budgets may differ, but the first halt of
the shared run is the same, and `haltAbsorb` freezes the halt control. -/
theorem forced_invariance_oneTape {s : Nat → Nat} (A : OneTapeAlgorithm s)
    {T T' : Array Bool} (hconfig : OTM.startConfig T = OTM.startConfig T')
    {n m : Nat} (hn : T.size = 2 ^ n) (hm : T'.size = 2 ^ m) :
    MCSP n (s n) T ↔ MCSP m (s m) T' := by
  have h1 := A.halts n T hn
  have h2 := A.halts m T' hm
  have hctrl := haltsIn_ctrl_one_iff hconfig
    (by show (0 : Nat) < A.m.states; exact A.m.statesPos) h1 h2
  rw [← A.correct n T hn, ← A.correct m T' hm, hctrl]

/-! ## 4. The table family: `OR` of bits `0..14` and its zero-extension -/

/-- `orUpTo k b = b 0 || … || b (k-1)`, left-nested so that it matches the
shape of the `or2` gate chain below. -/
def orUpTo : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | 1, b => b 0
  | k + 2, b => orUpTo (k + 1) b || b (k + 1)

/-- `orBits r` is `OR(x 0, …, x 14)` evaluated on the row `r`, i.e. on the
assignment `x i = Nat.testBit r i`. -/
def orBits (r : Nat) : Bool := orUpTo 15 (fun i => r.testBit i)

/-- **The table `T16`**: the 16-variable truth table of `OR(x 0, …, x 14)`
(variable `x 15` is unused), as `2^16` rows `r ↦ orBits r`. -/
def T16 : Array Bool := Array.ofFn (n := 2 ^ 16) (fun r => orBits r.val)

/-- **The table `T17`**: the zero-extension of `T16` to `2^17` rows, i.e. the
17-variable truth table of `OR(x 0, …, x 14) ∧ ¬ x 16`. -/
def T17 : Array Bool :=
  Array.ofFn (n := 2 ^ 17) (fun r => orBits r.val && !r.val.testBit 16)

theorem orUpTo_eq_false_iff : ∀ (k : Nat) (b : Nat → Bool),
    orUpTo k b = false ↔ ∀ i < k, b i = false
  | 0, _ => by simp [orUpTo]
  | 1, b => by simp [orUpTo]
  | k + 2, b => by
      have ih := orUpTo_eq_false_iff (k + 1) b
      simp only [orUpTo, Bool.or_eq_false_iff, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact h1 i h
        · rw [h]; exact h2
      · intro h
        exact ⟨fun i hi => h i (by omega), h (k + 1) (by omega)⟩

theorem orUpTo_eq_true_iff : ∀ (k : Nat) (b : Nat → Bool),
    orUpTo k b = true ↔ ∃ i, i < k ∧ b i = true
  | 0, _ => by simp [orUpTo]
  | 1, b => by simp [orUpTo]
  | k + 2, b => by
      have ih := orUpTo_eq_true_iff (k + 1) b
      simp only [orUpTo, Bool.or_eq_true_iff, ih]
      constructor
      · rintro (⟨i, hi, hb⟩ | hb)
        · exact ⟨i, by omega, hb⟩
        · exact ⟨k + 1, by omega, hb⟩
      · rintro ⟨i, hi, hb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
        · exact Or.inl ⟨i, h, hb⟩
        · exact Or.inr (h ▸ hb)

/-- `orBits` is `false` at the all-zero row. -/
theorem orBits_zero : orBits 0 = false := by
  unfold orBits
  exact (orUpTo_eq_false_iff 15 _).mpr (fun i _ => by rw [Nat.zero_testBit])

/-- `orBits` on a one-hot row: true exactly for a bit in `0..14`. -/
theorem orBits_two_pow (c : Nat) : orBits (2 ^ c) = decide (c < 15) := by
  by_cases hc : c < 15
  · have h1 : orBits (2 ^ c) = true := by
      unfold orBits
      exact (orUpTo_eq_true_iff 15 _).mpr ⟨c, hc, Nat.testBit_two_pow_self⟩
    rw [h1]
    exact (decide_eq_true_eq.mpr hc).symm
  · have h1 : orBits (2 ^ c) = false := by
      unfold orBits
      refine (orUpTo_eq_false_iff 15 _).mpr (fun i hi => ?_)
      rw [Nat.testBit_two_pow]
      exact decide_eq_false_iff_not.mpr (fun h => hc (h ▸ hi))
    rw [h1]
    exact (decide_eq_false_iff_not.mpr hc).symm

theorem T16_size : T16.size = 2 ^ 16 := Array.size_ofFn

theorem T17_size : T17.size = 2 ^ 17 := Array.size_ofFn

/-- The `getElem?` of `T16` in closed form; this avoids ever computing the
`2^16`-element array in the kernel. -/
theorem T16_getElem? (i : Nat) :
    T16[i]? = if i < 2 ^ 16 then some (orBits i) else none := by
  show (Array.ofFn (fun r : Fin (2 ^ 16) => orBits r.val))[i]? = _
  rw [Array.getElem?_ofFn]
  by_cases h : i < 2 ^ 16
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

theorem T17_getElem? (i : Nat) :
    T17[i]? = if i < 2 ^ 17 then some (orBits i && !i.testBit 16) else none := by
  show (Array.ofFn (fun r : Fin (2 ^ 17) => orBits r.val && !r.val.testBit 16))[i]? = _
  rw [Array.getElem?_ofFn]
  by_cases h : i < 2 ^ 17
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]

theorem T16_getElem! (i : Nat) (h : i < 2 ^ 16) : T16[i]! = orBits i := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, T16_getElem? i, if_pos h]
  rfl

theorem T16_getElem!_of_ge (i : Nat) (h : 2 ^ 16 ≤ i) : T16[i]! = false := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, T16_getElem? i,
    if_neg (by omega)]
  rfl

theorem T17_getElem! (i : Nat) (h : i < 2 ^ 17) :
    T17[i]! = (orBits i && !i.testBit 16) := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, T17_getElem? i, if_pos h]
  rfl

theorem T17_getElem!_of_ge (i : Nat) (h : 2 ^ 17 ≤ i) : T17[i]! = false := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, T17_getElem? i,
    if_neg (by omega)]
  rfl

/-- `T16` and `T17` agree on EVERY cell: `T17` is the zero-extension of
`T16`.  This is the pair of tables that the invariance of `startConfig`
erases. -/
theorem T16_T17_agree (i : Nat) : T16[i]! = T17[i]! := by
  by_cases h : i < 2 ^ 16
  · rw [T16_getElem! i h, T17_getElem! i (by omega)]
    have hb : Nat.testBit i 16 = false := Nat.testBit_lt_two_pow h
    rw [hb]
    cases orBits i <;> rfl
  · rw [T16_getElem!_of_ge i (by omega)]
    by_cases h2 : i < 2 ^ 17
    · rw [T17_getElem! i h2]
      have hb : Nat.testBit i 16 = true :=
        Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
      rw [hb]
      cases orBits i <;> rfl
    · rw [T17_getElem!_of_ge i (by omega)]

/-- The two `sRat 1 4` thresholds of the attack. -/
theorem sRat_1_4_16 : sRat 1 4 16 = 16 := by decide

theorem sRat_1_4_17 : sRat 1 4 17 = 32 := by decide

/-! ## 5. Dependence: a circuit's output is invariant in unread variables -/

/-- The value the gate `.var i` reads (`false` outside `0..n-1`). -/
def xv (n : Nat) (x : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then x ⟨i, h⟩ else false

theorem Gate.value_var (n : Nat) (x : Fin n → Bool) (i : Nat) (vals : Array Bool) :
    Gate.value (.var i) n x vals = xv n x i := rfl

/-- One step of the `List.values` fold, as a named function (so that the fold
type is determined at every use). -/
def vstep (n : Nat) (x : Fin n → Bool) (vs : Array Bool) (g : Gate) : Array Bool :=
  vs.push (g.value n x vs)

theorem List.values_eq_foldl (n : Nat) (x : Fin n → Bool) (gs : List Gate) :
    gs.values n x = gs.foldl (vstep n x) #[] := rfl

/-- Two inputs that agree off coordinate `i` feed the same value to a gate
that does not mention `.var i`. -/
theorem Gate.value_indep {n : Nat} {x y : Fin n → Bool} {i : Nat}
    (hagree : ∀ j : Fin n, j.val ≠ i → x j = y j) :
    ∀ (g : Gate), (∀ k, g = .var k → k ≠ i) → ∀ vals,
      g.value n x vals = g.value n y vals := by
  intro g hg vals
  cases g with
  | const b => rfl
  | var k =>
      have hk : k ≠ i := hg k rfl
      show (if h : k < n then x ⟨k, h⟩ else false)
        = (if h : k < n then y ⟨k, h⟩ else false)
      by_cases h : k < n
      · rw [dif_pos h, dif_pos h]
        exact hagree ⟨k, h⟩ hk
      · rw [dif_neg h, dif_neg h]
  | and2 a b => rfl
  | or2 a b => rfl
  | not1 a => rfl

/-- Does the gate mention variable `i`? -/
def Gate.varHit (i : Nat) : Gate → Bool
  | .var j => j == i
  | _ => false

/-- Does the variable `i` occur as a `.var` gate in the list? -/
def hasVar (i : Nat) : List Gate → Bool
  | [] => false
  | g :: rest => Gate.varHit i g || hasVar i rest

theorem hasVar_false_head {i : Nat} {g : Gate} {rest : List Gate}
    (h : hasVar i (g :: rest) = false) :
    (∀ k, g = .var k → k ≠ i) ∧ hasVar i rest = false := by
  have h' : (Gate.varHit i g || hasVar i rest) = false := h
  rw [Bool.or_eq_false_iff] at h'
  refine ⟨?_, h'.2⟩
  intro k hk
  subst hk
  have hb : Gate.varHit i (.var k) = false := h'.1
  exact beq_eq_false_iff_ne.mp hb

/-- The fold behind `List.values` is insensitive to coordinate `i` when no
gate mentions `.var i`. -/
theorem values_indep {n : Nat} {x y : Fin n → Bool} {i : Nat}
    (hagree : ∀ j : Fin n, j.val ≠ i → x j = y j) :
    ∀ (gs : List Gate), hasVar i gs = false → ∀ vals,
      gs.foldl (vstep n x) vals = gs.foldl (vstep n y) vals := by
  intro gs
  induction gs with
  | nil => intro _ vals; rfl
  | cons g rest ih =>
      intro hno vals
      obtain ⟨hg, hrest⟩ := hasVar_false_head hno
      rw [List.foldl_cons, List.foldl_cons]
      have hv : vstep n x vals g = vstep n y vals g := by
        show vals.push (g.value n x vals) = vals.push (g.value n y vals)
        rw [Gate.value_indep hagree g hg vals]
      rw [hv]
      exact ih hrest _

/-- **Output invariance**: unread variables cannot influence the output. -/
theorem evalCircuit_indep {n : Nat} {x y : Fin n → Bool} {i : Nat}
    (hagree : ∀ j : Fin n, j.val ≠ i → x j = y j) (gs : List Gate)
    (hno : hasVar i gs = false) :
    evalCircuit n gs x = evalCircuit n gs y := by
  have h2 : gs.values n x = gs.values n y :=
    values_indep (x := x) (y := y) hagree gs hno #[]
  show ((gs.values n x)[gs.length - 1]?).getD false
      = ((gs.values n y)[gs.length - 1]?).getD false
  rw [h2]

/-! ## 6. All-variable gate lists evaluate to projections -/

/-- Is the gate a variable gate? -/
def Gate.isVarG : Gate → Bool
  | .var _ => true
  | _ => false

/-- Is every gate of the list a variable gate? -/
def allVar (gs : List Gate) : Bool := gs.all Gate.isVarG

theorem allVar_cons {g : Gate} {rest : List Gate} (h : allVar (g :: rest) = true) :
    Gate.isVarG g = true ∧ allVar rest = true :=
  Bool.and_eq_true_iff.mp h

theorem getD_getElem?_eq {a : Array Bool} {k : Nat} (h : k < a.size) :
    (a[k]?).getD false = a[k]! := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  rfl

theorem getElem!_push_lt {a : Array Bool} {v : Bool} {k : Nat} (h : k < a.size) :
    (a.push v)[k]! = a[k]! := by
  rw [getElem!_eq_getElem (by rw [Array.size_push]; omega), getElem!_eq_getElem h,
    Array.getElem_push_lt h]

/-- The fold only appends: entries below the starting size are untouched. -/
theorem foldl_vstep_getElem!_lt {n : Nat} (x : Fin n → Bool) :
    ∀ (gs : List Gate) (vals : Array Bool) (k : Nat), k < vals.size →
      ((gs.foldl (vstep n x) vals)[k]!) = vals[k]! := by
  intro gs
  induction gs with
  | nil => intro vals k _; rfl
  | cons g rest ih =>
      intro vals k hk
      rw [List.foldl_cons]
      show ((rest.foldl (vstep n x) (vals.push (g.value n x vals)))[k]!) = vals[k]!
      rw [ih (vals.push (g.value n x vals)) k (by rw [Array.size_push]; omega)]
      exact getElem!_push_lt hk

/-- In an all-variable list every entry of the values array is the value of
the variable at that position. -/
theorem values_allVar_aux {n : Nat} (x : Fin n → Bool) :
    ∀ (gs : List Gate), allVar gs = true →
      ∀ (vals : Array Bool) (p : Nat), p < gs.length →
        ∃ i, gs[p]? = some (.var i) ∧
          ((gs.foldl (vstep n x) vals)[vals.size + p]!) = xv n x i := by
  intro gs
  induction gs with
  | nil => intro _ _ p hp; exact absurd hp (by simp)
  | cons g rest ih =>
      intro hv vals p hp
      obtain ⟨hgv, hrest⟩ := allVar_cons hv
      cases g with
      | var i =>
          rw [List.foldl_cons]
          cases p with
          | zero =>
              refine ⟨i, rfl, ?_⟩
              rw [Nat.add_zero]
              show ((rest.foldl (vstep n x) (vals.push (Gate.value (.var i) n x vals)))[vals.size]!)
                  = xv n x i
              rw [foldl_vstep_getElem!_lt x rest
                (vals.push (Gate.value (.var i) n x vals)) vals.size
                (by rw [Array.size_push]; omega)]
              rw [getElem!_eq_getElem (by rw [Array.size_push]; omega),
                Array.getElem_push_eq]
              exact Gate.value_var n x i vals
          | succ k =>
              have hk : k < rest.length := by simpa using hp
              obtain ⟨i', hgi', hval⟩ :=
                ih hrest (vals.push (Gate.value (.var i) n x vals)) k hk
              refine ⟨i', ?_, ?_⟩
              · rw [List.getElem?_cons_succ]
                exact hgi'
              · rw [show vals.size + (k + 1)
                    = (vals.push (Gate.value (.var i) n x vals)).size + k by
                  rw [Array.size_push]; omega]
                exact hval
      | const b => simp [Gate.isVarG] at hgv
      | and2 a b => simp [Gate.isVarG] at hgv
      | or2 a b => simp [Gate.isVarG] at hgv
      | not1 a => simp [Gate.isVarG] at hgv

theorem values_allVar {n : Nat} (x : Fin n → Bool) {gs : List Gate} (hv : allVar gs = true)
    {p : Nat} (hp : p < gs.length) :
    ∃ i, gs[p]'hp = .var i ∧ (gs.values n x)[p]! = xv n x i := by
  obtain ⟨i, h1, h2⟩ := values_allVar_aux x gs hv #[] p hp
  refine ⟨i, ?_, ?_⟩
  · have h3 : gs[p]? = some (gs[p]'hp) := List.getElem?_eq_getElem hp
    rw [h3] at h1
    exact Option.some.inj h1
  · have h4 : (gs.foldl (vstep n x) #[])[p]! = xv n x i := by
      have h5 : (#[] : Array Bool).size + p = p := by simp
      rw [h5] at h2
      exact h2
    show (gs.values n x)[p]! = xv n x i
    rw [List.values_eq_foldl]
    exact h4

/-- **Projection lemma**: an all-variable circuit outputs a single input bit. -/
theorem evalCircuit_allVar {n : Nat} (x : Fin n → Bool) {gs : List Gate}
    (hv : allVar gs = true) (hne : 0 < gs.length) :
    ∃ i, evalCircuit n gs x = xv n x i := by
  have hlen : (gs.values n x).size = gs.length := List.length_values n x gs
  obtain ⟨i, _hgi, hval⟩ := values_allVar x hv (p := gs.length - 1) (by omega)
  refine ⟨i, ?_⟩
  show (((gs.values n x)[gs.length - 1]?).getD false) = xv n x i
  rw [getD_getElem?_eq (by rw [hlen]; omega)]
  exact hval

/-! ## 7. THE LOWER BOUND: 16 gates cannot compute `OR(x 0, …, x 14)` -/

/-- Variable indices of a gate list, in order (with repetitions). -/
def varIdx (gs : List Gate) : List Nat :=
  (gs.filter Gate.isVarG).map (fun g => match g with | .var i => i | _ => 0)

theorem varIdx_length (gs : List Gate) :
    (varIdx gs).length = (gs.filter Gate.isVarG).length :=
  List.length_map _

theorem hasVar_eq_true_iff (i : Nat) (gs : List Gate) :
    hasVar i gs = true ↔ i ∈ varIdx gs := by
  unfold varIdx
  induction gs with
  | nil => simp [hasVar]
  | cons g rest ih =>
      cases g with
      | var k =>
          simp only [hasVar, Gate.varHit, List.filter_cons, Gate.isVarG, if_true,
            List.map_cons, List.mem_cons]
          rw [Bool.or_eq_true_iff, ih, beq_iff_eq]
          constructor
          · rintro (h | h)
            · exact Or.inl h.symm
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h.symm
            · exact Or.inr h
      | const b =>
          have hfil : List.filter Gate.isVarG (Gate.const b :: rest)
              = rest.filter Gate.isVarG := by simp [Gate.isVarG]
          rw [show hasVar i (Gate.const b :: rest) = hasVar i rest from rfl, ih, hfil]
      | and2 a b =>
          have hfil : List.filter Gate.isVarG (Gate.and2 a b :: rest)
              = rest.filter Gate.isVarG := by simp [Gate.isVarG]
          rw [show hasVar i (Gate.and2 a b :: rest) = hasVar i rest from rfl, ih, hfil]
      | or2 a b =>
          have hfil : List.filter Gate.isVarG (Gate.or2 a b :: rest)
              = rest.filter Gate.isVarG := by simp [Gate.isVarG]
          rw [show hasVar i (Gate.or2 a b :: rest) = hasVar i rest from rfl, ih, hfil]
      | not1 a =>
          have hfil : List.filter Gate.isVarG (Gate.not1 a :: rest)
              = rest.filter Gate.isVarG := by simp [Gate.isVarG]
          rw [show hasVar i (Gate.not1 a :: rest) = hasVar i rest from rfl, ih, hfil]

/-- **Counting**: if every variable `0..14` occurs in the list, the list has
at least 15 variable gates. -/
theorem var_count_ge (gs : List Gate) (h : ∀ i < 15, hasVar i gs = true) :
    15 ≤ (gs.filter Gate.isVarG).length := by
  have hsub : List.Subset (List.range 15) (varIdx gs) := by
    intro i hi
    exact (hasVar_eq_true_iff i gs).mp (h i (List.mem_range.mp hi))
  have h1 : (List.range 15).length ≤ (varIdx gs).length :=
    List.nodup_range.length_le_of_subset hsub
  have h2 : (varIdx gs).length = (gs.filter Gate.isVarG).length := varIdx_length gs
  rw [List.length_range, h2] at h1
  exact h1

theorem all_of_filter_length {gs : List Gate} {p : Gate → Bool}
    (h : (gs.filter p).length = gs.length) : gs.all p = true := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
      rw [List.filter_cons] at h
      by_cases hp : p g
      · rw [if_pos hp] at h
        simp only [List.length_cons] at h
        have h' : (rest.filter p).length = rest.length := by omega
        have hrest := ih h'
        show (p g && rest.all p) = true
        rw [hp]
        simpa using hrest
      · rw [if_neg hp] at h
        have hle := List.length_filter_le p rest
        simp only [List.length_cons] at h
        omega

theorem allVar_of_filter_length {gs : List Gate}
    (h : (gs.filter Gate.isVarG).length = gs.length) : allVar gs = true :=
  all_of_filter_length h

/-- Decomposition of a nonempty gate list into its last gate. -/
theorem exists_concat_singleton : ∀ (gs : List Gate), gs ≠ [] →
    ∃ (pre : List Gate) (g : Gate), gs = pre ++ [g]
  | [], h => absurd rfl h
  | [g], _ => ⟨[], g, rfl⟩
  | a :: b :: rest, _ => by
      obtain ⟨pre, g, h⟩ := exists_concat_singleton (b :: rest) (by simp)
      exact ⟨a :: pre, g, by rw [h]; rfl⟩

theorem values_concat_singleton {n : Nat} (x : Fin n → Bool) (pre : List Gate) (g : Gate) :
    (pre ++ [g]).values n x
      = (pre.values n x).push (g.value n x (pre.values n x)) := by
  show (pre ++ [g]).foldl (vstep n x) #[]
      = (pre.foldl (vstep n x) #[]).push
          (g.value n x (pre.foldl (vstep n x) #[]))
  rw [List.foldl_append, List.foldl_cons]
  rfl

/-- The output of a circuit is the value of its last gate. -/
theorem evalCircuit_concat_singleton {n : Nat} (x : Fin n → Bool) (pre : List Gate)
    (g : Gate) :
    evalCircuit n (pre ++ [g]) x = g.value n x (pre.values n x) := by
  have hlen : ((pre ++ [g]).values n x).size = pre.length + 1 := by
    rw [List.length_values]; simp
  have hlen2 : (pre.values n x).size = pre.length := List.length_values n x pre
  show ((((pre ++ [g]).values n x))[((pre ++ [g]).length) - 1]?).getD false = _
  rw [show (pre ++ [g]).length - 1 = pre.length by simp]
  rw [getD_getElem?_eq (by rw [hlen]; omega)]
  rw [values_concat_singleton]
  rw [show pre.length = (pre.values n x).size from hlen2.symm]
  rw [getElem!_eq_getElem (by rw [Array.size_push]; omega)]
  exact Array.getElem_push_eq

theorem wfCircuitAux_append (i : Nat) (l₁ l₂ : List Gate) :
    wfCircuitAux i (l₁ ++ l₂)
      = (wfCircuitAux i l₁ && wfCircuitAux (i + l₁.length) l₂) := by
  induction l₁ generalizing i with
  | nil => show wfCircuitAux i ([] ++ l₂) = (wfCircuitAux i [] && wfCircuitAux (i + 0) l₂)
           simp [wfCircuitAux]
  | cons g rest ih =>
      show wfCircuitAux i ((g :: rest) ++ l₂)
          = (wfCircuitAux i (g :: rest) && wfCircuitAux (i + (g :: rest).length) l₂)
      rw [List.cons_append]
      show (Gate.wfAt g i && wfCircuitAux (i + 1) (rest ++ l₂))
          = ((Gate.wfAt g i && wfCircuitAux (i + 1) rest)
              && wfCircuitAux (i + (g :: rest).length) l₂)
      rw [ih (i + 1)]
      rw [show i + (g :: rest).length = (i + 1) + rest.length from by
        simp only [List.length_cons]; omega]
      rw [Bool.and_assoc]

/-- Well-formedness of a gate appended at the end, at position `pre.length`. -/
theorem wfCircuit_append_singleton {pre : List Gate} {g : Gate}
    (hwf : List.wfCircuit (pre ++ [g]) = true) :
    Gate.wfAt g pre.length = true := by
  have h1 : wfCircuitAux 0 (pre ++ [g]) = true := hwf
  rw [wfCircuitAux_append] at h1
  have h2 : wfCircuitAux (0 + pre.length) [g] = true := (Bool.and_eq_true_iff.mp h1).2
  simpa [wfCircuitAux] using h2

/-- An all-variable list has a variable gate at every position. -/
theorem allVar_isVarG {gs : List Gate} (hv : allVar gs = true) {p : Nat}
    (hp : p < gs.length) : Gate.isVarG (gs[p]'hp) = true :=
  List.all_eq_true.mp hv _ (List.getElem_mem hp)

theorem allVar_getElem {gs : List Gate} (hv : allVar gs = true) {p : Nat}
    (hp : p < gs.length) : ∃ i, gs[p]'hp = .var i := by
  have h := allVar_isVarG hv hp
  cases hh : gs[p]'hp with
  | var i => exact ⟨i, rfl⟩
  | const b => rw [hh] at h; simp [Gate.isVarG] at h
  | and2 a b => rw [hh] at h; simp [Gate.isVarG] at h
  | or2 a b => rw [hh] at h; simp [Gate.isVarG] at h
  | not1 a => rw [hh] at h; simp [Gate.isVarG] at h

/-- The value stored at position `a` of an all-variable pre: the variable
`p` that sits there, for ANY input row. -/
theorem pre_value {n : Nat} (x : Fin n → Bool) {pre : List Gate}
    (hv : allVar pre = true) {a p : Nat} (ha : a < pre.length)
    (hpa : pre[a]'ha = .var p) :
    (pre.values n x)[a]! = xv n x p := by
  obtain ⟨p', hp', hval⟩ := values_allVar (n := n) x hv (p := a) ha
  have hpp : p' = p := Gate.var.inj (by rw [← hp', hpa])
  subst hpp
  exact hval

theorem xv_row_zero (n p : Nat) : xv n (decodeRow n 0) p = false := by
  unfold xv
  by_cases h : p < n
  · rw [dif_pos h]
    show Nat.testBit 0 p = false
    rw [Nat.zero_testBit]
  · rw [dif_neg h]

theorem xv_row_two_pow {n c p : Nat} (hc : c < n) :
    xv n (decodeRow n (2 ^ c)) p = decide (c = p) := by
  unfold xv
  by_cases h : p < n
  · rw [dif_pos h]
    show Nat.testBit (2 ^ c) p = decide (c = p)
    rw [Nat.testBit_two_pow]
  · rw [dif_neg h]
    rw [show decide (c = p) = false from decide_eq_false_iff_not.mpr (by omega)]

theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

theorem T16_zero : T16[0]! = false := by
  rw [T16_getElem! 0 (by decide)]
  exact orBits_zero

theorem T16_two_pow (c : Nat) (hc : c < 16) : T16[2 ^ c]! = decide (c < 15) := by
  rw [T16_getElem! (2 ^ c) (two_pow_lt_two_pow hc)]
  exact orBits_two_pow c

/-- A fresh index below 15 different from two given numbers: among `0,1,2`
one differs from both. -/
theorem exists_fresh (p q : Nat) : ∃ c, c < 15 ∧ c ≠ p ∧ c ≠ q := by
  by_cases hp0 : p = 0
  · by_cases hq1 : q = 1
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  · by_cases hq0 : q = 0
    · by_cases hp1 : p = 1
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega⟩

/-- No projection agrees with the `T16` table. -/
theorem projection_ne_T16 (i : Nat) :
    ∃ r, r < 2 ^ 16 ∧ xv 16 (decodeRow 16 r) i ≠ T16[r]! := by
  by_cases h : i < 15
  · have hci : (if i = 0 then 1 else 0) ≠ i := by split <;> omega
    have hclt : (if i = 0 then 1 else 0) < 15 := by split <;> omega
    have hclt16 : (if i = 0 then 1 else 0) < 16 := by omega
    refine ⟨2 ^ (if i = 0 then 1 else 0),
      two_pow_lt_two_pow (by omega), ?_⟩
    rw [xv_row_two_pow (n := 16) hclt16, T16_two_pow _ (by omega),
      decide_eq_true_eq.mpr hclt,
      show decide ((if i = 0 then 1 else 0) = i) = false from
        decide_eq_false_iff_not.mpr hci]
    exact by decide
  · by_cases h15 : i = 15
    · subst h15
      refine ⟨2 ^ 15, two_pow_lt_two_pow (by decide), ?_⟩
      rw [xv_row_two_pow (n := 16) (c := 15) (p := 15) (by decide),
        T16_two_pow 15 (by decide),
        show decide (15 < 15) = false from by decide]
      exact by decide
    · have hi : 16 ≤ i := by omega
      refine ⟨1, by decide, ?_⟩
      rw [show (1 : Nat) = 2 ^ 0 from rfl,
        xv_row_two_pow (n := 16) (c := 0) (p := i) (by decide),
        T16_two_pow 0 (by decide),
        show decide (0 < 15) = true from by decide,
        show decide (0 = i) = false from decide_eq_false_iff_not.mpr (by omega)]
      exact by decide

/-- **Dependence**: a circuit computing `T16` must mention every variable
`0..14`.  Rows `0` and `2^i` differ only in coordinate `i`. -/
theorem hasVar_of_computes (gs : List Gate)
    (hcorr : ∀ r < 2 ^ 16, evalCircuit 16 gs (decodeRow 16 r) = T16[r]!) :
    ∀ i < 15, hasVar i gs = true := by
  intro i hi
  by_cases hv : hasVar i gs = true
  · exact hv
  · exfalso
    have hno : hasVar i gs = false := by
      cases h : hasVar i gs
      · rfl
      · exact absurd h hv
    have hagree : ∀ j : Fin 16, j.val ≠ i → decodeRow 16 0 j = decodeRow 16 (2 ^ i) j := by
      intro j hj
      show Nat.testBit 0 j.val = Nat.testBit (2 ^ i) j.val
      rw [Nat.zero_testBit, Nat.testBit_two_pow,
        show decide (i = j.val) = false from decide_eq_false_iff_not.mpr (fun h => hj h.symm)]
    have heq := evalCircuit_indep (i := i) hagree gs hno
    have h0 := hcorr 0 (by decide)
    rw [heq] at h0
    have h1 := hcorr (2 ^ i) (two_pow_lt_two_pow (by omega : i < 16))
    rw [h1, T16_two_pow i (by omega), decide_eq_true_eq.mpr hi, T16_zero] at h0
    exact absurd h0 (by decide)

/-- **THE LOWER BOUND**: no 16-gate circuit computes the 16-variable truth
table of `OR(x 0, …, x 14)`.  (The honest lower bound is 29 gates: 15
variables plus 14 binary gates; 16 already suffices for the refutation.) -/
theorem not_mcsp_T16 : ¬ MCSP 16 16 T16 := by
  rintro ⟨_hsize, gs, hlen, hwf, hcorr⟩
  have hocc : ∀ i < 15, hasVar i gs = true := hasVar_of_computes gs hcorr
  have hvc : 15 ≤ (gs.filter Gate.isVarG).length := var_count_ge gs hocc
  have hvc_le : (gs.filter Gate.isVarG).length ≤ gs.length := List.length_filter_le _ _
  have hlen15 : 15 ≤ gs.length := Nat.le_trans hvc hvc_le
  have hne : gs ≠ [] := by intro h; rw [h] at hlen15; exact absurd hlen15 (by decide)
  obtain ⟨pre, g, hgs⟩ := exists_concat_singleton gs hne
  rw [hgs] at hwf hcorr hvc hvc_le hlen
  have heval : ∀ x : Fin 16 → Bool,
      evalCircuit 16 (pre ++ [g]) x = g.value 16 x (pre.values 16 x) :=
    fun x => evalCircuit_concat_singleton x pre g
  by_cases hgvar : Gate.isVarG g = true
  · have hlast : ∃ i, g = .var i := by
      cases g with
      | var i => exact ⟨i, rfl⟩
      | const b => exact absurd hgvar (by simp [Gate.isVarG])
      | and2 a b => exact absurd hgvar (by simp [Gate.isVarG])
      | or2 a b => exact absurd hgvar (by simp [Gate.isVarG])
      | not1 a => exact absurd hgvar (by simp [Gate.isVarG])
    obtain ⟨i, rfl⟩ := hlast
    obtain ⟨r, hr, hne'⟩ := projection_ne_T16 i
    exact hne' ((heval (decodeRow 16 r)).symm.trans (hcorr r hr))
  · have hgv : Gate.isVarG g = false := by
      cases h : Gate.isVarG g <;> simp_all
    have hfg : ((pre ++ [g]).filter Gate.isVarG).length
        = (pre.filter Gate.isVarG).length := by
      rw [List.filter_append]
      simp [hgv]
    have hf15 : 15 ≤ (pre.filter Gate.isVarG).length := hfg ▸ hvc
    have hfle : (pre.filter Gate.isVarG).length ≤ pre.length :=
      List.length_filter_le _ _
    have hplen16 : (pre ++ [g]).length ≤ 16 := hlen
    have hplen : pre.length = 15 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hplen16
      omega
    have hfilt : (pre.filter Gate.isVarG).length = 15 := by omega
    have hpref : allVar pre = true := by
      apply allVar_of_filter_length
      rw [hfilt, hplen]
    have hwfg : Gate.wfAt g pre.length = true := wfCircuit_append_singleton hwf
    -- generic kills -------------------------------------------------------
    have kill0 : ∀ {e : Bool}, g.value 16 (decodeRow 16 0) (pre.values 16 (decodeRow 16 0))
        = e → e = true → False := by
      intro e hge he
      have h0 := hcorr 0 (by decide : 0 < 2 ^ 16)
      rw [heval, T16_zero] at h0
      rw [hge, he] at h0
      exact absurd h0 (by decide)
    have kill1 : ∀ {e : Bool}, g.value 16 (decodeRow 16 1) (pre.values 16 (decodeRow 16 1))
        = e → e = false → False := by
      intro e hge he
      have h1 := hcorr 1 (by decide : 1 < 2 ^ 16)
      rw [heval, show T16[1]! = true from by
        rw [show (1 : Nat) = 2 ^ 0 from rfl, T16_two_pow 0 (by decide)]
        exact by decide] at h1
      rw [hge, he] at h1
      exact absurd h1 (by decide)
    have killp : ∀ {c p q : Nat}, c < 15 → c ≠ p → c ≠ q →
        g.value 16 (decodeRow 16 (2 ^ c)) (pre.values 16 (decodeRow 16 (2 ^ c)))
          = (xv 16 (decodeRow 16 (2 ^ c)) p && xv 16 (decodeRow 16 (2 ^ c)) q) → False := by
      intro c p q hc hpc hqc hge
      have hrow := hcorr (2 ^ c) (two_pow_lt_two_pow (by omega : c < 16))
      rw [heval, T16_two_pow c (by omega), decide_eq_true_eq.mpr hc] at hrow
      rw [hge, xv_row_two_pow (n := 16) (c := c) (p := p) (by omega),
        xv_row_two_pow (n := 16) (c := c) (p := q) (by omega),
        show decide (c = p) = false from decide_eq_false_iff_not.mpr hpc,
        show decide (c = q) = false from decide_eq_false_iff_not.mpr hqc] at hrow
      exact absurd hrow (by decide)
    have killor : ∀ {c p q : Nat}, c < 15 → c ≠ p → c ≠ q →
        g.value 16 (decodeRow 16 (2 ^ c)) (pre.values 16 (decodeRow 16 (2 ^ c)))
          = (xv 16 (decodeRow 16 (2 ^ c)) p || xv 16 (decodeRow 16 (2 ^ c)) q) → False := by
      intro c p q hc hpc hqc hge
      have hrow := hcorr (2 ^ c) (two_pow_lt_two_pow (by omega : c < 16))
      rw [heval, T16_two_pow c (by omega), decide_eq_true_eq.mpr hc] at hrow
      rw [hge, xv_row_two_pow (n := 16) (c := c) (p := p) (by omega),
        xv_row_two_pow (n := 16) (c := c) (p := q) (by omega),
        show decide (c = p) = false from decide_eq_false_iff_not.mpr hpc,
        show decide (c = q) = false from decide_eq_false_iff_not.mpr hqc] at hrow
      exact absurd hrow (by decide)
    -- case analysis on the last gate ------------------------------------
    cases g with
    | const b =>
        by_cases hb : b = true
        · refine kill0 (e := b) ?_ hb
          simp [Gate.value]
        · have hb' : b = false := by cases b <;> simp_all
          refine kill1 (e := b) ?_ hb'
          simp [Gate.value]
    | not1 a =>
        have ha : a < pre.length := by
          have h : decide (a < pre.length) = true := hwfg
          exact decide_eq_true_eq.mp h
        obtain ⟨p, hpa⟩ := allVar_getElem hpref ha
        by_cases hp15 : p < 15
        · have hrow := hcorr (2 ^ p) (two_pow_lt_two_pow (by omega : p < 16))
          rw [heval, T16_two_pow p (by omega), decide_eq_true_eq.mpr hp15] at hrow
          simp only [Gate.value] at hrow
          rw [pre_value (decodeRow 16 (2 ^ p)) hpref ha hpa,
            xv_row_two_pow (n := 16) (c := p) (p := p) (by omega)] at hrow
          rw [show decide (p = p) = true from decide_eq_true_eq.mpr rfl] at hrow
          exact absurd hrow (by decide)
        · refine kill0 (e := true) ?_ rfl
          simp only [Gate.value]
          rw [pre_value (decodeRow 16 0) hpref ha hpa, xv_row_zero]
          rfl
    | and2 a b =>
        have ha : a < pre.length := by
          have h : (decide (a < pre.length) && decide (b < pre.length)) = true := hwfg
          exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h).1
        obtain ⟨p, hpa⟩ := allVar_getElem hpref ha
        have hb : b < pre.length := by
          have h : (decide (a < pre.length) && decide (b < pre.length)) = true := hwfg
          exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h).2
        obtain ⟨q, hqb⟩ := allVar_getElem hpref hb
        obtain ⟨c, hc, hpc, hqc⟩ := exists_fresh p q
        refine killp (c := c) (p := p) (q := q) hc hpc hqc ?_
        simp only [Gate.value]
        rw [pre_value _ hpref ha hpa, pre_value _ hpref hb hqb]
    | or2 a b =>
        have ha : a < pre.length := by
          have h : (decide (a < pre.length) && decide (b < pre.length)) = true := hwfg
          exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h).1
        obtain ⟨p, hpa⟩ := allVar_getElem hpref ha
        have hb : b < pre.length := by
          have h : (decide (a < pre.length) && decide (b < pre.length)) = true := hwfg
          exact decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h).2
        obtain ⟨q, hqb⟩ := allVar_getElem hpref hb
        obtain ⟨c, hc, hpc, hqc⟩ := exists_fresh p q
        refine killor (c := c) (p := p) (q := q) hc hpc hqc ?_
        simp only [Gate.value]
        rw [pre_value _ hpref ha hpa, pre_value _ hpref hb hqb]
    | var i => exact absurd hgv (by simp [Gate.isVarG])

/-! ## 8. THE UPPER BOUND: a 32-gate circuit for the zero-extension -/

/-- `k` variable gates `.var 0 … .var (k-1)`. -/
def vGates (k : Nat) : List Gate := (List.range k).map Gate.var

/-- The value array after running through `vGates`; named so that the fold
invariants are readable. -/
def vRun {n : Nat} (x : Fin n → Bool) (vals : Array Bool) (k : Nat) : Array Bool :=
  (vGates k).foldl (vstep n x) vals

/-- The `j`-th gate of the accumulating `or2` chain (its position in the
circuit is `15 + j`; the first gate combines variables `0` and `1`). -/
def orChainGate (j : Nat) : Gate :=
  if j = 0 then .or2 0 1 else .or2 (14 + j) (j + 1)

/-- The 14-gate `or2` chain: after `j` gates the accumulator sits at position
`14 + j` and holds `OR(x 0, …, x (j+1))`. -/
def orChain (k : Nat) : List Gate := (List.range k).map orChainGate

def chainRun {n : Nat} (x : Fin n → Bool) (vals : Array Bool) (j : Nat) : Array Bool :=
  (orChain j).foldl (vstep n x) vals

/-- **The 32-gate witness** for `T17 = T16 ++ false^(2^16)`:
15 variable gates, the 14-gate `or2` chain, then `x 16`, its negation, and the
final conjunction, so that the circuit computes `OR(x 0,…,x 14) ∧ ¬ x 16`. -/
def w17 : List Gate :=
  vGates 15 ++ orChain 14 ++ [.var 16, .not1 29, .and2 28 30]

theorem w17_length : w17.length = 32 := by
  simp [w17, vGates, orChain]

theorem w17_wf : w17.wfCircuit = true := by
  decide

theorem foldl_vstep_size {n : Nat} (x : Fin n → Bool) :
    ∀ (gs : List Gate) (vals : Array Bool),
      (gs.foldl (vstep n x) vals).size = vals.size + gs.length := by
  intro gs
  induction gs with
  | nil => intro vals; rfl
  | cons g next ih =>
      intro vals
      rw [List.foldl_cons, ih]
      show (vals.push (g.value n x vals)).size + next.length
          = vals.size + (g :: next).length
      rw [Array.size_push]
      simp only [List.length_cons]
      omega

theorem orChain_succ (j : Nat) : orChain (j + 1) = orChain j ++ [orChainGate j] := by
  unfold orChain
  rw [List.range_succ, List.map_append]
  simp

theorem chainRun_succ {n : Nat} (x : Fin n → Bool) (vals : Array Bool) (j : Nat) :
    chainRun x vals (j + 1)
      = (chainRun x vals j).push ((orChainGate j).value n x (chainRun x vals j)) := by
  unfold chainRun
  rw [orChain_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, vstep]

theorem vGates_length (k : Nat) : (vGates k).length = k := by
  simp [vGates]

/-- The variable entries of the first block. -/
theorem vGates_fold {n : Nat} (x : Fin n → Bool) :
    ∀ (k : Nat) (vals : Array Bool) (p : Nat), p < k →
      (vRun x vals k)[vals.size + p]! = xv n x p := by
  intro k
  induction k with
  | zero => intro vals p hp; exact absurd hp (by simp)
  | succ j ih =>
      intro vals p hp
      have e : vGates (j + 1) = vGates j ++ [Gate.var j] := by
        unfold vGates
        rw [List.range_succ, List.map_append]
        simp
      show (vRun x vals (j + 1))[vals.size + p]! = xv n x p
      unfold vRun
      rw [e, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, vstep]
      by_cases hj : p < j
      · rw [getElem!_push_lt (by rw [foldl_vstep_size, vGates_length]; omega)]
        exact ih vals p hj
      · have hpj : p = j := by omega
        rw [hpj]
        rw [show vals.size + j = ((vGates j).foldl (vstep n x) vals).size from by
          rw [foldl_vstep_size, vGates_length]]
        rw [getElem!_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_eq]
        exact Gate.value_var n x j _

/-- **The `or2`-chain invariant**: after `j` chain gates, the variables are
still readable and the accumulator at position `14 + c` holds
`OR(x 0, …, x c)`. -/
theorem orChain_fold {n : Nat} (x : Fin n → Bool) :
    ∀ (j : Nat), j ≤ 14 → ∀ (vals : Array Bool), vals.size = 15 →
      (∀ i < 15, vals[i]! = xv n x i) →
      (∀ i < 15, (chainRun x vals j)[i]! = xv n x i) ∧
      (∀ c, 1 ≤ c → c ≤ j →
        (chainRun x vals j)[14 + c]! = orUpTo (c + 1) (fun i => xv n x i)) ∧
      (chainRun x vals j).size = 15 + j := by
  intro j
  induction j with
  | zero =>
      intro _ vals hsize hvar
      refine ⟨hvar, ?_, ?_⟩
      · intro c hc1 hc2; omega
      · show vals.size = 15 + 0
        omega
  | succ k ih =>
      intro hk vals hsize hvar
      obtain ⟨ihvar, ihacc, ihsize⟩ := ih (by omega) vals hsize hvar
      rw [chainRun_succ]
      have hnew : (orChainGate k).value n x (chainRun x vals k)
          = orUpTo (k + 2) (fun i => xv n x i) := by
        cases k with
        | zero =>
            show (Gate.or2 0 1).value n x (chainRun x vals 0)
                = orUpTo 2 (fun i => xv n x i)
            rw [show (Gate.or2 0 1).value n x (chainRun x vals 0)
                = ((chainRun x vals 0)[0]! || (chainRun x vals 0)[1]!) from rfl,
              ihvar 0 (by omega), ihvar 1 (by omega)]
            rfl
        | succ k' =>
            show (Gate.or2 (14 + (k' + 1)) ((k' + 1) + 1)).value n x (chainRun x vals (k' + 1))
                = orUpTo ((k' + 1) + 2) (fun i => xv n x i)
            rw [show (Gate.or2 (14 + (k' + 1)) ((k' + 1) + 1)).value n x (chainRun x vals (k' + 1))
                = ((chainRun x vals (k' + 1))[14 + (k' + 1)]!
                    || (chainRun x vals (k' + 1))[(k' + 1) + 1]!) from rfl,
              ihacc (k' + 1) (by omega) (by omega), ihvar ((k' + 1) + 1) (by omega)]
            rfl
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        rw [getElem!_push_lt (by rw [ihsize]; omega)]
        exact ihvar i hi
      · intro c hc1 hc2
        by_cases hcl : c ≤ k
        · rw [getElem!_push_lt (by rw [ihsize]; omega)]
          exact ihacc c hc1 hcl
        · have hce : c = k + 1 := by omega
          rw [hce]
          rw [show 14 + (k + 1) = (chainRun x vals k).size from by rw [ihsize]; omega]
          rw [getElem!_eq_getElem (by rw [Array.size_push]; omega), Array.getElem_push_eq, hnew]
      · rw [Array.size_push, ihsize]
        omega

/-- `orUpTo` only looks at its first `k` bits. -/
theorem orUpTo_congr : ∀ (k : Nat), ∀ {b b' : Nat → Bool},
    (∀ i < k, b i = b' i) → orUpTo k b = orUpTo k b'
  | 0, _, _, _ => rfl
  | 1, b, b', h => h 0 (by omega)
  | k + 2, b, b', h => by
      show (orUpTo (k + 1) b || b (k + 1)) = (orUpTo (k + 1) b' || b' (k + 1))
      rw [orUpTo_congr (k + 1) (fun i hi => h i (by omega)), h (k + 1) (by omega)]

theorem xv_decodeRow {n i r : Nat} (hi : i < n) :
    xv n (decodeRow n r) i = r.testBit i := by
  unfold xv
  rw [dif_pos hi]
  rfl

/-! ## 9. The refutation of A2 (and of A2-tied)

Round-2 status: BOTH halves of the B3 pair are now unconditional — the lower
bound `not_mcsp_T16` (Section 7) and the upper bound `mcsp_T17` (Section 10,
with the row identity `w17_eval` proved symbolically).  The `_of_upper`
theorems below are kept as the reusable form parameterized by the upper half;
Section 10 instantiates them at `mcsp_T17` to give the unconditional
`a2_tied_fails`, `a2_untied_fails` and `A1A2_refute_pnp`. -/

/-- The forced invariance of `TiedOneTape`/`OneTapeAlgorithm` contradicts the
unconditional lower bound once the upper half of the pair is available. -/
theorem invariance_fails (hUp : MCSP 17 32 T17) :
    ¬ (MCSP 16 (sRat 1 4 16) T16 ↔ MCSP 17 (sRat 1 4 17) T17) := by
  intro h
  have hlow : ¬ MCSP 16 (sRat 1 4 16) T16 := by
    rw [sRat_1_4_16]; exact not_mcsp_T16
  have hhigh : MCSP 17 (sRat 1 4 17) T17 := by
    rw [sRat_1_4_17]; exact hUp
  exact hlow (h.mpr hhigh)

/-- **A2-tied fails for every streaming algorithm** at `s = sRat 1 4`, given
the upper half: no `TiedOneTape` at that threshold (with ANY step bound) can
simulate `M`, because the forced invariance it would impose is false. -/
theorem a2_tied_fails_of_upper (hUp : MCSP 17 32 T17)
    (M : StreamingAlgorithm (fun n => sRat 1 4 n)) :
    ¬ ∃ T : TiedOneTape (fun n => sRat 1 4 n),
        ∀ n Tarr, Tarr.size = 2 ^ n →
          T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n := by
  rintro ⟨A, _hsteps⟩
  exact invariance_fails hUp
    (forced_invariance_tied A (startConfig_congr T16_T17_agree) T16_size T17_size)

/-- **A2 (untied) fails for every streaming algorithm** at `s = sRat 1 4`,
given the upper half. -/
theorem a2_untied_fails_of_upper (hUp : MCSP 17 32 T17)
    (M : StreamingAlgorithm (fun n => sRat 1 4 n)) :
    ¬ ∃ A : OneTapeAlgorithm (fun n => sRat 1 4 n),
        ∀ n T, T.size = 2 ^ n →
          A.steps (2 ^ n) T ≤ 2 ^ n * M.updateTime n := by
  rintro ⟨A, _hsteps⟩
  exact invariance_fails hUp
    (forced_invariance_oneTape A (startConfig_congr T16_T17_agree) T16_size T17_size)

/-- **A1 + A2 are inconsistent, given the upper half of the B3 pair.**
Under `PEqualsNP`, A1 supplies a streaming algorithm `M` for `s = sRat 1 4`;
A2-tied supplies a `TiedOneTape` simulating it, which
`a2_tied_fails_of_upper` forbids.  The only axioms used are Paper 1's
`mcsp_streaming_under_PNP` (A1) and `streaming_to_one_tape_tied` (A2-tied). -/
theorem A1A2_refute_pnp_of_upper (hUp : MCSP 17 32 T17) (hPnp : PEqualsNP) : False := by
  obtain ⟨_c, _d, hA1⟩ := mcsp_streaming_under_PNP hPnp
  have htc : TimeConstructible (fun n => sRat 1 4 n) := sRat_timeConstructible 1 4
  have hge : ∀ n, n ≤ sRat 1 4 n := fun n => Nat.le_max_left _ _
  obtain ⟨M, _hUpd⟩ := hA1 (fun n => sRat 1 4 n) htc hge
  exact a2_tied_fails_of_upper hUp M
    (streaming_to_one_tape_tied (fun n => sRat 1 4 n) M)

#print axioms forced_invariance_tied
#print axioms forced_invariance_oneTape
#print axioms not_mcsp_T16
#print axioms invariance_fails
#print axioms a2_tied_fails_of_upper
#print axioms a2_untied_fails_of_upper
#print axioms A1A2_refute_pnp_of_upper
#print axioms startConfig_congr
#print axioms T16_T17_agree
#print axioms sRat_1_4_16
#print axioms sRat_1_4_17
#print axioms orChain_fold
#print axioms vGates_fold
#print axioms hasVar_of_computes

/-! ## 10. Round 2: closing the row identity for the 32-gate witness -/

/-- The left-associated shape of `w17`, for peeling gates from the right. -/
theorem w17_eq :
    w17 = (((vGates 15 ++ orChain 14) ++ [Gate.var 16]) ++ [Gate.not1 29])
      ++ [Gate.and2 28 30] := by
  rw [w17]
  simp [List.append_assoc]

theorem vRun_15_size {n : Nat} (x : Fin n → Bool) :
    (vRun x #[] 15).size = 15 := by
  rw [show (vRun x #[] 15).size = (#[] : Array Bool).size + (vGates 15).length from
    foldl_vstep_size x _ _]
  simp [vGates_length]

theorem vRun_15_var {n : Nat} (x : Fin n → Bool) :
    ∀ i < 15, (vRun x #[] 15)[i]! = xv n x i := by
  intro i hi
  have h := vGates_fold (n := n) x 15 (vals := #[]) i hi
  rwa [show (#[] : Array Bool).size + i = i from by simp] at h

theorem chainRun_14_size {n : Nat} (x : Fin n → Bool) (vals : Array Bool)
    (hsize : vals.size = 15) (hvar : ∀ i < 15, vals[i]! = xv n x i) :
    (chainRun x vals 14).size = 29 := by
  have h := (orChain_fold x 14 (by omega) vals hsize hvar).2.2
  omega

theorem chainRun_14_acc {n : Nat} (x : Fin n → Bool) (vals : Array Bool)
    (hsize : vals.size = 15) (hvar : ∀ i < 15, vals[i]! = xv n x i) :
    (chainRun x vals 14)[28]! = orUpTo 15 (fun i => xv n x i) := by
  have h := (orChain_fold x 14 (by omega) vals hsize hvar).2.1 14 (by omega) (by omega)
  rwa [show (14 + 14 : Nat) = 28 from rfl] at h

/-- The values of the first block `vGates 15 ++ orChain 14`, in fold form. -/
theorem w17_block (r : Nat) :
    (vGates 15 ++ orChain 14).values 17 (decodeRow 17 r)
      = chainRun (decodeRow 17 r) (vRun (decodeRow 17 r) #[] 15) 14 := by
  rw [List.values_eq_foldl, List.foldl_append]
  rfl

/-- Reading the freshly pushed cell of a `push` by its index equation. -/
theorem getElem!_push_self {C : Array Bool} {u : Bool} {k : Nat} (h : k = C.size) :
    (C.push u)[k]! = u := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos h]
  rfl

/-- Reading index `28` of the double push (below the base array's size). -/
theorem getElem!_push_push_28 {C : Array Bool} {u1 u2 : Bool} (hsize : C.size = 29) :
    ((C.push u1).push u2)[28]! = C[28]! := by
  rw [getElem!_push_lt (by rw [Array.size_push]; omega),
    getElem!_push_lt (by rw [hsize]; omega)]

/-- Reading index `30` of the double push (the newly pushed cell). -/
theorem getElem!_push_push_30 {C : Array Bool} {u1 u2 : Bool} (hsize : C.size = 29) :
    ((C.push u1).push u2)[30]! = u2 := by
  rw [show ((C.push u1).push u2)[30]! = ((C.push u1).push u2)[(C.push u1).size]! from by
      rw [show (30 : Nat) = (C.push u1).size from by rw [Array.size_push, hsize]]]
  exact getElem!_push_self rfl

/-- Peeling the last three gates off `w17`: given the state `C` after the
first 29 gates (its size and its accumulator at position 28), the circuit
outputs `orUpTo 15 (fun i => xv 17 x i) && !xv 17 x 16`. -/
theorem w17_peel (x : Fin 17 → Bool) (C : Array Bool)
    (hC : (vGates 15 ++ orChain 14).values 17 x = C)
    (hsize : C.size = 29)
    (hacc : C[28]! = orUpTo 15 (fun i => xv 17 x i)) :
    evalCircuit 17 w17 x = (orUpTo 15 (fun i => xv 17 x i) && !xv 17 x 16) := by
  rw [w17_eq]
  rw [show evalCircuit 17 ((((vGates 15 ++ orChain 14) ++ [Gate.var 16]) ++ [Gate.not1 29])
        ++ [Gate.and2 28 30]) x
      = (Gate.and2 28 30).value 17 x
          ((((vGates 15 ++ orChain 14) ++ [Gate.var 16]) ++ [Gate.not1 29]).values 17 x) from
    evalCircuit_concat_singleton x _ _]
  rw [values_concat_singleton, values_concat_singleton]
  rw [hC]
  rw [show (Gate.var 16).value 17 x C = xv 17 x 16 from Gate.value_var 17 x 16 C]
  rw [show (Gate.not1 29).value 17 x (C.push (xv 17 x 16)) = !xv 17 x 16 from by
    show (!((C.push (xv 17 x 16))[29]!)) = !xv 17 x 16
    rw [getElem!_push_self (k := 29) (show (29 : Nat) = C.size from by rw [hsize])]]
  show (Gate.and2 28 30).value 17 x ((C.push (xv 17 x 16)).push (!xv 17 x 16))
      = (orUpTo 15 (fun i => xv 17 x i) && !xv 17 x 16)
  rw [show (Gate.and2 28 30).value 17 x ((C.push (xv 17 x 16)).push (!xv 17 x 16))
      = (((C.push (xv 17 x 16)).push (!xv 17 x 16))[28]!
          && ((C.push (xv 17 x 16)).push (!xv 17 x 16))[30]!) from rfl]
  rw [getElem!_push_push_28 hsize, getElem!_push_push_30 hsize, hacc]

/-- **Row agreement** for the 32-gate witness (unconditional, symbolic in `r`). -/
theorem w17_eval (r : Nat) :
    evalCircuit 17 w17 (decodeRow 17 r) = (orBits r && !r.testBit 16) := by
  have h := w17_peel (decodeRow 17 r)
    (chainRun (decodeRow 17 r) (vRun (decodeRow 17 r) #[] 15) 14)
    (w17_block r)
    (chainRun_14_size (decodeRow 17 r) _ (vRun_15_size _) (vRun_15_var _))
    (chainRun_14_acc (decodeRow 17 r) _ (vRun_15_size _) (vRun_15_var _))
  rw [h]
  rw [orUpTo_congr 15 (fun i _ => xv_decodeRow (n := 17) (by omega)),
    xv_decodeRow (n := 17) (i := 16) (r := r) (by omega)]
  rfl

/-- **THE UPPER BOUND (unconditional)**: the explicit 32-gate witness computes
the 17-variable zero-extension table `T17`. -/
theorem mcsp_T17 : MCSP 17 32 T17 := by
  refine ⟨T17_size, w17, ?_, w17_wf, ?_⟩
  · simp [w17_length]
  · intro r hr
    rw [w17_eval r, T17_getElem! r hr]

/-- **A2-tied fails for every streaming algorithm**, unconditionally. -/
theorem a2_tied_fails (M : StreamingAlgorithm (fun n => sRat 1 4 n)) :
    ¬ ∃ T : TiedOneTape (fun n => sRat 1 4 n),
        ∀ n Tarr, Tarr.size = 2 ^ n →
          T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n :=
  a2_tied_fails_of_upper mcsp_T17 M

/-- **A2 (untied) fails for every streaming algorithm**, unconditionally. -/
theorem a2_untied_fails (M : StreamingAlgorithm (fun n => sRat 1 4 n)) :
    ¬ ∃ A : OneTapeAlgorithm (fun n => sRat 1 4 n),
        ∀ n T, T.size = 2 ^ n →
          A.steps (2 ^ n) T ≤ 2 ^ n * M.updateTime n :=
  a2_untied_fails_of_upper mcsp_T17 M

/-- **A1 + A2 are inconsistent** (unconditional).  Under `PEqualsNP`, A1 gives a
streaming algorithm `M` at `s = sRat 1 4`; A2-tied gives a `TiedOneTape`
simulating it; `a2_tied_fails` forbids that.  The only axioms used are Paper 1's
`mcsp_streaming_under_PNP` (A1) and `streaming_to_one_tape_tied` (A2-tied). -/
theorem A1A2_refute_pnp (hPnp : PEqualsNP) : False :=
  A1A2_refute_pnp_of_upper mcsp_T17 hPnp

/-- **The B3 violation, in one statement**: the lower half is FALSE and the
upper half is TRUE, so `MCSP` at `s = sRat 1 4` is not invariant under the
zero-extension that `startConfig` cannot see. -/
theorem B3_pair : ¬ MCSP 16 16 T16 ∧ MCSP 17 32 T17 :=
  ⟨not_mcsp_T16, mcsp_T17⟩

/-- The forced invariance is refuted, unconditionally. -/
theorem invariance_fails_uncond :
    ¬ (MCSP 16 (sRat 1 4 16) T16 ↔ MCSP 17 (sRat 1 4 17) T17) :=
  invariance_fails mcsp_T17

/-- Non-vacuity: the upper table is not all-false (row `1` is `true`). -/
theorem T17_row_one : T17[1]! = true := by
  rw [T17_getElem! 1 (by decide)]
  decide

/-- Non-vacuity: the witness circuit actually evaluates to `true` on a row
where the table is `true`. -/
theorem w17_row_one : evalCircuit 17 w17 (decodeRow 17 1) = true := by
  rw [w17_eval 1]
  decide

/-- Non-vacuity of the lower-side table: `T16` is not all-false either. -/
theorem T16_row_one : T16[1]! = true := by
  rw [T16_getElem! 1 (by decide)]
  decide

#print axioms B3_pair
#print axioms invariance_fails_uncond
#print axioms T17_row_one
#print axioms w17_row_one
#print axioms T16_row_one

#print axioms w17_block
#print axioms w17_peel
#print axioms w17_eval
#print axioms mcsp_T17
#print axioms a2_tied_fails
#print axioms a2_untied_fails
#print axioms A1A2_refute_pnp

/-- `T17` is literally the zero-extension `T16 ++ false^(2^16)`. -/
theorem T17_eq_T16_append :
    T17 = T16 ++ Array.replicate (2 ^ 16) false := by
  apply Array.ext_getElem?
  intro i
  rw [T17_getElem?, Array.getElem?_append]
  by_cases h : i < 2 ^ 16
  · rw [if_pos (show i < T16.size from by rw [T16_size]; exact h), T16_getElem?, if_pos h,
      show Nat.testBit i 16 = false from Nat.testBit_lt_two_pow h,
      if_pos (show i < 2 ^ 17 by omega)]
    cases orBits i <;> rfl
  · rw [if_neg (show ¬ i < T16.size from by rw [T16_size]; omega)]
    rw [T16_size] at *
    rw [Array.getElem?_replicate]
    by_cases h2 : i < 2 ^ 17
    · rw [if_pos h2, if_pos (show i - 2 ^ 16 < 2 ^ 16 by omega),
        show Nat.testBit i 16 = true from
          Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)]
      cases orBits i <;> rfl
    · rw [if_neg h2, if_neg (show ¬ i - 2 ^ 16 < 2 ^ 16 by omega)]

#print axioms T17_eq_T16_append

end Attack1