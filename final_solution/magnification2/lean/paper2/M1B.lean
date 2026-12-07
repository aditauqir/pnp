/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Paper 2 — M1 simulation (Round 2: the {1,2}-halt machine)

Paper 1's `OTM.haltAbsorb` absorbs EVERY control `c ≥ 1`, so during a run the
control is pinned to `0` and the machine is a one-state scanner (M1's
`run_determined_by_ctrl0`).  The streaming state therefore cannot live in the
control.  This file builds `OTM2`, the minimal repair: the same machine but
`haltAbsorb` only for the halt set `{1, 2}`, so a running control `≥ 3` may
carry the packed streaming state.  On top of it we prove the general
bounded-state tied simulation.

Imports Paper 1 unchanged; never edits the vault.
-/

import paper1.magnification
import paper2.M1

namespace Sim2

-- ---------------------------------------------------------------------------
-- 1. OTM2: Paper 1's machine with halt set {1, 2}
-- ---------------------------------------------------------------------------

/-- Same shape as Paper 1's `OTM`, but `haltAbsorb` is required only on the
    halt set `{1, 2}`.  Controls `≥ 3` are free to move, which is exactly what
    lets the control carry the streaming state. -/
structure OTM2 where
  states : Nat
  delta : Nat → Bool → Nat × Nat × Bool
  work : Nat
  statesPos : 0 < states
  ctrlOk : ∀ c bit, c < states → (delta c bit).1 < states
  haltAbsorb : ∀ c bit, (c = 1 ∨ c = 2) → c < states → (delta c bit).1 = c

/-- The halt set. -/
def IsHalt (c : Nat) : Prop := c = 1 ∨ c = 2

theorem isHalt_iff (c : Nat) : IsHalt c ↔ c = 1 ∨ c = 2 := Iff.rfl

/-- One primitive step (identical to `OTM.tick`). -/
def OTM2.tick (m : OTM2) (c : OTMConfig) : OTMConfig :=
  let st := m.delta c.ctrl (c.tape c.head)
  { ctrl := st.1
  , head := match st.2.1 with
      | 0 => c.head - 1
      | 1 => c.head + 1
      | _ => c.head
  , tape := fun i => if i = c.head then st.2.2 else c.tape i }

/-- The configuration after `k` steps. -/
def OTM2.runK (m : OTM2) (c : OTMConfig) : Nat → OTMConfig
  | 0 => c
  | k + 1 => OTM2.runK m (OTM2.tick m c) k

/-- The tie relation for `OTM2`: run for `j ≤ k` steps, all earlier controls
    outside the halt set, and the halt control at `j` reads the answer. -/
def OTM2.RunsIn (m : OTM2) (c : OTMConfig) (k : Nat) (b : Bool) : Prop :=
  ∃ j ≤ k, (∀ j' < j, ¬ IsHalt (OTM2.runK m c j').ctrl) ∧
    IsHalt (OTM2.runK m c j).ctrl ∧
    ((b = true) ↔ (OTM2.runK m c j).ctrl = 1)

/-- Every control along an `OTM2` run stays `< states`. -/
theorem OTM2.runK_ctrl_lt (m : OTM2) : ∀ (c : OTMConfig), c.ctrl < m.states →
    ∀ k, (OTM2.runK m c k).ctrl < m.states := by
  intro c hc k
  induction k generalizing c with
  | zero => exact hc
  | succ j ih =>
    exact ih (OTM2.tick m c) (m.ctrlOk c.ctrl (c.tape c.head) hc)

/-- A halt control is absorbing. -/
theorem OTM2.tick_ctrl_halt (m : OTM2) (c : OTMConfig)
    (h1 : IsHalt c.ctrl) (h2 : c.ctrl < m.states) :
    (OTM2.tick m c).ctrl = c.ctrl :=
  m.haltAbsorb c.ctrl (c.tape c.head) h1 h2

/-- Composition of runs. -/
theorem OTM2.runK_add (m : OTM2) (c : OTMConfig) (a b : Nat) :
    OTM2.runK m c (a + b) = OTM2.runK m (OTM2.runK m c a) b := by
  induction a generalizing c with
  | zero => simp [OTM2.runK]
  | succ i ih =>
    have e : i.succ + b = (i + b).succ := by omega
    rw [e]
    have u1 : OTM2.runK m c (i + b).succ = OTM2.runK m (OTM2.tick m c) (i + b) := rfl
    have u2 : OTM2.runK m c i.succ = OTM2.runK m (OTM2.tick m c) i := rfl
    rw [u1, u2]
    exact ih (OTM2.tick m c)

/-- After a halt the control is frozen. -/
theorem OTM2.runK_ctrl_halt_eq (m : OTM2) (c : OTMConfig) (j : Nat)
    (h1 : IsHalt (OTM2.runK m c j).ctrl)
    (h2 : (OTM2.runK m c j).ctrl < m.states) :
    ∀ d, (OTM2.runK m c (j + d)).ctrl = (OTM2.runK m c j).ctrl := by
  intro d
  induction d with
  | zero => rfl
  | succ i ih =>
    have e : j + i.succ = (j + i) + 1 := by omega
    rw [e, OTM2.runK_add]
    have u : OTM2.runK m (OTM2.runK m c (j + i)) 1 =
        OTM2.tick m (OTM2.runK m c (j + i)) := rfl
    rw [u, OTM2.tick_ctrl_halt]
    · exact ih
    · rw [ih]; exact h1
    · rw [ih]; exact h2

-- ---------------------------------------------------------------------------
-- 2. OTM2 is strictly stronger on the control
-- ---------------------------------------------------------------------------

/-- A concrete `OTM2` whose control moves `3 → 4` while running. -/
def strictOTM2 : OTM2 where
  states := 6
  delta := fun c b => if c = 3 then (4, 1, b) else (c, 2, b)
  work := 1
  statesPos := by omega
  ctrlOk := by
    intro c bit hc
    by_cases h : c = 3
    · subst h; simp
    · simp [h]; omega
  haltAbsorb := by
    intro c bit h hc
    have hne : c ≠ 3 := by rintro rfl; exact absurd h (by omega)
    simp [hne]

theorem strictOTM2_ctrl_changes :
    (OTM2.runK strictOTM2 { ctrl := 3, head := 0, tape := fun _ => false } 1).ctrl = 4 := by
  show (OTM2.tick strictOTM2 { ctrl := 3, head := 0, tape := fun _ => false }).ctrl = 4
  simp [OTM2.tick, strictOTM2]

/-- The contrast: in Paper 1's `OTM` a control `≥ 1` is already absorbed, so
    `3 → 4` is impossible.  (Immediate from `OTM.haltAbsorb`.) -/
theorem OTM_ctrl_absorb (m : OTM) (c : OTMConfig) (h1 : 1 ≤ c.ctrl)
    (h2 : c.ctrl < m.states) : (OTM.tick m c).ctrl = c.ctrl :=
  OTM.tick_ctrl_absorb m c h1 h2

-- ---------------------------------------------------------------------------
-- 3. The doubled-input initialization
-- ---------------------------------------------------------------------------

/-- Packed control: `enc S ph st pm = 3 + (S*ph + st)*2 + pm`.  Values `1,2`
    are the halt controls, so every `enc` is a running control (`≥ 3`). -/
def enc (S ph st : Nat) (pm : Bool) : Nat :=
  3 + (S * ph + st) * 2 + (if pm then 1 else 0)

theorem enc_ge_three (S ph st : Nat) (pm : Bool) : 3 ≤ enc S ph st pm := by
  unfold enc
  have h : (0 : Nat) ≤ (S * ph + st) * 2 + (if pm then 1 else 0) := Nat.zero_le _
  omega

/-- The doubled truth table: cell `2i` and `2i+1` both hold `T[i]`, then the
    delimiter `(true, false)`, then blanks.  Doubling makes the end of the table
    detectable with one bit of state: aligned pairs are `(b,b)`, the delimiter is
    `(true,false)`, which never occurs at an even offset. -/
def dblTape (T : Array Bool) : Nat → Bool :=
  fun k => if k < 2 * T.size then T[k / 2]!
           else if k = 2 * T.size then true
           else if k = 2 * T.size + 1 then false
           else false

theorem dblTape_even (T : Array Bool) (i : Nat) (hi : i < T.size) :
    dblTape T (2 * i) = T[i]! := by
  unfold dblTape
  rw [if_pos (by omega)]
  rw [Nat.mul_div_cancel_left i (by omega)]

theorem dblTape_odd (T : Array Bool) (i : Nat) (hi : i < T.size) :
    dblTape T (2 * i + 1) = T[i]! := by
  unfold dblTape
  rw [if_pos (by omega)]
  have h : (2 * i + 1) / 2 = i := by omega
  rw [h]

theorem dblTape_delim1 (T : Array Bool) : dblTape T (2 * T.size) = true := by
  unfold dblTape
  rw [if_neg (by omega)]
  rw [if_pos rfl]

theorem dblTape_delim2 (T : Array Bool) : dblTape T (2 * T.size + 1) = false := by
  unfold dblTape
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

/-- Delimited start carrying `st0` in the control (phase 0, pair-memory off). -/
def simInit (S st0 : Nat) (T : Array Bool) : OTMConfig :=
  { ctrl := enc S 0 st0 false, head := 0, tape := dblTape T }

-- ---------------------------------------------------------------------------
-- 4. Decoding the packed control
-- ---------------------------------------------------------------------------

def decP (c : Nat) : Nat := (c - 3) % 2
def decR (c : Nat) : Nat := (c - 3) / 2
def decPh (S c : Nat) : Nat := decR c / S
def decSt (S c : Nat) : Nat := decR c % S

theorem enc_sub (S ph st : Nat) (pm : Bool) :
    enc S ph st pm - 3 = (S * ph + st) * 2 + (if pm then 1 else 0) := by
  unfold enc; omega

theorem enc_mod_two (S ph st : Nat) (pm : Bool) :
    ((S * ph + st) * 2 + (if pm then 1 else 0)) % 2 = (if pm then 1 else 0) := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  cases pm <;> simp

theorem enc_div_two (S ph st : Nat) (pm : Bool) :
    ((S * ph + st) * 2 + (if pm then 1 else 0)) / 2 = S * ph + st := by
  rw [Nat.add_comm, Nat.mul_comm (S * ph + st) 2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
  have h : (if pm then 1 else 0) / 2 = 0 := by cases pm <;> simp
  rw [h, Nat.zero_add]

theorem decP_enc (S ph st : Nat) (pm : Bool) :
    decP (enc S ph st pm) = (if pm then 1 else 0) := by
  unfold decP; rw [enc_sub]; exact enc_mod_two ..

theorem decR_enc (S ph st : Nat) (pm : Bool) :
    decR (enc S ph st pm) = S * ph + st := by
  unfold decR; rw [enc_sub]; exact enc_div_two ..

theorem decPh_enc (S ph st : Nat) (pm : Bool) (hS : 0 < S) (hst : st < S) :
    decPh S (enc S ph st pm) = ph := by
  unfold decPh; rw [decR_enc, Nat.add_comm, Nat.add_mul_div_left _ _ hS,
    Nat.div_eq_of_lt hst, Nat.zero_add]

theorem decSt_enc (S ph st : Nat) (pm : Bool) (hst : st < S) :
    decSt S (enc S ph st pm) = st := by
  unfold decSt
  rw [decR_enc, Nat.add_comm, Nat.mul_comm S ph, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hst]

-- ---------------------------------------------------------------------------
-- 5. The simulating machine
-- ---------------------------------------------------------------------------

/-- Transition of the simulation, a closure capturing `M`.  Phases:
    `0` = first cell of a doubled pair, `1` = second cell.  Reading `(true,false)`
    at a pair boundary is the delimiter and halts with `M.finish st`. -/
def simDelta (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) :
    Nat → Bool → Nat × Nat × Bool :=
  fun c b =>
    if c = 1 ∨ c = 2 then (c, 2, b)
    else if decPh S c = 0 then (enc S 1 (decSt S c) b, 1, b)
    else if decP c = 1 ∧ b = false then
      (if M.finish (decSt S c) then 1 else 2, 2, b)
    else (enc S 0 ((M.step (decSt S c) (decide (decP c = 1))) % S) false, 1, b)

/-- The simulating OTM2: `states = 4*S + 3` covers every packed control. -/
def simOTM (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S) : OTM2 where
  states := 4 * S + 3
  delta := simDelta s M S
  work := 1
  statesPos := by omega
  ctrlOk := by
    intro c bit hc
    unfold simDelta
    by_cases h1 : c = 1 ∨ c = 2
    · rw [if_pos h1]; omega
    · rw [if_neg h1]
      by_cases h2 : decPh S c = 0
      · rw [if_pos h2]
        unfold enc
        have hst : decSt S c < S := by unfold decSt; exact Nat.mod_lt _ hS
        have hb : (if bit then 1 else 0) ≤ 1 := by cases bit <;> simp
        omega
      · rw [if_neg h2]
        by_cases h3 : decP c = 1 ∧ bit = false
        · rw [if_pos h3]
          split <;> omega
        · rw [if_neg h3]
          unfold enc
          have hst : (M.step (decSt S c) (decide (decP c = 1))) % S < S := Nat.mod_lt _ hS
          simp only [Bool.false_eq_true, if_false]
          omega
  haltAbsorb := by
    intro c bit h hc
    unfold simDelta
    rw [if_pos h]

-- ---------------------------------------------------------------------------
-- 6. Transition lemmas on reachable packed controls
-- ---------------------------------------------------------------------------

theorem simDelta_enc0 (s : Nat → Nat) (M : StreamingAlgorithm s) (S st : Nat)
    (hS : 0 < S) (hst : st < S) (b : Bool) :
    simDelta s M S (enc S 0 st false) b = (enc S 1 st b, 1, b) := by
  unfold simDelta
  have hne : ¬ (enc S 0 st false = 1 ∨ enc S 0 st false = 2) := by unfold enc; omega
  rw [if_neg hne, decPh_enc S 0 st false hS hst, decSt_enc S 0 st false hst]
  simp

theorem simDelta_enc1_same (s : Nat → Nat) (M : StreamingAlgorithm s) (S st : Nat)
    (hS : 0 < S) (hst : st < S) (b : Bool) :
    simDelta s M S (enc S 1 st b) b
      = (enc S 0 ((M.step st b) % S) false, 1, b) := by
  unfold simDelta
  have hne : ¬ (enc S 1 st b = 1 ∨ enc S 1 st b = 2) := by unfold enc; omega
  rw [if_neg hne, decPh_enc S 1 st b hS hst]
  have hp : decP (enc S 1 st b) = (if b then 1 else 0) := decP_enc ..
  have hs : decSt S (enc S 1 st b) = st := decSt_enc S 1 st b hst
  rw [hp, hs]
  have hnot : ¬ ((if b then 1 else 0) = 1 ∧ b = false) := by
    cases b <;> simp
  rw [if_neg hnot]
  have hd : decide ((if b then 1 else 0) = 1) = b := by cases b <;> rfl
  rw [hd]
  simp

theorem simDelta_enc1_delim (s : Nat → Nat) (M : StreamingAlgorithm s) (S st : Nat)
    (hS : 0 < S) (hst : st < S) :
    simDelta s M S (enc S 1 st true) false
      = (if M.finish st then 1 else 2, 2, false) := by
  unfold simDelta
  have hne : ¬ (enc S 1 st true = 1 ∨ enc S 1 st true = 2) := by unfold enc; omega
  rw [if_neg hne, decPh_enc S 1 st true hS hst]
  have hp : decP (enc S 1 st true) = 1 := by rw [decP_enc]; rfl
  have hs : decSt S (enc S 1 st true) = st := decSt_enc S 1 st true hst
  rw [hp, hs]
  simp

-- ---------------------------------------------------------------------------
-- 7. The prefix fold and its bridge to Paper 1's `Array.foldl`
-- ---------------------------------------------------------------------------

/-- Fold of the first `i` bits, by recursion on `i` (avoids `Array.take` API). -/
def preFold {β : Type} (f : β → Bool → β) (init : β) (T : Array Bool) : Nat → β
  | 0 => init
  | i + 1 => f (preFold f init T i) T[i]!

/-- At `i = T.size` the recursive prefix fold is Paper 1's `Array.foldl`. -/
theorem preFold_size {β : Type} (f : β → Bool → β) (init : β) (T : Array Bool) :
    preFold f init T T.size = T.foldl f init := by
  have h := Array.foldl_induction (as := T)
    (motive := fun i b => b = preFold f init T i) (init := init) rfl
    (fun i b hb => by
      show f b T[i] = preFold f init T (↑i + 1)
      rw [hb]
      simp only [preFold]
      exact congrArg _ (getElem!_pos T ↑i i.isLt).symm)
  exact h.symm

theorem getElem?_take (T : Array Bool) (i k : Nat) :
    (T.take i)[k]? = if k < min i T.size then T[k]? else none := by
  rw [Array.take_eq_extract, Array.getElem?_extract, Nat.sub_zero]
  split
  · simp
  · rfl

theorem take_push (T : Array Bool) (i : Nat) (hi : i < T.size) :
    (T.take i).push T[i] = T.take (i + 1) := by
  apply Array.ext_getElem?
  intro k
  rw [Array.getElem?_push, getElem?_take, getElem?_take]
  have hsize : (T.take i).size = i := by
    rw [Array.take_eq_extract, Array.size_extract]; omega
  rw [hsize]
  have hmin : min i T.size = i := by omega
  have hmin2 : min (i + 1) T.size = i + 1 := by omega
  rw [hmin, hmin2]
  by_cases hk : k < i
  · rw [if_neg (by omega : ¬ k = i), if_pos hk, if_pos (by omega : k < i + 1)]
  · by_cases hki : k = i
    · rw [hki, if_pos rfl, if_pos (by omega : i < i + 1),
        Array.getElem?_eq_getElem hi]
    · rw [if_neg hki, if_neg hk, if_neg (by omega : ¬ k < i + 1)]

theorem foldl_take_succ {β : Type} (f : β → Bool → β) (init : β) (T : Array Bool)
    (i : Nat) (hi : i < T.size) :
    (T.take (i + 1)).foldl f init = f ((T.take i).foldl f init) T[i]! := by
  rw [← take_push T i hi, Array.foldl_push, getElem!_pos T i hi]

/-- The recursive prefix fold agrees with `Array.take`-then-`foldl`. -/
theorem preFold_eq_take {β : Type} (f : β → Bool → β) (init : β) (T : Array Bool) :
    ∀ i, i ≤ T.size → preFold f init T i = (T.take i).foldl f init := by
  intro i hi
  induction i with
  | zero =>
    show preFold f init T 0 = (T.take 0).foldl f init
    have h0 : T.take 0 = #[] := by
      apply Array.ext_getElem?
      intro k
      rw [getElem?_take]
      simp
    rw [h0]
    rfl
  | succ j ih =>
    rw [foldl_take_succ f init T j (by omega), ← ih (by omega)]
    rfl

/-- Under `hK` the prefix fold stays below `S = 2^K` (this is `stateOk`). -/
theorem preFold_lt (s : Nat → Nat) (M : StreamingAlgorithm s)
    (K : Nat) (hK : ∀ n, M.stateBits n ≤ K)
    (n : Nat) (T : Array Bool) (hT : T.size = 2 ^ n) (i : Nat) (hi : i ≤ T.size) :
    preFold M.step M.init T i < 2 ^ K := by
  rw [preFold_eq_take _ _ _ i hi]
  have h1 := M.stateOk n T hT i hi
  have h2 : 2 ^ M.stateBits n ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (hK n)
  omega

-- ---------------------------------------------------------------------------
-- 8. One-tick computations
-- ---------------------------------------------------------------------------

def headOf (mv h : Nat) : Nat := match mv with | 0 => h - 1 | 1 => h + 1 | _ => h

theorem OTM2.tick_spec (m : OTM2) (c : OTMConfig) (nc mv : Nat) (wr : Bool)
    (h : m.delta c.ctrl (c.tape c.head) = (nc, mv, wr)) :
    OTM2.tick m c = OTMConfig.mk nc (headOf mv c.head)
      (fun i => if i = c.head then wr else c.tape i) := by
  unfold OTM2.tick
  rw [h]
  rfl

theorem tape_update_eq (t : Nat → Bool) (p : Nat) (v : Bool) (h : t p = v) :
    (fun i => if i = p then v else t i) = t := by
  funext i
  by_cases hi : i = p
  · subst hi; rw [if_pos rfl, h]
  · rw [if_neg hi]

/-- First cell of a pair. -/
theorem tick1 (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (q st : Nat) (hst : st < S) :
    OTM2.tick (simOTM s M S hS)
        { ctrl := enc S 0 st false, head := 2 * q, tape := dblTape T }
      = { ctrl := enc S 1 st ((dblTape T) (2 * q)), head := 2 * q + 1, tape := dblTape T } := by
  have hd : (simOTM s M S hS).delta (enc S 0 st false) ((dblTape T) (2 * q))
      = (enc S 1 st ((dblTape T) (2 * q)), 1, (dblTape T) (2 * q)) :=
    simDelta_enc0 s M S st hS hst _
  rw [OTM2.tick_spec _ _ _ 1 _ hd]
  rw [tape_update_eq (dblTape T) (2 * q) ((dblTape T) (2 * q)) rfl]
  rfl

/-- Second cell of a pair inside the table (reads the same bit again). -/
theorem tick2 (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (q st : Nat) (hq : q < T.size) (hst : st < S)
    (hnext : M.step st T[q]! < S) :
    OTM2.tick (simOTM s M S hS)
        { ctrl := enc S 1 st T[q]!, head := 2 * q + 1, tape := dblTape T }
      = { ctrl := enc S 0 (M.step st T[q]!) false, head := 2 * (q + 1), tape := dblTape T } := by
  have hread : (dblTape T) (2 * q + 1) = T[q]! := dblTape_odd T q hq
  have hd : (simOTM s M S hS).delta (enc S 1 st T[q]!) ((dblTape T) (2 * q + 1))
      = (enc S 0 ((M.step st T[q]!) % S) false, 1, T[q]!) := by
    rw [hread]; exact simDelta_enc1_same s M S st hS hst T[q]!
  rw [OTM2.tick_spec _ _ _ 1 _ hd]
  rw [tape_update_eq (dblTape T) (2 * q + 1) T[q]! hread]
  rw [Nat.mod_eq_of_lt hnext]
  rfl

/-- First delimiter cell. -/
theorem tick1_delim (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (st : Nat) (hst : st < S) :
    OTM2.tick (simOTM s M S hS)
        { ctrl := enc S 0 st false, head := 2 * T.size, tape := dblTape T }
      = { ctrl := enc S 1 st true, head := 2 * T.size + 1, tape := dblTape T } := by
  have hd : (simOTM s M S hS).delta (enc S 0 st false) ((dblTape T) (2 * T.size))
      = (enc S 1 st true, 1, true) := by
    rw [dblTape_delim1]; exact simDelta_enc0 s M S st hS hst true
  rw [OTM2.tick_spec _ _ _ 1 _ hd]
  rw [tape_update_eq (dblTape T) (2 * T.size) true (dblTape_delim1 T)]
  rfl

/-- Second delimiter cell: read `(true, false)` and halt with `M.finish st`. -/
theorem tick2_delim (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (st : Nat) (hst : st < S) :
    OTM2.tick (simOTM s M S hS)
        { ctrl := enc S 1 st true, head := 2 * T.size + 1, tape := dblTape T }
      = { ctrl := (if M.finish st then 1 else 2), head := 2 * T.size + 1, tape := dblTape T } := by
  have hread : (dblTape T) (2 * T.size + 1) = false := dblTape_delim2 T
  have hd : (simOTM s M S hS).delta (enc S 1 st true) ((dblTape T) (2 * T.size + 1))
      = (if M.finish st then 1 else 2, 2, false) := by
    rw [hread]; exact simDelta_enc1_delim s M S st hS hst
  rw [OTM2.tick_spec _ _ _ 2 _ hd]
  rw [tape_update_eq (dblTape T) (2 * T.size + 1) false hread]
  rfl

-- ---------------------------------------------------------------------------
-- 9. The run invariant
-- ---------------------------------------------------------------------------

/-- After `2q` ticks the machine has read `q` doubled bits: control is
    `enc 0 (preFold q) false`, head `2q`, tape untouched. -/
theorem runEven (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (hbound : ∀ i ≤ T.size, preFold M.step M.init T i < S) :
    ∀ q ≤ T.size, OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * q)
      = { ctrl := enc S 0 (preFold M.step M.init T q) false, head := 2 * q, tape := dblTape T } := by
  intro q hq
  induction q with
  | zero =>
    show simInit S M.init T = { ctrl := enc S 0 (preFold M.step M.init T 0) false, head := 0, tape := dblTape T }
    rfl
  | succ j ih =>
    have hprev : OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * j)
        = { ctrl := enc S 0 (preFold M.step M.init T j) false, head := 2 * j, tape := dblTape T } :=
      ih (by omega)
    have hstep : OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * (j + 1))
        = OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * j + 2) := by
      rw [show 2 * (j + 1) = 2 * j + 2 from by omega]
    rw [hstep, OTM2.runK_add, hprev]
    have hst : preFold M.step M.init T j < S := hbound j (by omega)
    have hnext : M.step (preFold M.step M.init T j) T[j]! < S := hbound (j + 1) (by omega)
    have hpf : preFold M.step M.init T (j + 1) = M.step (preFold M.step M.init T j) T[j]! := by
      simp only [preFold]
    rw [hpf]
    have e : OTM2.runK (simOTM s M S hS)
        { ctrl := enc S 0 (preFold M.step M.init T j) false, head := 2 * j, tape := dblTape T } 2
        = OTM2.tick (simOTM s M S hS) (OTM2.tick (simOTM s M S hS)
          { ctrl := enc S 0 (preFold M.step M.init T j) false, head := 2 * j, tape := dblTape T }) := rfl
    rw [e, tick1 s M S hS T j _ hst,
      show (dblTape T) (2 * j) = T[j]! from dblTape_even T j (by omega)]
    rw [tick2 s M S hS T j _ (by omega) hst hnext]

/-- After `2q+1` ticks (having read the first cell of pair `q`). -/
theorem runOdd (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (hbound : ∀ i ≤ T.size, preFold M.step M.init T i < S) :
    ∀ q ≤ T.size, OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * q + 1)
      = { ctrl := enc S 1 (preFold M.step M.init T q) ((dblTape T) (2 * q)), head := 2 * q + 1, tape := dblTape T } := by
  intro q hq
  have he := runEven s M S hS T hbound q hq
  have hst : preFold M.step M.init T q < S := hbound q hq
  rw [OTM2.runK_add, he]
  show OTM2.tick (simOTM s M S hS) _ = _
  exact tick1 s M S hS T q _ hst

/-- After `2N + 2` ticks the machine halts with `M.finish (T.foldl M.step M.init)`. -/
theorem runHalt (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (hbound : ∀ i ≤ T.size, preFold M.step M.init T i < S) :
    OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * T.size + 2)
      = { ctrl := (if M.finish (T.foldl M.step M.init) then 1 else 2)
        , head := 2 * T.size + 1, tape := dblTape T } := by
  have he := runEven s M S hS T hbound T.size (Nat.le_refl _)
  have hst : preFold M.step M.init T T.size < S := hbound _ (Nat.le_refl _)
  have hstep : OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * T.size + 2)
      = OTM2.runK (simOTM s M S hS) (simInit S M.init T) (2 * T.size + (1 + 1)) := by
    rw [show 2 * T.size + 2 = 2 * T.size + (1 + 1) from by omega]
  rw [hstep, OTM2.runK_add, he]
  rw [OTM2.runK_add]
  show OTM2.tick (simOTM s M S hS) (OTM2.tick (simOTM s M S hS)
    { ctrl := enc S 0 (preFold M.step M.init T T.size) false, head := 2 * T.size, tape := dblTape T }) = _
  rw [tick1_delim s M S hS T _ hst, tick2_delim s M S hS T _ hst, preFold_size]

/-- Every control before the halt is a packed control, hence `≥ 3` (not a halt). -/
theorem ctrl_ge_before (s : Nat → Nat) (M : StreamingAlgorithm s) (S : Nat) (hS : 0 < S)
    (T : Array Bool) (hbound : ∀ i ≤ T.size, preFold M.step M.init T i < S) :
    ∀ j ≤ 2 * T.size + 1, 3 ≤ (OTM2.runK (simOTM s M S hS) (simInit S M.init T) j).ctrl := by
  intro j hj
  have hdec : 2 * (j / 2) + j % 2 = j := Nat.div_add_mod j 2
  have hlt : j % 2 < 2 := Nat.mod_lt _ (by omega)
  rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h0 | h1
  · have hj' : j = 2 * (j / 2) := by omega
    rw [hj', runEven s M S hS T hbound (j / 2) (by omega)]
    exact enc_ge_three _ _ _ _
  · have hj' : j = 2 * (j / 2) + 1 := by omega
    rw [hj', runOdd s M S hS T hbound (j / 2) (by omega)]
    exact enc_ge_three _ _ _ _

-- ---------------------------------------------------------------------------
-- 10. The tied structure over OTM2 and the general theorem
-- ---------------------------------------------------------------------------

/-- The `OTM2` analogue of M1's `TiedOneTapeSim`: same `RunsIn`-style tie, but
    over the `{1,2}`-halt machine with the doubled delimited start. -/
structure TiedOneTapeSim2 (s : Nat → Nat) where
  m : OTM2
  init : (n : Nat) → Array Bool → OTMConfig
  steps : (N : Nat) → Array Bool → Nat
  ties : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n →
    ∃ b : Bool, (b = true ↔ MCSP n (s n) T) ∧
      OTM2.RunsIn m (init n T) (steps (2 ^ n) T) b

/-- **General bounded-state tied simulation.**  Under `hK` (state bound) and
    `hU` (per-bit time at least `4`, which covers the factor-2 doubling), every
    streaming algorithm becomes a tied one-tape `OTM2` run within the A2 budget
    `2^n * updateTime n`. -/
theorem streamingToTiedOneTapeSim (s : Nat → Nat) (M : StreamingAlgorithm s)
    (hK : ∃ K, ∀ n, M.stateBits n ≤ K)
    (hU : ∀ n, 4 ≤ M.updateTime n) :
    ∃ Tz : TiedOneTapeSim2 s, ∀ n Tarr, Tarr.size = 2 ^ n →
      Tz.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n := by
  obtain ⟨K, hK⟩ := hK
  refine ⟨{ m := simOTM s M (2 ^ K) (Nat.two_pow_pos K)
            , init := fun n T => simInit (2 ^ K) M.init T
            , steps := fun N T => 2 * N + 2
            , ties := ?_ }, ?_⟩
  · intro n T hT
    have hS : 0 < 2 ^ K := Nat.two_pow_pos K
    have hbound : ∀ i ≤ T.size, preFold M.step M.init T i < 2 ^ K :=
      fun i hi => preFold_lt s M K hK n T hT i hi
    have hhalt := runHalt s M (2 ^ K) hS T hbound
    have hpre := ctrl_ge_before s M (2 ^ K) hS T hbound
    refine ⟨M.finish (T.foldl M.step M.init), ?_, ?_⟩
    · exact M.correct n T hT
    · refine ⟨2 * T.size + 2, by omega, ?_, ?_, ?_⟩
      · intro j' hj'
        have hge := hpre j' (by omega)
        intro hh
        rcases hh with h1 | h2 <;> omega
      · rw [hhalt]
        cases M.finish (T.foldl M.step M.init) <;> simp [IsHalt]
      · rw [hhalt]
        cases M.finish (T.foldl M.step M.init) <;> simp
  · intro n Tarr hT
    show 2 * 2 ^ n + 2 ≤ 2 ^ n * M.updateTime n
    have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hu : 4 ≤ M.updateTime n := hU n
    calc 2 * 2 ^ n + 2 ≤ 2 * 2 ^ n + 2 * 2 ^ n := by omega
      _ = 4 * 2 ^ n := by omega
      _ ≤ M.updateTime n * 2 ^ n := Nat.mul_le_mul_right _ hu
      _ = 2 ^ n * M.updateTime n := Nat.mul_comm _ _

-- ---------------------------------------------------------------------------
-- 11. Compiled instantiation against a concrete streamer (non-vacuity)
-- ---------------------------------------------------------------------------

/-- M1's toy streamer decides MCSP at threshold `0` and is NOT constant: its
    answer depends on the state (`0` accepts, `1` rejects). -/
theorem toy_nonconstant : Sim.toyStreaming.finish 0 ≠ Sim.toyStreaming.finish 1 := by
  decide

/-- The toy's per-bit time is `5`, so the `hU` used by the theorem holds. -/
theorem toy_hU4 : ∀ n, 4 ≤ Sim.toyStreaming.updateTime n :=
  fun n => by have h : Sim.toyStreaming.updateTime n = 5 := rfl; omega

/-- **Compiled realization.**  Applying `streamingToTiedOneTapeSim` to M1's toy
    streamer (state bound `K = 1`, `updateTime = 5`) yields an actual
    `TiedOneTapeSim2` within the A2 budget.  This exhibits the hypotheses as
    satisfiable and the theorem as firing, not vacuous. -/
theorem toy_sim_realized :
    ∃ Tz : TiedOneTapeSim2 (fun _ => 0),
      ∀ n Tarr, Tarr.size = 2 ^ n →
        Tz.steps (2 ^ n) Tarr ≤ 2 ^ n * Sim.toyStreaming.updateTime n :=
  streamingToTiedOneTapeSim (fun _ => 0) Sim.toyStreaming Sim.toy_hK toy_hU4

end Sim2

-- ---------------------------------------------------------------------------
-- Axiom profile (all must be ⊆ {propext, Classical.choice, Quot.sound})
-- ---------------------------------------------------------------------------
#print axioms Sim2.strictOTM2_ctrl_changes
#print axioms Sim2.simDelta_enc0
#print axioms Sim2.simDelta_enc1_same
#print axioms Sim2.simDelta_enc1_delim
#print axioms Sim2.preFold_size
#print axioms Sim2.runEven
#print axioms Sim2.runHalt
#print axioms Sim2.ctrl_ge_before
#print axioms Sim2.streamingToTiedOneTapeSim
#print axioms Sim2.toy_nonconstant
#print axioms Sim2.toy_hU4
#print axioms Sim2.toy_sim_realized
