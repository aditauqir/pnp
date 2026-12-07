/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Paper 2 — M2B (OTM2 port + non-vacuity witness)

This file ports M2's crossing-sequence machinery from Paper 1's `OTM` to the
`{1,2}`-halt machine `OTM2` of `M1B`, and then exhibits an explicit `OTM2` for
which the acceptance/rejection premises of the palindrome bound are actually
satisfiable at `m = 1` (a kernel-checked non-vacuity witness).

Why a port is needed: in Paper 1's `OTM` every control `≥ 1` is absorbing
(`OTM.haltAbsorb`), so a run that accepts (first non-zero control is `1`) has
`ctrl = 0` up to its accept step.  This makes the premises `hacc ∧ hrej` of
`palindrome_bound_uncond` jointly unsatisfiable for `m ≥ 1`.  In `OTM2` the
halt set is `{1, 2}` only, controls `≥ 3` may move, and the acceptance decision
can be deferred, so the bound is non-vacuous.  See `M2B_report.md`.

Round-2 update (hy4 round-9 red team, main-agent verified): the premises are
not merely satisfiable -- they FORCE `T ≥ 3m` (`satisfier_time_lower`, via the
mirror lemma on the pair `x* = 2^(m-1)`, `y = 0`), which subsumes the crossing
bound `2^m ≤ 2·(2Q+2)^(T+1)` (`bound_of_satisfier_time`).  The crossing
pigeonhole is therefore a stepping stone, not the quantitative content.  Also
(A6): `states` is a declared field and can be padded without changing the
machine's behaviour, so the bound's quantitative content is machine-specific.

Imports Paper 1 and `M1B` unchanged; never edits them.
-/
import paper2.M1B

open Sim2

set_option maxRecDepth 4000

namespace M2B

/-! ## 1. Model glue: initial configuration and head movement -/

/-- The canonical start configuration on an arbitrary Boolean tape. -/
def initConfig (f : Nat → Bool) : OTMConfig := { ctrl := 0, head := 0, tape := f }

/-- A run unfolds at its last step. -/
theorem runK_succ (m : OTM2) (c : OTMConfig) :
    ∀ k, OTM2.runK m c (k + 1) = OTM2.tick m (OTM2.runK m c k)
  | 0 => rfl
  | k + 1 => runK_succ m (OTM2.tick m c) k

theorem tick_ctrl_eq (m : OTM2) (c : OTMConfig) :
    (OTM2.tick m c).ctrl = (m.delta c.ctrl (c.tape c.head)).1 := rfl

theorem tick_head_eq (m : OTM2) (c : OTMConfig) :
    (OTM2.tick m c).head =
      (match (m.delta c.ctrl (c.tape c.head)).2.1 with
       | 0 => c.head - 1
       | 1 => c.head + 1
       | _ => c.head) := rfl

theorem tick_tape_eq (m : OTM2) (c : OTMConfig) (i : Nat) :
    (OTM2.tick m c).tape i
      = if i = c.head then (m.delta c.ctrl (c.tape c.head)).2.2 else c.tape i := rfl

/-- The three possible head movements of one step. -/
theorem tick_head_cases (m : OTM2) (c : OTMConfig) :
    (OTM2.tick m c).head = c.head - 1 ∨ (OTM2.tick m c).head = c.head + 1 ∨
      (OTM2.tick m c).head = c.head := by
  rw [tick_head_eq]
  split
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **The head moves by at most one cell per step** (rightward bound). -/
theorem tick_head_le (m : OTM2) (c : OTMConfig) : (OTM2.tick m c).head ≤ c.head + 1 := by
  rcases tick_head_cases m c with h | h | h
  · rw [h]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _)
  · rw [h]; exact Nat.le_refl _
  · rw [h]; exact Nat.le_succ _

/-- **The head moves by at most one cell per step** (leftward bound). -/
theorem head_le_tick_head (m : OTM2) (c : OTMConfig) : c.head ≤ (OTM2.tick m c).head + 1 := by
  rcases tick_head_cases m c with h | h | h
  · rw [h]
    cases c.head with
    | zero => simp
    | succ n => simp
  · rw [h]; show c.head ≤ c.head + 1 + 1; omega
  · rw [h]; show c.head ≤ c.head + 1; omega

theorem runK_head_le (m : OTM2) (c : OTMConfig) :
    ∀ k, (OTM2.runK m c k).head ≤ c.head + k
  | 0 => by show c.head ≤ c.head + 0; omega
  | k + 1 => by
      rw [runK_succ]
      have h1 := tick_head_le m (OTM2.runK m c k)
      have h2 := runK_head_le m c k
      omega

theorem runK_le_head (m : OTM2) (c : OTMConfig) :
    ∀ k, c.head ≤ (OTM2.runK m c k).head + k
  | 0 => by show c.head ≤ c.head + 0; omega
  | k + 1 => by
      rw [runK_succ]
      have h1 := head_le_tick_head m (OTM2.runK m c k)
      have h2 := runK_le_head m c k
      omega

/-! ## 2. Crossings and crossing sequences -/

/-- The head crosses the boundary `bnd` (between cells `bnd` and `bnd + 1`)
rightward at step `k`: the step starts on the left and ends strictly right. -/
def crossesRight (m : OTM2) (c : OTMConfig) (k bnd : Nat) : Prop :=
  (OTM2.runK m c k).head ≤ bnd ∧ bnd < (OTM2.runK m c (k + 1)).head

/-- The head crosses `bnd` leftward at step `k`. -/
def crossesLeft (m : OTM2) (c : OTMConfig) (k bnd : Nat) : Prop :=
  (OTM2.runK m c (k + 1)).head ≤ bnd ∧ bnd < (OTM2.runK m c k).head

/-- The head crosses `bnd` at step `k` (in one of the two directions). -/
def crosses (m : OTM2) (c : OTMConfig) (k bnd : Nat) : Prop :=
  crossesRight m c k bnd ∨ crossesLeft m c k bnd

/-- A rightward crossing is exactly a step from cell `bnd` to cell `bnd + 1`. -/
theorem crossesRight_shape {m : OTM2} {c : OTMConfig} {k bnd : Nat}
    (h : crossesRight m c k bnd) :
    (OTM2.runK m c k).head = bnd ∧ (OTM2.runK m c (k + 1)).head = bnd + 1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (OTM2.runK m c (k + 1)).head ≤ (OTM2.runK m c k).head + 1 := by
    rw [runK_succ]; exact tick_head_le m _
  omega

/-- A leftward crossing is exactly a step from cell `bnd + 1` to cell `bnd`. -/
theorem crossesLeft_shape {m : OTM2} {c : OTMConfig} {k bnd : Nat}
    (h : crossesLeft m c k bnd) :
    (OTM2.runK m c (k + 1)).head = bnd ∧ (OTM2.runK m c k).head = bnd + 1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (OTM2.runK m c k).head ≤ (OTM2.runK m c (k + 1)).head + 1 := by
    rw [runK_succ]; exact head_le_tick_head m _
  omega

/-- **Each step crosses at most one boundary.** -/
theorem crosses_unique {m : OTM2} {c : OTMConfig} {k bnd bnd' : Nat}
    (h1 : crosses m c k bnd) (h2 : crosses m c k bnd') : bnd = bnd' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨a, b⟩ := crossesRight_shape h1
    obtain ⟨a', b'⟩ := crossesRight_shape h2
    omega
  · obtain ⟨a, b⟩ := crossesRight_shape h1
    obtain ⟨a', b'⟩ := crossesLeft_shape h2
    omega
  · obtain ⟨a, b⟩ := crossesLeft_shape h1
    obtain ⟨a', b'⟩ := crossesRight_shape h2
    omega
  · obtain ⟨a, b⟩ := crossesLeft_shape h1
    obtain ⟨a', b'⟩ := crossesLeft_shape h2
    omega

/-- The crossing contribution of step `k`: the `(arrival control, direction)`
pair if the step crosses `bnd`, otherwise nothing. -/
def crossStep (m : OTM2) (c : OTMConfig) (k bnd : Nat) : List (Nat × Nat) :=
  if (OTM2.runK m c k).head ≤ bnd ∧ bnd < (OTM2.runK m c (k + 1)).head then
    [((OTM2.runK m c (k + 1)).ctrl, 1)]
  else if (OTM2.runK m c (k + 1)).head ≤ bnd ∧ bnd < (OTM2.runK m c k).head then
    [((OTM2.runK m c (k + 1)).ctrl, 0)]
  else []

/-- **The crossing sequence** (Hennie 1965, §2, finite horizon): the list of
`(arrival control, direction)` pairs of all crossings of `bnd` in the first `k`
steps of the run from `c`. -/
def crossData (m : OTM2) (c : OTMConfig) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, bnd => crossData m c k bnd ++ crossStep m c k bnd

theorem crossData_succ (m : OTM2) (c : OTMConfig) (k bnd : Nat) :
    crossData m c (k + 1) bnd = crossData m c k bnd ++ crossStep m c k bnd := rfl

theorem crossStep_length_le (m : OTM2) (c : OTMConfig) (k bnd : Nat) :
    (crossStep m c k bnd).length ≤ 1 := by
  unfold crossStep
  split
  · simp
  · split <;> simp

/-- **Total crossing length is at most the time**: each step contributes at
most one boundary crossing. -/
theorem crossData_length_le (m : OTM2) (c : OTMConfig) :
    ∀ k bnd, (crossData m c k bnd).length ≤ k
  | 0, _ => Nat.zero_le _
  | k + 1, bnd => by
      rw [crossData_succ]
      have h1 := crossData_length_le m c k bnd
      have h2 := crossStep_length_le m c k bnd
      rw [List.length_append]
      omega

/-! ## 3. Determinacy of the two sides -/

/-- Tapes agree on the cells `≤ bnd` (the closed left side). -/
def AgreeLe (a b : Nat → Bool) (bnd : Nat) : Prop := ∀ k, k ≤ bnd → a k = b k

/-- Tapes agree on the cells `> bnd` (the open right side). -/
def AgreeGt (a b : Nat → Bool) (bnd : Nat) : Prop := ∀ k, bnd < k → a k = b k

/-- One tick preserves left-side agreement, provided the head is on the left. -/
theorem tick_agree_left (m : OTM2) {c1 c2 : OTMConfig} {bnd : Nat}
    (hc : c1.ctrl = c2.ctrl) (hh : c1.head = c2.head) (hb : c1.head ≤ bnd)
    (ht : AgreeLe c1.tape c2.tape bnd) :
    (OTM2.tick m c1).ctrl = (OTM2.tick m c2).ctrl ∧
    (OTM2.tick m c1).head = (OTM2.tick m c2).head ∧
    AgreeLe (OTM2.tick m c1).tape (OTM2.tick m c2).tape bnd := by
  have hread : c1.tape c1.head = c2.tape c2.head := by
    rw [hh]; exact ht c2.head (by omega)
  have hdel : m.delta c1.ctrl (c1.tape c1.head) = m.delta c2.ctrl (c2.tape c2.head) := by
    rw [hc, hread]
  refine ⟨?_, ?_, ?_⟩
  · rw [tick_ctrl_eq, tick_ctrl_eq, hdel]
  · rw [tick_head_eq, tick_head_eq, hdel, hh]
  · intro k hk
    rw [tick_tape_eq, tick_tape_eq, hdel, hh]
    by_cases h : k = c2.head
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact ht k hk

/-- One tick preserves right-side agreement, provided the head is on the right. -/
theorem tick_agree_right (m : OTM2) {c1 c2 : OTMConfig} {bnd : Nat}
    (hc : c1.ctrl = c2.ctrl) (hh : c1.head = c2.head) (hb : bnd < c1.head)
    (ht : AgreeGt c1.tape c2.tape bnd) :
    (OTM2.tick m c1).ctrl = (OTM2.tick m c2).ctrl ∧
    (OTM2.tick m c1).head = (OTM2.tick m c2).head ∧
    AgreeGt (OTM2.tick m c1).tape (OTM2.tick m c2).tape bnd := by
  have hread : c1.tape c1.head = c2.tape c2.head := by
    rw [hh]; exact ht c2.head (by omega)
  have hdel : m.delta c1.ctrl (c1.tape c1.head) = m.delta c2.ctrl (c2.tape c2.head) := by
    rw [hc, hread]
  refine ⟨?_, ?_, ?_⟩
  · rw [tick_ctrl_eq, tick_ctrl_eq, hdel]
  · rw [tick_head_eq, tick_head_eq, hdel, hh]
  · intro k hk
    rw [tick_tape_eq, tick_tape_eq, hdel, hh]
    by_cases h : k = c2.head
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact ht k hk

/-- **Left-phase determinacy.**  Two configurations agreeing on
`(ctrl, head, tape on cells ≤ bnd)`, with the head on the left, have runs that
agree on that data at every step for as long as the head stays on the left. -/
theorem leftPhase (m : OTM2) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeLe c1.tape c2.tape bnd →
      (∀ s ≤ t, (OTM2.runK m c2 s).head ≤ bnd) →
      (OTM2.runK m c1 t).ctrl = (OTM2.runK m c2 t).ctrl ∧
      (OTM2.runK m c1 t).head = (OTM2.runK m c2 t).head ∧
      AgreeLe (OTM2.runK m c1 t).tape (OTM2.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := leftPhase m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : (OTM2.runK m c1 t).head ≤ bnd := by
        rw [hprev.2.1]; exact hstay t (by omega)
      rw [runK_succ m c1 t, runK_succ m c2 t]
      exact tick_agree_left m hprev.1 hprev.2.1 hhead hprev.2.2

/-- **Right-phase determinacy.** -/
theorem rightPhase (m : OTM2) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeGt c1.tape c2.tape bnd →
      (∀ s ≤ t, bnd < (OTM2.runK m c2 s).head) →
      (OTM2.runK m c1 t).ctrl = (OTM2.runK m c2 t).ctrl ∧
      (OTM2.runK m c1 t).head = (OTM2.runK m c2 t).head ∧
      AgreeGt (OTM2.runK m c1 t).tape (OTM2.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := rightPhase m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : bnd < (OTM2.runK m c1 t).head := by
        rw [hprev.2.1]; exact hstay t (by omega)
      rw [runK_succ m c1 t, runK_succ m c2 t]
      exact tick_agree_right m hprev.1 hprev.2.1 hhead hprev.2.2

/-! ## 4. Side stability, splicing, and the restricted splice theorems -/

/-- A run that starts on the left of `bnd` and never crosses it stays on the left. -/
theorem staysLeft (m : OTM2) (c : OTMConfig) (bnd : Nat)
    (h0 : (OTM2.runK m c 0).head ≤ bnd) :
    ∀ t, (∀ s < t, ¬ crosses m c s bnd) → ∀ s, s ≤ t → (OTM2.runK m c s).head ≤ bnd := by
  intro t
  induction t with
  | zero =>
      intro _ s hs
      have hs0 : s = 0 := by omega
      subst hs0
      exact h0
  | succ t ih =>
      intro hnoc s hs
      by_cases hst : s ≤ t
      · exact ih (fun s' hs' => hnoc s' (by omega)) s hst
      · have hse : s = t + 1 := by omega
        subst hse
        have hprev : (OTM2.runK m c t).head ≤ bnd :=
          ih (fun s' hs' => hnoc s' (by omega)) t (by omega)
        by_cases hgt : bnd < (OTM2.runK m c (t + 1)).head
        · exact absurd (Or.inl ⟨hprev, hgt⟩) (hnoc t (by omega))
        · omega

/-- A run that is on the right of `bnd` at time `k` and does not cross `bnd`
again stays on the right. -/
theorem staysRight (m : OTM2) (c : OTMConfig) (bnd : Nat) :
    ∀ (k : Nat), bnd < (OTM2.runK m c k).head →
      ∀ t, k ≤ t → (∀ s, k ≤ s → s < t → ¬ crosses m c s bnd) →
        bnd < (OTM2.runK m c t).head := by
  intro k hk t
  induction t with
  | zero =>
      intro hkt _
      have hk0 : k = 0 := by omega
      subst hk0
      exact hk
  | succ t ih =>
      intro hkt hnoc
      by_cases hst : k ≤ t
      · have hprev : bnd < (OTM2.runK m c t).head :=
          ih hst (fun s hs hst' => hnoc s hs (by omega))
        by_cases hle : (OTM2.runK m c (t + 1)).head ≤ bnd
        · exact absurd (Or.inr ⟨hle, hprev⟩) (hnoc t hst (by omega))
        · omega
      · have hte : t + 1 = k := by omega
        subst hte
        exact hk

/-- The tape that is `f` on the cells `≤ bnd` and `g` on the cells `> bnd`. -/
def splice (f g : Nat → Bool) (bnd : Nat) : Nat → Bool :=
  fun k => if k ≤ bnd then f k else g k

theorem splice_le {f g : Nat → Bool} {bnd k : Nat} (h : k ≤ bnd) :
    splice f g bnd k = f k := by
  simp [splice, h]

theorem splice_gt {f g : Nat → Bool} {bnd k : Nat} (h : bnd < k) :
    splice f g bnd k = g k := by
  simp [splice, Nat.not_le.mpr h]

theorem splice_agree_le (f g : Nat → Bool) (bnd : Nat) :
    AgreeLe (splice f g bnd) f bnd := fun k hk => splice_le hk

theorem splice_agree_gt (f g : Nat → Bool) (bnd : Nat) :
    AgreeGt (splice f g bnd) g bnd := fun k hk => splice_gt hk

/-- **Splice theorem, no-crossing case.** -/
theorem splice_halts_left {m : OTM2} {f g : Nat → Bool} {bnd t : Nat}
    (hleft : ∀ s ≤ t, (OTM2.runK m (initConfig f) s).head ≤ bnd) :
    (OTM2.runK m (initConfig (splice f g bnd)) t).ctrl
      = (OTM2.runK m (initConfig f) t).ctrl :=
  (leftPhase m t (initConfig (splice f g bnd)) (initConfig f) bnd rfl rfl
    (splice_agree_le f g bnd) (fun s _ => hleft s (by omega))).1

/-- **Splice theorem, one right excursion.** -/
theorem splice_excursion_right {m : OTM2} {c1 c2 : OTMConfig} {bnd t : Nat}
    (hc : c1.ctrl = c2.ctrl) (hh : c1.head = c2.head)
    (ht : AgreeGt c1.tape c2.tape bnd)
    (hstay : ∀ s ≤ t, bnd < (OTM2.runK m c1 s).head) :
    (OTM2.runK m c2 t).ctrl = (OTM2.runK m c1 t).ctrl :=
  (rightPhase m t c2 c1 bnd hc.symm hh.symm (fun k hk => (ht k hk).symm) hstay).1

/-- A step whose head is on the left of `bnd` does not touch the right side. -/
theorem tick_preserves_gt (m : OTM2) (c : OTMConfig) {bnd : Nat} (h : c.head ≤ bnd) :
    AgreeGt (OTM2.tick m c).tape c.tape bnd := by
  intro k hk
  rw [tick_tape_eq, if_neg (by omega : ¬ k = c.head)]

/-- A step whose head is on the right of `bnd` does not touch the left side. -/
theorem tick_preserves_le (m : OTM2) (c : OTMConfig) {bnd : Nat} (h : bnd < c.head) :
    AgreeLe (OTM2.tick m c).tape c.tape bnd := by
  intro k hk
  rw [tick_tape_eq, if_neg (by omega : ¬ k = c.head)]

/-- A left-side phase leaves the right side untouched. -/
theorem leftPhase_preserves_gt (m : OTM2) (c : OTMConfig) (bnd : Nat) :
    ∀ t, (∀ s < t, (OTM2.runK m c s).head ≤ bnd) →
      AgreeGt (OTM2.runK m c t).tape c.tape bnd
  | 0, _ => fun _ _ => rfl
  | t + 1, hstay => by
      rw [runK_succ]
      intro k hk
      exact Eq.trans (tick_preserves_gt m (OTM2.runK m c t) (hstay t (by omega)) k hk)
        (leftPhase_preserves_gt m c bnd t (fun s hs => hstay s (by omega)) k hk)

/-- A right-side phase leaves the left side untouched. -/
theorem rightPhase_preserves_le (m : OTM2) (c : OTMConfig) (bnd : Nat) :
    ∀ t, (∀ s < t, bnd < (OTM2.runK m c s).head) →
      AgreeLe (OTM2.runK m c t).tape c.tape bnd
  | 0, _ => fun _ _ => rfl
  | t + 1, hstay => by
      rw [runK_succ]
      intro k hk
      exact Eq.trans (tick_preserves_le m (OTM2.runK m c t) (hstay t (by omega)) k hk)
        (rightPhase_preserves_le m c bnd t (fun s hs => hstay s (by omega)) k hk)

/-- **Splice theorem, one crossing.** -/
theorem splice_cross_once {m : OTM2} {f g : Nat → Bool} {bnd tc tg d : Nat}
    (hleftF : ∀ s ≤ tc, (OTM2.runK m (initConfig f) s).head ≤ bnd)
    (hleftG : ∀ s ≤ tg, (OTM2.runK m (initConfig g) s).head ≤ bnd)
    (hdropF : (OTM2.runK m (initConfig f) (tc + 1)).head = bnd + 1)
    (hdropG : (OTM2.runK m (initConfig g) (tg + 1)).head = bnd + 1)
    (hctrl : (OTM2.runK m (initConfig f) (tc + 1)).ctrl
      = (OTM2.runK m (initConfig g) (tg + 1)).ctrl)
    (hstayG : ∀ s ≤ d, bnd < (OTM2.runK m (initConfig g) (tg + 1 + s)).head) :
    (OTM2.runK m (initConfig (splice f g bnd)) (tc + 1 + d)).ctrl
      = (OTM2.runK m (initConfig g) (tg + 1 + d)).ctrl := by
  have hdropF' : (OTM2.tick m (OTM2.runK m (initConfig f) tc)).head = bnd + 1 := by
    rw [← runK_succ]; exact hdropF
  have hA := leftPhase m tc (initConfig (splice f g bnd)) (initConfig f) bnd rfl rfl
    (splice_agree_le f g bnd) (fun s hs => hleftF s (by omega))
  have htc1 : (OTM2.runK m (initConfig (splice f g bnd)) (tc + 1)).ctrl
      = (OTM2.runK m (initConfig f) (tc + 1)).ctrl ∧
      (OTM2.runK m (initConfig (splice f g bnd)) (tc + 1)).head = bnd + 1 := by
    rw [runK_succ, runK_succ]
    have hstep := tick_agree_left m hA.1 hA.2.1 (by rw [hA.2.1]; exact hleftF tc (by omega)) hA.2.2
    exact ⟨hstep.1, hstep.2.1.trans hdropF'⟩
  have hrightS : AgreeGt (OTM2.runK m (initConfig (splice f g bnd)) (tc + 1)).tape
      (initConfig g).tape bnd := by
    intro k hk
    have hstay : ∀ s < tc + 1, (OTM2.runK m (initConfig (splice f g bnd)) s).head ≤ bnd := by
      intro s hs
      have hhead := (leftPhase m s (initConfig (splice f g bnd)) (initConfig f) bnd rfl rfl
        (splice_agree_le f g bnd) (fun s' hs' => hleftF s' (by omega))).2.1
      rw [hhead]
      exact hleftF s (by omega)
    have h1 := leftPhase_preserves_gt m (initConfig (splice f g bnd)) bnd (tc + 1) hstay k hk
    show (OTM2.runK m (initConfig (splice f g bnd)) (tc + 1)).tape k = g k
    rw [h1]
    exact splice_gt hk
  have hrightG : AgreeGt (OTM2.runK m (initConfig g) (tg + 1)).tape (initConfig g).tape bnd :=
    leftPhase_preserves_gt m (initConfig g) bnd (tg + 1) (fun s hs => hleftG s (by omega))
  have hphase := rightPhase m d (OTM2.runK m (initConfig (splice f g bnd)) (tc + 1))
    (OTM2.runK m (initConfig g) (tg + 1)) bnd
    (by rw [htc1.1, hctrl])
    (by rw [htc1.2, hdropG])
    (fun k hk => (hrightS k hk).trans (hrightG k hk).symm)
    (fun s hs => by
      rw [show (OTM2.runK m (OTM2.runK m (initConfig g) (tg + 1)) s)
          = OTM2.runK m (initConfig g) (tg + 1 + s) from (OTM2.runK_add m _ (tg + 1) s).symm]
      exact hstayG s hs)
  rw [show OTM2.runK m (initConfig (splice f g bnd)) (tc + 1 + d)
      = OTM2.runK m (OTM2.runK m (initConfig (splice f g bnd)) (tc + 1)) d from
    (OTM2.runK_add m _ (tc + 1) d)]
  rw [show OTM2.runK m (initConfig g) (tg + 1 + d)
      = OTM2.runK m (OTM2.runK m (initConfig g) (tg + 1)) d from
    (OTM2.runK_add m _ (tg + 1) d)]
  exact hphase.1

/-! ## 5. Counting: short sequences are few -/

/-- Base-`B` encoding of a digit list with a length sentinel:
`encList B [] = 1` and `encList B (a :: l) = a + B * encList B l`. -/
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

/-- Every cons has value at least `2` when `B ≥ 2`. -/
theorem encList_cons_ge (B : Nat) (hB : 2 ≤ B) (a : Nat) (l : List Nat) :
    2 ≤ encList B (a :: l) := by
  have hpos := encList_pos B (by omega) l
  have hmul : 2 ≤ B * encList B l := by
    have h1 : 2 * 1 ≤ B * encList B l := Nat.mul_le_mul hB hpos
    simpa using h1
  rw [encList_cons]
  omega

/-- **The encoding is injective** on digit lists with entries `< B`, `B ≥ 2`. -/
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

/-- **Size of the encoding**: `encList B l + 1 ≤ 2 * B ^ l.length`. -/
theorem encList_lt (B : Nat) (hB : 1 ≤ B) :
    ∀ (l : List Nat), (∀ a ∈ l, a < B) → encList B l + 1 ≤ 2 * B ^ l.length
  | [], _ => by simp [encList]
  | a :: t, hl => by
      have ha : a < B := hl a (by simp)
      have ht : ∀ x ∈ t, x < B := fun x hx => hl x (by simp [hx])
      have ih := encList_lt B hB t ht
      have hgoal : a + B * encList B t + 1 ≤ 2 * B ^ (t.length + 1) := by
        have hBpos : 0 < B := by omega
        have h1 : a + B * encList B t + 1 ≤ B * (encList B t + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        have h2 : B * (encList B t + 1) ≤ B * (2 * B ^ t.length) :=
          Nat.mul_le_mul_left B ih
        have h3 : B * (2 * B ^ t.length) = 2 * B ^ (t.length + 1) := by
          rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (B ^ t.length) B]
        omega
      simpa [encList, List.length_cons] using hgoal

/-- **A Nodup list of naturals below `N` has at most `N` elements.** -/
theorem nodup_nat_le {N : Nat} {S : List Nat} (hnd : S.Nodup)
    (h : ∀ x ∈ S, x < N) : S.length ≤ N := by
  have hsub : List.Subset S (List.range N) := fun x hx => List.mem_range.mpr (h x hx)
  have := hnd.length_le_of_subset hsub
  rwa [List.length_range] at this

/-- Mapping an injective-on-`l` function preserves `Nodup`. -/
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

/-- **At most `2 * B^(L+1)` lists** of digits `< B` with length `≤ L` can be
pairwise distinct. -/
theorem nodup_lists_length_le {B L : Nat} (hB : 2 ≤ B) (S : List (List Nat))
    (hnd : S.Nodup) (hentry : ∀ l ∈ S, ∀ a ∈ l, a < B)
    (hlen : ∀ l ∈ S, l.length ≤ L) :
    S.length ≤ 2 * B ^ (L + 1) := by
  have hmap : (S.map (encList B)).Nodup :=
    nodup_map (encList B) S hnd
      (fun l hl l' hl' he => encList_inj B hB l l' (hentry l hl) (hentry l' hl') he)
  have hlt : ∀ x ∈ S.map (encList B), x < 2 * B ^ (L + 1) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have h1 := encList_lt B (by omega) l (hentry l hl)
    have h2 : B ^ l.length ≤ B ^ (L + 1) :=
      Nat.pow_le_pow_right (by omega) (by have := hlen l hl; omega)
    have h3 : 2 * B ^ l.length ≤ 2 * B ^ (L + 1) := Nat.mul_le_mul_left 2 h2
    omega
  have := nodup_nat_le hmap hlt
  rwa [List.length_map] at this

/-- **Few short sequences**: `K` pairwise-distinct digit sequences of length
`≤ T` over an alphabet of `B ≥ 2` symbols satisfy `K ≤ 2 * B^(T+1)`. -/
theorem count_short_sequences {B T K : Nat} (hB : 2 ≤ B) (S : List (List Nat))
    (hnd : S.Nodup) (hK : S.length = K) (hentry : ∀ l ∈ S, ∀ a ∈ l, a < B)
    (hlen : ∀ l ∈ S, l.length ≤ T) :
    K ≤ 2 * B ^ (T + 1) := by
  rw [← hK]
  exact nodup_lists_length_le hB S hnd hentry hlen

/-- **The pigeonhole in logarithmic form**. -/
theorem log2_count_short_sequences {B T K : Nat} (hB : 2 ≤ B) (S : List (List Nat))
    (hnd : S.Nodup) (hK : S.length = K) (hentry : ∀ l ∈ S, ∀ a ∈ l, a < B)
    (hlen : ∀ l ∈ S, l.length ≤ T) :
    Nat.log2 K ≤ (T + 1) * (Nat.log2 B + 1) + 1 := by
  have hcount := count_short_sequences hB S hnd hK hentry hlen
  have hBle : B ≤ 2 ^ (Nat.log2 B + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hpow : B ^ (T + 1) ≤ 2 ^ ((Nat.log2 B + 1) * (T + 1)) := by
    calc B ^ (T + 1) ≤ (2 ^ (Nat.log2 B + 1)) ^ (T + 1) := Nat.pow_le_pow_left hBle _
      _ = 2 ^ ((Nat.log2 B + 1) * (T + 1)) := (Nat.pow_mul ..).symm
  have h2 : 2 * B ^ (T + 1) ≤ 2 ^ ((T + 1) * (Nat.log2 B + 1) + 1) := by
    have := Nat.mul_le_mul_left 2 hpow
    rw [show (Nat.log2 B + 1) * (T + 1) = (T + 1) * (Nat.log2 B + 1) from
      Nat.mul_comm _ _] at this
    calc 2 * B ^ (T + 1) ≤ 2 * 2 ^ ((T + 1) * (Nat.log2 B + 1)) := this
      _ = 2 ^ ((T + 1) * (Nat.log2 B + 1) + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
  have hKle : K ≤ 2 ^ ((T + 1) * (Nat.log2 B + 1) + 1) := Nat.le_trans hcount h2
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0; exact Nat.zero_le _
  · have hlt : K < 2 ^ ((T + 1) * (Nat.log2 B + 1) + 1 + 1) := by
      refine Nat.lt_of_le_of_lt hKle ?_
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have := (Nat.log2_lt (by omega : K ≠ 0)).mpr hlt
    omega

/-- Digit encoding of a `(control, direction)` crossing pair: `2*ctrl + dir`. -/
def pairDigit (p : Nat × Nat) : Nat := 2 * p.1 + p.2

theorem pairDigit_inj {p p' : Nat × Nat} (h : p.2 < 2) (h' : p'.2 < 2)
    (he : pairDigit p = pairDigit p') : p = p' := by
  have h1 : p.1 = p'.1 := by
    simp only [pairDigit] at he
    omega
  have h2 : p.2 = p'.2 := by
    simp only [pairDigit] at he
    omega
  exact Prod.ext h1 h2

theorem map_pairDigit_inj :
    ∀ (l l' : List (Nat × Nat)), (∀ p ∈ l, p.2 < 2) → (∀ p ∈ l', p.2 < 2) →
      l.map pairDigit = l'.map pairDigit → l = l'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: t, a' :: t', hl, hl', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have ha : a = a' := pairDigit_inj (hl a (by simp)) (hl' a' (by simp)) h1
      have ht : t = t' := map_pairDigit_inj t t' (fun p hp => hl p (by simp [hp]))
        (fun p hp => hl' p (by simp [hp])) h2
      rw [ha, ht]

/-- **The crossing-sequence pigeonhole.** -/
theorem pigeonhole_crossing_sequences {Q T K : Nat} (S : List (List (Nat × Nat)))
    (hK : S.length = K) (hnd : S.Nodup)
    (hentry : ∀ l ∈ S, ∀ p ∈ l, p.1 < Q ∧ p.2 < 2)
    (hlen : ∀ l ∈ S, l.length ≤ T) :
    K ≤ 2 * (2 * Q + 2) ^ (T + 1) := by
  have hnd' : (S.map (fun l => l.map pairDigit)).Nodup := by
    refine nodup_map (fun l => l.map pairDigit) S hnd ?_
    intro l hl l' hl' he
    exact map_pairDigit_inj l l' (fun p hp => (hentry l hl p hp).2)
      (fun p hp => (hentry l' hl' p hp).2) he
  have hentry' : ∀ l ∈ S.map (fun l => l.map pairDigit), ∀ a ∈ l, a < 2 * Q + 2 := by
    intro l hl a ha
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1, h2⟩ := hentry l0 hl0 p hp
    simp only [pairDigit]
    omega
  have hlen' : ∀ l ∈ S.map (fun l => l.map pairDigit), l.length ≤ T := by
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    rw [List.length_map]
    exact hlen l0 hl0
  exact count_short_sequences (B := 2 * Q + 2) (by omega)
    (S.map (fun l => l.map pairDigit)) hnd' (by rw [List.length_map]; exact hK) hentry' hlen'

/-- **The pigeonhole fires at `m = 6`, `Q = 2`, `T = 1`.** -/
theorem pigeonhole_fires_six : 2 ^ 6 ≤ 2 * (2 * 2 + 2) ^ (1 + 1) := by decide

/-- **The pigeonhole fires at `m = 7`, `Q = 2`, `T = 1`** (impossible). -/
theorem pigeonhole_fires_seven : ¬ (2 ^ 7 ≤ 2 * (2 * 2 + 2) ^ (1 + 1)) := by decide

/-! ## 6. Halting, first and next crossings (preparation for the iterated splice) -/

/-- The run from `c` accepts at `t`: it reaches control `1` for the first time
and no halt control (`1` or `2`) was seen before. -/
def AcceptsAt2 (m : OTM2) (c : OTMConfig) (t : Nat) : Prop :=
  (OTM2.runK m c t).ctrl = 1 ∧ ∀ s < t, ¬ IsHalt (OTM2.runK m c s).ctrl

/-- A halt control stays put (with the time added explicitly). -/
theorem ctrl_absorb_of_halt (m : OTM2) (c : OTMConfig) (hc : c.ctrl < m.states) :
    ∀ j d, IsHalt (OTM2.runK m c j).ctrl →
      (OTM2.runK m c (j + d)).ctrl = (OTM2.runK m c j).ctrl := by
  intro j d hj
  exact OTM2.runK_ctrl_halt_eq m c j hj (OTM2.runK_ctrl_lt m c hc j) d

/-- If the run reaches control `1` at some time, it does so for the FIRST time
at some time. -/
theorem exists_first_ctrl1 (m : OTM2) (c : OTMConfig) (hc : c.ctrl < m.states) :
    ∀ t, (OTM2.runK m c t).ctrl = 1 →
      ∃ u ≤ t, (OTM2.runK m c u).ctrl = 1 ∧ ∀ s < u, (OTM2.runK m c s).ctrl ≠ 1 := by
  intro t
  induction t with
  | zero =>
      intro h
      exact ⟨0, Nat.le_refl 0, h, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ n ih =>
      intro h
      by_cases hn : (OTM2.runK m c n).ctrl = 1
      · obtain ⟨u, hu, h1, h2⟩ := ih hn
        exact ⟨u, by omega, h1, h2⟩
      · refine ⟨n + 1, Nat.le_refl _, h, ?_⟩
        intro s hs h1
        have hs' : s ≤ n := by omega
        have habs := ctrl_absorb_of_halt m c hc s (n - s) (Or.inl h1)
        rw [show s + (n - s) = n from by omega] at habs
        exact hn (habs.trans h1)

/-- **First-halt equivalence**: reaching control `1` at all is the same as
`AcceptsAt2` at some time.  (In `OTM2` controls `1` and `2` are absorbing, so the
first time control `1` appears is exactly an `AcceptsAt2` time.) -/
theorem acceptsAt2_iff (m : OTM2) (c : OTMConfig) (hc : c.ctrl < m.states) :
    (∃ t, (OTM2.runK m c t).ctrl = 1) ↔ ∃ t, AcceptsAt2 m c t := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨u, _, h1, h2⟩ := exists_first_ctrl1 m c hc t ht
    refine ⟨u, h1, ?_⟩
    intro s hs
    rintro (h | h)
    · exact h2 s hs h
    · have habs := ctrl_absorb_of_halt m c hc s (u - s) (Or.inr h)
      rw [show s + (u - s) = u from by omega, h1] at habs
      omega
  · rintro ⟨t, h1, _⟩
    exact ⟨t, h1⟩

/-- An accepting run, restarted `k` steps along, still accepts (at the shifted time). -/
theorem AcceptsAt2_shift {m : OTM2} {c : OTMConfig} {t k : Nat}
    (h : AcceptsAt2 m c t) (hk : k ≤ t) : AcceptsAt2 m (OTM2.runK m c k) (t - k) := by
  obtain ⟨hctrl, hpre⟩ := h
  constructor
  · rw [← OTM2.runK_add, show k + (t - k) = t from by omega]
    exact hctrl
  · intro s hs
    rw [← OTM2.runK_add]
    exact hpre (k + s) (by omega)

/-- The first crossing of a run that starts on the right is leftward. -/
theorem first_cross_left {m : OTM2} {c : OTMConfig} {j bnd : Nat}
    (h0 : bnd < (OTM2.runK m c 0).head) (hj : crosses m c j bnd)
    (hmin : ∀ s < j, ¬ crosses m c s bnd) : crossesLeft m c j bnd := by
  rcases hj with hr | hl
  · exfalso
    obtain ⟨a, b⟩ := crossesRight_shape hr
    have hright : bnd < (OTM2.runK m c j).head :=
      staysRight m c bnd 0 (by simpa using h0) j (by omega) (fun s _ hs => hmin s hs)
    omega
  · exact hl

theorem crossesRight_not_left {m : OTM2} {c : OTMConfig} {k bnd : Nat}
    (h : crossesRight m c k bnd) : ¬ crossesLeft m c k bnd := by
  intro h2
  obtain ⟨a, b⟩ := crossesRight_shape h
  obtain ⟨a', b'⟩ := crossesLeft_shape h2
  omega

theorem crossStep_eq_nil_iff {m : OTM2} {c : OTMConfig} {k bnd : Nat} :
    crossStep m c k bnd = [] ↔ ¬ crosses m c k bnd := by
  unfold crossStep crosses crossesRight crossesLeft
  split <;> simp_all

theorem crossStep_of_right {m : OTM2} {c : OTMConfig} {k bnd : Nat}
    (h : crossesRight m c k bnd) :
    crossStep m c k bnd = [((OTM2.runK m c (k + 1)).ctrl, 1)] := by
  unfold crossStep
  rw [if_pos (show (OTM2.runK m c k).head ≤ bnd ∧ bnd < (OTM2.runK m c (k + 1)).head from h)]

theorem crossStep_of_left {m : OTM2} {c : OTMConfig} {k bnd : Nat}
    (h : crossesLeft m c k bnd) :
    crossStep m c k bnd = [((OTM2.runK m c (k + 1)).ctrl, 0)] := by
  unfold crossStep
  rw [if_neg (show ¬ ((OTM2.runK m c k).head ≤ bnd ∧ bnd < (OTM2.runK m c (k + 1)).head) from
        (fun hr => crossesRight_not_left hr h)),
      if_pos (show (OTM2.runK m c (k + 1)).head ≤ bnd ∧ bnd < (OTM2.runK m c k).head from h)]

/-- The crossing sequence is empty exactly when the run crosses no boundary in
the first `k` steps. -/
theorem crossData_eq_nil_iff {m : OTM2} {c : OTMConfig} {k bnd : Nat} :
    crossData m c k bnd = [] ↔ ∀ s < k, ¬ crosses m c s bnd := by
  induction k with
  | zero => simp [crossData]
  | succ K ih =>
      rw [crossData_succ, List.append_eq_nil_iff, ih, crossStep_eq_nil_iff]
      constructor
      · rintro ⟨h1, h2⟩ s hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
        · exact h1 s h
        · subst h; exact h2
      · intro h
        exact ⟨fun s hs => h s (by omega), h K (by omega)⟩

/-- **There is a first crossing** whenever the crossing sequence is nonempty. -/
theorem exists_first_crossing {m : OTM2} {c : OTMConfig} {K bnd : Nat}
    (h : crossData m c K bnd ≠ []) :
    ∃ j, j < K ∧ crosses m c j bnd ∧ ∀ s < j, ¬ crosses m c s bnd := by
  induction K with
  | zero => exact absurd rfl h
  | succ K ih =>
      rw [crossData_succ] at h
      by_cases hK : crossData m c K bnd = []
      · rw [hK, List.nil_append] at h
        have hc : crosses m c K bnd := by
          by_cases hcr : crosses m c K bnd
          · exact hcr
          · rw [crossStep_eq_nil_iff.mpr hcr] at h
            exact absurd rfl h
        exact ⟨K, by omega, hc, fun s hs => (crossData_eq_nil_iff.mp hK) s hs⟩
      · obtain ⟨j, hjK, hc, hmin⟩ := ih hK
        exact ⟨j, by omega, hc, hmin⟩

/-- Shifting the start by `k` steps shifts the crossing sequence. -/
theorem crossData_shift (m : OTM2) (c : OTMConfig) (k : Nat) :
    ∀ (d bnd : Nat),
      crossData m c (k + d) bnd
        = crossData m c k bnd ++ crossData m (OTM2.runK m c k) d bnd := by
  intro d
  induction d with
  | zero => intro bnd; rw [Nat.add_zero]; exact (List.append_nil _).symm
  | succ d ih =>
      intro bnd
      have hstep : crossStep m c (k + d) bnd = crossStep m (OTM2.runK m c k) d bnd := by
        have h1 : OTM2.runK m c (k + d) = OTM2.runK m (OTM2.runK m c k) d :=
          OTM2.runK_add m c k d
        have h2 : OTM2.runK m c (k + d + 1) = OTM2.runK m (OTM2.runK m c k) (d + 1) := by
          rw [show k + d + 1 = k + (d + 1) from by omega, OTM2.runK_add]
        unfold crossStep
        rw [h1, h2]
      rw [show k + (d + 1) = (k + d) + 1 from by omega, crossData_succ, ih bnd,
        hstep, List.append_assoc, crossData_succ]

/-- **The first crossing shape (rightward)**. -/
theorem crossData_first_right {m : OTM2} {c : OTMConfig} {j K bnd : Nat}
    (hj : j < K) (hmin : ∀ s < j, ¬ crosses m c s bnd) (hr : crossesRight m c j bnd) :
    crossData m c K bnd
      = ((OTM2.runK m c (j + 1)).ctrl, 1)
        :: crossData m (OTM2.runK m c (j + 1)) (K - (j + 1)) bnd := by
  have hnil : crossData m c j bnd = [] := crossData_eq_nil_iff.mpr hmin
  have hone : crossData m c (j + 1) bnd = [((OTM2.runK m c (j + 1)).ctrl, 1)] := by
    rw [crossData_succ, hnil, List.nil_append, crossStep_of_right hr]
  have hshift := crossData_shift m c (j + 1) (K - (j + 1)) bnd
  rw [show j + 1 + (K - (j + 1)) = K from by omega] at hshift
  rw [hshift, hone, List.singleton_append]

theorem crossData_first_left {m : OTM2} {c : OTMConfig} {j K bnd : Nat}
    (hj : j < K) (hmin : ∀ s < j, ¬ crosses m c s bnd) (hl : crossesLeft m c j bnd) :
    crossData m c K bnd
      = ((OTM2.runK m c (j + 1)).ctrl, 0)
        :: crossData m (OTM2.runK m c (j + 1)) (K - (j + 1)) bnd := by
  have hnil : crossData m c j bnd = [] := crossData_eq_nil_iff.mpr hmin
  have hone : crossData m c (j + 1) bnd = [((OTM2.runK m c (j + 1)).ctrl, 0)] := by
    rw [crossData_succ, hnil, List.nil_append, crossStep_of_left hl]
  have hshift := crossData_shift m c (j + 1) (K - (j + 1)) bnd
  rw [show j + 1 + (K - (j + 1)) = K from by omega] at hshift
  rw [hshift, hone, List.singleton_append]

/-- **The first crossing is rightward** (the head starts at cell `0 ≤ bnd`). -/
theorem first_cross_right {m : OTM2} {c : OTMConfig} {j bnd : Nat}
    (h0 : (OTM2.runK m c 0).head ≤ bnd) (hj : crosses m c j bnd)
    (hmin : ∀ s < j, ¬ crosses m c s bnd) : crossesRight m c j bnd := by
  rcases hj with hr | hl
  · exact hr
  · exfalso
    obtain ⟨a, b⟩ := crossesLeft_shape hl
    have hleft : (OTM2.runK m c j).head ≤ bnd :=
      staysLeft m c bnd (by simpa using h0) j hmin j (by omega)
    omega

/-- **After a rightward crossing, the next crossing is leftward.** -/
theorem next_cross_left {m : OTM2} {c : OTMConfig} {j k bnd : Nat}
    (hr : crossesRight m c j bnd) (hjk : j < k) (hk : crosses m c k bnd)
    (hmin : ∀ s, j < s → s < k → ¬ crosses m c s bnd) : crossesLeft m c k bnd := by
  have h1 : bnd < (OTM2.runK m c (j + 1)).head := by
    obtain ⟨a, b⟩ := crossesRight_shape hr
    omega
  have hright : bnd < (OTM2.runK m c k).head := by
    by_cases hle : k ≤ j + 1
    · have hke : k = j + 1 := by omega
      subst hke; exact h1
    · exact staysRight m c bnd (j + 1) h1 k (by omega) (fun s hs1 hs2 => hmin s (by omega) hs2)
  rcases hk with hr' | hl'
  · exfalso
    obtain ⟨a, b⟩ := crossesRight_shape hr'
    omega
  · exact hl'

/-- `runK` from a shifted configuration, with the shift made explicit. -/
theorem runK_add_left (m : OTM2) (c : OTMConfig) (k u : Nat) :
    OTM2.runK m (OTM2.runK m c k) u = OTM2.runK m c (k + u) :=
  (OTM2.runK_add m c k u).symm

/-- The step at absolute time `k+u` is the step at relative time `u` of the
shifted run. -/
theorem crossStep_shift (m : OTM2) (c : OTMConfig) (k u bnd : Nat) :
    crossStep m (OTM2.runK m c k) u bnd = crossStep m c (k + u) bnd := by
  have h1 : OTM2.runK m (OTM2.runK m c k) u = OTM2.runK m c (k + u) := runK_add_left m c k u
  have h2 : OTM2.runK m (OTM2.runK m c k) (u + 1) = OTM2.runK m c (k + (u + 1)) :=
    runK_add_left m c k (u + 1)
  unfold crossStep
  rw [h1, h2, show k + (u + 1) = k + u + 1 from by omega]

/-- Crossing is shift-invariant. -/
theorem crosses_shift (m : OTM2) (c : OTMConfig) (k u bnd : Nat) :
    crosses m (OTM2.runK m c k) u bnd ↔ crosses m c (k + u) bnd := by
  have key : ∀ (x : OTMConfig) (w : Nat), crosses m x w bnd ↔ crossStep m x w bnd ≠ [] := by
    intro x w
    constructor
    · intro h hnil
      exact (crossStep_eq_nil_iff.mp hnil) h
    · intro h
      by_cases hc : crosses m x w bnd
      · exact hc
      · exact absurd (crossStep_eq_nil_iff.mpr hc) h
  rw [key, key, crossStep_shift]

/-! ## 7. The iterated splice (closing Gap A) -/

/-- `leftPhase` with the weaker hypothesis `∀ s < t`. -/
theorem leftPhase_lt (m : OTM2) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeLe c1.tape c2.tape bnd →
      (∀ s < t, (OTM2.runK m c2 s).head ≤ bnd) →
      (OTM2.runK m c1 t).ctrl = (OTM2.runK m c2 t).ctrl ∧
      (OTM2.runK m c1 t).head = (OTM2.runK m c2 t).head ∧
      AgreeLe (OTM2.runK m c1 t).tape (OTM2.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := leftPhase_lt m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : (OTM2.runK m c1 t).head ≤ bnd := by
        rw [hprev.2.1]; exact hstay t (by omega)
      rw [runK_succ m c1 t, runK_succ m c2 t]
      exact tick_agree_left m hprev.1 hprev.2.1 hhead hprev.2.2

/-- `rightPhase` with the weaker hypothesis `∀ s < t`. -/
theorem rightPhase_lt (m : OTM2) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeGt c1.tape c2.tape bnd →
      (∀ s < t, bnd < (OTM2.runK m c2 s).head) →
      (OTM2.runK m c1 t).ctrl = (OTM2.runK m c2 t).ctrl ∧
      (OTM2.runK m c1 t).head = (OTM2.runK m c2 t).head ∧
      AgreeGt (OTM2.runK m c1 t).tape (OTM2.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := rightPhase_lt m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : bnd < (OTM2.runK m c1 t).head := by
        rw [hprev.2.1]; exact hstay t (by omega)
      rw [runK_succ m c1 t, runK_succ m c2 t]
      exact tick_agree_right m hprev.1 hprev.2.1 hhead hprev.2.2

/-- The spliced-run state `cS` is linked to the reference states `cF` (left) and
`cG` (right) at the same phase start. -/
def Link (cS cF cG : OTMConfig) (bnd : Nat) : Prop :=
  cS.ctrl = cF.ctrl ∧ cS.head = cF.head ∧ cS.head ≤ bnd ∧ cG.head ≤ bnd ∧
  AgreeLe cS.tape cF.tape bnd ∧ AgreeGt cS.tape cG.tape bnd

/-! ## 8. Gap A closed: the iterated splice -/

/-- The initial link: the spliced tape versus the two reference tapes. -/
theorem link_init (f g : Nat → Bool) (bnd : Nat) :
    Link (initConfig (splice f g bnd)) (initConfig f) (initConfig g) bnd :=
  ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, splice_agree_le f g bnd, splice_agree_gt f g bnd⟩

/-- The base case of the iterated splice: an empty crossing sequence means the
`cF`-run never crosses, so the spliced run shares its (left) phase and accepts
when it accepts. -/
theorem splice_nil_case (m : OTM2) (cS cF cG : OTMConfig) (bnd tf tg : Nat)
    (hlink : Link cS cF cG bnd) (hf : AcceptsAt2 m cF tf)
    (hsf : crossData m cF tf bnd = []) :
    ∃ ts, (OTM2.runK m cS ts).ctrl = 1 := by
  obtain ⟨hctrl, hhead, hleS, hleG, hle, hgt⟩ := hlink
  have hnoc : ∀ s < tf, ¬ crosses m cF s bnd := crossData_eq_nil_iff.mp hsf
  have hleft : ∀ s < tf, (OTM2.runK m cF s).head ≤ bnd :=
    fun s hs => staysLeft m cF bnd (by show cF.head ≤ bnd; rw [← hhead]; exact hleS) tf hnoc s
      (by omega)
  have hph := leftPhase_lt m tf cS cF bnd hctrl hhead hle hleft
  exact ⟨tf, by rw [hph.1]; exact hf.1⟩

/-- **The iterated splice.**  If the runs from `cF` and `cG` accept (at `tf`, `tg`)
and their crossing sequences at `bnd` agree, then any run linked to them at a
phase start reaches control `1`. -/
theorem splice_accepts (m : OTM2) :
    ∀ (n : Nat) (L : List (Nat × Nat)), L.length ≤ n →
      ∀ (cS cF cG : OTMConfig) (bnd tf tg : Nat),
        Link cS cF cG bnd → AcceptsAt2 m cF tf → AcceptsAt2 m cG tg →
        crossData m cF tf bnd = L → crossData m cG tg bnd = L →
        ∃ ts, (OTM2.runK m cS ts).ctrl = 1 := by
  intro n
  induction n with
  | zero =>
      intro L hlen cS cF cG bnd tf tg hlink hf hg hsf hsg
      cases L with
      | nil => exact splice_nil_case m cS cF cG bnd tf tg hlink hf hsf
      | cons q L' => simp at hlen
  | succ n ih =>
      intro L hlen cS cF cG bnd tf tg hlink hf hg hsf hsg
      cases L with
      | nil => exact splice_nil_case m cS cF cG bnd tf tg hlink hf hsf
      | cons p L1 =>
          obtain ⟨hctrl, hhead, hleS, hleG, hle, hgt⟩ := hlink
          have hcFle : cF.head ≤ bnd := by rw [← hhead]; exact hleS
          have hneF : crossData m cF tf bnd ≠ [] := by rw [hsf]; simp
          obtain ⟨tc, htc_lt, hcrossF, hminF⟩ := exists_first_crossing hneF
          have hfR : crossesRight m cF tc bnd :=
            first_cross_right (m := m) (by show cF.head ≤ bnd; exact hcFle) hcrossF hminF
          obtain ⟨hf_cur, hf_next⟩ := crossesRight_shape hfR
          have hsplitF := crossData_first_right (m := m) (c := cF) (j := tc) (K := tf)
            (bnd := bnd) htc_lt hminF hfR
          rw [hsf] at hsplitF
          obtain ⟨hpF, htailF⟩ := List.cons.inj hsplitF
          have hneG : crossData m cG tg bnd ≠ [] := by rw [hsg]; simp
          obtain ⟨tg1, htg1_lt, hcrossG, hminG⟩ := exists_first_crossing hneG
          have hgR : crossesRight m cG tg1 bnd :=
            first_cross_right (m := m) (by show cG.head ≤ bnd; exact hleG) hcrossG hminG
          obtain ⟨hg_cur, hg_next⟩ := crossesRight_shape hgR
          have hsplitG := crossData_first_right (m := m) (c := cG) (j := tg1) (K := tg)
            (bnd := bnd) htg1_lt hminG hgR
          rw [hsg] at hsplitG
          obtain ⟨hpG, htailG⟩ := List.cons.inj hsplitG
          have hq : (OTM2.runK m cF (tc + 1)).ctrl = (OTM2.runK m cG (tg1 + 1)).ctrl := by
            have h1 : p.1 = (OTM2.runK m cF (tc + 1)).ctrl := congrArg Prod.fst hpF
            have h2 : p.1 = (OTM2.runK m cG (tg1 + 1)).ctrl := congrArg Prod.fst hpG
            rw [← h1, ← h2]
          have hleftF : ∀ s < tc + 1, (OTM2.runK m cF s).head ≤ bnd := by
            intro s hs
            by_cases hst : s < tc
            · exact staysLeft m cF bnd (by show cF.head ≤ bnd; exact hcFle) tc hminF s (by omega)
            · have hse : s = tc := by omega
              subst hse
              rw [hf_cur]
              exact Nat.le_refl _
          have hS1 := leftPhase_lt m (tc + 1) cS cF bnd hctrl hhead hle hleftF
          have hrightS : AgreeGt (OTM2.runK m cS (tc + 1)).tape
              (OTM2.runK m cG (tg1 + 1)).tape bnd := by
            intro k hk
            have hA : AgreeGt (OTM2.runK m cS (tc + 1)).tape cS.tape bnd :=
              leftPhase_preserves_gt m cS bnd (tc + 1) (fun s hs => by
                have hph := leftPhase_lt m s cS cF bnd hctrl hhead hle
                  (fun s' hs' => hleftF s' (by omega))
                rw [hph.2.1]
                exact hleftF s hs)
            have hB : AgreeGt (OTM2.runK m cG (tg1 + 1)).tape cG.tape bnd :=
              leftPhase_preserves_gt m cG bnd (tg1 + 1) (fun s hs => by
                by_cases hst : s < tg1
                · exact staysLeft m cG bnd (by show cG.head ≤ bnd; exact hleG) tg1 hminG s (by omega)
                · have hse : s = tg1 := by omega
                  subst hse
                  rw [hg_cur]
                  exact Nat.le_refl _)
            exact (hA k hk).trans ((hgt k hk).trans (hB k hk).symm)
          cases L1 with
          | nil =>
              have htailG0 : crossData m (OTM2.runK m cG (tg1 + 1)) (tg - (tg1 + 1)) bnd = [] := by
                rw [← htailG]
              have hnocG : ∀ s, tg1 < s → s < tg → ¬ crosses m cG s bnd := by
                intro s hs1 hs2
                have h1 := crossData_eq_nil_iff.mp htailG0 (s - (tg1 + 1)) (by omega)
                rw [crosses_shift, show tg1 + 1 + (s - (tg1 + 1)) = s from by omega] at h1
                exact h1
              have hstayG : ∀ s < tg - (tg1 + 1),
                  bnd < (OTM2.runK m (OTM2.runK m cG (tg1 + 1)) s).head := by
                intro s hs
                rw [runK_add_left m cG (tg1 + 1) s]
                exact staysRight m cG bnd (tg1 + 1) (by rw [hg_next]; omega) (tg1 + 1 + s)
                  (by omega) (fun u hu1 hu2 => hnocG u (by omega) (by omega))
              have hph2 := rightPhase_lt m (tg - (tg1 + 1))
                (OTM2.runK m cS (tc + 1)) (OTM2.runK m cG (tg1 + 1)) bnd
                (by rw [hS1.1, hq])
                (by rw [hS1.2.1, hf_next, hg_next])
                hrightS hstayG
              have hd : tg1 + 1 + (tg - (tg1 + 1)) = tg := by omega
              refine ⟨tc + 1 + (tg - (tg1 + 1)), ?_⟩
              rw [show tc + 1 + (tg - (tg1 + 1)) = (tc + 1) + (tg - (tg1 + 1)) from rfl,
                OTM2.runK_add m cS (tc + 1) (tg - (tg1 + 1)), hph2.1]
              rw [← OTM2.runK_add m cG (tg1 + 1) (tg - (tg1 + 1)), hd]
              exact hg.1
          | cons p2 L2 =>
              have htailGne : crossData m (OTM2.runK m cG (tg1 + 1)) (tg - (tg1 + 1)) bnd ≠ [] := by
                rw [← htailG]; simp
              obtain ⟨jg, hjg_lt, hcrossG2, hminG2⟩ := exists_first_crossing htailGne
              have hgstart : bnd < (OTM2.runK m (OTM2.runK m cG (tg1 + 1)) 0).head := by
                show bnd < (OTM2.runK m cG (tg1 + 1)).head
                rw [hg_next]; omega
              have hgL : crossesLeft m (OTM2.runK m cG (tg1 + 1)) jg bnd :=
                first_cross_left (m := m) hgstart hcrossG2 hminG2
              obtain ⟨hg2_next, hg2_cur⟩ := crossesLeft_shape hgL
              have hsplitG2 := crossData_first_left (m := m) (c := OTM2.runK m cG (tg1 + 1))
                (j := jg) (K := tg - (tg1 + 1)) (bnd := bnd) hjg_lt hminG2 hgL
              rw [← htailG] at hsplitG2
              obtain ⟨hp2G, htailG2⟩ := List.cons.inj hsplitG2
              have htailFne : crossData m (OTM2.runK m cF (tc + 1)) (tf - (tc + 1)) bnd ≠ [] := by
                rw [← htailF]; simp
              obtain ⟨jf, hjf_lt, hcrossF2, hminF2⟩ := exists_first_crossing htailFne
              have hfstart : bnd < (OTM2.runK m (OTM2.runK m cF (tc + 1)) 0).head := by
                show bnd < (OTM2.runK m cF (tc + 1)).head
                rw [hf_next]; omega
              have hfL : crossesLeft m (OTM2.runK m cF (tc + 1)) jf bnd :=
                first_cross_left (m := m) hfstart hcrossF2 hminF2
              obtain ⟨hf2_next, hf2_cur⟩ := crossesLeft_shape hfL
              have hsplitF2 := crossData_first_left (m := m) (c := OTM2.runK m cF (tc + 1))
                (j := jf) (K := tf - (tc + 1)) (bnd := bnd) hjf_lt hminF2 hfL
              rw [← htailF] at hsplitF2
              obtain ⟨hp2F, htailF2⟩ := List.cons.inj hsplitF2
              have hnocG2 : ∀ s, tg1 < s → s < tg1 + 1 + jg → ¬ crosses m cG s bnd := by
                intro s hs1 hs2
                have h1 := hminG2 (s - (tg1 + 1)) (by omega)
                rw [crosses_shift, show tg1 + 1 + (s - (tg1 + 1)) = s from by omega] at h1
                exact h1
              have hnocF2 : ∀ s, tc < s → s < tc + 1 + jf → ¬ crosses m cF s bnd := by
                intro s hs1 hs2
                have h1 := hminF2 (s - (tc + 1)) (by omega)
                rw [crosses_shift, show tc + 1 + (s - (tc + 1)) = s from by omega] at h1
                exact h1
              have hstayG : ∀ s < jg + 1,
                  bnd < (OTM2.runK m (OTM2.runK m cG (tg1 + 1)) s).head := by
                intro s hs
                by_cases hsj : s < jg
                · rw [runK_add_left m cG (tg1 + 1) s]
                  exact staysRight m cG bnd (tg1 + 1) (by rw [hg_next]; omega) (tg1 + 1 + s)
                    (by omega) (fun u hu1 hu2 => hnocG2 u (by omega) (by omega))
                · have hse : s = jg := by omega
                  subst hse
                  rw [hg2_cur]
                  exact Nat.lt_succ_self bnd
              have hc1 : (OTM2.runK m cS (tc + 1)).ctrl = (OTM2.runK m cG (tg1 + 1)).ctrl := by
                rw [hS1.1, hq]
              have hh1 : (OTM2.runK m cS (tc + 1)).head = (OTM2.runK m cG (tg1 + 1)).head := by
                rw [hS1.2.1, hf_next, hg_next]
              have hph2 := rightPhase_lt m (jg + 1)
                (OTM2.runK m cS (tc + 1)) (OTM2.runK m cG (tg1 + 1)) bnd hc1 hh1 hrightS hstayG
              have hS2head : (OTM2.runK m (OTM2.runK m cS (tc + 1)) (jg + 1)).head = bnd := by
                rw [hph2.2.1, hg2_next]
              have hctrl2 : (OTM2.runK m (OTM2.runK m cS (tc + 1)) (jg + 1)).ctrl
                  = (OTM2.runK m (OTM2.runK m cF (tc + 1)) (jf + 1)).ctrl :=
                hph2.1.trans ((congrArg Prod.fst hp2G).symm.trans (congrArg Prod.fst hp2F))
              have hhead2 : (OTM2.runK m (OTM2.runK m cS (tc + 1)) (jg + 1)).head
                  = (OTM2.runK m (OTM2.runK m cF (tc + 1)) (jf + 1)).head := by
                rw [hS2head, hf2_next]
              have hleft2 : AgreeLe (OTM2.runK m (OTM2.runK m cS (tc + 1)) (jg + 1)).tape
                  (OTM2.runK m (OTM2.runK m cF (tc + 1)) (jf + 1)).tape bnd := by
                intro k hk
                have a1 : (OTM2.runK m (OTM2.runK m cS (tc + 1)) (jg + 1)).tape k
                    = (OTM2.runK m cS (tc + 1)).tape k :=
                  rightPhase_preserves_le m (OTM2.runK m cS (tc + 1)) bnd (jg + 1)
                    (fun s hs => by
                      have hh := (rightPhase_lt m s (OTM2.runK m cS (tc + 1))
                        (OTM2.runK m cG (tg1 + 1)) bnd hc1 hh1 hrightS
                        (fun s' hs' => hstayG s' (by omega))).2.1
                      rw [hh]
                      exact hstayG s (by omega)) k hk
                have a2 : (OTM2.runK m cS (tc + 1)).tape k = (OTM2.runK m cF (tc + 1)).tape k :=
                  hS1.2.2 k hk
                have a3 : (OTM2.runK m (OTM2.runK m cF (tc + 1)) (jf + 1)).tape k
                    = (OTM2.runK m cF (tc + 1)).tape k :=
                  rightPhase_preserves_le m (OTM2.runK m cF (tc + 1)) bnd (jf + 1)
                    (fun s hs => by
                      rw [runK_add_left m cF (tc + 1) s]
                      exact staysRight m cF bnd (tc + 1) (by rw [hf_next]; omega) (tc + 1 + s)
                        (by omega) (fun u hu1 hu2 => hnocF2 u (by omega) (by omega))) k hk
                exact a1.trans (a2.trans a3.symm)
              have hlink2 : Link (OTM2.runK m (OTM2.runK m cS (tc + 1)) (jg + 1))
                  (OTM2.runK m (OTM2.runK m cF (tc + 1)) (jf + 1))
                  (OTM2.runK m (OTM2.runK m cG (tg1 + 1)) (jg + 1)) bnd :=
                ⟨hctrl2, hhead2, by rw [hS2head]; exact Nat.le_refl _, by rw [hg2_next]; exact Nat.le_refl _,
                  hleft2, hph2.2.2⟩
              have hf1 : AcceptsAt2 m (OTM2.runK m cF (tc + 1)) (tf - (tc + 1)) :=
                AcceptsAt2_shift hf (by omega)
              have hg1 : AcceptsAt2 m (OTM2.runK m cG (tg1 + 1)) (tg - (tg1 + 1)) :=
                AcceptsAt2_shift hg (by omega)
              have haccF2 : AcceptsAt2 m (OTM2.runK m (OTM2.runK m cF (tc + 1)) (jf + 1))
                  ((tf - (tc + 1)) - (jf + 1)) := AcceptsAt2_shift hf1 (by omega)
              have haccG2 : AcceptsAt2 m (OTM2.runK m (OTM2.runK m cG (tg1 + 1)) (jg + 1))
                  ((tg - (tg1 + 1)) - (jg + 1)) := AcceptsAt2_shift hg1 (by omega)
              have hlen2 : L2.length ≤ n := by
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨ts, hts⟩ := ih L2 hlen2
                (OTM2.runK m (OTM2.runK m cS (tc + 1)) (jg + 1))
                (OTM2.runK m (OTM2.runK m cF (tc + 1)) (jf + 1))
                (OTM2.runK m (OTM2.runK m cG (tg1 + 1)) (jg + 1)) bnd
                ((tf - (tc + 1)) - (jf + 1)) ((tg - (tg1 + 1)) - (jg + 1))
                hlink2 haccF2 haccG2 htailF2.symm htailG2.symm
              refine ⟨tc + 1 + (jg + 1) + ts, ?_⟩
              rw [OTM2.runK_add m cS (tc + 1 + (jg + 1)) ts,
                OTM2.runK_add m cS (tc + 1) (jg + 1)]
              exact hts

/-! ## 8b. Gap B: the palindrome family and the palindrome bound -/

/-- The crossing-sequence entries have control `< states`. -/
theorem crossData_ctrl_lt {m : OTM2} {c : OTMConfig} (h0 : c.ctrl < m.states) :
    ∀ (K bnd : Nat), ∀ p ∈ crossData m c K bnd, p.1 < m.states := by
  intro K
  induction K with
  | zero => intro bnd p hp; simp [crossData] at hp
  | succ K ih =>
      intro bnd p hp
      rw [crossData_succ, List.mem_append] at hp
      rcases hp with hp | hp
      · exact ih bnd p hp
      · unfold crossStep at hp
        split at hp
        · simp only [List.mem_singleton] at hp
          rw [hp]
          exact OTM2.runK_ctrl_lt m c h0 (K + 1)
        · split at hp
          · simp only [List.mem_singleton] at hp
            rw [hp]
            exact OTM2.runK_ctrl_lt m c h0 (K + 1)
          · simp at hp

/-- The crossing-sequence directions are `< 2`. -/
theorem crossData_dir_lt {m : OTM2} {c : OTMConfig} :
    ∀ (K bnd : Nat), ∀ p ∈ crossData m c K bnd, p.2 < 2 := by
  intro K
  induction K with
  | zero => intro bnd p hp; simp [crossData] at hp
  | succ K ih =>
      intro bnd p hp
      rw [crossData_succ, List.mem_append] at hp
      rcases hp with hp | hp
      · exact ih bnd p hp
      · unfold crossStep at hp
        split at hp
        · simp only [List.mem_singleton] at hp
          rw [hp]
          simp
        · split at hp
          · simp only [List.mem_singleton] at hp
            rw [hp]
            simp
          · simp at hp

/-- Hennie's palindrome family on an infinite Boolean tape:
`x 1^(2m) x̄` of length `4m` (cells `[0,m)` are `x`, `[m,3m)` is the `1`-block,
`[3m,4m)` is the reverse of `x`, and the tape is `false` beyond `4m`). -/
def palTape (m x : Nat) : Nat → Bool :=
  fun k =>
    if k < m then Nat.testBit x k
    else if k < 3 * m then true
    else if k < 4 * m then Nat.testBit x (4 * m - 1 - k)
    else false

/-- **Gap A, stated precisely as a `Prop`** (not an axiom), for `OTM2`. -/
def SpliceProperty2 (m : OTM2) (bnd : Nat) : Prop :=
  ∀ (f g : Nat → Bool) (tf tg : Nat),
    AcceptsAt2 m (initConfig f) tf → AcceptsAt2 m (initConfig g) tg →
    crossData m (initConfig f) tf bnd = crossData m (initConfig g) tg bnd →
    ∃ ts, (OTM2.runK m (initConfig (splice f g bnd)) ts).ctrl = 1

/-- **Gap A is closed for `OTM2`**: the splice property holds for every machine
and boundary. -/
theorem spliceProperty_holds2 (m : OTM2) (bnd : Nat) : SpliceProperty2 m bnd := by
  intro f g tf tg hf hg hseq
  exact splice_accepts m (crossData m (initConfig f) tf bnd).length
    (crossData m (initConfig f) tf bnd) (Nat.le_refl _)
    (initConfig (splice f g bnd)) (initConfig f) (initConfig g) bnd tf tg
    (link_init f g bnd) hf hg rfl hseq.symm

/-- **The palindrome bound, conditional on Gap A**, for `OTM2`. -/
theorem palindrome_bound2 (mm : OTM2) (m T : Nat)
    (hsp : SpliceProperty2 mm (2 * m))
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    2 ^ m ≤ 2 * (2 * mm.states + 2) ^ (T + 1) := by
  classical
  let tfOf : Nat → Nat := fun x => if h : x < 2 ^ m then (hacc x h).choose else 0
  have htf_le : ∀ x (hx : x < 2 ^ m), tfOf x ≤ T := by
    intro x hx
    have e : tfOf x = (hacc x hx).choose := by unfold tfOf; rw [dif_pos hx]
    rw [e]
    exact (hacc x hx).choose_spec.1
  have haccAt : ∀ x (hx : x < 2 ^ m), AcceptsAt2 mm (initConfig (palTape m x)) (tfOf x) := by
    intro x hx
    have e : tfOf x = (hacc x hx).choose := by unfold tfOf; rw [dif_pos hx]
    rw [e]
    exact (hacc x hx).choose_spec.2
  let seqOf : Nat → List (Nat × Nat) :=
    fun x => crossData mm (initConfig (palTape m x)) (tfOf x) (2 * m)
  let S : List (List (Nat × Nat)) := (List.range (2 ^ m)).map seqOf
  have hSlen : S.length = 2 ^ m := by simp [S]
  have hSnd : S.Nodup := by
    refine nodup_map seqOf (List.range (2 ^ m)) List.nodup_range ?_
    intro x hx y hy heq
    rw [List.mem_range] at hx hy
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      exact hrej x y hx hy hxy
        (hsp (palTape m x) (palTape m y) (tfOf x) (tfOf y)
          (haccAt x hx) (haccAt y hy) heq)
  have hentry : ∀ l ∈ S, ∀ p ∈ l, p.1 < mm.states ∧ p.2 < 2 := by
    intro l hl p hp
    obtain ⟨x, _hx, rfl⟩ := List.mem_map.mp hl
    exact ⟨crossData_ctrl_lt (m := mm) (c := initConfig (palTape m x))
              (by show (0 : Nat) < mm.states; exact mm.statesPos) (tfOf x) (2 * m) p hp,
           crossData_dir_lt (m := mm) (c := initConfig (palTape m x)) (tfOf x) (2 * m) p hp⟩
  have hlen : ∀ l ∈ S, l.length ≤ T := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    rw [List.mem_range] at hx
    have h1 : (crossData mm (initConfig (palTape m x)) (tfOf x) (2 * m)).length ≤ tfOf x :=
      crossData_length_le mm _ (tfOf x) (2 * m)
    have h2 := htf_le x hx
    exact Nat.le_trans h1 h2
  exact pigeonhole_crossing_sequences S hSlen hSnd hentry hlen

/-- From `2^m ≤ 2 * B^(T+1)` conclude the logarithmic form. -/
theorem pow_bound_log {B T m : Nat} (hB : 2 ≤ B) (h : 2 ^ m ≤ 2 * B ^ (T + 1)) :
    m ≤ (T + 1) * (Nat.log2 B + 1) + 1 := by
  have hBle : B ≤ 2 ^ (Nat.log2 B + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hpow : B ^ (T + 1) ≤ 2 ^ ((Nat.log2 B + 1) * (T + 1)) := by
    calc B ^ (T + 1) ≤ (2 ^ (Nat.log2 B + 1)) ^ (T + 1) := Nat.pow_le_pow_left hBle _
      _ = 2 ^ ((Nat.log2 B + 1) * (T + 1)) := (Nat.pow_mul ..).symm
  have h2 : 2 * B ^ (T + 1) ≤ 2 ^ ((T + 1) * (Nat.log2 B + 1) + 1) := by
    have hm := Nat.mul_le_mul_left 2 hpow
    rw [show (Nat.log2 B + 1) * (T + 1) = (T + 1) * (Nat.log2 B + 1) from
      Nat.mul_comm _ _] at hm
    calc 2 * B ^ (T + 1) ≤ 2 * 2 ^ ((T + 1) * (Nat.log2 B + 1)) := hm
      _ = 2 ^ ((T + 1) * (Nat.log2 B + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans h h2)

/-- **The palindrome bound in logarithmic form** for `OTM2`. -/
theorem palindrome_bound_log2 (mm : OTM2) (m T : Nat)
    (hsp : SpliceProperty2 mm (2 * m))
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    m ≤ (T + 1) * (Nat.log2 (2 * mm.states + 2) + 1) + 1 :=
  pow_bound_log (by omega) (palindrome_bound2 mm m T hsp hacc hrej)

/-- **The palindrome bound, UNCONDITIONAL** for `OTM2` (Gap A is discharged by
`spliceProperty_holds2`). -/
theorem palindrome_bound_uncond2 (mm : OTM2) (m T : Nat)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    2 ^ m ≤ 2 * (2 * mm.states + 2) ^ (T + 1) :=
  palindrome_bound2 mm m T (spliceProperty_holds2 mm (2 * m)) hacc hrej

/-- **The palindrome time lower bound, UNCONDITIONAL, in logarithmic form**. -/
theorem palindrome_time_lower2 (mm : OTM2) (m T : Nat)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    m ≤ (T + 1) * (Nat.log2 (2 * mm.states + 2) + 1) + 1 :=
  palindrome_bound_log2 mm m T (spliceProperty_holds2 mm (2 * m)) hacc hrej

/-- **Red-team: the bound bites at `m = 7`, `states = 2`.** -/
theorem palindrome_bound_bites :
    ¬ (2 ^ 7 ≤ 2 * (2 * 2 + 2) ^ (1 + 1)) := by decide

/-- **Red-team: and it is met at `T = 2`.** -/
theorem palindrome_bound_met :
    2 ^ 7 ≤ 2 * (2 * 2 + 2) ^ (2 + 1) := by decide

/-- **Red-team: at `m = 3`, `states = 2` the inequality holds even for `T = 0`.** -/
theorem palindrome_bound_small :
    2 ^ 3 ≤ 2 * (2 * 2 + 2) ^ (0 + 1) := by decide

/-- **Red-team check for the palindrome distinctness at `m = 2`.** -/
theorem splice_pal_check :
    splice (palTape 2 1) (palTape 2 2) (2 * 2) 0
      ≠ splice (palTape 2 1) (palTape 2 2) (2 * 2) 7 := by decide

/-- **Red-team check for the palindrome distinctness at `m = 3`.** -/
theorem splice_pal_check_three :
    splice (palTape 3 3) (palTape 3 5) (2 * 3) 1
      ≠ splice (palTape 3 3) (palTape 3 5) (2 * 3) 10 := by decide

/-- **Red-team check: the members themselves are palindromes.** -/
theorem palTape_check :
    (∀ k < 8, palTape 2 1 k = palTape 2 1 (7 - k)) := by decide

/-! ## 9. The non-vacuity witness: an explicit `OTM2` satisfying `hacc ∧ hrej` at `m = 1` -/

/-- The witness machine's transition table.  Control meanings:
`0` start, `1` accept, `2` reject, `3`/`4` walking right after reading cell `0`
(`false`/`true`), `5`/`6` after verifying cell `1`, `7`/`8` at cell `3` comparing
it with cell `0`, `9`/`10` checking cell `4` is `false` after a match.
It accepts iff cell `3 = cell 0` (with cells `1, 2` verified `true` and cell `4`
verified `false`) — exactly the `m = 1` palindrome test `x 1 1 x` versus a
splice `x 1 1 y` with `x ≠ y`. -/
def mm1Delta (c : Nat) (b : Bool) : Nat × Nat × Bool :=
  match c with
  | 0 => if b then (4, 1, b) else (3, 1, b)
  | 3 => if b then (5, 1, b) else (2, 2, b)
  | 4 => if b then (6, 1, b) else (2, 2, b)
  | 5 => if b then (7, 1, b) else (2, 2, b)
  | 6 => if b then (8, 1, b) else (2, 2, b)
  | 7 => if b then (2, 2, b) else (9, 1, b)
  | 8 => if b then (10, 1, b) else (2, 2, b)
  | 9 => if b then (2, 2, b) else (1, 2, b)
  | 10 => if b then (2, 2, b) else (1, 2, b)
  | c => (c, 2, b)

/-- The witness machine: 11 states, halt set `{1, 2}`. -/
def mm1 : OTM2 where
  states := 11
  delta := mm1Delta
  work := 1
  statesPos := by decide
  ctrlOk := by
    intro c bit hc
    unfold mm1Delta
    split <;> (try split) <;> simp_all <;> omega
  haltAbsorb := by
    intro c bit h hc
    rcases h with rfl | rfl <;> simp [mm1Delta]

/-- **Every listed control is a running control** (`≥ 3`), so reaching one of
them is not a halt. -/
theorem notHalt_of_ne {x : Nat} (h : ¬(x = 1 ∨ x = 2)) : ¬ IsHalt x := h

/-- A machine that reaches control `2` at time `t0`, having never reached `1`
before, never reaches `1` at all (control `2` is absorbing). -/
theorem rejectsAt2 (m : OTM2) (c : OTMConfig) (hc : c.ctrl < m.states) (t0 : Nat)
    (h2 : (OTM2.runK m c t0).ctrl = 2) (hpre : ∀ s < t0, (OTM2.runK m c s).ctrl ≠ 1) :
    ¬ ∃ t, (OTM2.runK m c t).ctrl = 1 := by
  rintro ⟨t, ht⟩
  by_cases h : t < t0
  · exact hpre t h ht
  · have habs := OTM2.runK_ctrl_halt_eq m c t0 (Or.inr h2)
      (h2 ▸ OTM2.runK_ctrl_lt m c hc t0) (t - t0)
    rw [show t0 + (t - t0) = t from by omega, h2] at habs
    omega

/-- **Acceptance at `m = 1`**: both members (`0110` for `x = 0`, `1111` for
`x = 1`) are accepted within 5 steps. -/
theorem mm1_hacc :
    ∀ x, x < 2 ^ 1 → ∃ tf, tf ≤ 5 ∧ AcceptsAt2 mm1 (initConfig (palTape 1 x)) tf := by
  intro x hx
  have hx2 : x < 2 := by simpa using hx
  have hx01 : x = 0 ∨ x = 1 := by omega
  rcases hx01 with rfl | rfl
  · refine ⟨5, by decide, ?_, ?_⟩
    · decide
    · intro s hs
      have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact notHalt_of_ne (by decide)
  · refine ⟨5, by decide, ?_, ?_⟩
    · decide
    · intro s hs
      have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl | rfl <;> exact notHalt_of_ne (by decide)

/-- **Rejection of every splice at `m = 1`**: the two splices `0111` and `1110`
both reach the reject control `2` at time `4` and never accept. -/
theorem mm1_hrej :
    ∀ x y, x < 2 ^ 1 → y < 2 ^ 1 → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm1 (initConfig (splice (palTape 1 x) (palTape 1 y) (2 * 1))) t).ctrl = 1 := by
  intro x y hx hy hxy
  have hx2 : x < 2 := by simpa using hx
  have hy2 : y < 2 := by simpa using hy
  have hx01 : x = 0 ∨ x = 1 := by omega
  have hy01 : y = 0 ∨ y = 1 := by omega
  rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl
  · exact absurd rfl hxy
  · refine rejectsAt2 mm1 (initConfig (splice (palTape 1 0) (palTape 1 1) (2 * 1)))
      (by decide) 4 (by decide) ?_
    intro s hs
    have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · refine rejectsAt2 mm1 (initConfig (splice (palTape 1 1) (palTape 1 0) (2 * 1)))
      (by decide) 4 (by decide) ?_
    intro s hs
    have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · exact absurd rfl hxy

/-- **The premises of the palindrome bound are non-vacuous in `OTM2`**: there is
a machine and a palindrome instance (`m = 1`, `T = 5`) satisfying both `hacc`
and `hrej` of `palindrome_bound_uncond2`.  This is the anti-vacuity certificate
for the port; kernel `decide` over the four tapes and their first steps. -/
theorem m2_premises_nonvacuous :
    ∃ (mm : OTM2) (m T : Nat), 1 ≤ m ∧
      (∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf) ∧
      (∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
        ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :=
  ⟨mm1, 1, 5, by decide, mm1_hacc, mm1_hrej⟩

/-! ## 10. Axiom profile -/

#print axioms runK_succ
#print axioms crossesRight_shape
#print axioms crossData_length_le
#print axioms leftPhase
#print axioms rightPhase
#print axioms splice_cross_once
#print axioms count_short_sequences
#print axioms log2_count_short_sequences
#print axioms pigeonhole_crossing_sequences
#print axioms acceptsAt2_iff
#print axioms AcceptsAt2_shift
#print axioms exists_first_crossing
#print axioms crosses_shift
#print axioms splice_accepts
#print axioms spliceProperty_holds2
#print axioms palindrome_bound2
#print axioms palindrome_bound_log2
#print axioms palindrome_bound_uncond2
#print axioms palindrome_time_lower2
#print axioms palindrome_bound_bites
#print axioms palindrome_bound_met
#print axioms palindrome_bound_small
#print axioms splice_pal_check
#print axioms splice_pal_check_three
#print axioms palTape_check
#print axioms notHalt_of_ne
#print axioms rejectsAt2
#print axioms mm1_hacc
#print axioms mm1_hrej
#print axioms m2_premises_nonvacuous

/-! ## 11. Naming aliases matching the port table -/

/-- Alias: `crossesRight` for `OTM2`. -/
abbrev crossesRight2 := @crossesRight
/-- Alias: `crossesLeft` for `OTM2`. -/
abbrev crossesLeft2 := @crossesLeft
/-- Alias: `crosses` for `OTM2`. -/
abbrev crosses2 := @crosses
/-- Alias: `crossData` for `OTM2`. -/
abbrev crossData2 := @crossData

/-! ## 12. Round 2 (hy4 round-9 red team): the premises force `T ≥ 3m` -/

/-- **Mirror lemma.**  Two configurations with the same control and head, whose
tapes agree on the cells `< K`, have runs that agree on `(ctrl, head, tape < K)`
at every step `t` for which the reference run's head stays `< K`.  (This is
`leftPhase` at boundary `K - 1`, stated for the open range `< K`.) -/
theorem mirror_agree_lt (m : OTM2) (t K : Nat) (c1 c2 : OTMConfig)
    (hc : c1.ctrl = c2.ctrl) (hh : c1.head = c2.head)
    (ht : ∀ k, k < K → c1.tape k = c2.tape k)
    (hstay : ∀ s ≤ t, (OTM2.runK m c2 s).head < K) :
    (OTM2.runK m c1 t).ctrl = (OTM2.runK m c2 t).ctrl ∧
    (OTM2.runK m c1 t).head = (OTM2.runK m c2 t).head ∧
    ∀ k, k < K → (OTM2.runK m c1 t).tape k = (OTM2.runK m c2 t).tape k := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; exact absurd (hstay 0 (Nat.zero_le t)) (Nat.not_lt_zero _)
    · exact h
  have hbnd : ∀ s ≤ t, (OTM2.runK m c2 s).head ≤ K - 1 := by
    intro s hs; have := hstay s hs; omega
  have h := leftPhase m t c1 c2 (K - 1) hc hh (fun k hk => ht k (by omega)) hbnd
  exact ⟨h.1, h.2.1, fun k hk => h.2.2 k (by omega)⟩

/-- Inside the `1`-block of `palTape` the tape reads `true`. -/
theorem palTape_of_block (m x k : Nat) (h1 : m ≤ k) (h2 : k < 3 * m) :
    palTape m x k = true := by
  unfold palTape
  rw [if_neg (by omega), if_pos h2]

/-- **The splice agrees with its first member below `3m`.**  For `k < 3m` the
splice at the centre boundary `2m` equals `palTape m x k`: for `k ≤ 2m` it is
the first member by definition, and for `2m < k < 3m` both sides sit in the
`1`-block. -/
theorem splice_pal_agree_lt (m x y k : Nat) (hk : k < 3 * m) :
    splice (palTape m x) (palTape m y) (2 * m) k = palTape m x k := by
  by_cases h : k ≤ 2 * m
  · rw [splice_le h]
  · rw [splice_gt (by omega)]
    have h1 : m ≤ k := by omega
    rw [palTape_of_block m y k h1 hk, palTape_of_block m x k h1 hk]

/-- **Every satisfier of the palindrome premises needs `T ≥ 3m`.**  Take the
member `x* = 2^(m-1)` and the splice with `y = 0`: they agree on all cells
`< 3m`, and an accepting run of length `tf ≤ T < 3m` never leaves `[0, 3m)`
(the head moves by at most one cell per step from cell `0`).  The mirror lemma
then makes the splice run accept too, contradicting `hrej`. -/
theorem satisfier_time_lower (mm : OTM2) (m T : Nat) (hm : 1 ≤ m)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    3 * m ≤ T := by
  rcases Nat.lt_or_ge T (3 * m) with hlt | hge
  · exfalso
    have hx : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hne : 2 ^ (m - 1) ≠ 0 := by
      have := Nat.two_pow_pos (m - 1); omega
    have hy : 0 < 2 ^ m := Nat.two_pow_pos m
    obtain ⟨tf, htfT, haccAt⟩ := hacc (2 ^ (m - 1)) hx
    apply hrej (2 ^ (m - 1)) 0 hx hy hne
    refine ⟨tf, ?_⟩
    have hstay : ∀ s ≤ tf, (OTM2.runK mm (initConfig (palTape m (2 ^ (m - 1)))) s).head < 3 * m := by
      intro s hs
      have h1 := runK_head_le mm (initConfig (palTape m (2 ^ (m - 1)))) s
      show (OTM2.runK mm (initConfig (palTape m (2 ^ (m - 1)))) s).head < 3 * m
      have hhead : (initConfig (palTape m (2 ^ (m - 1)))).head = 0 := rfl
      rw [hhead] at h1
      omega
    have hmir := mirror_agree_lt mm tf (3 * m)
      (initConfig (splice (palTape m (2 ^ (m - 1))) (palTape m 0) (2 * m)))
      (initConfig (palTape m (2 ^ (m - 1)))) rfl rfl
      (fun k hk => splice_pal_agree_lt m (2 ^ (m - 1)) 0 k hk) hstay
    rw [hmir.1]
    exact haccAt.1
  · exact hge

/-- **Subsumption**: `3m ≤ T` alone already implies the crossing bound
`2^m ≤ 2·(2Q+2)^(T+1)` (for `Q ≥ 1`).  Hence the pigeonhole bound never bites
where the premises are satisfiable. -/
theorem bound_of_satisfier_time (mm : OTM2) (m T : Nat) (h3m : 3 * m ≤ T) :
    2 ^ m ≤ 2 * (2 * mm.states + 2) ^ (T + 1) := by
  have hQ : 1 ≤ mm.states := mm.statesPos
  have hB : 4 ≤ 2 * mm.states + 2 := by omega
  have hmT : m ≤ T + 1 := by omega
  have h1 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide : 2 ≤ 4) m
  have h2 : 4 ^ m ≤ 4 ^ (T + 1) := Nat.pow_le_pow_right (by decide : 0 < 4) hmT
  have h3 : 4 ^ (T + 1) ≤ (2 * mm.states + 2) ^ (T + 1) := Nat.pow_le_pow_left hB _
  have h4 : (2 * mm.states + 2) ^ (T + 1) ≤ 2 * (2 * mm.states + 2) ^ (T + 1) := by omega
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

/-- **The premises imply the crossing bound** (corollary of subsumption): the
content of `palindrome_bound_uncond2` under its own hypotheses is `T ≥ 3m`. -/
theorem bound_of_premises (mm : OTM2) (m T : Nat) (hm : 1 ≤ m)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    2 ^ m ≤ 2 * (2 * mm.states + 2) ^ (T + 1) :=
  bound_of_satisfier_time mm m T (satisfier_time_lower mm m T hm hacc hrej)

/-! ### 12b. The `m = 2` kernel witness `mm2` (`states = 35`) -/

/-- One phase of `mm2`: `p = 2·b0 + b1` packs the prefix bits, `ph ∈ 0..7` the
phase.  Phases: `1` stores `b1`, `2..5` verify cells `2..5` are `true`, `6`
compares cell `6` with `b1`, `7` compares cell `7` with `b0`. -/
def mm2Step (p ph : Nat) (b : Bool) : Nat × Nat × Bool :=
  match ph with
  | 0 => (3 + 8 * p + 1, 1, b)
  | 1 => (3 + 8 * ((p / 2) * 2 + (if b then 1 else 0)) + 2, 1, b)
  | 2 => if b then (3 + 8 * p + 3, 1, b) else (2, 2, b)
  | 3 => if b then (3 + 8 * p + 4, 1, b) else (2, 2, b)
  | 4 => if b then (3 + 8 * p + 5, 1, b) else (2, 2, b)
  | 5 => if b then (3 + 8 * p + 6, 1, b) else (2, 2, b)
  | 6 => if b = decide (p % 2 = 1) then (3 + 8 * p + 7, 1, b) else (2, 2, b)
  | 7 => if b = decide (p / 2 = 1) then (1, 2, b) else (2, 2, b)
  | _ => (2, 2, b)

/-- Every `mm2Step` output is a valid control (`< 35`) when `p ≤ 3`, `ph ≤ 7`. -/
theorem mm2Step_lt (p ph : Nat) (b : Bool) (hp : p ≤ 3) (hph : ph ≤ 7) :
    (mm2Step p ph b).1 < 35 := by
  unfold mm2Step
  split <;> (try split) <;> simp_all <;> omega

/-- The witness machine's transition table: control `0` starts, `1` accepts,
`2` rejects, and `3 + 8·p + ph` is the packed running control. -/
def mm2Delta (c : Nat) (b : Bool) : Nat × Nat × Bool :=
  if c = 0 then (3 + 16 * (if b then 1 else 0) + 1, 1, b)
  else if c = 1 ∨ c = 2 then (c, 2, b)
  else if c < 35 then mm2Step ((c - 3) / 8) ((c - 3) % 8) b
  else (c, 2, b)

/-- The `m = 2` witness machine: 35 controls, halt set `{1, 2}`. -/
def mm2 : OTM2 where
  states := 35
  delta := mm2Delta
  work := 1
  statesPos := by decide
  ctrlOk := by
    intro c bit hc
    unfold mm2Delta
    by_cases h0 : c = 0
    · rw [if_pos h0]
      split <;> omega
    · rw [if_neg h0]
      by_cases h12 : c = 1 ∨ c = 2
      · rw [if_pos h12]
        rcases h12 with rfl | rfl <;> simp
      · rw [if_neg h12]
        by_cases h35 : c < 35
        · rw [if_pos h35]
          have hdm := Nat.div_add_mod (c - 3) 8
          have hmod := Nat.mod_lt (c - 3) (by decide : 0 < 8)
          exact mm2Step_lt _ _ _ (by omega) (by omega)
        · rw [if_neg h35]
          exact absurd hc h35
  haltAbsorb := by
    intro c bit h hc
    unfold mm2Delta
    rcases h with rfl | rfl <;> simp

/-- If every prefix entry of `List.range n` satisfies `p`, then `p s` holds for
every `s < n`. -/
theorem all_range {p : Nat → Bool} {n s : Nat}
    (h : (List.range n).all p = true) (hs : s < n) : p s = true :=
  List.all_eq_true.mp h s (List.mem_range.mpr hs)

/-- `AcceptsAt2` from a concrete accept control plus a `decide`-checked table of
the earlier controls. -/
theorem acceptsAt2_of_check (m : OTM2) (c : OTMConfig) (t : Nat)
    (h1 : (OTM2.runK m c t).ctrl = 1)
    (hcheck : ((List.range t).all (fun s => decide (¬((OTM2.runK m c s).ctrl = 1 ∨
      (OTM2.runK m c s).ctrl = 2)))) = true) :
    AcceptsAt2 m c t := by
  refine ⟨h1, ?_⟩
  intro s hs
  exact notHalt_of_ne (of_decide_eq_true (all_range hcheck hs))

/-- Never reaching control `1`, from a concrete reject control plus a
`decide`-checked table of the earlier controls. -/
theorem rejects_upto (m : OTM2) (c : OTMConfig) (hc : c.ctrl < m.states) (t0 : Nat)
    (h2 : (OTM2.runK m c t0).ctrl = 2)
    (hcheck : ((List.range t0).all (fun s => decide ((OTM2.runK m c s).ctrl ≠ 1))) = true) :
    ¬ ∃ t, (OTM2.runK m c t).ctrl = 1 := by
  refine rejectsAt2 m c hc t0 h2 (fun s hs => ?_)
  exact of_decide_eq_true (all_range hcheck hs)

/-- **Acceptance at `m = 2`** for all four members, within 8 steps. -/
theorem mm2_hacc :
    ∀ x, x < 2 ^ 2 → ∃ tf, tf ≤ 8 ∧ AcceptsAt2 mm2 (initConfig (palTape 2 x)) tf := by
  intro x hx
  have hx4 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx4 with rfl | rfl | rfl | rfl
  · exact ⟨8, by decide, acceptsAt2_of_check mm2 _ 8 (by decide) (by decide)⟩
  · exact ⟨8, by decide, acceptsAt2_of_check mm2 _ 8 (by decide) (by decide)⟩
  · exact ⟨8, by decide, acceptsAt2_of_check mm2 _ 8 (by decide) (by decide)⟩
  · exact ⟨8, by decide, acceptsAt2_of_check mm2 _ 8 (by decide) (by decide)⟩

/-- **Rejection of every splice at `m = 2`**: a splice `x 11 11 ȳ` differs from
its member in cell `6` or `7`, which `mm2` compares against the remembered
prefix. -/
theorem mm2_hrej :
    ∀ x y, x < 2 ^ 2 → y < 2 ^ 2 → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm2 (initConfig (splice (palTape 2 x) (palTape 2 y) (2 * 2))) t).ctrl = 1 := by
  intro x y hx hy hxy
  have hx4 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have hy4 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases hx4 with rfl | rfl | rfl | rfl <;> rcases hy4 with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 0) (palTape 2 1) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 0) (palTape 2 2) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 0) (palTape 2 3) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 1) (palTape 2 0) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact absurd rfl hxy
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 1) (palTape 2 2) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 1) (palTape 2 3) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 2) (palTape 2 0) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 2) (palTape 2 1) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact absurd rfl hxy
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 2) (palTape 2 3) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 3) (palTape 2 0) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 3) (palTape 2 1) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact rejects_upto mm2 (initConfig (splice (palTape 2 3) (palTape 2 2) (2 * 2))) (by decide) 8 (by decide) (by decide)
  · exact absurd rfl hxy

/-- **The premises are non-vacuous at `m = 2`** with `mm2`, `T = 8`. -/
theorem premises_nonvacuous_m2 :
    ∃ (mm : OTM2) (m T : Nat), 2 ≤ m ∧
      (∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf) ∧
      (∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
        ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :=
  ⟨mm2, 2, 8, by decide, mm2_hacc, mm2_hrej⟩

/-- **Consistency of the `m = 1` witness with `T ≥ 3m`**: `5 ≥ 3`. -/
theorem mm1_time_consistent : 3 * 1 ≤ 5 :=
  satisfier_time_lower mm1 1 5 (by decide) mm1_hacc mm1_hrej

/-- **Consistency of the `m = 2` witness with `T ≥ 3m`**: `8 ≥ 6`. -/
theorem mm2_time_consistent : 3 * 2 ≤ 8 :=
  satisfier_time_lower mm2 2 8 (by decide) mm2_hacc mm2_hrej

#print axioms mirror_agree_lt
#print axioms palTape_of_block
#print axioms splice_pal_agree_lt
#print axioms satisfier_time_lower
#print axioms bound_of_satisfier_time
#print axioms bound_of_premises
#print axioms mm2Step
#print axioms mm2Step_lt
#print axioms mm2Delta
#print axioms mm2
#print axioms all_range
#print axioms acceptsAt2_of_check
#print axioms rejects_upto
#print axioms mm2_hacc
#print axioms mm2_hrej
#print axioms premises_nonvacuous_m2
#print axioms mm1_time_consistent
#print axioms mm2_time_consistent

end M2B
