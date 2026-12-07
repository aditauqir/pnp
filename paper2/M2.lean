import paper1.magnification

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Paper 2 — M2: crossing sequences for Paper 1's one-tape machine.

Hennie-style lower-bound machinery for Paper 1's exact `OTM`
(Hennie, *Information and Control* 8(6):553–578, 1965).

Contents, in the order of BRIEF §4:

1. **Head-move calculus.** `OTM.tick` moves the head by `-1`, `+1` or `0`
   (`tick_head_eq`), hence by at most one cell per step (`tick_head_le`,
   `head_le_tick_head`), and after `k` steps the head is within `k` cells of
   its start (`runK_head_le`, `runK_le_head`).
2. **Crossings and crossing sequences.** `crossesRight` / `crossesLeft` /
   `crosses`; `crossData m c k bnd` is the list of `(arrival control,
   direction)` pairs of all crossings of the boundary between cells `bnd` and
   `bnd+1` in the first `k` steps (direction `1` = rightward, `0` = leftward).
   * `crossesRight_shape`, `crossesLeft_shape`: a crossing is exactly a step
     between the two cells adjacent to the boundary;
   * `crosses_unique`: **each step crosses at most one boundary**;
   * `crossData_length_le`: **the crossing sequence is at most as long as the
     time** — so the total number of crossings is at most the time.
3. **Determinacy (the heart).**
   * `leftPhase`: configurations agreeing on `(ctrl, head, tape on cells ≤ bnd)`
     run identically on that data while the head stays left of `bnd`;
   * `rightPhase`: configurations agreeing on `(ctrl, head, tape on cells > bnd)`
     run identically on that data while the head stays right of `bnd`;
   * `staysLeft` / `staysRight`: a run cannot change sides without crossing;
   * `splice`, `splice_halts_left`, `splice_excursion_right`: the tape spliced
     at `bnd` reproduces any run that halts on the left without crossing, and
     any single right-side excursion — the first half of the splice argument.
4. **Counting.** `encList` is a base-`B` encoding with a length sentinel;
   `encList_inj` / `encList_lt` give an injection of digit lists (digits `< B`,
   length `≤ L`) into `Fin (2 * B ^ (L + 1))`; hence `nodup_lists_length_le`,
   `count_short_sequences` and the logarithmic form
   `log2_count_short_sequences`: at most `2 * B^(T+1)` pairwise-distinct
   sequences of length `≤ T`, i.e. `log2 K ≤ (T+1)*(log2 B + 1) + 1`.

Honest scope (see `paper2/M2_report.md` §Gaps): items 1–2 are complete; item 3
is complete as the two phase lemmas plus the no-crossing and single-excursion
splice theorems; item 4 is complete as the counting/pigeonhole half.  The
*iterated* splice (composing the phases of two different computations across an
arbitrary number of alternations, which is what turns the phase lemmas into the
full "same crossing sequence ⇒ same answer" theorem) and its instantiation for
the palindrome family are the remaining gap and are not claimed here.

Everything below is unconditional: no `axiom`, `sorry`, `opaque` or `unsafe`,
and every theorem's axioms are among `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option maxRecDepth 4000

namespace M2

/-! ## 1. Model glue: initial configuration and head movement -/

/-- The canonical start configuration on an arbitrary Boolean tape (definitely
equal to `OTM.startConfig T` when `f = fun i => T[i]!`, but allowing arbitrary
infinite tapes). -/
def initConfig (f : Nat → Bool) : OTMConfig := { ctrl := 0, head := 0, tape := f }

theorem startConfig_eq_initConfig (T : Array Bool) :
    OTM.startConfig T = initConfig (fun i => T[i]!) := rfl

/-- A run unfolds at its last step. -/
theorem runK_succ (m : OTM) (c : OTMConfig) :
    ∀ k, OTM.runK m c (k + 1) = OTM.tick m (OTM.runK m c k)
  | 0 => rfl
  | k + 1 => runK_succ m (OTM.tick m c) k

theorem tick_ctrl_eq (m : OTM) (c : OTMConfig) :
    (OTM.tick m c).ctrl = (m.delta c.ctrl (c.tape c.head)).1 := rfl

theorem tick_head_eq (m : OTM) (c : OTMConfig) :
    (OTM.tick m c).head =
      (match (m.delta c.ctrl (c.tape c.head)).2.1 with
       | 0 => c.head - 1
       | 1 => c.head + 1
       | _ => c.head) := rfl

theorem tick_tape_eq (m : OTM) (c : OTMConfig) (i : Nat) :
    (OTM.tick m c).tape i
      = if i = c.head then (m.delta c.ctrl (c.tape c.head)).2.2 else c.tape i := rfl

/-- The three possible head movements of one step. -/
theorem tick_head_cases (m : OTM) (c : OTMConfig) :
    (OTM.tick m c).head = c.head - 1 ∨ (OTM.tick m c).head = c.head + 1 ∨
      (OTM.tick m c).head = c.head := by
  rw [tick_head_eq]
  split
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- **The head moves by at most one cell per step** (rightward bound). -/
theorem tick_head_le (m : OTM) (c : OTMConfig) : (OTM.tick m c).head ≤ c.head + 1 := by
  rcases tick_head_cases m c with h | h | h
  · rw [h]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ _)
  · rw [h]; exact Nat.le_refl _
  · rw [h]; exact Nat.le_succ _

/-- **The head moves by at most one cell per step** (leftward bound). -/
theorem head_le_tick_head (m : OTM) (c : OTMConfig) : c.head ≤ (OTM.tick m c).head + 1 := by
  rcases tick_head_cases m c with h | h | h
  · rw [h]
    cases c.head with
    | zero => simp
    | succ n => simp
  · rw [h]; show c.head ≤ c.head + 1 + 1; omega
  · rw [h]; show c.head ≤ c.head + 1; omega

theorem runK_head_le (m : OTM) (c : OTMConfig) :
    ∀ k, (OTM.runK m c k).head ≤ c.head + k
  | 0 => by show c.head ≤ c.head + 0; omega
  | k + 1 => by
      rw [runK_succ]
      have h1 := tick_head_le m (OTM.runK m c k)
      have h2 := runK_head_le m c k
      omega

theorem runK_le_head (m : OTM) (c : OTMConfig) :
    ∀ k, c.head ≤ (OTM.runK m c k).head + k
  | 0 => by show c.head ≤ c.head + 0; omega
  | k + 1 => by
      rw [runK_succ]
      have h1 := head_le_tick_head m (OTM.runK m c k)
      have h2 := runK_le_head m c k
      omega

/-! ## 2. Crossings and crossing sequences -/

/-- The head crosses the boundary `bnd` (between cells `bnd` and `bnd + 1`)
rightward at step `k`: the step starts on the left and ends strictly right. -/
def crossesRight (m : OTM) (c : OTMConfig) (k bnd : Nat) : Prop :=
  (OTM.runK m c k).head ≤ bnd ∧ bnd < (OTM.runK m c (k + 1)).head

/-- The head crosses `bnd` leftward at step `k`. -/
def crossesLeft (m : OTM) (c : OTMConfig) (k bnd : Nat) : Prop :=
  (OTM.runK m c (k + 1)).head ≤ bnd ∧ bnd < (OTM.runK m c k).head

/-- The head crosses `bnd` at step `k` (in one of the two directions). -/
def crosses (m : OTM) (c : OTMConfig) (k bnd : Nat) : Prop :=
  crossesRight m c k bnd ∨ crossesLeft m c k bnd

/-- A rightward crossing is exactly a step from cell `bnd` to cell `bnd + 1`. -/
theorem crossesRight_shape {m : OTM} {c : OTMConfig} {k bnd : Nat}
    (h : crossesRight m c k bnd) :
    (OTM.runK m c k).head = bnd ∧ (OTM.runK m c (k + 1)).head = bnd + 1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (OTM.runK m c (k + 1)).head ≤ (OTM.runK m c k).head + 1 := by
    rw [runK_succ]; exact tick_head_le m _
  omega

/-- A leftward crossing is exactly a step from cell `bnd + 1` to cell `bnd`. -/
theorem crossesLeft_shape {m : OTM} {c : OTMConfig} {k bnd : Nat}
    (h : crossesLeft m c k bnd) :
    (OTM.runK m c (k + 1)).head = bnd ∧ (OTM.runK m c k).head = bnd + 1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 : (OTM.runK m c k).head ≤ (OTM.runK m c (k + 1)).head + 1 := by
    rw [runK_succ]; exact head_le_tick_head m _
  omega

/-- **Each step crosses at most one boundary.** -/
theorem crosses_unique {m : OTM} {c : OTMConfig} {k bnd bnd' : Nat}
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
def crossStep (m : OTM) (c : OTMConfig) (k bnd : Nat) : List (Nat × Nat) :=
  if (OTM.runK m c k).head ≤ bnd ∧ bnd < (OTM.runK m c (k + 1)).head then
    [((OTM.runK m c (k + 1)).ctrl, 1)]
  else if (OTM.runK m c (k + 1)).head ≤ bnd ∧ bnd < (OTM.runK m c k).head then
    [((OTM.runK m c (k + 1)).ctrl, 0)]
  else []

/-- **The crossing sequence** (Hennie 1965, §2, finite horizon): the list of
`(arrival control, direction)` pairs of all crossings of `bnd` in the first `k`
steps of the run from `c`.  The control recorded is the one the head carries
into the new side; the direction is `1` for rightward and `0` for leftward. -/
def crossData (m : OTM) (c : OTMConfig) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, bnd => crossData m c k bnd ++ crossStep m c k bnd

theorem crossData_succ (m : OTM) (c : OTMConfig) (k bnd : Nat) :
    crossData m c (k + 1) bnd = crossData m c k bnd ++ crossStep m c k bnd := rfl

theorem crossStep_length_le (m : OTM) (c : OTMConfig) (k bnd : Nat) :
    (crossStep m c k bnd).length ≤ 1 := by
  unfold crossStep
  split
  · simp
  · split <;> simp

/-- **Total crossing length is at most the time** (BRIEF §4.2): each step
contributes at most one boundary crossing, so a crossing sequence of the first
`k` steps has at most `k` entries. -/
theorem crossData_length_le (m : OTM) (c : OTMConfig) :
    ∀ k bnd, (crossData m c k bnd).length ≤ k
  | 0, _ => Nat.zero_le _
  | k + 1, bnd => by
      rw [crossData_succ]
      have h1 := crossData_length_le m c k bnd
      have h2 := crossStep_length_le m c k bnd
      rw [List.length_append]
      omega

/-- A step crosses no boundary at all. -/
theorem crosses_mono_head {m : OTM} {c : OTMConfig} {k bnd : Nat} :
    crossesRight m c k bnd → (OTM.runK m c k).head < (OTM.runK m c (k + 1)).head := by
  rintro ⟨h1, h2⟩; omega

/-! ## 3. Determinacy of the two sides -/

/-- Tapes agree on the cells `≤ bnd` (the closed left side). -/
def AgreeLe (a b : Nat → Bool) (bnd : Nat) : Prop := ∀ k, k ≤ bnd → a k = b k

/-- Tapes agree on the cells `> bnd` (the open right side). -/
def AgreeGt (a b : Nat → Bool) (bnd : Nat) : Prop := ∀ k, bnd < k → a k = b k

/-- One tick preserves left-side agreement, provided the head is on the left. -/
theorem tick_agree_left (m : OTM) {c1 c2 : OTMConfig} {bnd : Nat}
    (hc : c1.ctrl = c2.ctrl) (hh : c1.head = c2.head) (hb : c1.head ≤ bnd)
    (ht : AgreeLe c1.tape c2.tape bnd) :
    (OTM.tick m c1).ctrl = (OTM.tick m c2).ctrl ∧
    (OTM.tick m c1).head = (OTM.tick m c2).head ∧
    AgreeLe (OTM.tick m c1).tape (OTM.tick m c2).tape bnd := by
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
theorem tick_agree_right (m : OTM) {c1 c2 : OTMConfig} {bnd : Nat}
    (hc : c1.ctrl = c2.ctrl) (hh : c1.head = c2.head) (hb : bnd < c1.head)
    (ht : AgreeGt c1.tape c2.tape bnd) :
    (OTM.tick m c1).ctrl = (OTM.tick m c2).ctrl ∧
    (OTM.tick m c1).head = (OTM.tick m c2).head ∧
    AgreeGt (OTM.tick m c1).tape (OTM.tick m c2).tape bnd := by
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

/-- **Left-phase determinacy** (BRIEF §4.3, left side).  Two configurations
agreeing on `(ctrl, head, tape on cells ≤ bnd)`, with the head on the left,
have runs that agree on that data at every step for as long as the head stays
on the left: nothing on the right of `bnd` can influence them. -/
theorem leftPhase (m : OTM) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeLe c1.tape c2.tape bnd →
      (∀ s ≤ t, (OTM.runK m c2 s).head ≤ bnd) →
      (OTM.runK m c1 t).ctrl = (OTM.runK m c2 t).ctrl ∧
      (OTM.runK m c1 t).head = (OTM.runK m c2 t).head ∧
      AgreeLe (OTM.runK m c1 t).tape (OTM.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := leftPhase m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : (OTM.runK m c1 t).head ≤ bnd := by
        rw [hprev.2.1]; exact hstay t (by omega)
      rw [runK_succ m c1 t, runK_succ m c2 t]
      exact tick_agree_left m hprev.1 hprev.2.1 hhead hprev.2.2

/-- **Right-phase determinacy** (BRIEF §4.3, right side).  Two configurations
agreeing on `(ctrl, head, tape on cells > bnd)`, with the head on the right,
have runs that agree on that data at every step for as long as the head stays
on the right. -/
theorem rightPhase (m : OTM) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeGt c1.tape c2.tape bnd →
      (∀ s ≤ t, bnd < (OTM.runK m c2 s).head) →
      (OTM.runK m c1 t).ctrl = (OTM.runK m c2 t).ctrl ∧
      (OTM.runK m c1 t).head = (OTM.runK m c2 t).head ∧
      AgreeGt (OTM.runK m c1 t).tape (OTM.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := rightPhase m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : bnd < (OTM.runK m c1 t).head := by
        rw [hprev.2.1]; exact hstay t (by omega)
      rw [runK_succ m c1 t, runK_succ m c2 t]
      exact tick_agree_right m hprev.1 hprev.2.1 hhead hprev.2.2

/-! ## 4. Side stability, splicing, and the restricted splice theorems -/

/-- A run that starts on the left of `bnd` and never crosses it stays on the
left. -/
theorem staysLeft (m : OTM) (c : OTMConfig) (bnd : Nat)
    (h0 : (OTM.runK m c 0).head ≤ bnd) :
    ∀ t, (∀ s < t, ¬ crosses m c s bnd) → ∀ s, s ≤ t → (OTM.runK m c s).head ≤ bnd := by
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
        have hprev : (OTM.runK m c t).head ≤ bnd :=
          ih (fun s' hs' => hnoc s' (by omega)) t (by omega)
        by_cases hgt : bnd < (OTM.runK m c (t + 1)).head
        · exact absurd (Or.inl ⟨hprev, hgt⟩) (hnoc t (by omega))
        · omega

/-- A run that is on the right of `bnd` at time `k` and does not cross `bnd`
again stays on the right. -/
theorem staysRight (m : OTM) (c : OTMConfig) (bnd : Nat) :
    ∀ (k : Nat), bnd < (OTM.runK m c k).head →
      ∀ t, k ≤ t → (∀ s, k ≤ s → s < t → ¬ crosses m c s bnd) →
        bnd < (OTM.runK m c t).head := by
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
      · have hprev : bnd < (OTM.runK m c t).head :=
          ih hst (fun s hs hst' => hnoc s hs (by omega))
        by_cases hle : (OTM.runK m c (t + 1)).head ≤ bnd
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

/-- **Splice theorem, no-crossing case.**  If the run on `f` halts at time `t`
with control `≠ 0` and stays on the left of `bnd` up to and including `t`, then
the run on `splice f g bnd` halts at the same time with the same control: the
right-hand tape `g` is invisible. -/
theorem splice_halts_left {m : OTM} {f g : Nat → Bool} {bnd t : Nat}
    (hleft : ∀ s ≤ t, (OTM.runK m (initConfig f) s).head ≤ bnd) :
    (OTM.runK m (initConfig (splice f g bnd)) t).ctrl
      = (OTM.runK m (initConfig f) t).ctrl :=
  (leftPhase m t (initConfig (splice f g bnd)) (initConfig f) bnd rfl rfl
    (splice_agree_le f g bnd) (fun s _ => hleft s (by omega))).1

/-- **Splice theorem, one right excursion.**  If two configurations agree on
`(ctrl, head, tape on cells > bnd)` and the head is on the right, then a run
from the first that stays right of `bnd` until it halts there halts with the
same control as the run from the second: a right-side excursion only sees the
right-hand tape. -/
theorem splice_excursion_right {m : OTM} {c1 c2 : OTMConfig} {bnd t : Nat}
    (hc : c1.ctrl = c2.ctrl) (hh : c1.head = c2.head)
    (ht : AgreeGt c1.tape c2.tape bnd)
    (hstay : ∀ s ≤ t, bnd < (OTM.runK m c1 s).head) :
    (OTM.runK m c2 t).ctrl = (OTM.runK m c1 t).ctrl :=
  (rightPhase m t c2 c1 bnd hc.symm hh.symm (fun k hk => (ht k hk).symm) hstay).1

/-- A step whose head is on the left of `bnd` does not touch the right side. -/
theorem tick_preserves_gt (m : OTM) (c : OTMConfig) {bnd : Nat} (h : c.head ≤ bnd) :
    AgreeGt (OTM.tick m c).tape c.tape bnd := by
  intro k hk
  rw [tick_tape_eq, if_neg (by omega : ¬ k = c.head)]

/-- A step whose head is on the right of `bnd` does not touch the left side. -/
theorem tick_preserves_le (m : OTM) (c : OTMConfig) {bnd : Nat} (h : bnd < c.head) :
    AgreeLe (OTM.tick m c).tape c.tape bnd := by
  intro k hk
  rw [tick_tape_eq, if_neg (by omega : ¬ k = c.head)]

/-- A left-side phase leaves the right side untouched. -/
theorem leftPhase_preserves_gt (m : OTM) (c : OTMConfig) (bnd : Nat) :
    ∀ t, (∀ s < t, (OTM.runK m c s).head ≤ bnd) →
      AgreeGt (OTM.runK m c t).tape c.tape bnd
  | 0, _ => fun _ _ => rfl
  | t + 1, hstay => by
      rw [runK_succ]
      intro k hk
      exact Eq.trans (tick_preserves_gt m (OTM.runK m c t) (hstay t (by omega)) k hk)
        (leftPhase_preserves_gt m c bnd t (fun s hs => hstay s (by omega)) k hk)

/-- A right-side phase leaves the left side untouched. -/
theorem rightPhase_preserves_le (m : OTM) (c : OTMConfig) (bnd : Nat) :
    ∀ t, (∀ s < t, bnd < (OTM.runK m c s).head) →
      AgreeLe (OTM.runK m c t).tape c.tape bnd
  | 0, _ => fun _ _ => rfl
  | t + 1, hstay => by
      rw [runK_succ]
      intro k hk
      exact Eq.trans (tick_preserves_le m (OTM.runK m c t) (hstay t (by omega)) k hk)
        (rightPhase_preserves_le m c bnd t (fun s hs => hstay s (by omega)) k hk)

/-- **Splice theorem, one crossing.**  Suppose

* the run on `f` stays on the left of `bnd` up to time `tc` and then crosses to
  cell `bnd + 1` with arrival control `q` at step `tc`;
* the run on `g` stays on the left up to time `tg` and crosses to `bnd + 1` with
  the SAME arrival control `q` at step `tg`;
* the run on `g` then stays on the right for `d` more steps and is still halted
  (control `≠ 0`) at time `tg + 1 + d`.

Then the run on the spliced tape `splice f g bnd` is on the right after the same
`tc + 1` steps and halts with the same control after `d` further steps:

  `ctrl (splice-run, tc+1+d) = ctrl (g-run, tg+1+d)`.

This is the two-phase composition of `leftPhase` and `rightPhase`: the left
phase is shared with `f`, the right phase with `g`, and the matching arrival
control is the first entry of the common crossing sequence. -/
theorem splice_cross_once {m : OTM} {f g : Nat → Bool} {bnd tc tg d : Nat}
    (hleftF : ∀ s ≤ tc, (OTM.runK m (initConfig f) s).head ≤ bnd)
    (hleftG : ∀ s ≤ tg, (OTM.runK m (initConfig g) s).head ≤ bnd)
    (hdropF : (OTM.runK m (initConfig f) (tc + 1)).head = bnd + 1)
    (hdropG : (OTM.runK m (initConfig g) (tg + 1)).head = bnd + 1)
    (hctrl : (OTM.runK m (initConfig f) (tc + 1)).ctrl
      = (OTM.runK m (initConfig g) (tg + 1)).ctrl)
    (hstayG : ∀ s ≤ d, bnd < (OTM.runK m (initConfig g) (tg + 1 + s)).head) :
    (OTM.runK m (initConfig (splice f g bnd)) (tc + 1 + d)).ctrl
      = (OTM.runK m (initConfig g) (tg + 1 + d)).ctrl := by
  have hdropF' : (OTM.tick m (OTM.runK m (initConfig f) tc)).head = bnd + 1 := by
    rw [← runK_succ]; exact hdropF
  -- the spliced run and the `f`-run agree on the left up to time `tc`
  have hA := leftPhase m tc (initConfig (splice f g bnd)) (initConfig f) bnd rfl rfl
    (splice_agree_le f g bnd) (fun s hs => hleftF s (by omega))
  -- hence their first tick to the right agrees as well
  have htc1 : (OTM.runK m (initConfig (splice f g bnd)) (tc + 1)).ctrl
      = (OTM.runK m (initConfig f) (tc + 1)).ctrl ∧
      (OTM.runK m (initConfig (splice f g bnd)) (tc + 1)).head = bnd + 1 := by
    rw [runK_succ, runK_succ]
    have hstep := tick_agree_left m hA.1 hA.2.1 (by rw [hA.2.1]; exact hleftF tc (by omega)) hA.2.2
    exact ⟨hstep.1, hstep.2.1.trans hdropF'⟩
  -- the right side of the spliced run at that moment is `g`
  have hrightS : AgreeGt (OTM.runK m (initConfig (splice f g bnd)) (tc + 1)).tape
      (initConfig g).tape bnd := by
    intro k hk
    have hstay : ∀ s < tc + 1, (OTM.runK m (initConfig (splice f g bnd)) s).head ≤ bnd := by
      intro s hs
      have hhead := (leftPhase m s (initConfig (splice f g bnd)) (initConfig f) bnd rfl rfl
        (splice_agree_le f g bnd) (fun s' hs' => hleftF s' (by omega))).2.1
      rw [hhead]
      exact hleftF s (by omega)
    have h1 := leftPhase_preserves_gt m (initConfig (splice f g bnd)) bnd (tc + 1) hstay k hk
    show (OTM.runK m (initConfig (splice f g bnd)) (tc + 1)).tape k = g k
    rw [h1]
    exact splice_gt hk
  have hrightG : AgreeGt (OTM.runK m (initConfig g) (tg + 1)).tape (initConfig g).tape bnd :=
    leftPhase_preserves_gt m (initConfig g) bnd (tg + 1) (fun s hs => hleftG s (by omega))
  -- apply the right-phase determinacy for `d` steps
  have hphase := rightPhase m d (OTM.runK m (initConfig (splice f g bnd)) (tc + 1))
    (OTM.runK m (initConfig g) (tg + 1)) bnd
    (by rw [htc1.1, hctrl])
    (by rw [htc1.2, hdropG])
    (fun k hk => (hrightS k hk).trans (hrightG k hk).symm)
    (fun s hs => by
      rw [show (OTM.runK m (OTM.runK m (initConfig g) (tg + 1)) s)
          = OTM.runK m (initConfig g) (tg + 1 + s) from (OTM.runK_add m _ (tg + 1) s).symm]
      exact hstayG s hs)
  rw [show OTM.runK m (initConfig (splice f g bnd)) (tc + 1 + d)
      = OTM.runK m (OTM.runK m (initConfig (splice f g bnd)) (tc + 1)) d from
    (OTM.runK_add m _ (tc + 1) d)]
  rw [show OTM.runK m (initConfig g) (tg + 1 + d)
      = OTM.runK m (OTM.runK m (initConfig g) (tg + 1)) d from
    (OTM.runK_add m _ (tg + 1) d)]
  exact hphase.1

/-! ## 5. Counting: short sequences are few -/

/-- Base-`B` encoding of a digit list with a length sentinel:
`encList B [] = 1` and `encList B (a :: l) = a + B * encList B l`.  (The
sentinel `1` at position `length` makes the length part of the value.) -/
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

/-- **The pigeonhole in logarithmic form**: `K` pairwise-distinct sequences of
length `≤ T` over `B ≥ 2` symbols satisfy
`log2 K ≤ (T + 1) * (log2 B + 1) + 1`, i.e. `T ≥ log2 K / (log2 B + 1) - 1`. -/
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

/-- **The crossing-sequence pigeonhole.**  If `K` distinct crossing sequences
have length `≤ T` and entries `(control < Q, direction < 2)`, then
`K ≤ 2 * (2*Q + 2)^(T+1)`; in logarithmic form
`log2 K ≤ (T+1) * (log2 (2Q+2) + 1) + 1`.  This is the counting half of
Hennie's lower bound, stated for an arbitrary list of sequences (the caller
supplies the list of crossing sequences of the inputs of a family). -/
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

/-- **The pigeonhole fires at `m = 6`, `Q = 2`, `T = 1`** (a consistency check of
the arithmetic): six bits still fit. -/
theorem pigeonhole_fires_six : 2 ^ 6 ≤ 2 * (2 * 2 + 2) ^ (1 + 1) := by decide

/-- **The pigeonhole fires at `m = 7`, `Q = 2`, `T = 1`**: seven pairwise-distinct
crossing sequences of length `≤ 1` with two controls are impossible, since there
are only `2 * (2*2+2)^2 = 72 < 128` candidate short sequences. -/
theorem pigeonhole_fires_seven : ¬ (2 ^ 7 ≤ 2 * (2 * 2 + 2) ^ (1 + 1)) := by decide

/-! ### 5b. Concrete sanity checks for `crossData` -/

/-- The machine that ignores its tape and moves right forever (one control, so
`haltAbsorb` is vacuous). -/
def rightMachine : OTM where
  states := 1
  delta := fun _ _ => (0, 1, false)
  work := 1
  statesPos := by decide
  ctrlOk := by intro c bit hc; simp
  haltAbsorb := by intro c bit h1 h2; omega

/-- One step of the right-moving machine moves the head right. -/
theorem rightMachine_tick_head (c : OTMConfig) : (OTM.tick rightMachine c).head = c.head + 1 := rfl

/-- Its head is at cell `k` after `k` steps. -/
theorem rightMachine_head (k : Nat) :
    (OTM.runK rightMachine (initConfig (fun _ : Nat => false)) k).head = k := by
  induction k with
  | zero => rfl
  | succ j ih => rw [runK_succ, rightMachine_tick_head, ih]

/-- **Concrete computation of a crossing sequence**: the right-moving machine
crosses the boundary `3` exactly once (at step `3`, arriving with control `0`),
so its crossing sequence at boundary `3` over `5` steps is `[(0, 1)]`. -/
theorem rightMachine_crossData_three :
    crossData rightMachine (initConfig (fun _ : Nat => false)) 5 3 = [(0, 1)] := by decide

/-- And boundary `0` is crossed at step `0` only. -/
theorem rightMachine_crossData_zero :
    crossData rightMachine (initConfig (fun _ : Nat => false)) 5 0 = [(0, 1)] := by decide

#print axioms rightMachine_head
#print axioms rightMachine_crossData_three
#print axioms rightMachine_crossData_zero

#print axioms pairDigit_inj
#print axioms map_pairDigit_inj
#print axioms pigeonhole_crossing_sequences
#print axioms pigeonhole_fires_six
#print axioms pigeonhole_fires_seven

#print axioms tick_head_eq
#print axioms tick_head_le
#print axioms head_le_tick_head
#print axioms runK_head_le
#print axioms crossesRight_shape
#print axioms crosses_unique
#print axioms crossData_succ
#print axioms crossData_length_le
#print axioms leftPhase
#print axioms rightPhase
#print axioms staysLeft
#print axioms staysRight
#print axioms splice_halts_left
#print axioms splice_excursion_right
#print axioms leftPhase_preserves_gt
#print axioms rightPhase_preserves_le
#print axioms splice_cross_once
#print axioms encList_inj
#print axioms encList_lt
#print axioms nodup_lists_length_le
#print axioms count_short_sequences
#print axioms log2_count_short_sequences

end M2
