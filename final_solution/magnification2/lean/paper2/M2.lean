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

Honest scope (see `paper2/M2_report.md`): items 1–2 are complete; item 3 is
complete — the two phase lemmas plus the no-crossing and single-excursion
splice theorems AND the *iterated* splice (`spliceProperty_holds`, §8); item 4
is complete as the counting/pigeonhole half and as the quadratic sum of §9.

The resulting lower bounds are unconditional in the axiom sense (std3 only),
but for Paper 1's `OTM` the decision premises (`hacc`/`hrej` of the palindrome
theorems) are jointly unsatisfiable for `m ≥ 1`, because of the `haltAbsorb`
field: ctrl is pinned to `0` through every run, and every splice of two family
members shares the readable prefix/`1`-block with a member.  The bounds are
therefore **VACUOUS in the nontrivial regime for this machine model** (see the
Round-4 report).  The non-vacuous form is the OTM2 port (`paper2/M2B.lean`).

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

/-! ## 6. Halting, first and next crossings (preparation for the iterated splice) -/

/-- The run from `c` halts for the FIRST time at `t`. -/
def HaltsAt (m : OTM) (c : OTMConfig) (t : Nat) : Prop :=
  (OTM.runK m c t).ctrl ≠ 0 ∧ ∀ s < t, (OTM.runK m c s).ctrl = 0

/-- The run from `c` accepts at `t`: it reaches control `1` for the first time. -/
def AcceptsAt (m : OTM) (c : OTMConfig) (t : Nat) : Prop :=
  (OTM.runK m c t).ctrl = 1 ∧ ∀ s < t, (OTM.runK m c s).ctrl = 0

/-- An accepting run, restarted `k` steps along, still accepts (at the shifted time). -/
theorem AcceptsAt_shift {m : OTM} {c : OTMConfig} {t k : Nat}
    (h : AcceptsAt m c t) (hk : k ≤ t) : AcceptsAt m (OTM.runK m c k) (t - k) := by
  obtain ⟨hctrl, hpre⟩ := h
  constructor
  · rw [← OTM.runK_add, show k + (t - k) = t from by omega]
    exact hctrl
  · intro s hs
    rw [← OTM.runK_add]
    exact hpre (k + s) (by omega)

/-- The first crossing of a run that starts on the right is leftward. -/
theorem first_cross_left {m : OTM} {c : OTMConfig} {j bnd : Nat}
    (h0 : bnd < (OTM.runK m c 0).head) (hj : crosses m c j bnd)
    (hmin : ∀ s < j, ¬ crosses m c s bnd) : crossesLeft m c j bnd := by
  rcases hj with hr | hl
  · exfalso
    obtain ⟨a, b⟩ := crossesRight_shape hr
    have hright : bnd < (OTM.runK m c j).head :=
      staysRight m c bnd 0 (by simpa using h0) j (by omega) (fun s _ hs => hmin s hs)
    omega
  · exact hl


theorem crossesRight_not_left {m : OTM} {c : OTMConfig} {k bnd : Nat}
    (h : crossesRight m c k bnd) : ¬ crossesLeft m c k bnd := by
  intro h2
  obtain ⟨a, b⟩ := crossesRight_shape h
  obtain ⟨a', b'⟩ := crossesLeft_shape h2
  omega

theorem crossStep_eq_nil_iff {m : OTM} {c : OTMConfig} {k bnd : Nat} :
    crossStep m c k bnd = [] ↔ ¬ crosses m c k bnd := by
  unfold crossStep crosses crossesRight crossesLeft
  split <;> simp_all

theorem crossStep_of_right {m : OTM} {c : OTMConfig} {k bnd : Nat}
    (h : crossesRight m c k bnd) :
    crossStep m c k bnd = [((OTM.runK m c (k + 1)).ctrl, 1)] := by
  unfold crossStep
  rw [if_pos (show (OTM.runK m c k).head ≤ bnd ∧ bnd < (OTM.runK m c (k + 1)).head from h)]

theorem crossStep_of_left {m : OTM} {c : OTMConfig} {k bnd : Nat}
    (h : crossesLeft m c k bnd) :
    crossStep m c k bnd = [((OTM.runK m c (k + 1)).ctrl, 0)] := by
  unfold crossStep
  rw [if_neg (show ¬ ((OTM.runK m c k).head ≤ bnd ∧ bnd < (OTM.runK m c (k + 1)).head) from
        (fun hr => crossesRight_not_left hr h)),
      if_pos (show (OTM.runK m c (k + 1)).head ≤ bnd ∧ bnd < (OTM.runK m c k).head from h)]

/-- The crossing sequence is empty exactly when the run crosses no boundary in
the first `k` steps. -/
theorem crossData_eq_nil_iff {m : OTM} {c : OTMConfig} {k bnd : Nat} :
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
theorem exists_first_crossing {m : OTM} {c : OTMConfig} {K bnd : Nat}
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

/-- The crossing sequence only depends on the position through the run: shifting
the start by `k` steps shifts the crossing sequence. -/
theorem crossData_shift (m : OTM) (c : OTMConfig) (k : Nat) :
    ∀ (d bnd : Nat),
      crossData m c (k + d) bnd
        = crossData m c k bnd ++ crossData m (OTM.runK m c k) d bnd := by
  intro d
  induction d with
  | zero => intro bnd; rw [Nat.add_zero]; exact (List.append_nil _).symm
  | succ d ih =>
      intro bnd
      have hstep : crossStep m c (k + d) bnd = crossStep m (OTM.runK m c k) d bnd := by
        have h1 : OTM.runK m c (k + d) = OTM.runK m (OTM.runK m c k) d :=
          OTM.runK_add m c k d
        have h2 : OTM.runK m c (k + d + 1) = OTM.runK m (OTM.runK m c k) (d + 1) := by
          rw [show k + d + 1 = k + (d + 1) from by omega, OTM.runK_add]
        unfold crossStep
        rw [h1, h2]
      rw [show k + (d + 1) = (k + d) + 1 from by omega, crossData_succ, ih bnd,
        hstep, List.append_assoc, crossData_succ]

/-- **The first crossing shape (rightward)**: the crossing sequence splits as that
entry followed by the sequence of the run restarted just after the crossing. -/
theorem crossData_first_right {m : OTM} {c : OTMConfig} {j K bnd : Nat}
    (hj : j < K) (hmin : ∀ s < j, ¬ crosses m c s bnd) (hr : crossesRight m c j bnd) :
    crossData m c K bnd
      = ((OTM.runK m c (j + 1)).ctrl, 1)
        :: crossData m (OTM.runK m c (j + 1)) (K - (j + 1)) bnd := by
  have hnil : crossData m c j bnd = [] := crossData_eq_nil_iff.mpr hmin
  have hone : crossData m c (j + 1) bnd = [((OTM.runK m c (j + 1)).ctrl, 1)] := by
    rw [crossData_succ, hnil, List.nil_append, crossStep_of_right hr]
  have hshift := crossData_shift m c (j + 1) (K - (j + 1)) bnd
  rw [show j + 1 + (K - (j + 1)) = K from by omega] at hshift
  rw [hshift, hone, List.singleton_append]

theorem crossData_first_left {m : OTM} {c : OTMConfig} {j K bnd : Nat}
    (hj : j < K) (hmin : ∀ s < j, ¬ crosses m c s bnd) (hl : crossesLeft m c j bnd) :
    crossData m c K bnd
      = ((OTM.runK m c (j + 1)).ctrl, 0)
        :: crossData m (OTM.runK m c (j + 1)) (K - (j + 1)) bnd := by
  have hnil : crossData m c j bnd = [] := crossData_eq_nil_iff.mpr hmin
  have hone : crossData m c (j + 1) bnd = [((OTM.runK m c (j + 1)).ctrl, 0)] := by
    rw [crossData_succ, hnil, List.nil_append, crossStep_of_left hl]
  have hshift := crossData_shift m c (j + 1) (K - (j + 1)) bnd
  rw [show j + 1 + (K - (j + 1)) = K from by omega] at hshift
  rw [hshift, hone, List.singleton_append]

/-- **The first crossing is rightward**: the head starts at cell `0 ≤ bnd`, so it
cannot leave the left side any other way. -/
theorem first_cross_right {m : OTM} {c : OTMConfig} {j bnd : Nat}
    (h0 : (OTM.runK m c 0).head ≤ bnd) (hj : crosses m c j bnd)
    (hmin : ∀ s < j, ¬ crosses m c s bnd) : crossesRight m c j bnd := by
  rcases hj with hr | hl
  · exact hr
  · exfalso
    obtain ⟨a, b⟩ := crossesLeft_shape hl
    have hleft : (OTM.runK m c j).head ≤ bnd :=
      staysLeft m c bnd (by simpa using h0) j hmin j (by omega)
    omega

/-- **After a rightward crossing, the next crossing is leftward.** -/
theorem next_cross_left {m : OTM} {c : OTMConfig} {j k bnd : Nat}
    (hr : crossesRight m c j bnd) (hjk : j < k) (hk : crosses m c k bnd)
    (hmin : ∀ s, j < s → s < k → ¬ crosses m c s bnd) : crossesLeft m c k bnd := by
  have h1 : bnd < (OTM.runK m c (j + 1)).head := by
    obtain ⟨a, b⟩ := crossesRight_shape hr
    omega
  have hright : bnd < (OTM.runK m c k).head := by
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
theorem runK_add_left (m : OTM) (c : OTMConfig) (k u : Nat) :
    OTM.runK m (OTM.runK m c k) u = OTM.runK m c (k + u) :=
  (OTM.runK_add m c k u).symm

/-- The step at absolute time `k+u` is the step at relative time `u` of the
shifted run. -/
theorem crossStep_shift (m : OTM) (c : OTMConfig) (k u bnd : Nat) :
    crossStep m (OTM.runK m c k) u bnd = crossStep m c (k + u) bnd := by
  have h1 : OTM.runK m (OTM.runK m c k) u = OTM.runK m c (k + u) := runK_add_left m c k u
  have h2 : OTM.runK m (OTM.runK m c k) (u + 1) = OTM.runK m c (k + (u + 1)) :=
    runK_add_left m c k (u + 1)
  unfold crossStep
  rw [h1, h2, show k + (u + 1) = k + u + 1 from by omega]

/-- Crossing is shift-invariant. -/
theorem crosses_shift (m : OTM) (c : OTMConfig) (k u bnd : Nat) :
    crosses m (OTM.runK m c k) u bnd ↔ crosses m c (k + u) bnd := by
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

/-- `leftPhase` with the weaker (and more usable) hypothesis `∀ s < t` about the
reference run's head. -/
theorem leftPhase_lt (m : OTM) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeLe c1.tape c2.tape bnd →
      (∀ s < t, (OTM.runK m c2 s).head ≤ bnd) →
      (OTM.runK m c1 t).ctrl = (OTM.runK m c2 t).ctrl ∧
      (OTM.runK m c1 t).head = (OTM.runK m c2 t).head ∧
      AgreeLe (OTM.runK m c1 t).tape (OTM.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := leftPhase_lt m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : (OTM.runK m c1 t).head ≤ bnd := by
        rw [hprev.2.1]; exact hstay t (by omega)
      rw [runK_succ m c1 t, runK_succ m c2 t]
      exact tick_agree_left m hprev.1 hprev.2.1 hhead hprev.2.2

/-- `rightPhase` with the weaker hypothesis `∀ s < t`. -/
theorem rightPhase_lt (m : OTM) :
    ∀ (t : Nat) (c1 c2 : OTMConfig) (bnd : Nat),
      c1.ctrl = c2.ctrl → c1.head = c2.head →
      AgreeGt c1.tape c2.tape bnd →
      (∀ s < t, bnd < (OTM.runK m c2 s).head) →
      (OTM.runK m c1 t).ctrl = (OTM.runK m c2 t).ctrl ∧
      (OTM.runK m c1 t).head = (OTM.runK m c2 t).head ∧
      AgreeGt (OTM.runK m c1 t).tape (OTM.runK m c2 t).tape bnd
  | 0, c1, c2, bnd, hc, hh, ht, _ => ⟨hc, hh, ht⟩
  | t + 1, c1, c2, bnd, hc, hh, ht, hstay => by
      have hprev := rightPhase_lt m t c1 c2 bnd hc hh ht (fun s hs => hstay s (by omega))
      have hhead : bnd < (OTM.runK m c1 t).head := by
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
theorem splice_nil_case (m : OTM) (cS cF cG : OTMConfig) (bnd tf tg : Nat)
    (hlink : Link cS cF cG bnd) (hf : AcceptsAt m cF tf)
    (hsf : crossData m cF tf bnd = []) :
    ∃ ts, (OTM.runK m cS ts).ctrl = 1 := by
  obtain ⟨hctrl, hhead, hleS, hleG, hle, hgt⟩ := hlink
  have hnoc : ∀ s < tf, ¬ crosses m cF s bnd := crossData_eq_nil_iff.mp hsf
  have hleft : ∀ s < tf, (OTM.runK m cF s).head ≤ bnd :=
    fun s hs => staysLeft m cF bnd (by show cF.head ≤ bnd; rw [← hhead]; exact hleS) tf hnoc s
      (by omega)
  have hph := leftPhase_lt m tf cS cF bnd hctrl hhead hle hleft
  exact ⟨tf, by rw [hph.1]; exact hf.1⟩

/-- **The iterated splice.**  If the runs from `cF` and `cG` accept (at `tf`, `tg`)
and their crossing sequences at `bnd` agree, then any run linked to them at a
phase start reaches control `1`.  Induction on the length of the common sequence;
each round consumes the first rightward crossing (`p`) and the next leftward one
(`p2`), re-establishing `Link` at the second phase start. -/
theorem splice_accepts (m : OTM) :
    ∀ (n : Nat) (L : List (Nat × Nat)), L.length ≤ n →
      ∀ (cS cF cG : OTMConfig) (bnd tf tg : Nat),
        Link cS cF cG bnd → AcceptsAt m cF tf → AcceptsAt m cG tg →
        crossData m cF tf bnd = L → crossData m cG tg bnd = L →
        ∃ ts, (OTM.runK m cS ts).ctrl = 1 := by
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
          -- the f-run's first crossing
          have hneF : crossData m cF tf bnd ≠ [] := by rw [hsf]; simp
          obtain ⟨tc, htc_lt, hcrossF, hminF⟩ := exists_first_crossing hneF
          have hfR : crossesRight m cF tc bnd :=
            first_cross_right (m := m) (by show cF.head ≤ bnd; exact hcFle) hcrossF hminF
          obtain ⟨hf_cur, hf_next⟩ := crossesRight_shape hfR
          have hsplitF := crossData_first_right (m := m) (c := cF) (j := tc) (K := tf)
            (bnd := bnd) htc_lt hminF hfR
          rw [hsf] at hsplitF
          obtain ⟨hpF, htailF⟩ := List.cons.inj hsplitF
          -- the g-run's first crossing
          have hneG : crossData m cG tg bnd ≠ [] := by rw [hsg]; simp
          obtain ⟨tg1, htg1_lt, hcrossG, hminG⟩ := exists_first_crossing hneG
          have hgR : crossesRight m cG tg1 bnd :=
            first_cross_right (m := m) (by show cG.head ≤ bnd; exact hleG) hcrossG hminG
          obtain ⟨hg_cur, hg_next⟩ := crossesRight_shape hgR
          have hsplitG := crossData_first_right (m := m) (c := cG) (j := tg1) (K := tg)
            (bnd := bnd) htg1_lt hminG hgR
          rw [hsg] at hsplitG
          obtain ⟨hpG, htailG⟩ := List.cons.inj hsplitG
          -- the two arrival controls agree
          have hq : (OTM.runK m cF (tc + 1)).ctrl = (OTM.runK m cG (tg1 + 1)).ctrl := by
            have h1 : p.1 = (OTM.runK m cF (tc + 1)).ctrl := congrArg Prod.fst hpF
            have h2 : p.1 = (OTM.runK m cG (tg1 + 1)).ctrl := congrArg Prod.fst hpG
            rw [← h1, ← h2]
          -- the f-run stays on the left through its crossing step
          have hleftF : ∀ s < tc + 1, (OTM.runK m cF s).head ≤ bnd := by
            intro s hs
            by_cases hst : s < tc
            · exact staysLeft m cF bnd (by show cF.head ≤ bnd; exact hcFle) tc hminF s (by omega)
            · have hse : s = tc := by omega
              subst hse
              rw [hf_cur]
              exact Nat.le_refl _
          -- the spliced run's left phase, up to and including the crossing step
          have hS1 := leftPhase_lt m (tc + 1) cS cF bnd hctrl hhead hle hleftF
          -- the right views at the two first crossings agree
          have hrightS : AgreeGt (OTM.runK m cS (tc + 1)).tape
              (OTM.runK m cG (tg1 + 1)).tape bnd := by
            intro k hk
            have hA : AgreeGt (OTM.runK m cS (tc + 1)).tape cS.tape bnd :=
              leftPhase_preserves_gt m cS bnd (tc + 1) (fun s hs => by
                have hph := leftPhase_lt m s cS cF bnd hctrl hhead hle
                  (fun s' hs' => hleftF s' (by omega))
                rw [hph.2.1]
                exact hleftF s hs)
            have hB : AgreeGt (OTM.runK m cG (tg1 + 1)).tape cG.tape bnd :=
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
              -- the g-run crosses no more: it halts on the right, and the spliced
              -- run's right phase mirrors it
              have htailG0 : crossData m (OTM.runK m cG (tg1 + 1)) (tg - (tg1 + 1)) bnd = [] := by
                rw [← htailG]
              have hnocG : ∀ s, tg1 < s → s < tg → ¬ crosses m cG s bnd := by
                intro s hs1 hs2
                have h1 := crossData_eq_nil_iff.mp htailG0 (s - (tg1 + 1)) (by omega)
                rw [crosses_shift, show tg1 + 1 + (s - (tg1 + 1)) = s from by omega] at h1
                exact h1
              have hstayG : ∀ s < tg - (tg1 + 1),
                  bnd < (OTM.runK m (OTM.runK m cG (tg1 + 1)) s).head := by
                intro s hs
                rw [runK_add_left m cG (tg1 + 1) s]
                exact staysRight m cG bnd (tg1 + 1) (by rw [hg_next]; omega) (tg1 + 1 + s)
                  (by omega) (fun u hu1 hu2 => hnocG u (by omega) (by omega))
              have hph2 := rightPhase_lt m (tg - (tg1 + 1))
                (OTM.runK m cS (tc + 1)) (OTM.runK m cG (tg1 + 1)) bnd
                (by rw [hS1.1, hq])
                (by rw [hS1.2.1, hf_next, hg_next])
                hrightS hstayG
              have hd : tg1 + 1 + (tg - (tg1 + 1)) = tg := by omega
              refine ⟨tc + 1 + (tg - (tg1 + 1)), ?_⟩
              rw [show tc + 1 + (tg - (tg1 + 1)) = (tc + 1) + (tg - (tg1 + 1)) from rfl,
                OTM.runK_add m cS (tc + 1) (tg - (tg1 + 1)), hph2.1]
              rw [← OTM.runK_add m cG (tg1 + 1) (tg - (tg1 + 1)), hd]
              exact hg.1
          | cons p2 L2 =>
              -- both runs cross back leftward; re-align at the second phase start
              have htailGne : crossData m (OTM.runK m cG (tg1 + 1)) (tg - (tg1 + 1)) bnd ≠ [] := by
                rw [← htailG]; simp
              obtain ⟨jg, hjg_lt, hcrossG2, hminG2⟩ := exists_first_crossing htailGne
              have hgstart : bnd < (OTM.runK m (OTM.runK m cG (tg1 + 1)) 0).head := by
                show bnd < (OTM.runK m cG (tg1 + 1)).head
                rw [hg_next]; omega
              have hgL : crossesLeft m (OTM.runK m cG (tg1 + 1)) jg bnd :=
                first_cross_left (m := m) hgstart hcrossG2 hminG2
              obtain ⟨hg2_next, hg2_cur⟩ := crossesLeft_shape hgL
              have hsplitG2 := crossData_first_left (m := m) (c := OTM.runK m cG (tg1 + 1))
                (j := jg) (K := tg - (tg1 + 1)) (bnd := bnd) hjg_lt hminG2 hgL
              rw [← htailG] at hsplitG2
              obtain ⟨hp2G, htailG2⟩ := List.cons.inj hsplitG2
              -- the f-run's second crossing
              have htailFne : crossData m (OTM.runK m cF (tc + 1)) (tf - (tc + 1)) bnd ≠ [] := by
                rw [← htailF]; simp
              obtain ⟨jf, hjf_lt, hcrossF2, hminF2⟩ := exists_first_crossing htailFne
              have hfstart : bnd < (OTM.runK m (OTM.runK m cF (tc + 1)) 0).head := by
                show bnd < (OTM.runK m cF (tc + 1)).head
                rw [hf_next]; omega
              have hfL : crossesLeft m (OTM.runK m cF (tc + 1)) jf bnd :=
                first_cross_left (m := m) hfstart hcrossF2 hminF2
              obtain ⟨hf2_next, hf2_cur⟩ := crossesLeft_shape hfL
              have hsplitF2 := crossData_first_left (m := m) (c := OTM.runK m cF (tc + 1))
                (j := jf) (K := tf - (tc + 1)) (bnd := bnd) hjf_lt hminF2 hfL
              rw [← htailF] at hsplitF2
              obtain ⟨hp2F, htailF2⟩ := List.cons.inj hsplitF2
              -- no crossings of either run inside its right phase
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
              -- the spliced run's right phase, through the g-run's crossing step
              have hstayG : ∀ s < jg + 1,
                  bnd < (OTM.runK m (OTM.runK m cG (tg1 + 1)) s).head := by
                intro s hs
                by_cases hsj : s < jg
                · rw [runK_add_left m cG (tg1 + 1) s]
                  exact staysRight m cG bnd (tg1 + 1) (by rw [hg_next]; omega) (tg1 + 1 + s)
                    (by omega) (fun u hu1 hu2 => hnocG2 u (by omega) (by omega))
                · have hse : s = jg := by omega
                  subst hse
                  rw [hg2_cur]
                  exact Nat.lt_succ_self bnd
              have hc1 : (OTM.runK m cS (tc + 1)).ctrl = (OTM.runK m cG (tg1 + 1)).ctrl := by
                rw [hS1.1, hq]
              have hh1 : (OTM.runK m cS (tc + 1)).head = (OTM.runK m cG (tg1 + 1)).head := by
                rw [hS1.2.1, hf_next, hg_next]
              have hph2 := rightPhase_lt m (jg + 1)
                (OTM.runK m cS (tc + 1)) (OTM.runK m cG (tg1 + 1)) bnd hc1 hh1 hrightS hstayG
              -- the spliced run at its second phase start
              have hS2head : (OTM.runK m (OTM.runK m cS (tc + 1)) (jg + 1)).head = bnd := by
                rw [hph2.2.1, hg2_next]
              -- re-establish the Link
              have hctrl2 : (OTM.runK m (OTM.runK m cS (tc + 1)) (jg + 1)).ctrl
                  = (OTM.runK m (OTM.runK m cF (tc + 1)) (jf + 1)).ctrl :=
                hph2.1.trans ((congrArg Prod.fst hp2G).symm.trans (congrArg Prod.fst hp2F))
              have hhead2 : (OTM.runK m (OTM.runK m cS (tc + 1)) (jg + 1)).head
                  = (OTM.runK m (OTM.runK m cF (tc + 1)) (jf + 1)).head := by
                rw [hS2head, hf2_next]
              have hleft2 : AgreeLe (OTM.runK m (OTM.runK m cS (tc + 1)) (jg + 1)).tape
                  (OTM.runK m (OTM.runK m cF (tc + 1)) (jf + 1)).tape bnd := by
                intro k hk
                have a1 : (OTM.runK m (OTM.runK m cS (tc + 1)) (jg + 1)).tape k
                    = (OTM.runK m cS (tc + 1)).tape k :=
                  rightPhase_preserves_le m (OTM.runK m cS (tc + 1)) bnd (jg + 1)
                    (fun s hs => by
                      have hh := (rightPhase_lt m s (OTM.runK m cS (tc + 1))
                        (OTM.runK m cG (tg1 + 1)) bnd hc1 hh1 hrightS
                        (fun s' hs' => hstayG s' (by omega))).2.1
                      rw [hh]
                      exact hstayG s (by omega)) k hk
                have a2 : (OTM.runK m cS (tc + 1)).tape k = (OTM.runK m cF (tc + 1)).tape k :=
                  hS1.2.2 k hk
                have a3 : (OTM.runK m (OTM.runK m cF (tc + 1)) (jf + 1)).tape k
                    = (OTM.runK m cF (tc + 1)).tape k :=
                  rightPhase_preserves_le m (OTM.runK m cF (tc + 1)) bnd (jf + 1)
                    (fun s hs => by
                      rw [runK_add_left m cF (tc + 1) s]
                      exact staysRight m cF bnd (tc + 1) (by rw [hf_next]; omega) (tc + 1 + s)
                        (by omega) (fun u hu1 hu2 => hnocF2 u (by omega) (by omega))) k hk
                exact a1.trans (a2.trans a3.symm)
              have hlink2 : Link (OTM.runK m (OTM.runK m cS (tc + 1)) (jg + 1))
                  (OTM.runK m (OTM.runK m cF (tc + 1)) (jf + 1))
                  (OTM.runK m (OTM.runK m cG (tg1 + 1)) (jg + 1)) bnd :=
                ⟨hctrl2, hhead2, by rw [hS2head]; exact Nat.le_refl _, by rw [hg2_next]; exact Nat.le_refl _,
                  hleft2, hph2.2.2⟩
              -- the remaining data for the recursive call
              have hf1 : AcceptsAt m (OTM.runK m cF (tc + 1)) (tf - (tc + 1)) :=
                AcceptsAt_shift hf (by omega)
              have hg1 : AcceptsAt m (OTM.runK m cG (tg1 + 1)) (tg - (tg1 + 1)) :=
                AcceptsAt_shift hg (by omega)
              have haccF2 : AcceptsAt m (OTM.runK m (OTM.runK m cF (tc + 1)) (jf + 1))
                  ((tf - (tc + 1)) - (jf + 1)) := AcceptsAt_shift hf1 (by omega)
              have haccG2 : AcceptsAt m (OTM.runK m (OTM.runK m cG (tg1 + 1)) (jg + 1))
                  ((tg - (tg1 + 1)) - (jg + 1)) := AcceptsAt_shift hg1 (by omega)
              have hlen2 : L2.length ≤ n := by
                simp only [List.length_cons] at hlen
                omega
              obtain ⟨ts, hts⟩ := ih L2 hlen2
                (OTM.runK m (OTM.runK m cS (tc + 1)) (jg + 1))
                (OTM.runK m (OTM.runK m cF (tc + 1)) (jf + 1))
                (OTM.runK m (OTM.runK m cG (tg1 + 1)) (jg + 1)) bnd
                ((tf - (tc + 1)) - (jf + 1)) ((tg - (tg1 + 1)) - (jg + 1))
                hlink2 haccF2 haccG2 htailF2.symm htailG2.symm
              refine ⟨tc + 1 + (jg + 1) + ts, ?_⟩
              rw [OTM.runK_add m cS (tc + 1 + (jg + 1)) ts,
                OTM.runK_add m cS (tc + 1) (jg + 1)]
              exact hts

/-! ## 8b. Gap B: the palindrome family and the palindrome bound -/

/-- The crossing-sequence entries have control `< states`. -/
theorem crossData_ctrl_lt {m : OTM} {c : OTMConfig} (h0 : c.ctrl < m.states) :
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
          exact OTM.runK_ctrl_lt m c h0 (K + 1)
        · split at hp
          · simp only [List.mem_singleton] at hp
            rw [hp]
            exact OTM.runK_ctrl_lt m c h0 (K + 1)
          · simp at hp

/-- The crossing-sequence directions are `< 2` (`1` rightward, `0` leftward). -/
theorem crossData_dir_lt {m : OTM} {c : OTMConfig} :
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

/-- **Gap A, stated precisely as a `Prop`** (not an axiom): two accepting runs with
equal crossing sequences at `bnd` have their spliced tape accepted.  This is the
iterated-splice statement; it is PROVED for every machine and boundary as
`spliceProperty_holds` immediately below (induction on the crossing sequence). -/
def SpliceProperty (m : OTM) (bnd : Nat) : Prop :=
  ∀ (f g : Nat → Bool) (tf tg : Nat),
    AcceptsAt m (initConfig f) tf → AcceptsAt m (initConfig g) tg →
    crossData m (initConfig f) tf bnd = crossData m (initConfig g) tg bnd →
    ∃ ts, (OTM.runK m (initConfig (splice f g bnd)) ts).ctrl = 1

/-- **Gap A is closed**: the splice property holds for every machine and boundary. -/
theorem spliceProperty_holds (m : OTM) (bnd : Nat) : SpliceProperty m bnd := by
  intro f g tf tg hf hg hseq
  exact splice_accepts m (crossData m (initConfig f) tf bnd).length
    (crossData m (initConfig f) tf bnd) (Nat.le_refl _)
    (initConfig (splice f g bnd)) (initConfig f) (initConfig g) bnd tf tg
    (link_init f g bnd) hf hg rfl hseq.symm



/-- **The palindrome bound, conditional on Gap A.**  Let `mm` be a machine that,
for every `x < 2^m`, accepts the palindrome `x 1^(2m) x̄` within `T` steps, and
rejects every splice `x 1^(2m) ȳ` of two distinct members (`x ≠ y`).  If the
splice property holds at the centre boundary `2m`, then

  `2^m ≤ 2 * (2 * states + 2)^(T+1)`,

i.e. `T ≥ m / (log2 (2 * states + 2) + 1) - 1`: the linear per-boundary bound.

The two acceptance/rejection hypotheses are exactly what "the machine decides the
palindrome family" means (`x 1^(2m) ȳ` is a palindrome iff `x = y`, so a correct
machine accepts the members and rejects the splices). -/
theorem palindrome_bound (mm : OTM) (m T : Nat)
    (hsp : SpliceProperty mm (2 * m))
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    2 ^ m ≤ 2 * (2 * mm.states + 2) ^ (T + 1) := by
  classical
  -- an accepting time for each family member
  let tfOf : Nat → Nat := fun x => if h : x < 2 ^ m then (hacc x h).choose else 0
  have htf_le : ∀ x (hx : x < 2 ^ m), tfOf x ≤ T := by
    intro x hx
    have e : tfOf x = (hacc x hx).choose := by unfold tfOf; rw [dif_pos hx]
    rw [e]
    exact (hacc x hx).choose_spec.1
  have haccAt : ∀ x (hx : x < 2 ^ m), AcceptsAt mm (initConfig (palTape m x)) (tfOf x) := by
    intro x hx
    have e : tfOf x = (hacc x hx).choose := by unfold tfOf; rw [dif_pos hx]
    rw [e]
    exact (hacc x hx).choose_spec.2
  -- the family's crossing sequences at the centre boundary
  let seqOf : Nat → List (Nat × Nat) :=
    fun x => crossData mm (initConfig (palTape m x)) (tfOf x) (2 * m)
  let S : List (List (Nat × Nat)) := (List.range (2 ^ m)).map seqOf
  have hSlen : S.length = 2 ^ m := by simp [S]
  -- distinctness, from the splice property and the rejection of splices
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

/-- **The palindrome bound in logarithmic form**: for a machine of `states`
controls that decides the palindrome family and satisfies the splice property,
some member needs `T ≥ m / (log2 (2*states + 2) + 1) - 1` steps, i.e.
`m ≤ (T+1) * (log2 (2*states+2) + 1) + 1`. -/
theorem palindrome_bound_log (mm : OTM) (m T : Nat)
    (hsp : SpliceProperty mm (2 * m))
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    m ≤ (T + 1) * (Nat.log2 (2 * mm.states + 2) + 1) + 1 :=
  pow_bound_log (by omega) (palindrome_bound mm m T hsp hacc hrej)

/-- **The palindrome bound, UNCONDITIONAL** (Gap A is discharged by
`spliceProperty_holds`): a machine of `states` controls that accepts every
`x 1^(2m) x̄` within `T` steps and rejects every splice `x 1^(2m) ȳ` (`x ≠ y`)
satisfies `2^m ≤ 2·(2·states+2)^(T+1)`. -/
theorem palindrome_bound_uncond (mm : OTM) (m T : Nat)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    2 ^ m ≤ 2 * (2 * mm.states + 2) ^ (T + 1) :=
  palindrome_bound mm m T (spliceProperty_holds mm (2 * m)) hacc hrej

/-- **The palindrome time lower bound, UNCONDITIONAL, in logarithmic form**:
`T ≥ m / (log2 (2·states + 2) + 1) − 1`, i.e.
`m ≤ (T+1)·(log2 (2·states+2) + 1) + 1`. -/
theorem palindrome_time_lower (mm : OTM) (m T : Nat)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    m ≤ (T + 1) * (Nat.log2 (2 * mm.states + 2) + 1) + 1 :=
  palindrome_bound_log mm m T (spliceProperty_holds mm (2 * m)) hacc hrej

/-- **Red-team: the bound bites at `m = 7`, `states = 2`.**  With `T = 1` the
inequality `2^7 ≤ 2·(2·2+2)^(1+1)` is FALSE (`128 > 72`), so no 2-state machine
can decide the family within one step at `m = 7`. -/
theorem palindrome_bound_bites :
    ¬ (2 ^ 7 ≤ 2 * (2 * 2 + 2) ^ (1 + 1)) := by decide

/-- **Red-team: and it is met at `T = 2`** (`2^7 ≤ 2·6^3 = 432`). -/
theorem palindrome_bound_met :
    2 ^ 7 ≤ 2 * (2 * 2 + 2) ^ (2 + 1) := by decide

/-- **Red-team: at `m = 3`, `states = 2` the inequality holds even for `T = 0`**
(the arithmetic forces nothing there; the first biting instance for 2 states is
`m = 7`, `T = 1`). -/
theorem palindrome_bound_small :
    2 ^ 3 ≤ 2 * (2 * 2 + 2) ^ (0 + 1) := by decide

/-- **Red-team check for the palindrome distinctness at `m = 2`**: the splice of
the members `x = 1` and `y = 2` (i.e. `01 1111 10` and `10 1111 01`) is
`01 1111 01`, whose cell `0` and cell `7` differ — so the splice is NOT a
palindrome, which is exactly the fact the distinctness argument consumes. -/
theorem splice_pal_check :
    splice (palTape 2 1) (palTape 2 2) (2 * 2) 0
      ≠ splice (palTape 2 1) (palTape 2 2) (2 * 2) 7 := by decide

/-- **Red-team check for the palindrome distinctness at `m = 3`** (different
family members, boundary `6`, cells `1` vs `10` of the length-`12` splice). -/
theorem splice_pal_check_three :
    splice (palTape 3 3) (palTape 3 5) (2 * 3) 1
      ≠ splice (palTape 3 3) (palTape 3 5) (2 * 3) 10 := by decide

/-- **Red-team check: the members themselves are palindromes** (`m = 2`,
`x = 1`: `01 1111 10` reads the same both ways on all eight cells). -/
theorem palTape_check :
    (∀ k < 8, palTape 2 1 k = palTape 2 1 (7 - k)) := by decide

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

#print axioms splice_nil_case
#print axioms splice_accepts
#print axioms spliceProperty_holds
#print axioms link_init
#print axioms palindrome_bound_uncond
#print axioms palindrome_time_lower
#print axioms palindrome_bound_bites
#print axioms palindrome_bound_met
#print axioms palindrome_bound_small

#print axioms crossesRight_not_left
#print axioms crossStep_eq_nil_iff
#print axioms crossStep_of_right
#print axioms crossStep_of_left
#print axioms crossData_eq_nil_iff
#print axioms exists_first_crossing
#print axioms runK_add_left
#print axioms crossStep_shift
#print axioms crosses_shift
#print axioms crossData_shift
#print axioms crossData_first_right
#print axioms crossData_first_left
#print axioms first_cross_right
#print axioms first_cross_left
#print axioms next_cross_left
#print axioms AcceptsAt_shift
#print axioms leftPhase_lt
#print axioms rightPhase_lt
#print axioms crossData_ctrl_lt
#print axioms crossData_dir_lt
#print axioms palindrome_bound
#print axioms pow_bound_log
#print axioms palindrome_bound_log
#print axioms splice_pal_check
#print axioms splice_pal_check_three
#print axioms palTape_check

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

/-! ## 9. The quadratic sum: from one boundary to `Ω(m²)` -/

/-! ### 9.1 List-sum helpers -/

theorem sublist_sum_le {α : Type} (g : α → Nat) {l1 l2 : List α}
    (h : List.Sublist l1 l2) : (l1.map g).sum ≤ (l2.map g).sum := by
  induction h with
  | slnil => simp
  | cons x _ ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  | cons_cons x _ ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem length_mul_le_sum_of_forall {α : Type} (g : α → Nat) (c : Nat) :
    ∀ (s : List α), (∀ x ∈ s, c ≤ g x) → s.length * c ≤ (s.map g).sum
  | [], _ => by simp
  | x :: t, h => by
      have hx : c ≤ g x := h x (by simp)
      have ht : t.length * c ≤ (t.map g).sum :=
        length_mul_le_sum_of_forall g c t (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc (t.length + 1) * c = t.length * c + c := by rw [Nat.succ_mul]
        _ ≤ (t.map g).sum + g x := Nat.add_le_add ht hx
        _ = g x + (t.map g).sum := Nat.add_comm _ _

theorem sum_le_length_mul {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (s : List α), (∀ x ∈ s, f x ≤ c) → (s.map f).sum ≤ s.length * c
  | [], _ => by simp
  | x :: t, h => by
      have hx : f x ≤ c := h x (by simp)
      have ht : (t.map f).sum ≤ t.length * c :=
        sum_le_length_mul f c t (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc f x + (t.map f).sum ≤ c + t.length * c := Nat.add_le_add hx ht
        _ = (t.length + 1) * c := by rw [Nat.succ_mul]; omega

theorem sum_map_le {α : Type} (f h : α → Nat) :
    ∀ (s : List α), (∀ x ∈ s, f x ≤ h x) → (s.map f).sum ≤ (s.map h).sum
  | [], _ => by simp
  | x :: t, hh => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hh x (by simp))
        (sum_map_le f h t (fun y hy => hh y (by simp [hy])))

theorem length_mul_le_sum_filter {α : Type} (g : α → Nat) (level : Nat) (s : List α) :
    (s.filter (fun x => level < g x)).length * (level + 1) ≤ (s.map g).sum := by
  have h1 : (s.filter (fun x => level < g x)).length * (level + 1)
      ≤ ((s.filter (fun x => level < g x)).map g).sum :=
    length_mul_le_sum_of_forall g (level + 1) (s.filter (fun x => level < g x))
      (fun x hx => Nat.succ_le_of_lt (of_decide_eq_true (List.mem_filter.mp hx).2))
  have h2 := sublist_sum_le g (List.filter_sublist (p := fun x => level < g x) (l := s))
  exact Nat.le_trans h1 h2

theorem length_filter_add_length_filter_not {α : Type} (p : α → Bool) :
    ∀ (s : List α), (s.filter p).length + (s.filter (fun x => !p x)).length = s.length
  | [] => rfl
  | x :: t => by
      have ih := length_filter_add_length_filter_not p t
      rw [List.filter_cons, List.filter_cons]
      cases h : p x <;> simp <;> omega

theorem sum_map_add {α : Type} (s : List α) (f g : α → Nat) :
    (s.map (fun x => f x + g x)).sum = (s.map f).sum + (s.map g).sum := by
  induction s with
  | nil => rfl
  | cons x t ih =>
      simp only [List.map_cons, List.sum_cons] at *
      omega

theorem sum_map_zero {α : Type} (s : List α) : (s.map (fun _ => (0 : Nat))).sum = 0 := by
  induction s with
  | nil => rfl
  | cons x t ih => simp [ih]

theorem sum_map_sum_comm {α β : Type} (s : List α) (P : List β) (g : α → β → Nat) :
    (s.map (fun x => (P.map (g x)).sum)).sum
      = (P.map (fun p => (s.map (fun x => g x p)).sum)).sum := by
  induction s with
  | nil => simp [sum_map_zero]
  | cons x t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      exact (sum_map_add P (fun p => g x p) (fun p => (t.map (fun x => g x p)).sum)).symm

theorem sum_map_const {α : Type} (s : List α) (c : Nat) :
    (s.map (fun _ => c)).sum = s.length * c := by
  induction s with
  | nil => simp
  | cons x t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih, Nat.succ_mul]
      omega

/-! ### 9.2 The arithmetic of the level `m / (2·(log2 (2Q+2) + 1))` -/

theorem level_arith (d m : Nat) (hd : 1 ≤ d) (hm : 2*d + 4 ≤ m) :
    d * (m / (2*d) + 1) + 1 ≤ m - 1 := by
  have hdiv : m / (2*d) * (2*d) ≤ m := Nat.div_mul_le_self m (2*d)
  have h1 : d * (m/(2*d)) ≤ m/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have he : (d * (m/(2*d))) * 2 = m/(2*d) * (2*d) := by ac_rfl
    rw [he]; exact hdiv
  have h2 : d + 2 ≤ m/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    rw [Nat.add_mul]
    omega
  have h3 : m/2 + m/2 ≤ m := by
    have := Nat.div_mul_le_self m 2
    omega
  have hmul : d * (m/(2*d)+1) = d * (m/(2*d)) + d := by rw [Nat.mul_succ]
  rw [hmul]
  omega

theorem short_arith (Q m : Nat) (hQ : 1 ≤ Q) (hm : 2 * (Nat.log2 (2*Q+2) + 1) + 4 ≤ m) :
    2 * (2*Q+2) ^ (m / (2 * (Nat.log2 (2*Q+2)+1)) + 1) ≤ 2 ^ (m - 1) := by
  let B := 2*Q+2
  let d := Nat.log2 B + 1
  have hd : 1 ≤ d := by omega
  have hBle : B ≤ 2^d := Nat.le_of_lt Nat.lt_log2_self
  have hlevel : d * (m / (2*d) + 1) + 1 ≤ m - 1 := by
    exact level_arith d m hd (by dsimp [d]; omega)
  have hpow : B ^ (m / (2*d) + 1) ≤ 2 ^ (d * (m / (2*d) + 1)) := by
    calc B ^ (m / (2*d) + 1) ≤ (2^d) ^ (m / (2*d) + 1) := Nat.pow_le_pow_left hBle _
      _ = 2 ^ (d * (m / (2*d) + 1)) := (Nat.pow_mul 2 d (m / (2*d) + 1)).symm
  have h2 : 2 * B ^ (m / (2*d) + 1) ≤ 2 ^ (d * (m / (2*d) + 1) + 1) := by
    have := Nat.mul_le_mul_left 2 hpow
    calc 2 * B ^ (m / (2*d) + 1) ≤ 2 * 2 ^ (d * (m / (2*d) + 1)) := this
      _ = 2 ^ (d * (m / (2*d) + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h3 : 2 ^ (d * (m / (2*d) + 1) + 1) ≤ 2 ^ (m - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hlevel
  exact Nat.le_trans h2 h3

theorem bound_ge (d m : Nat) (hd : 1 ≤ d) :
    m ≤ 2*d * (m / (2*d) + 1) := by
  have hdiv := Nat.div_add_mod m (2*d)
  have hmod := Nat.mod_lt m (by omega : 0 < 2*d)
  have hmul : 2*d * (m/(2*d)+1) = 2*d*(m/(2*d)) + 2*d := by rw [Nat.mul_succ]
  rw [hmul]
  omega

theorem final_arith (d m T : Nat) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (h : (2*m+1) * (2^(m-1) * (m/(2*d)+1)) ≤ 2^m * T) :
    m*m ≤ 2*d*T := by
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) :=
    (congrArg (fun e => 2 ^ e) (by omega : m = (m - 1) + 1)).trans
      (Nat.pow_succ' (m := 2) (n := m - 1))
  have hpos : 0 < 2^(m-1) := Nat.pow_pos (by decide : 0 < 2)
  have h1 : (2*m+1) * (m/(2*d)+1) ≤ 2*T := by
    have hh : ((2*m+1) * (m/(2*d)+1)) * 2^(m-1) ≤ (2*T) * 2^(m-1) := by
      calc ((2*m+1) * (m/(2*d)+1)) * 2^(m-1)
          = (2*m+1) * (2^(m-1) * (m/(2*d)+1)) := by ac_rfl
        _ ≤ 2^m * T := h
        _ = (2*T) * 2^(m-1) := by rw [h2m]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hh hpos
  have h2 : 2 * (m * (m/(2*d)+1)) ≤ 2*T := by
    have hle : 2 * (m * (m/(2*d)+1)) ≤ (2*m+1) * (m/(2*d)+1) := by
      have hle' : 2*m ≤ 2*m+1 := by omega
      calc 2 * (m * (m/(2*d)+1)) = (2*m) * (m/(2*d)+1) := by ac_rfl
        _ ≤ (2*m+1) * (m/(2*d)+1) := Nat.mul_le_mul_right _ hle'
    exact Nat.le_trans hle h1
  have h3 : m * (m/(2*d)+1) ≤ T := Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  have h4 := bound_ge d m hd
  have h5 : m * m ≤ m * (2*d * (m/(2*d)+1)) := Nat.mul_le_mul_left m h4
  have h6 : m * (2*d * (m/(2*d)+1)) = 2*d * (m * (m/(2*d)+1)) := by ac_rfl
  have h7 : 2*d * (m * (m/(2*d)+1)) ≤ 2*d*T := Nat.mul_le_mul_left (2*d) h3
  exact Nat.le_trans (Nat.le_trans h5 (by rw [h6]; exact Nat.le_refl _)) h7

/-! ### 9.3 The time is the sum of the crossing lengths -/

theorem crosses_of_crossStep_ne_nil {m : OTM} {c : OTMConfig} {k bnd : Nat}
    (h : crossStep m c k bnd ≠ []) : crosses m c k bnd := by
  unfold crossStep at h
  by_cases hR : (OTM.runK m c k).head ≤ bnd ∧ bnd < (OTM.runK m c (k + 1)).head
  · exact Or.inl hR
  · rw [if_neg hR] at h
    by_cases hL : (OTM.runK m c (k + 1)).head ≤ bnd ∧ bnd < (OTM.runK m c k).head
    · exact Or.inr hL
    · rw [if_neg hL] at h
      exact absurd rfl h

theorem sum_eq_zero_of_forall {α : Type} (f : α → Nat) :
    ∀ (s : List α), (∀ x ∈ s, f x = 0) → (s.map f).sum = 0
  | [], _ => rfl
  | x :: t, h => by
      simp only [List.map_cons, List.sum_cons]
      rw [h x (by simp), sum_eq_zero_of_forall f t (fun y hy => h y (by simp [hy]))]

theorem crossStep_sum_le_one (m : OTM) (c : OTMConfig) (k : Nat) :
    ∀ (P : List Nat), P.Nodup →
      (P.map (fun p => (crossStep m c k p).length)).sum ≤ 1 := by
  intro P
  induction P with
  | nil => intro _; simp
  | cons p t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨hpt, hndt⟩ := hnd
      rw [List.map_cons, List.sum_cons]
      have iht := ih hndt
      have hlen := crossStep_length_le m c k p
      by_cases hp0 : (crossStep m c k p).length = 0
      · rw [hp0]; omega
      · have hp1 : (crossStep m c k p).length = 1 := by omega
        rw [hp1]
        have hz : (t.map (fun q => (crossStep m c k q).length)).sum = 0 := by
          refine sum_eq_zero_of_forall (fun q => (crossStep m c k q).length) t ?_
          intro q hq
          by_cases hq0 : (crossStep m c k q).length = 0
          · exact hq0
          · exfalso
            have hqc : crosses m c k q :=
              crosses_of_crossStep_ne_nil (by intro hh; exact hq0 (by rw [hh]; rfl))
            have hpc : crosses m c k p :=
              crosses_of_crossStep_ne_nil (by intro hh; rw [hh] at hp1; simp at hp1)
            have hpq : p = q := (crosses_unique hqc hpc).symm
            rw [← hpq] at hq
            exact hpt hq
        rw [hz]; omega

theorem sum_crossData_le_time (m : OTM) (c : OTMConfig) :
    ∀ (K : Nat) (P : List Nat), P.Nodup →
      (P.map (fun p => (crossData m c K p).length)).sum ≤ K
  | 0, P, _ => by simp [crossData, sum_map_zero]
  | K + 1, P, hnd => by
      have ih := sum_crossData_le_time m c K P hnd
      have hstep := crossStep_sum_le_one m c K P hnd
      simp only [crossData_succ, List.length_append]
      rw [sum_map_add]
      omega

/-! ### 9.4 The `2m+1` boundaries of the `1`-block -/

/-- The `2m+1` boundaries `m-1, m, …, 3m-1` inside the `1`-block of `palTape`. -/
def palBoundaries (m : Nat) : List Nat :=
  (List.range (2 * m + 1)).map (fun i => m - 1 + i)

theorem palBoundaries_length (m : Nat) : (palBoundaries m).length = 2 * m + 1 := by
  simp [palBoundaries]

theorem palBoundaries_nodup (m : Nat) : (palBoundaries m).Nodup :=
  nodup_map (fun i => m - 1 + i) (List.range (2 * m + 1)) List.nodup_range
    (fun i _ j _ h => by omega)

theorem mem_palBoundaries {m p : Nat} (hp : p ∈ palBoundaries m) :
    m - 1 ≤ p ∧ p ≤ 3 * m - 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range] at hi
  omega

/-! ### 9.5 The level and the per-boundary crossing length -/

/-- The threshold level used in the counting argument. -/
def palLevel (Q m : Nat) : Nat := m / (2 * (Nat.log2 (2 * Q + 2) + 1))

/-- The number of crossings of `p` in the accepting run of `x`. -/
def palSeqLen (mm : OTM) (m : Nat) (tfOf : Nat → Nat) (p x : Nat) : Nat :=
  (crossData mm (initConfig (palTape m x)) (tfOf x) p).length

/-! ### 9.6 The splice tape is boundary-independent on the `1`-block -/

theorem palTape_of_block (m x k : Nat) (h1 : m ≤ k) (h2 : k < 3 * m) :
    palTape m x k = true := by
  unfold palTape
  rw [if_neg (by omega), if_pos h2]

theorem splice_pal_boundary (m x y p : Nat) (hp1 : m - 1 ≤ p) (hp2 : p ≤ 3 * m - 1) :
    splice (palTape m x) (palTape m y) p
      = splice (palTape m x) (palTape m y) (2 * m) := by
  funext k
  by_cases hkp : k ≤ p
  · rw [splice_le hkp]
    by_cases hk2 : k ≤ 2 * m
    · rw [splice_le hk2]
    · rw [splice_gt (by omega)]
      have h1 : m ≤ k := by omega
      have h2 : k < 3 * m := by omega
      rw [palTape_of_block m x k h1 h2, palTape_of_block m y k h1 h2]
  · rw [splice_gt (by omega)]
    by_cases hk2 : k ≤ 2 * m
    · rw [splice_le hk2]
      have h1 : m ≤ k := by omega
      have h2 : k < 3 * m := by omega
      rw [palTape_of_block m x k h1 h2, palTape_of_block m y k h1 h2]
    · rw [splice_gt (by omega)]

/-! ### 9.7 Injectivity of the boundary sequences -/

theorem seq_inj_on_boundary (mm : OTM) (m : Nat) (tfOf : Nat → Nat)
    (haccAt : ∀ x, x < 2 ^ m → AcceptsAt mm (initConfig (palTape m x)) (tfOf x))
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1)
    (p : Nat) (hp1 : m - 1 ≤ p) (hp2 : p ≤ 3 * m - 1) :
    ∀ x < 2 ^ m, ∀ y < 2 ^ m,
      crossData mm (initConfig (palTape m x)) (tfOf x) p
        = crossData mm (initConfig (palTape m y)) (tfOf y) p → x = y := by
  intro x hx y hy heq
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    obtain ⟨t, ht⟩ := spliceProperty_holds mm p (palTape m x) (palTape m y)
      (tfOf x) (tfOf y) (haccAt x hx) (haccAt y hy) heq
    rw [splice_pal_boundary m x y p hp1 hp2] at ht
    exact hrej x y hx hy hxy ⟨t, ht⟩

/-! ### 9.8 At most half of the inputs are short at any boundary -/

theorem short_filter_bound (mm : OTM) (m : Nat) (tfOf : Nat → Nat)
    (haccAt : ∀ x, x < 2 ^ m → AcceptsAt mm (initConfig (palTape m x)) (tfOf x))
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1)
    (hm : 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 ≤ m)
    (p : Nat) (hp1 : m - 1 ≤ p) (hp2 : p ≤ 3 * m - 1) :
    ((List.range (2 ^ m)).filter
        (fun x => ! decide (palLevel mm.states m < palSeqLen mm m tfOf p x))).length
      ≤ 2 ^ (m - 1) := by
  let level := palLevel mm.states m
  let s := List.range (2 ^ m)
  let seq : Nat → List (Nat × Nat) :=
    fun x => crossData mm (initConfig (palTape m x)) (tfOf x) p
  let short := s.filter (fun x => ! decide (level < palSeqLen mm m tfOf p x))
  have hshort_mem : ∀ x ∈ short, palSeqLen mm m tfOf p x ≤ level := by
    intro x hx
    have hx' := (List.mem_filter.mp hx).2
    by_cases h : level < palSeqLen mm m tfOf p x
    · simp [h] at hx'
    · omega
  have hshort_nd : short.Nodup := by
    show (s.filter (fun x => ! decide (level < palSeqLen mm m tfOf p x))).Nodup
    exact List.Sublist.nodup List.filter_sublist List.nodup_range
  have hseq_nd : (short.map seq).Nodup := by
    refine nodup_map seq short hshort_nd ?_
    intro x hx y hy heq
    have hxmem : x < 2 ^ m := by
      have hh := (List.mem_filter.mp hx).1
      simpa [s] using (List.mem_range.mp hh)
    have hymem : y < 2 ^ m := by
      have hh := (List.mem_filter.mp hy).1
      simpa [s] using (List.mem_range.mp hh)
    exact seq_inj_on_boundary mm m tfOf haccAt hrej p hp1 hp2 x hxmem y hymem heq
  have hentry : ∀ l ∈ short.map seq, ∀ a ∈ l, a.1 < mm.states ∧ a.2 < 2 := by
    intro l hl a ha
    obtain ⟨x, _hx, rfl⟩ := List.mem_map.mp hl
    exact ⟨crossData_ctrl_lt (m := mm) (c := initConfig (palTape m x))
        (by show (0 : Nat) < mm.states; exact mm.statesPos) (tfOf x) p a ha,
      crossData_dir_lt (m := mm) (c := initConfig (palTape m x)) (tfOf x) p a ha⟩
  have hlen : ∀ l ∈ short.map seq, l.length ≤ level := by
    intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact hshort_mem x hx
  have hcount : short.length ≤ 2 * (2 * mm.states + 2) ^ (level + 1) :=
    pigeonhole_crossing_sequences (Q := mm.states) (T := level)
      (short.map seq) (by rw [List.length_map]) hseq_nd hentry hlen
  have harith : 2 * (2 * mm.states + 2) ^ (level + 1) ≤ 2 ^ (m - 1) := by
    simpa [level, palLevel] using
      short_arith mm.states m (by have := mm.statesPos; omega) hm
  show short.length ≤ 2 ^ (m - 1)
  exact Nat.le_trans hcount harith

/-! ### 9.9 The per-boundary lower bound on the total crossing length -/

theorem boundary_sum_lower (mm : OTM) (m : Nat) (tfOf : Nat → Nat)
    (haccAt : ∀ x, x < 2 ^ m → AcceptsAt mm (initConfig (palTape m x)) (tfOf x))
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1)
    (hm : 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 ≤ m)
    (p : Nat) (hp1 : m - 1 ≤ p) (hp2 : p ≤ 3 * m - 1) :
    2 ^ (m - 1) * (palLevel mm.states m + 1)
      ≤ ((List.range (2 ^ m)).map (fun x => palSeqLen mm m tfOf p x)).sum := by
  let level := palLevel mm.states m
  let s := List.range (2 ^ m)
  let long := s.filter (fun x => level < palSeqLen mm m tfOf p x)
  let short := s.filter (fun x => ! decide (level < palSeqLen mm m tfOf p x))
  have hshort : short.length ≤ 2 ^ (m - 1) := by
    simpa [short, s, level] using short_filter_bound mm m tfOf haccAt hrej hm p hp1 hp2
  have hpart0 : long.length + short.length = s.length := by
    simpa [long, short] using
      length_filter_add_length_filter_not
        (fun x => decide (level < palSeqLen mm m tfOf p x)) s
  have hpart : short.length + long.length = s.length := by omega
  have hlen_s : s.length = 2 ^ m := by simp [s]
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) :=
    (congrArg (fun e => 2 ^ e) (by omega : m = (m - 1) + 1)).trans
      (Nat.pow_succ' (m := 2) (n := m - 1))
  have hlong : 2 ^ (m - 1) ≤ long.length := by omega
  have hsum_long : long.length * (level + 1)
      ≤ (s.map (fun x => palSeqLen mm m tfOf p x)).sum := by
    simpa [long] using
      length_mul_le_sum_filter (fun x => palSeqLen mm m tfOf p x) level s
  have hc : 2 ^ (m - 1) * (level + 1) ≤ long.length * (level + 1) :=
    Nat.mul_le_mul_right _ hlong
  exact Nat.le_trans hc hsum_long

/-! ### 9.10 The quadratic lower bound -/

/-- **The quadratic lower bound.**  A machine with `states` controls that accepts
every member `x 1^(2m) x̄` (`x < 2^m`) within `T` steps and rejects every splice
`x 1^(2m) ȳ` of two distinct members satisfies

  `m^2 ≤ 2·(log2 (2·states+2) + 1)·T`,

i.e. `T ≥ m^2 / (2·(log2 (2·states+2)+1))`.  The hypothesis on `m` is the
threshold `2·(log2 (2·states+2)+1) + 4 ≤ m` needed for the counting step. -/
theorem palindrome_quadratic (mm : OTM) (m T : Nat)
    (hm : 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 ≤ m)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    m * m ≤ 2 * (Nat.log2 (2 * mm.states + 2) + 1) * T := by
  classical
  let tfOf : Nat → Nat := fun x => if h : x < 2 ^ m then (hacc x h).choose else 0
  have htf_le : ∀ x (hx : x < 2 ^ m), tfOf x ≤ T := by
    intro x hx
    have e : tfOf x = (hacc x hx).choose := by unfold tfOf; rw [dif_pos hx]
    rw [e]
    exact (hacc x hx).choose_spec.1
  have haccAt : ∀ x (hx : x < 2 ^ m), AcceptsAt mm (initConfig (palTape m x)) (tfOf x) := by
    intro x hx
    have e : tfOf x = (hacc x hx).choose := by unfold tfOf; rw [dif_pos hx]
    rw [e]
    exact (hacc x hx).choose_spec.2
  let s := List.range (2 ^ m)
  let P := palBoundaries m
  let g : Nat → Nat → Nat := fun x p => palSeqLen mm m tfOf p x
  let c : Nat := 2 ^ (m - 1) * (palLevel mm.states m + 1)
  have hper : ∀ p ∈ P, c ≤ (s.map (fun x => g x p)).sum := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_palBoundaries hp
    exact boundary_sum_lower mm m tfOf haccAt hrej hm p hp1 hp2
  have hPnd : P.Nodup := palBoundaries_nodup m
  have hPlen : P.length = 2 * m + 1 := palBoundaries_length m
  have hlower : (P.map (fun _ => c)).sum
      ≤ (P.map (fun p => (s.map (fun x => g x p)).sum)).sum :=
    sum_map_le (fun _ => c) (fun p => (s.map (fun x => g x p)).sum) P hper
  have hswap : (P.map (fun p => (s.map (fun x => g x p)).sum)).sum
      = (s.map (fun x => (P.map (fun p => g x p)).sum)).sum :=
    (sum_map_sum_comm s P g).symm
  have hxbound : ∀ x, (P.map (fun p => g x p)).sum ≤ tfOf x := by
    intro x
    exact sum_crossData_le_time mm (initConfig (palTape m x)) (tfOf x) P hPnd
  have hupper : (s.map (fun x => (P.map (fun p => g x p)).sum)).sum
      ≤ (s.map tfOf).sum :=
    sum_map_le (fun x => (P.map (fun p => g x p)).sum) tfOf s (fun x _ => hxbound x)
  have hupper2 : (s.map tfOf).sum ≤ s.length * T :=
    sum_le_length_mul tfOf T s (fun x hx => by
      have hxr : x ∈ List.range (2 ^ m) := by simpa [s] using hx
      exact htf_le x (List.mem_range.mp hxr))
  have hmain : (P.map (fun _ => c)).sum ≤ 2 ^ m * T := by
    calc (P.map (fun _ => c)).sum
        ≤ (P.map (fun p => (s.map (fun x => g x p)).sum)).sum := hlower
      _ = (s.map (fun x => (P.map (fun p => g x p)).sum)).sum := hswap
      _ ≤ (s.map tfOf).sum := hupper
      _ ≤ s.length * T := hupper2
      _ = 2 ^ m * T := by rw [show s.length = 2 ^ m from by simp [s]]
  have hquad : (2 * m + 1) * c ≤ 2 ^ m * T := by
    have hsum : (P.map (fun _ => c)).sum = (2 * m + 1) * c := by
      rw [sum_map_const, hPlen]
    rw [← hsum]
    exact hmain
  have hd : 1 ≤ Nat.log2 (2 * mm.states + 2) + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  exact final_arith (Nat.log2 (2 * mm.states + 2) + 1) m T hd hm1
    (by simpa [c, palLevel] using hquad)

/-- **The quadratic lower bound without a threshold on `m`**: the same
hypotheses give
`m^2 ≤ 2·(log2 (2·states+2)+1)·T + (2·(log2 (2·states+2)+1)+4)^2`,
which is `T ≥ m^2/(2·(log2 (2·states+2)+1)) − O((log Q)^2)`. -/
theorem palindrome_quadratic_all (mm : OTM) (m T : Nat)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    m * m ≤ 2 * (Nat.log2 (2 * mm.states + 2) + 1) * T
      + (2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4)
        * (2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4) := by
  by_cases hm : 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 ≤ m
  · have h := palindrome_quadratic mm m T hm hacc hrej
    omega
  · have hmle : m ≤ 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 := by omega
    have hsq : m * m
        ≤ (2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4)
          * (2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4) :=
      Nat.mul_le_mul hmle hmle
    omega

/-- **The quadratic lower bound in the input length `N = 4m`**:
`N^2 ≤ 32·(log2 (2·states+2)+1)·T`, i.e. `T ≥ N^2/(32·(log2 (2Q+2)+1))`. -/
theorem palindrome_quadratic_N (mm : OTM) (m T : Nat)
    (hm : 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 ≤ m)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    (4 * m) * (4 * m) ≤ 32 * (Nat.log2 (2 * mm.states + 2) + 1) * T := by
  have h := palindrome_quadratic mm m T hm hacc hrej
  have h16 : (4 * m) * (4 * m) = 16 * (m * m) := by ac_rfl
  have e2 : 16 * (2 * (Nat.log2 (2 * mm.states + 2) + 1) * T)
      = 32 * (Nat.log2 (2 * mm.states + 2) + 1) * T := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [h16]
  calc 16 * (m * m) ≤ 16 * (2 * (Nat.log2 (2 * mm.states + 2) + 1) * T) :=
        Nat.mul_le_mul_left 16 h
    _ = 32 * (Nat.log2 (2 * mm.states + 2) + 1) * T := e2

/-- **Red team: the quadratic bound bites at `m = 10`, `states = 2`, `T = 16`.**
With `Q = 2` one has `log2 (2Q+2) = log2 6 = 2`, so the threshold is `10` and
the bound reads `100 ≤ 6T`; `T = 16` fails (`100 > 96`). -/
theorem quadratic_bites : ¬ (10 * 10 ≤ 2 * (Nat.log2 (2 * 2 + 2) + 1) * 16) := by decide

/-- **Red team: and `T = 17` is consistent** (`100 ≤ 6·17 = 102`). -/
theorem quadratic_met : 10 * 10 ≤ 2 * (Nat.log2 (2 * 2 + 2) + 1) * 17 := by decide

/-- **Red team: the threshold at `Q = 2` is exactly `10`.** -/
theorem quadratic_threshold : 2 * (Nat.log2 (2 * 2 + 2) + 1) + 4 = 10 := by decide

#print axioms sublist_sum_le
#print axioms length_mul_le_sum_filter
#print axioms sum_map_sum_comm
#print axioms level_arith
#print axioms short_arith
#print axioms bound_ge
#print axioms final_arith
#print axioms crosses_of_crossStep_ne_nil
#print axioms crossStep_sum_le_one
#print axioms sum_crossData_le_time
#print axioms palBoundaries_nodup
#print axioms mem_palBoundaries
#print axioms palTape_of_block
#print axioms splice_pal_boundary
#print axioms seq_inj_on_boundary
#print axioms short_filter_bound
#print axioms boundary_sum_lower
#print axioms palindrome_quadratic
#print axioms palindrome_quadratic_all
#print axioms palindrome_quadratic_N
#print axioms quadratic_bites
#print axioms quadratic_met
#print axioms quadratic_threshold

end M2
