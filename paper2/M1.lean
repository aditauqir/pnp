/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Paper 2 — M1 simulation

Milestone 1 of the Paper 2 lane: the barrier analysis of Paper 1's one-tape
simulation premise (A2 / A2-tied) and the constructive delimited-initialization
API that a real fix must live on, with every hypothesis stated honestly.

This file imports Paper 1 unchanged and never edits the vault.
-/

import paper1.magnification

/-!
# Barriers to eliminating A2 inside Paper 1's exact `OTM`

We document three barriers and, where Lean permits, make them theorems.

## B1 — state visibility (and the stronger `haltAbsorb` barrier)

`OTM.tick` feeds `delta` only `(ctrl, tape[head])`.  The streaming fold state
after `k` bits is `< 2 ^ stateBits n` with `stateBits n` unbounded in `n`, so a
single fixed OTM cannot hold it in `ctrl` for all `n`.

The brief's proposed escape was `hK : ∃ K, ∀ n, M.stateBits n ≤ K` plus a
control that packs `(state, phase)`.  But Paper 1's `OTM.haltAbsorb` is

    ∀ c bit, 1 ≤ c → c < states → (delta c bit).1 = c

i.e. **every** control `c ≥ 1` is absorbing, not just the halt controls `1, 2`.
Consequently during any run the control is `0` until the first halt:
`ctrl` can never carry the streaming state while the machine is still running.
With `ctrl` pinned to `0`, `delta` has only the two active rules
`delta 0 false` and `delta 0 true`, so the whole running dynamics is a
*one-state* machine determined by those four numbers.  A one-state binary
machine cannot compute an arbitrary monolithic `M.step`.  This is proved below
as `run_determined_by_ctrl0`: two OTMs that agree on `delta 0 ·` have identical
runs as long as the control stays `0`.  The escape therefore requires a
*Paper 2* machine whose `haltAbsorb` applies only to the designated halt
controls; the delimited `simConfig` API below is the initialization such a
machine needs.

## B2 — stopping / N-knowledge

`OTM.startConfig T` does not encode `N = T.size`: cells `≥ N` are blank
`false`, and trailing data `false`s are indistinguishable from blanks.  Any
fixed lookahead fails on a table ending in enough `false`s, the control cannot
count to `N` (finite states, and `haltAbsorb` freezes it anyway), and a
tape counter costs a head shuttle of `O(N²)`.

## B3 — false-extension invariance

For `T̂ = T ++ false^k`, `startConfig T = startConfig T̂` pointwise, so every
run is identical and any `OneTapeAlgorithm`/`TiedOneTape` forces
`MCSP n (s n) T ↔ MCSP m (s m) T̂`, which fails at `sRat 1 4` (`n = 16`,
`m = 17`).  This is the refutation of the *universal* axiom A2-tied; the
arithmetic is owned by `ATTACK1.lean` and only the initialization equality is
reproved here (`startConfig_append_false`).
-/

namespace Sim

-- ---------------------------------------------------------------------------
-- 1. A delimited initialization (Paper 2 STRENGTHENING, no vault edit)
-- ---------------------------------------------------------------------------

/-- Delimited start for the streaming simulation: the truth table `T`,
    a `true` marker, `n` in unary, and a closing `false` marker.  This is
    literally Paper 1's `OTM.instConfig n 0 T` (the decider-level layout with
    `s = 0`), so it reuses Paper 1's exact `OTM` and `OTMConfig` without
    weakening a single field.  Unlike `startConfig`, the machine can now
    *know* where the table ends, which is the B2 fix. -/
def simConfig (n : Nat) (T : Array Bool) : OTMConfig := OTM.instConfig n 0 T

theorem simConfig_ctrl (n : Nat) (T : Array Bool) : (simConfig n T).ctrl = 0 := rfl

theorem simConfig_head (n : Nat) (T : Array Bool) : (simConfig n T).head = 0 := rfl

/-- The tape of `instConfig`, unfolded once and for all. -/
theorem instConfig_tape (n s : Nat) (T : Array Bool) (i : Nat) :
    (OTM.instConfig n s T).tape i =
      (if i < T.size then T[i]!
       else if i = T.size then true
       else if i < T.size + 1 + n then true
       else if i = T.size + 1 + n then false
       else if i < T.size + 2 + n + s then true
       else false) := rfl

/-- On the truth-table part the delimited start agrees with `T`. -/
theorem simConfig_tape_prefix (n : Nat) (T : Array Bool) (i : Nat)
    (h : i < T.size) : (simConfig n T).tape i = T[i]! := by
  rw [simConfig, instConfig_tape]
  simp [h]

/-- The cell right after the table is the `true` marker. -/
theorem simConfig_marker (n : Nat) (T : Array Bool) :
    (simConfig n T).tape T.size = true := by
  rw [simConfig, instConfig_tape]
  simp

/-- The unary encoding of `n` sits right after the marker. -/
theorem simConfig_tape_n (n : Nat) (T : Array Bool) (j : Nat) (hj : j < n) :
    (simConfig n T).tape (T.size + 1 + j) = true := by
  rw [simConfig, instConfig_tape]
  have h1 : ¬ T.size + 1 + j < T.size := by omega
  have h2 : T.size + 1 + j ≠ T.size := by omega
  have h3 : T.size + 1 + j < T.size + 1 + n := by omega
  simp [h1, h2, h3]

/-- The closing marker after the unary `n`. -/
theorem simConfig_tape_close (n : Nat) (T : Array Bool) :
    (simConfig n T).tape (T.size + 1 + n) = false := by
  rw [simConfig, instConfig_tape]
  have h1 : ¬ T.size + 1 + n < T.size := by omega
  have h2 : T.size + 1 + n ≠ T.size := by omega
  have h3 : ¬ T.size + 1 + n < T.size + 1 + n := by omega
  simp [h1, h2, h3]

-- ---------------------------------------------------------------------------
-- 2. The tied structure at the delimited start
-- ---------------------------------------------------------------------------

/-- The delimited analogue of Paper 1's `TiedOneTape`: the same `OTM` and the
    same `OTM.RunsIn` tie, but started from `simConfig n T` (which encodes the
    input length) instead of `startConfig T`.  This sits NEXT TO
    `TiedOneTape`; it does not modify or weaken it. -/
structure TiedOneTapeSim (s : Nat → Nat) where
  m : OTM
  steps : (N : Nat) → Array Bool → Nat
  ties : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n →
    ∃ b : Bool, (b = true ↔ MCSP n (s n) T) ∧
      OTM.RunsIn m (simConfig n T) (steps (2 ^ n) T) b

-- ---------------------------------------------------------------------------
-- 3. B1 as a theorem: the running dynamics is a one-state machine
-- ---------------------------------------------------------------------------

/-- **B1 barrier lemma.**  If two OTMs have the same two active rules
    (`delta 0 b` for both bits `b`), then starting from `ctrl = 0` and staying
    in `ctrl = 0` for `k` steps, their configurations after `k` steps are
    identical.  In other words, while running, Paper 1's OTM is a one-state
    machine: `ctrl` cannot carry information, exactly because `haltAbsorb`
    makes every `ctrl ≥ 1` absorbing. -/
theorem run_determined_by_ctrl0 (m₁ m₂ : OTM) (c : OTMConfig) (_h0 : c.ctrl = 0)
    (heq : ∀ b, m₁.delta 0 b = m₂.delta 0 b) :
    ∀ k, (∀ j ≤ k, (OTM.runK m₁ c j).ctrl = 0) → OTM.runK m₁ c k = OTM.runK m₂ c k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hk' : ∀ j ≤ k, (OTM.runK m₁ c j).ctrl = 0 := fun j hj => hk j (by omega)
    have hcfg : OTM.runK m₁ c k = OTM.runK m₂ c k := ih hk'
    have hctrl : (OTM.runK m₁ c k).ctrl = 0 := hk k (by omega)
    have e1 : OTM.runK m₁ c (k + 1) = OTM.tick m₁ (OTM.runK m₁ c k) := by
      rw [OTM.runK_add]; rfl
    have e2 : OTM.runK m₂ c (k + 1) = OTM.tick m₂ (OTM.runK m₂ c k) := by
      rw [OTM.runK_add]; rfl
    rw [e1, e2, hcfg]
    have hd : m₁.delta (OTM.runK m₂ c k).ctrl
          ((OTM.runK m₂ c k).tape (OTM.runK m₂ c k).head)
        = m₂.delta (OTM.runK m₂ c k).ctrl
          ((OTM.runK m₂ c k).tape (OTM.runK m₂ c k).head) := by
      have hctrl2 : (OTM.runK m₂ c k).ctrl = 0 := by rw [← hcfg]; exact hctrl
      rw [hctrl2]; exact heq _
    simp only [OTM.tick]
    rw [hd]

-- ---------------------------------------------------------------------------
-- 4. B3: the initialization equality (own copy; ATTACK1 owns the arithmetic)
-- ---------------------------------------------------------------------------

/-- Out-of-range `[i]!` reads the default (`false` for `Bool`). -/
theorem getElem!_eq_false_of_le {T : Array Bool} {i : Nat} (h : T.size ≤ i) :
    T[i]! = false := by
  rw [Array.getElem!_eq_getD]
  simp only [Array.getD]
  rw [dif_neg (Nat.not_lt.mpr h)]
  rfl

/-- Reading an array with `[i]!` is unchanged by appending `false`s. -/
theorem getElem!_append_replicate_false (T : Array Bool) (k i : Nat) :
    (T ++ Array.replicate k false)[i]! = T[i]! := by
  by_cases h : i < T.size
  · have h2 : i < (T ++ Array.replicate k false).size := by
      rw [Array.size_append]; omega
    rw [getElem!_pos T i h, getElem!_pos (T ++ Array.replicate k false) i h2,
      Array.getElem_append_left h]
  · have hT : T[i]! = false := getElem!_eq_false_of_le (Nat.le_of_not_lt h)
    rw [hT]
    by_cases h2 : i < (T ++ Array.replicate k false).size
    · have hik : i - T.size < k := by
        have hs : (T ++ Array.replicate k false).size = T.size + k := by
          rw [Array.size_append, Array.size_replicate]
        omega
      rw [getElem!_pos (T ++ Array.replicate k false) i h2,
        Array.getElem_append_right (by omega)]
      rw [Array.getElem_replicate (h := by rw [Array.size_replicate]; exact hik)]
    · exact getElem!_eq_false_of_le (Nat.le_of_not_lt h2)

/-- **B3 initialization equality.**  `startConfig T` and
    `startConfig (T ++ false^k)` are the same configuration, so the two tables
    are indistinguishable to EVERY machine started at `startConfig`. -/
theorem startConfig_append_false (T : Array Bool) (k : Nat) :
    OTM.startConfig T = OTM.startConfig (T ++ Array.replicate k false) := by
  unfold OTM.startConfig
  congr 1
  funext i
  exact (getElem!_append_replicate_false T k i).symm

-- ---------------------------------------------------------------------------
-- 5. Non-vacuity: a concrete streaming algorithm with bounded state
-- ---------------------------------------------------------------------------

/-- The empty circuit outputs `false`. -/
theorem evalCircuit_nil (n : Nat) (x : Fin n → Bool) : evalCircuit n [] x = false := rfl

/-- `MCSP` at threshold `0` says exactly: the table has the right size and
    every entry is `false` (the only `0`-gate circuit is the empty one). -/
theorem mcsp_zero_iff (n : Nat) (T : Array Bool) :
    MCSP n 0 T ↔ T.size = 2 ^ n ∧ ∀ i, i < T.size → T[i]! = false := by
  constructor
  · rintro ⟨hsize, gs, hlen, _hwf, hcomp⟩
    have hgs : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨hsize, ?_⟩
    intro i hi
    have hi' : i < 2 ^ n := by omega
    have h := hcomp i hi'
    rw [hgs, evalCircuit_nil] at h
    exact h.symm
  · rintro ⟨hsize, hall⟩
    refine ⟨hsize, [], by simp, rfl, ?_⟩
    intro r hr
    rw [evalCircuit_nil]
    exact (hall r (by omega)).symm

/-- Toy streaming step: remember whether a `true` bit has been seen. -/
def toyStep (st : Nat) (b : Bool) : Nat := if b then 1 else st

/-- Toy finishing rule: accept iff no `true` bit was seen. -/
def toyFinish (st : Nat) : Bool := st == 0

/-- The toy step never exceeds `max st 1`. -/
theorem toyStep_le_max (st : Nat) (b : Bool) : toyStep st b ≤ max st 1 := by
  unfold toyStep
  by_cases hb : b = true
  · rw [if_pos hb]; omega
  · rw [if_neg hb]; omega

/-- Generalized toy fold: from any start `st` the result is `≤ max st 1`, and
    it is `0` exactly when the start was `0` and every bit is `false`. -/
theorem listFold_gen : ∀ (l : List Bool) (st : Nat),
    List.foldl toyStep st l ≤ max st 1 ∧
    (List.foldl toyStep st l = 0 ↔ st = 0 ∧ ∀ b ∈ l, b = false)
  | [], st => by
    refine ⟨?_, ?_⟩
    · show st ≤ max st 1; omega
    · simp
  | a :: t, st => by
    rw [List.foldl_cons]
    obtain ⟨hle, hzero⟩ := listFold_gen t (toyStep st a)
    constructor
    · calc List.foldl toyStep (toyStep st a) t
          ≤ max (toyStep st a) 1 := hle
        _ ≤ max st 1 := Nat.max_le.mpr ⟨toyStep_le_max st a, by omega⟩
    · rw [hzero]
      constructor
      · rintro ⟨hst, hall⟩
        have hsa : toyStep st a = 0 := hst
        unfold toyStep at hsa
        by_cases ha : a = true
        · simp [ha] at hsa
        · have haf : a = false := by cases a <;> simp_all
          refine ⟨?_, ?_⟩
          · simp [haf] at hsa; exact hsa
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact haf
            · exact hall b hb'
      · rintro ⟨hst, hall⟩
        refine ⟨?_, ?_⟩
        · unfold toyStep
          have haf : a = false := hall a (List.mem_cons_self ..)
          simp [haf, hst]
        · intro b hb
          exact hall b (List.mem_cons_of_mem a hb)

/-- On lists: the toy fold never exceeds `1`, and it is `0` exactly when every
    bit is `false`. -/
theorem listFold_spec (l : List Bool) :
    List.foldl toyStep 0 l ≤ 1 ∧
    (List.foldl toyStep 0 l = 0 ↔ ∀ b ∈ l, b = false) := by
  have h := listFold_gen l 0
  simpa using h

/-- The toy fold never exceeds `1`, and it is `0` exactly when every bit is
    `false`.  Proved on lists (Paper 1's `List.foldl_cons`) and transported to
    arrays through `Array.foldl_toList`. -/
theorem toyFold_spec (as : Array Bool) :
    Array.foldl toyStep 0 as ≤ 1 ∧
    (Array.foldl toyStep 0 as = 0 ↔ ∀ j, j < as.size → as[j]! = false) := by
  have h := listFold_spec as.toList
  have harr : Array.foldl toyStep 0 as = List.foldl toyStep 0 as.toList :=
    (Array.foldl_toList toyStep).symm
  refine ⟨?_, ?_⟩
  · rw [harr]; exact h.1
  · rw [harr, h.2]
    constructor
    · intro hall j hj
      have hmem : as[j] ∈ as.toList := by
        rw [Array.mem_toList_iff]; exact Array.getElem_mem hj
      have := hall as[j] hmem
      rwa [getElem!_pos as j hj]
    · intro hall b hb
      rw [Array.mem_toList_iff] at hb
      obtain ⟨j, hj, hjb⟩ := Array.mem_iff_getElem.mp hb
      rw [← hjb]
      have h2 := hall j hj
      rwa [getElem!_pos as j hj] at h2

/-- The toy streaming algorithm for MCSP at threshold `0`: it tracks whether
    any bit is `true`, and accepts exactly the all-`false` tables. -/
def toyStreaming : StreamingAlgorithm (fun _ => 0) where
  init := 0
  step := toyStep
  finish := toyFinish
  updateTime := fun _ => 5
  work := fun _ => 1
  workOk := by intro n; omega
  workPos := by intro n; omega
  stateBits := fun _ => 1
  stateBitsOk := by intro n; omega
  stateOk := by
    intro n T _hT k _hk
    have h := (toyFold_spec (T.take k)).1
    show (T.take k).foldl toyStep 0 < 2 ^ 1
    omega
  correct := by
    intro n T _hT
    have hspec := toyFold_spec T
    have hfin : toyFinish (T.foldl toyStep 0) = true ↔ T.foldl toyStep 0 = 0 :=
      beq_iff_eq
    rw [hfin, hspec.2, mcsp_zero_iff]
    constructor
    · intro hall; exact ⟨_hT, hall⟩
    · rintro ⟨_, hall⟩; exact hall

/-- `hK` is satisfiable for the toy (`K = 1`). -/
theorem toy_hK : ∃ K, ∀ n, toyStreaming.stateBits n ≤ K :=
  ⟨1, fun n => by have h : toyStreaming.stateBits n = 1 := rfl; omega⟩

/-- `hU` is satisfiable for the toy (`updateTime = 5`). -/
theorem toy_hU : ∀ n, 2 ≤ toyStreaming.updateTime n :=
  fun n => by have h : toyStreaming.updateTime n = 5 := rfl; omega

-- ---------------------------------------------------------------------------
-- 6. Non-vacuity of the tie relation: a concrete halting run
-- ---------------------------------------------------------------------------

/-- Immediate-halt machine: from control `0` it halts at `1` (accept) or `2`
    (reject), reading nothing.  `states = 3` so both halt controls are legal,
    and `haltAbsorb` holds because every control `≥ 1` maps to itself. -/
def immOTM (ans : Bool) : OTM where
  states := 3
  delta := fun c b => if c = 0 then (if ans then 1 else 2, 2, b) else (c, 2, b)
  work := 1
  statesPos := by omega
  ctrlOk := by
    intro c bit hc
    by_cases h : c = 0
    · subst h; simp; split <;> omega
    · simp [h]; omega
  haltAbsorb := by
    intro c bit h1 h2
    have hne : c ≠ 0 := by omega
    simp [hne]

theorem immOTM_runK_one (ans : Bool) (c : OTMConfig) (hc : c.ctrl = 0) :
    (OTM.runK (immOTM ans) c 1).ctrl = if ans then 1 else 2 := by
  show (OTM.tick (immOTM ans) c).ctrl = _
  simp [OTM.tick, immOTM, hc]

/-- `OTM.RunsIn` is inhabited from ANY running configuration: the immediate
    machine runs for one tick and halts with the requested answer.  This checks
    the tie relation is not vacuous (it is NOT a simulation of a streaming
    algorithm). -/
theorem immOTM_runsIn_of_ctrl (ans : Bool) (c : OTMConfig) (hc : c.ctrl = 0) :
    OTM.RunsIn (immOTM ans) c 1 ans := by
  refine ⟨1, Nat.le_refl 1, ?_, ?_, ?_⟩
  · intro j' hj
    have h0 : j' = 0 := by omega
    subst h0
    exact hc
  · rw [immOTM_runK_one ans c hc]
    cases ans <;> simp
  · rw [immOTM_runK_one ans c hc]
    cases ans <;> simp

theorem immOTM_runsIn (ans : Bool) (T : Array Bool) :
    OTM.RunsIn (immOTM ans) (OTM.startConfig T) 1 ans :=
  immOTM_runsIn_of_ctrl ans _ rfl

-- ---------------------------------------------------------------------------
-- 6b. A genuine simulation when the state is constant (`stateBits = 0`)
-- ---------------------------------------------------------------------------

/-- With `stateBits ≡ 0` the fold is always `M.init` (`< 2^0 = 1`), so the
    answer `M.finish 0` is independent of the table and the immediate machine
    decides it.  This is a real `TiedOneTapeSim` witness: the simulation exists
    unconditionally for constant-state streamers. -/
theorem simulate_of_stateBits_zero (s : Nat → Nat) (M : StreamingAlgorithm s)
    (h0 : ∀ n, M.stateBits n = 0) :
    ∃ T : TiedOneTapeSim s, ∀ n Tarr, Tarr.size = 2 ^ n →
      T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n := by
  have hfold : ∀ n (Tarr : Array Bool), Tarr.size = 2 ^ n →
      Tarr.foldl M.step M.init = 0 := by
    intro n Tarr hT
    have h := M.stateOk n Tarr hT Tarr.size (Nat.le_refl _)
    have htake : Tarr.take Tarr.size = Tarr := by ext i <;> simp
    rw [htake] at h
    have hp : 2 ^ M.stateBits n = 1 := by rw [h0 n]
    omega
  refine ⟨{ m := immOTM (M.finish 0), steps := fun _ _ => 1, ties := ?_ }, ?_⟩
  · intro n Tarr hT
    refine ⟨M.finish 0, ?_, ?_⟩
    · have hc := M.correct n Tarr hT
      rw [hfold n Tarr hT] at hc
      exact hc
    · exact immOTM_runsIn_of_ctrl _ _ (simConfig_ctrl n Tarr)
  · intro n Tarr _hT
    show 1 ≤ 2 ^ n * M.updateTime n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 1 ≤ M.updateTime n := Nat.le_trans (M.workPos n) (M.workOk n)
    calc 1 = 1 * 1 := by omega
      _ ≤ 2 ^ n * M.updateTime n := Nat.mul_le_mul h1 h2

-- ---------------------------------------------------------------------------
-- 6c. The step-bound arithmetic (why `hU : 2 ≤ updateTime` is the honest fix)
-- ---------------------------------------------------------------------------

/-- `n + 1 ≤ 2 ^ n`: the one-pass overhead `n + 1` fits inside the table size. -/
theorem two_pow_ge_succ : ∀ n, n + 1 ≤ 2 ^ n
  | 0 => by omega
  | n + 1 => by
    have ih := two_pow_ge_succ n
    rw [Nat.pow_succ]
    omega

/-- If the per-bit update time is at least `2`, then a one-pass simulation that
    costs `2^n + (n + 1)` ticks fits inside the A2 budget `2^n * updateTime n`.
    With `updateTime n = 1` it does NOT fit: the bound `2^n * 1` is exactly the
    table length and leaves no room for the `n + 1` delimiter scan.  Hence the
    honest hypothesis is `hU : ∀ n, 2 ≤ M.updateTime n` (option (a)), or the
    additive form `steps ≤ 2^n * updateTime n + (n + 1)` (option (b)). -/
theorem onepass_fits (n u : Nat) (hu : 2 ≤ u) : 2 ^ n + (n + 1) ≤ 2 ^ n * u := by
  have h1 := two_pow_ge_succ n
  calc 2 ^ n + (n + 1) ≤ 2 ^ n + 2 ^ n := by omega
    _ = 2 ^ n * 2 := by omega
    _ ≤ 2 ^ n * u := Nat.mul_le_mul_left _ hu

-- ---------------------------------------------------------------------------
-- 6d. Small-n probes (decide-level) and the shuttle arithmetic
-- ---------------------------------------------------------------------------

/-- `simConfig` on a concrete 4-bit table (`n = 2`): marker at cell `4`. -/
theorem probe_simConfig_marker :
    (Sim.simConfig 2 #[true, false, true, false]).tape 4 = true := by decide

/-- Closing marker after the unary `n = 2` at cell `4 + 1 + 2 = 7`. -/
theorem probe_simConfig_close :
    (Sim.simConfig 2 #[true, false, true, false]).tape 7 = false := by decide

/-- A concrete one-tick run of the immediate machine on a small table. -/
theorem probe_small_run :
    (OTM.runK (immOTM true) (OTM.startConfig #[true, false]) 1).ctrl = 1 := by decide

/-- A tape-counter shuttle costs `N²`, which exceeds the A2 budget
    `N * updateTime` whenever `updateTime < N`.  In the magnification
    application `updateTime n ≈ 2^(n/200)` while `N = 2^n`, so `N² ≫ N * updateTime n`
    for every `n ≥ 1` -- the shuttle is NOT affordable, which is why B2 needs the
    delimited `simConfig` instead of a counter. -/
theorem shuttle_exceeds (N u : Nat) (hN : 0 < N) (hu : u < N) : N * u < N * N :=
  Nat.mul_lt_mul_of_pos_left hu hN

-- ---------------------------------------------------------------------------
-- 7. What remains: the exact open premise and its clean consequence
-- ---------------------------------------------------------------------------

/-- **The precise missing statement of M1.**  Under bounded streaming state
    (`∃ K, ∀ n, M.stateBits n ≤ K`) a delimited-start tied one-tape simulation
    with the A2 step bound exists.  This is NOT an axiom: it is a `def ... : Prop`.
    Given the B1 barrier above, the machine that realises it cannot be Paper 1's
    `OTM` unchanged on `ctrl` (every `ctrl ≥ 1` is absorbing); it needs a
    Paper 2 machine whose halt set is `{1, 2}` only. -/
def OpenPremise_M1 : Prop :=
  ∀ (s : Nat → Nat) (M : StreamingAlgorithm s), (∃ K, ∀ n, M.stateBits n ≤ K) →
    ∃ T : TiedOneTapeSim s, ∀ n Tarr, Tarr.size = 2 ^ n →
      T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n

/-- `OpenPremise_M1` is exactly the target shape (honest: the premise is the
    construction, so this is a packaging implication, not a proof of it). -/
theorem openPremise_M1_implies_target (s : Nat → Nat) (M : StreamingAlgorithm s)
    (hK : ∃ K, ∀ n, M.stateBits n ≤ K) (h : OpenPremise_M1) :
    ∃ T : TiedOneTapeSim s, ∀ n Tarr, Tarr.size = 2 ^ n →
      T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n :=
  h s M hK

end Sim

-- ---------------------------------------------------------------------------
-- Axiom profile of the M1 results (all must be ⊆ standard three)
-- ---------------------------------------------------------------------------
#print axioms Sim.run_determined_by_ctrl0
#print axioms Sim.startConfig_append_false
#print axioms Sim.toyFold_spec
#print axioms Sim.toy_hK
#print axioms Sim.toy_hU
#print axioms Sim.immOTM_runsIn
#print axioms Sim.simulate_of_stateBits_zero
#print axioms Sim.onepass_fits
#print axioms Sim.probe_simConfig_marker
#print axioms Sim.probe_simConfig_close
#print axioms Sim.probe_small_run
#print axioms Sim.shuttle_exceeds
#print axioms Sim.openPremise_M1_implies_target
