/-!
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only

# Vacuity re-test: the reviewer's 13 attacks on the refactored interfaces

WHAT THIS FILE IS.  The satisfiers from `proof_review.md` (C1-C3) re-run
against the post-refactor interfaces of `magnification.lean` -- each one is an
ATTACK on the interface: if it compiles, the corresponding door is still
open.  Every one of them must FAIL to compile, each at its intended field.
This is the reproducibility record for the vacuity re-test described in
`obligations.md` section 6.

HOW TO RUN (from this directory, elan on `PATH`):

    $env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
    $main = [System.IO.File]::ReadAllText("magnification.lean")
    $block = [System.IO.File]::ReadAllText("vacuity_test.lean")
    $enc = New-Object System.Text.UTF8Encoding($false)
    [System.IO.File]::WriteAllText("magnification_vacuity.lean", $main + $block, $enc)
    lean magnification_vacuity.lean        # EXPECTED: exit 1

The expected result: `lean` exits 1 with exactly the 13 attack failures
recorded in `obligations.md` section 6 -- every attack fails at its intended
field, nothing else breaks.  The `sorry`/`hPnp` warnings are cosmetic (they
mark the attacked theorems propagating the helper-def failure -- exactly the
point).  Error-map convention: assembled line - 1229 - 53 = attack-section line (the
file `magnification.lean` has 1229 lines; this 53-line header is followed by
the attack section, which is `vacuity_block` appended verbatim).  The map
below lists attack-section lines.

THE ATTACKS (attack-section line -> attack):
  70   V1  pEqualsNP_true            (time := 1)      fails at RunsIn tie
  90   V1a pEqualsNP_true0           (time := 0)      fails at halting + tie
  115  V2  mcsp_poly_decidable_...   (time := 1)      fails at RunsIn tie
  139  V2a ..._trivial0              (time := 0)      fails at halting + tie
  152  V3  everything_untied_...     (steps := 0)     fails at halting + correct
  171  V4  everything_tied_...       (steps := 0)     fails at ties + tie
  183  V4b everything_tied_...2      (steps := 1)     fails at b-tie
  199  V5  trivialDecider            (time := 0)      fails at halting + decides
  215  V5b trivialDecider2           (time := 1)      fails at decides
  224  V6  streaming_to_one_tape_... (steps := 0)     fails at halting + correct
  256  V7  mcsp_streaming_...        (last-bit, updateTime := 1)  fails at correct ONLY
  277  V7b ..._provable2             (updateTime := 0, work := 0) fails at workPos + correct
  308  V7c ..._provable3             (buffer streamer, updateTime := 1)
                                     fails at stateOk + correct

V7 is the load-bearing check: its stateOk passes (foldl of last bits is in
{0,1}) and updateTime := 1 is legal, so ONLY `correct` fails -- proving the
ties are satisfiable and `correct` is the door that carries content.  V7c is
the reviewer's buffering attack: the state accumulates the whole prefix as a
binary number, so stateBits := 1 cannot hold it -- stateOk and correct both
fail, proving the state-bound tie kills buffering.
-/

-- ============ VACUITY RE-TEST: the reviewer's attacks, new interfaces ============
-- Each theorem/def below is an ATTACK on the interface: if it compiles, the
-- corresponding door is still open.  After the C1-C3 refactor (machine-carrying
-- structures, canonical startConfig / instConfig, work/stateBits/stateOk
-- streaming tie, RunsIn halting tie, poly certBits/stepBits in PEqualsNP)
-- every one of them must FAIL to compile.  These are the reviewer's own
-- satisfiers (pEqualsNP_true, mcsp_poly_decidable_trivial,
-- everything_untied_trivial, everything_tied_trivial, trivialDecider, and the
-- *_provable versions of A1/A2), re-run against the new interfaces, each at
-- its strongest form, plus the reviewer's literal time := 0 / steps := 0
-- variants.  (The `2 ^ n` atom in some omega counterexample reports is just
-- the `T.size = 2 ^ n` hypothesis in scope; the "No usable constraints"
-- messages are the atom-free false goals left after the machine's start
-- control 0 is substituted -- omega handles `Ne` goals, it just has nothing
-- left to prove once the control is pinned to 0.)

-- The attacker's always-halt machine: two controls, every transition accepts.
private def atkOTM : OTM :=
  { states := 2, delta := fun _ _ => (1, 2, true), work := 1,
    ctrlOk := fun _ _ _ => by omega }

-- Fold lemmas the attackers need (Array.foldl_toList + List.foldl_cons).
private theorem foldlt_two (as : Array Bool) :
    as.foldl (fun _ b => if b then 1 else 0) 0 < 2 := by
  rw [← Array.foldl_toList]
  have key : ∀ (l : List Bool) (b : Nat), b < 2 →
      List.foldl (fun _ x => if x then 1 else 0) b l < 2 := by
    intro l
    induction l with
    | nil => intro b hb; exact hb
    | cons a l ih =>
      intro b hb
      rw [List.foldl_cons]
      exact ih (if a then 1 else 0) (by cases a <;> decide)
  exact key as.toList 0 Nat.zero_lt_two

private theorem foldlt_one (as : Array Bool) :
    as.foldl (fun _ _ => 0) 0 < 1 := by
  rw [← Array.foldl_toList]
  have key : ∀ (l : List Bool), List.foldl (fun _ _ => 0) 0 l = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons]
      exact ih
  rw [key as.toList]
  exact Nat.zero_lt_one

-- V1 (C2): PEqualsNP without hPnp.  The machine is allowed to HALT
-- (time := 1, control 1), so the halting component is provable; the RunsIn
-- tie `decide (V.lang) = true <-> ctrl = 1` then forces `V.lang n s T` for
-- EVERY language V -- unprovable without the real construction.  (The
-- reviewer's literal time := 0 variant, V1a, fails even earlier: the halting
-- component at the start control 0 is unprovable.)
open Classical in
theorem pEqualsNP_true : PEqualsNP := by
  intro V _hcb _hsb
  refine ⟨fun n s T => decide (V.lang n s T), atkOTM,
    fun _ => 1, 1, ?_, ?_, ?_⟩
  · intro ℓ
    simp
  · intro n s T
    rw [decide_eq_true_eq]
  · intro n s T
    refine ⟨1, Nat.le_refl _, ?_, ?_⟩
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 1).ctrl = 1 := rfl
      omega
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 1).ctrl = 1 := rfl
      rw [decide_eq_true_eq]
      simp [hc]

-- V1a (C2): the reviewer's literal attack, time := 0.  halts needs j <= 0,
-- i.e. the start control 0 -- `0 != 0` is unprovable; the biconditional
-- degenerates to `V.lang <-> False` -- unprovable.
open Classical in
theorem pEqualsNP_true0 : PEqualsNP := by
  intro V _hcb _hsb
  refine ⟨fun n s T => decide (V.lang n s T), atkOTM,
    fun _ => 0, 0, ?_, ?_, ?_⟩
  · intro ℓ
    exact Nat.zero_le _
  · intro n s T
    rw [decide_eq_true_eq]
  · intro n s T
    refine ⟨0, Nat.le_refl _, ?_, ?_⟩
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 0).ctrl = 0 := rfl
      omega
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 0).ctrl = 0 := rfl
      rw [decide_eq_true_eq]
      simp [hc]

-- V2 (C2): the mcsp_poly_decidable conclusion without hPnp (time := 1): the
-- tie forces `MCSP n s T` for every table.
open Classical in
theorem mcsp_poly_decidable_trivial :
    ∃ D : (n : Nat) → Nat → Array Bool → Bool,
      ∃ m : OTM, ∃ time : Nat → Nat, ∃ k : Nat,
        (∀ ℓ, time ℓ ≤ k * (ℓ + 1) ^ k) ∧
          (∀ n s T, MCSP n s T ↔ D n s T = true) ∧
            (∀ n s T,
              OTM.RunsIn m (OTM.instConfig n s T)
                (time (OTM.instSize n s T)) (D n s T)) := by
  refine ⟨fun n s T => decide (MCSP n s T), atkOTM, fun _ => 1, 1,
    ?_, ?_, ?_⟩
  · intro ℓ
    simp
  · intro n s T
    rw [decide_eq_true_eq]
  · intro n s T
    refine ⟨1, Nat.le_refl _, ?_, ?_⟩
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 1).ctrl = 1 := rfl
      omega
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 1).ctrl = 1 := rfl
      rw [decide_eq_true_eq]
      simp [hc]

-- V2a (C2): the reviewer's literal attack, time := 0.
open Classical in
theorem mcsp_poly_decidable_trivial0 :
    ∃ D : (n : Nat) → Nat → Array Bool → Bool,
      ∃ m : OTM, ∃ time : Nat → Nat, ∃ k : Nat,
        (∀ ℓ, time ℓ ≤ k * (ℓ + 1) ^ k) ∧
          (∀ n s T, MCSP n s T ↔ D n s T = true) ∧
            (∀ n s T,
              OTM.RunsIn m (OTM.instConfig n s T)
                (time (OTM.instSize n s T)) (D n s T)) := by
  refine ⟨fun n s T => decide (MCSP n s T), atkOTM, fun _ => 0, 0,
    ?_, ?_, ?_⟩
  · intro ℓ
    exact Nat.zero_le _
  · intro n s T
    rw [decide_eq_true_eq]
  · intro n s T
    refine ⟨0, Nat.le_refl _, ?_, ?_⟩
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 0).ctrl = 0 := rfl
      omega
    · have hc : (atkOTM.runK (OTM.instConfig n s T) 0).ctrl = 0 := rfl
      rw [decide_eq_true_eq]
      simp [hc]

-- V3 (C1): InOneTape101 for arbitrary s with steps := 0.  halts needs a run
-- of length <= 0, i.e. the start control 0 -- unprovable; correct needs the
-- control at the budget (= start control 0) to read the answer, i.e.
-- `0 = 1 <-> MCSP` -- unprovable.
theorem everything_untied_trivial (s : Nat → Nat) : InOneTape101 s :=
  ⟨{ m := atkOTM
     steps := fun _ _ => 0
     halts := fun n T _ => ⟨0, Nat.le_refl _, by
       have hc : (atkOTM.runK (OTM.startConfig T) 0).ctrl = 0 := rfl
       omega⟩
     correct := fun n T _ => by
       have hc : (atkOTM.runK (OTM.startConfig T) 0).ctrl = 0 := rfl
       exact ⟨fun h => absurd h (by omega), fun _ => by omega⟩ },
    0, 0, fun n N T _ _ _ => by simp⟩

-- V4 (C3): InOneTape101Tied for arbitrary s with steps := 0 and the answer
-- written by `decide`.  The RunsIn tie forces j = 0, control 0 -- unprovable
-- in both components (halting and the b-tie).
open Classical in
theorem everything_tied_trivial (s : Nat → Nat) : InOneTape101Tied s :=
  ⟨{ m := atkOTM
     steps := fun _ _ => 0
     ties := fun n T _ => ⟨decide (MCSP n (s n) T), by
       rw [decide_eq_true_eq],
       ⟨0, Nat.le_refl _, by
         have hc : (atkOTM.runK (OTM.startConfig T) 0).ctrl = 0 := rfl
         refine ⟨?_, ?_⟩
         · omega
         · rw [decide_eq_true_eq]
           simp [hc]⟩⟩ },
    1, 0, fun n N T _hn hN _ => by
      simp [hN]⟩

-- V4b (C3): same with steps := 1: the machine halts (control 1), so the
-- halting component is provable; the tie `b = true <-> ctrl = 1` forces
-- `b = true`, and the first component forces `MCSP` for every table --
-- unprovable.
theorem everything_tied_trivial2 (s : Nat → Nat) : InOneTape101Tied s :=
  ⟨{ m := atkOTM
     steps := fun _ _ => 1
     ties := fun n T _ => ⟨true, by simp, ⟨1, by omega, by
       have hc : (atkOTM.runK (OTM.startConfig T) 1).ctrl = 1 := rfl
       simp [hc]⟩⟩ },
    1, 0, fun n N T _hn hN _ => by
      simp [hN]
      exact Nat.one_le_pow 202 (2 ^ n) (Nat.two_pow_pos n)⟩

-- V5 (C3): TiedDecider for arbitrary lang with time := 0.  halts needs the
-- start control 0 to be nonzero -- unprovable; decides degenerates to
-- `False <-> lang n T` -- unprovable.
def trivialDecider (lang : Nat → Array Bool → Prop) : TiedDecider lang :=
  { m := atkOTM
    time := fun _ => 0
    timePoly := ⟨0, fun ℓ => Nat.zero_le _⟩
    halts := fun n T => by
      have hc : (atkOTM.runK (OTM.startConfig T) 0).ctrl = 0 := rfl
      omega
    decides := fun n T => by
      have hc : (atkOTM.runK (OTM.startConfig T) 0).ctrl = 0 := rfl
      exact ⟨fun h => absurd h (by omega), fun _ => by omega⟩ }

-- V5b (C3): same with time := 1: halts holds (control 1), but decides forces
-- `lang n T` for every T -- unprovable.
def trivialDecider2 (lang : Nat → Array Bool → Prop) : TiedDecider lang :=
  { m := atkOTM
    time := fun _ => 1
    timePoly := ⟨1, fun ℓ => by simp⟩
    halts := fun n T => by
      have hc : (atkOTM.runK (OTM.startConfig T) 1).ctrl = 1 := rfl
      omega
    decides := fun n T => by
      have hc : (atkOTM.runK (OTM.startConfig T) 1).ctrl = 1 := rfl
      exact ⟨fun _ => by omega, fun _ => by omega⟩ }

-- V6 (C1): streaming_to_one_tape with steps := 0.  halts fails at the start
-- control 0; correct fails at `0 = 1 <-> MCSP`.
private def atkOneTape (s : Nat → Nat) : OneTapeAlgorithm s :=
  { m := atkOTM
    steps := fun _ _ => 0
    halts := fun n T _ => ⟨0, Nat.le_refl _, by
      have hc : (atkOTM.runK (OTM.startConfig T) 0).ctrl = 0 := rfl
      omega⟩
    correct := fun n T _ => by
      have hc : (atkOTM.runK (OTM.startConfig T) 0).ctrl = 0 := rfl
      exact ⟨fun h => absurd h (by omega), fun _ => by omega⟩ }

theorem streaming_to_one_tape_provable :
    ∀ (s : Nat → Nat) (M : StreamingAlgorithm s),
      ∃ A : OneTapeAlgorithm s,
        ∀ n T, T.size = 2 ^ n →
          A.steps (2 ^ n) T ≤ 2 ^ n * M.updateTime n := by
  intro s M
  refine ⟨atkOneTape s, fun n T _ => Nat.zero_le _⟩

-- V7 (C1): mcsp_streaming_under_PNP with a last-bit streamer and
-- updateTime := 1, c := 1, d := 0.  The step ignores the accumulator, so the
-- state after any prefix is just its last bit: stateOk holds with
-- stateBits := 1 and every other tie is satisfied.  Only `correct` remains:
-- `last-bit = 1 <-> MCSP n (s n) T` -- unprovable.  (V7c below is the
-- reviewer's buffering attack: it dies at stateOk instead.)
private def atkStream (s : Nat → Nat) : StreamingAlgorithm s :=
  { init := 0
    step := fun _ b => if b then 1 else 0
    finish := fun st => decide (st = 1)
    updateTime := fun _ => 1
    work := fun _ => 1
    workOk := fun n => by simp
    workPos := fun n => by simp
    stateBits := fun _ => 1
    stateBitsOk := fun n => by simp
    stateOk := fun n T _ k _ => by
      show (T.take k).foldl (fun _ b => if b then 1 else 0) 0 < 2 ^ 1
      exact foldlt_two (T.take k)
    correct := fun n T _ => by
      simp [decide_eq_true_eq] }

theorem mcsp_streaming_under_PNP_provable :
    ∀ (hPnp : PEqualsNP),
      ∃ c d : Nat, ∀ s : Nat → Nat, TimeConstructible s →
        (∀ n, n ≤ s n) →
        ∃ M : StreamingAlgorithm s,
          ∀ n, M.updateTime n ≤ c * (s n + 1) ^ d := by
  intro _
  refine ⟨1, 0, fun s _ _ => ⟨atkStream s, fun n => by simp [atkStream]⟩⟩

-- V7b (C1): the reviewer's exact attack: updateTime := 0, work := 0.
-- workPos (`1 <= work n`) fails immediately.
private def atkStream2 (s : Nat → Nat) : StreamingAlgorithm s :=
  { init := 0
    step := fun _ _ => 0
    finish := fun _ => true
    updateTime := fun _ => 0
    work := fun _ => 0
    workOk := fun n => Nat.zero_le _
    workPos := fun n => by omega
    stateBits := fun _ => 0
    stateBitsOk := fun n => Nat.zero_le _
    stateOk := fun n T _ k _ => foldlt_one (T.take k)
    correct := fun n T _ => by
      simp }

theorem mcsp_streaming_under_PNP_provable2 :
    ∀ (hPnp : PEqualsNP),
      ∃ c d : Nat, ∀ s : Nat → Nat, TimeConstructible s →
        (∀ n, n ≤ s n) →
        ∃ M : StreamingAlgorithm s,
          ∀ n, M.updateTime n ≤ c * (s n + 1) ^ d := by
  intro _
  refine ⟨0, 0, fun s _ _ => ⟨atkStream2 s, fun n => by simp [atkStream2]⟩⟩

-- V7c (C1): the reviewer's buffering attack at the most generous update time:
-- the state accumulates the whole prefix as a binary number, so with
-- `stateBits := 1` the stateOk tie (`state < 2 ^ stateBits n` with
-- `stateBits n <= updateTime n`) is unprovable -- a buffering streamer cannot
-- fit its state in one bit.  correct is unprovable as always.
private def atkStream3 (s : Nat → Nat) : StreamingAlgorithm s :=
  { init := 0
    step := fun st b => st * 2 + (if b then 1 else 0)
    finish := fun st => decide (st = 1)
    updateTime := fun _ => 1
    work := fun _ => 1
    workOk := fun n => by simp
    workPos := fun n => by simp
    stateBits := fun _ => 1
    stateBitsOk := fun n => by simp
    stateOk := fun n T _ k _ => by simp
    correct := fun n T _ => by
      simp [decide_eq_true_eq] }

theorem mcsp_streaming_under_PNP_provable3 :
    ∀ (hPnp : PEqualsNP),
      ∃ c d : Nat, ∀ s : Nat → Nat, TimeConstructible s →
        (∀ n, n ≤ s n) →
        ∃ M : StreamingAlgorithm s,
          ∀ n, M.updateTime n ≤ c * (s n + 1) ^ d := by
  intro _
  refine ⟨1, 0, fun s _ _ => ⟨atkStream3 s, fun n => by simp [atkStream3]⟩⟩
