/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only

Paper 2 — M1C (additive simulation bound, `hU` eliminated)

`M1B.streamingToTiedOneTapeSim` proved the bounded-state tied simulation under
an extra hypothesis `hU : ∀ n, 4 ≤ M.updateTime n`.  `hU` is genuinely extra:
A1 only upper-bounds `updateTime`, and `workPos`/`workOk` give only
`1 ≤ updateTime`.  It was used exactly once, in the final arithmetic
`2N + 2 ≤ 4N ≤ N * updateTime` (`N = 2^n`), i.e. to pay for the factor-2
doubling of the input tape.

This file restates the bound ADDITIVELY,

    steps ≤ 2^n * updateTime n + (2^n + 2),

which holds with no hypothesis on `updateTime` beyond the structure's own
`1 ≤ updateTime` (from `workPos` + `workOk`).  The construction is `M1B`'s
(unchanged); only the step-count arithmetic changes.  Under
`3 ≤ updateTime` the additive form gives the A2-shaped bound with factor 2,
and under `4 ≤ updateTime` it specialises to `M1B`'s multiplicative form
(already proved there).

Imports Paper 1 and `M1B` unchanged; never edits them.
-/
import paper2.M1B

open Sim2

namespace M1C

/-! ## 1. The arithmetic: where `hU` was used, and the additive replacement -/

/-- The additive step arithmetic of the doubled simulation: with `u ≥ 1`,
`2N + 2 ≤ N·u + (N + 2)`.  (`N·u` is kept as one atom; only linear reasoning
about it is needed.) -/
theorem two_mul_add_two_le (N u : Nat) (hu : 1 ≤ u) :
    2 * N + 2 ≤ N * u + (N + 2) := by
  have h : N ≤ N * u := by
    have := Nat.mul_le_mul_left N hu
    simpa using this
  omega

/-- **The exact `hU` usage site.**  At `n = 0` (`N = 1`) the multiplicative
bound `2N + 2 ≤ N·u` is *equivalent* to `4 ≤ u`; so `M1B`'s `hU` is tight and
cannot be dropped from the multiplicative statement. -/
theorem mul_at_zero_iff (u : Nat) :
    (2 * 2 ^ 0 + 2 ≤ 2 ^ 0 * u) ↔ 4 ≤ u := by
  show (2 * 1 + 2 ≤ 1 * u) ↔ 4 ≤ u
  omega

/-- With `u ≥ 3`, the additive bound upgrades to twice the A2 budget. -/
theorem add_le_double_mul (N u : Nat) (hN : 1 ≤ N) (hu : 3 ≤ u) :
    N * u + (N + 2) ≤ 2 * (N * u) := by
  have h3 : N + 2 ≤ N * u := by
    have h : N * 3 ≤ N * u := Nat.mul_le_mul_left N hu
    omega
  omega

/-! ## 2. The simulation with the additive bound (no `hU`) -/

/-- **Bounded-state tied simulation, additive budget.**  Under `hK` alone,
every streaming algorithm becomes a tied one-tape `OTM2` run with
`steps ≤ 2^n * updateTime n + (2^n + 2)`.

This is `M1B.streamingToTiedOneTapeSim` without `hU`: the same machine
`simOTM s M (2^K)`, the same initialization `simInit`, the same `steps = 2N+2`,
and the same tie proof (`runHalt` + `ctrl_ge_before` + `preFold_lt`); only the
final arithmetic is replaced by `two_mul_add_two_le` fed by
`1 ≤ updateTime n`. -/
theorem streamingToTiedOneTapeSim_add (s : Nat → Nat) (M : StreamingAlgorithm s)
    (hK : ∃ K, ∀ n, M.stateBits n ≤ K) :
    ∃ Tz : TiedOneTapeSim2 s, ∀ n Tarr, Tarr.size = 2 ^ n →
      Tz.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n + (2 ^ n + 2) := by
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
    show 2 * 2 ^ n + 2 ≤ 2 ^ n * M.updateTime n + (2 ^ n + 2)
    exact two_mul_add_two_le _ _ (Nat.le_trans (M.workPos n) (M.workOk n))

/-- **A2-shaped bound with factor two**, from the additive bound under
`3 ≤ updateTime` (weaker than `M1B`'s `hU : 4 ≤ updateTime`). -/
theorem streamingToTiedOneTapeSim_double (s : Nat → Nat) (M : StreamingAlgorithm s)
    (hK : ∃ K, ∀ n, M.stateBits n ≤ K) (h3 : ∀ n, 3 ≤ M.updateTime n) :
    ∃ Tz : TiedOneTapeSim2 s, ∀ n Tarr, Tarr.size = 2 ^ n →
      Tz.steps (2 ^ n) Tarr ≤ 2 * (2 ^ n * M.updateTime n) := by
  obtain ⟨Tz, hTz⟩ := streamingToTiedOneTapeSim_add s M hK
  exact ⟨Tz, fun n Tarr hT =>
    Nat.le_trans (hTz n Tarr hT) (add_le_double_mul _ _ Nat.one_le_two_pow (h3 n))⟩

/-! ## 3. The toy, with no `hU` at all -/

/-- **Compiled realization without `hU`.**  `M1`'s toy streamer (state bound
`K = 1`, `updateTime = 5`) satisfies the additive theorem with no extra
hypothesis.  (The round-3 version in `M1B` needed `toy_hU4 : 4 ≤ updateTime`.) -/
theorem toy_sim_realized_add :
    ∃ Tz : TiedOneTapeSim2 (fun _ => 0),
      ∀ n Tarr, Tarr.size = 2 ^ n →
        Tz.steps (2 ^ n) Tarr ≤ 2 ^ n * Sim.toyStreaming.updateTime n + (2 ^ n + 2) :=
  streamingToTiedOneTapeSim_add (fun _ => 0) Sim.toyStreaming Sim.toy_hK

/-- The toy also gets the factor-2 A2-shaped bound (`updateTime = 5 ≥ 3`),
without `hU`. -/
theorem toy_sim_realized_double :
    ∃ Tz : TiedOneTapeSim2 (fun _ => 0),
      ∀ n Tarr, Tarr.size = 2 ^ n →
        Tz.steps (2 ^ n) Tarr ≤ 2 * (2 ^ n * Sim.toyStreaming.updateTime n) :=
  streamingToTiedOneTapeSim_double _ _ Sim.toy_hK
    (fun n => by have h : Sim.toyStreaming.updateTime n = 5 := rfl; omega)

/-! ## 4. Packaging: the additive open premise and its consequence -/

/-- The `OTM2` version of M1's open premise, with the additive budget.  Unlike
the OTM version (`Sim.OpenPremise_M1`), this one is PROVED below. -/
def OpenPremise_M1_add : Prop :=
  ∀ (s : Nat → Nat) (M : StreamingAlgorithm s), (∃ K, ∀ n, M.stateBits n ≤ K) →
    ∃ T : TiedOneTapeSim2 s, ∀ n Tarr, Tarr.size = 2 ^ n →
      T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n + (2 ^ n + 2)

/-- **`OpenPremise_M1_add` holds** (it is exactly the additive theorem). -/
theorem openPremise_M1_add_holds : OpenPremise_M1_add :=
  fun s M hK => streamingToTiedOneTapeSim_add s M hK

/-- Its target shape: a delimited-start tied `OTM2` simulation with the
additive step bound. -/
theorem openPremise_M1_add_implies_target (s : Nat → Nat) (M : StreamingAlgorithm s)
    (hK : ∃ K, ∀ n, M.stateBits n ≤ K) (h : OpenPremise_M1_add) :
    ∃ T : TiedOneTapeSim2 s, ∀ n Tarr, Tarr.size = 2 ^ n →
      T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n + (2 ^ n + 2) :=
  h s M hK

#print axioms two_mul_add_two_le
#print axioms mul_at_zero_iff
#print axioms add_le_double_mul
#print axioms streamingToTiedOneTapeSim_add
#print axioms streamingToTiedOneTapeSim_double
#print axioms toy_sim_realized_add
#print axioms toy_sim_realized_double
#print axioms OpenPremise_M1_add
#print axioms openPremise_M1_add_holds
#print axioms openPremise_M1_add_implies_target

end M1C
