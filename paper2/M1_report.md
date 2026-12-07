<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M1 report
-->

# M1 report — barrier analysis + delimited-initialization simulation API

Paper 2, Milestone 1. Everything below is machine-checked in Lean 4.36.0 against
Paper 1's vault (`import paper1.magnification`). Repo root `E:\Coding Sam\Research\pnp`.

## 1. Files written

| File | Lines |
|---|---|
| `paper2\M1.lean` | 528 |
| `paper2\M1_report.md` | this file |

No vault file was touched. No git command was run.

## 2. What was proved, and the honest headline

The brief's proposed construction (control packs `(state, phase)`,
`states := 2^K * P`) is **impossible inside Paper 1's exact `OTM`**, and this is
now a theorem, not an opinion:

* `OTM.haltAbsorb` makes **every** control `c ≥ 1` absorbing, not just the halt
  controls `1, 2`. Hence along any run the control is `0` until the first halt.
* With `ctrl` pinned to `0`, `delta` has only the two active rules
  `delta 0 false`, `delta 0 true`. The running dynamics is therefore a
  *one-state* machine (`run_determined_by_ctrl0`).
* So the streaming state can never be carried in the control while running, and
  a one-state binary machine cannot compute an arbitrary monolithic `M.step`.

Consequently a real fix needs a **Paper 2 machine** whose halt set is `{1,2}`
only (running controls `≥ 3` are not absorbed). What M1 delivers is the
*initialization* and the *tie structure* such a machine needs, plus the pieces
that do go through in Paper 1's `OTM` without any change:

* `simConfig n T = OTM.instConfig n 0 T` (T ++ `true` marker ++ unary `n` ++
  `false` marker) with four layout lemmas — this is the B2 fix (input length is
  on the tape), built from Paper 1's exact `instConfig`.
* `TiedOneTapeSim s`, a structure **next to** `TiedOneTape` (same `OTM.RunsIn`
  tie, delimited start). `TiedOneTape` itself is unchanged.
* The B1 barrier theorem, the B3 initialization equality, a concrete
  `StreamingAlgorithm` with bounded state (hK/hU satisfiable), a genuine
  `TiedOneTapeSim` witness for constant-state streamers, and the step-bound
  arithmetic.

## 3. Theorem inventory (`#print axioms` verbatim)

Compiled output of the `#print axioms` commands at the end of `M1.lean`:

```
'Sim.run_determined_by_ctrl0' depends on axioms: [propext, Quot.sound]
'Sim.startConfig_append_false' depends on axioms: [propext, Quot.sound]
'Sim.toyFold_spec' depends on axioms: [propext, Quot.sound]
'Sim.toy_hK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sim.toy_hU' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sim.immOTM_runsIn' depends on axioms: [propext, Quot.sound]
'Sim.simulate_of_stateBits_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sim.onepass_fits' depends on axioms: [propext, Quot.sound]
'Sim.probe_simConfig_marker' does not depend on any axioms
'Sim.probe_simConfig_close' does not depend on any axioms
'Sim.probe_small_run' depends on axioms: [propext, Quot.sound]
'Sim.shuttle_exceeds' does not depend on any axioms
'Sim.openPremise_M1_implies_target' depends on axioms: [propext]
```

Every profile is a subset of `{propext, Classical.choice, Quot.sound}`. No new
`axiom`, `sorry`, `opaque` or `unsafe` (grep-verified).

Definitions and theorems, one line each:

* `Sim.simConfig (n T) : OTMConfig` — `= OTM.instConfig n 0 T`, the delimited start.
* `Sim.TiedOneTapeSim s` — `m : OTM`, `steps`, `ties` via `OTM.RunsIn` at `simConfig`.
* `simConfig_ctrl`, `simConfig_head`, `instConfig_tape` (`rfl`), `simConfig_tape_prefix`,
  `simConfig_marker`, `simConfig_tape_n`, `simConfig_tape_close` — layout lemmas.
* `run_determined_by_ctrl0` — B1: two OTMs agreeing on `delta 0 ·` have equal runs while
  the control stays `0`.
* `getElem!_eq_false_of_le`, `getElem!_append_replicate_false`, `startConfig_append_false`
  — B3 initialization equality (own copy).
* `evalCircuit_nil`, `mcsp_zero_iff` — the `s = 0` MCSP characterization.
* `toyStep`, `toyFinish`, `toyStep_le_max`, `listFold_gen`, `listFold_spec`, `toyFold_spec`,
  `toyStreaming : StreamingAlgorithm (fun _ => 0)`, `toy_hK`, `toy_hU` — a concrete toy with
  bounded state (`stateBits = 1`, `updateTime = 5`) and a proved `correct` field.
* `immOTM ans`, `immOTM_runK_one`, `immOTM_runsIn_of_ctrl`, `immOTM_runsIn` — the tie
  relation is inhabited (one-tick halt from any running config).
* `simulate_of_stateBits_zero` — a real `TiedOneTapeSim` witness when `stateBits ≡ 0`.
* `two_pow_ge_succ`, `onepass_fits` — one-pass cost `2^n + (n+1) ≤ 2^n * u` when `2 ≤ u`.
* `shuttle_exceeds` — `N * u < N * N` when `u < N` (the shuttle is unaffordable).
* `probe_simConfig_marker`, `probe_simConfig_close`, `probe_small_run` — decide-level probes.
* `OpenPremise_M1 : Prop`, `openPremise_M1_implies_target` — the exact missing statement
  packaged as a `def` (never an axiom) plus its clean consequence.

## 4. Compile evidence

```
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
lean paper2\M1.lean
```

Final successful run: **exit code 0, elapsed 1201 ms** (Stopwatch). Only
deprecation warnings (`dif_neg`, `if_pos`, `if_neg`) remain; they do not affect
correctness. Paper 1 warm import is ~1 s, so the whole file is ~1.2 s.

## 5. Step bound — the tightness resolution (honest)

A one-pass simulation costs `2^n` input ticks plus an `n + 1`-tick delimiter /
unary-`n` scan. The A2 budget is `2^n * M.updateTime n`, which is exactly `2^n`
when `updateTime n = 1`; `workPos`/`workOk` only give `1 ≤ work ≤ updateTime`,
so `updateTime` can be `1`. Therefore:

* Option (a) `hU : ∀ n, 2 ≤ M.updateTime n`: then `2^n + (n+1) ≤ 2^n * u`
  (`onepass_fits`, proved). This is the clean hypothesis to state.
* Option (b) additive form `steps ≤ 2^n * updateTime n + (n+1)` always holds for
  a one-pass machine with one tick per bit.
* Option (c): no trick fits exactly, because `updateTime = 1` is admissible.

Does the magnification application force `updateTime ≥ 2`? **No.** A1 only
supplies an upper bound `updateTime n ≤ c*(s n+1)^d`; nothing forces it above
`work n ≥ 1`. So `hU` is a genuine extra hypothesis, stated as such. What I can
prove unconditionally is the arithmetic (`onepass_fits`) and the constant-state
simulation (`simulate_of_stateBits_zero`, whose step is `1 ≤ 2^n * updateTime n`
unconditionally).

## 6. Red-team section

(a) **Non-vacuity.** `toyStreaming` is a concrete `StreamingAlgorithm` with
`stateBits = 1` and `updateTime = 5`; `toy_hK` (`K = 1`) and `toy_hU` (`2 ≤ 5`)
show both hypotheses are satisfiable, and its `correct` field is proved
(`toyFold_spec` + `mcsp_zero_iff`). `simulate_of_stateBits_zero` produces an
actual `TiedOneTapeSim` (non-vacuous witness of the structure). `immOTM_runsIn`
shows `OTM.RunsIn` is inhabited. Decide-level probes run the machinery on small
tables (`probe_simConfig_marker`, `probe_simConfig_close`, `probe_small_run`).

(b) **The tie must force the answer.** `TiedOneTapeSim.ties` uses Paper 1's exact
`OTM.RunsIn`, whose third component is `(b = true ↔ ctrl = 1)`; `simulate_of_stateBits_zero`
fills it with `b = M.finish 0` and the proof `M.correct` transported along
`hfold`. Unpacking direction checked: `RunsIn` gives `HaltsIn`
(`Smoke.lean`'s `smoke_runsIn_tie`), and the answer component is the biconditional
`(b = true ↔ ctrl = 1)`, so `ctrl ∈ {1,2}` really reads the MCSP answer.

(c) **Did I weaken `TiedOneTape`?** No. `TiedOneTapeSim` is a separate structure
started at `simConfig`; `TiedOneTape` and `startConfig` are untouched in the vault.
This is a Paper 2 strengthening (a delimited initialization), not a weakening.

(d) **Axiom audit.** All profiles ⊆ `{propext, Classical.choice, Quot.sound}`.

## 7. Gaps (precise)

Proved:
* B1 as a theorem: control stays `0` while running, so the running machine is
  one-state (`run_determined_by_ctrl0`).
* B3 initialization equality (`startConfig_append_false`).
* Delimited initialization + tie structure (`simConfig`, `TiedOneTapeSim`).
* A real simulation for `stateBits ≡ 0` (`simulate_of_stateBits_zero`).
* One-pass step arithmetic under `hU` (`onepass_fits`).

Not proved (the exact open premise, `OpenPremise_M1`):
* For general bounded-state `M` (`∃ K, ∀ n, M.stateBits n ≤ K`) a delimited-start
  `TiedOneTapeSim` with the A2 bound. Blocked by B1 for Paper 1's `OTM`: because
  `haltAbsorb` freezes every `ctrl ≥ 1`, the machine cannot carry the streaming
  state in the control and is a one-state binary machine while running. The fix
  requires a Paper 2 machine with halt set `{1, 2}` (running controls `≥ 3` not
  absorbed) and a running-control predicate in the tie; that machine model and
  its simulation proof are the remaining obligation.

No `P = NP` / `P ≠ NP` claim is made here.

---

# Round 2 — the {1,2}-halt machine and the general bounded-state simulation

<!-- Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3 -->

## R2.1 Files written

| File | Lines |
|---|---|
| `paper2\M1B.lean` | 627 |
| `paper2\M1_report.md` | this file (Round 2 appended) |

## R2.2 Design choice: (a) a new machine, not (b) a tape-state encoding

The B4 barrier is fatal to (b) *inside Paper 1's `OTM`*: `OTM.haltAbsorb`
absorbs every `c ≥ 1`, so `ctrl = 0` throughout the run and `delta` has only
two active rules.  A one-state binary machine cannot compute an arbitrary
monolithic `M.step`, so no tape-only encoding can realise the simulation for
all `M`.  I therefore took (a): `OTM2`, identical to `OTM` except
`haltAbsorb` is required only on the halt set `{1,2}`.  `OTM` and every Paper 1
definition are imported unchanged.

## R2.3 What closed

* `OTM2` + `OTM2.tick`/`runK` + `OTM2.RunsIn` (`IsHalt c := c = 1 ∨ c = 2`),
  with `runK_ctrl_lt`, halt-absorption and run-composition re-proved.
* Strictness: `strictOTM2` moves `3 → 4` while running
  (`strictOTM2_ctrl_changes`); in Paper 1's `OTM` that is impossible
  (`OTM_ctrl_absorb`).
* The packed-control construction: `enc S ph st pm = 3 + (S*ph+st)*2 + pm`,
  decode lemmas (`decP/decPh/decSt` on `enc`), and the transition lemmas
  `simDelta_enc0`, `simDelta_enc1_same`, `simDelta_enc1_delim`.
* A doubled delimited initialization `dblTape`/`simInit` (`T ++ T` interleaved as
  pairs `(b,b)` plus the delimiter `(true,false)`): the delimiter is detectable
  because aligned pairs are never `(true,false)`.  This removes the B2
  end-detection wall at a factor-2 cost.
* The run invariant `runEven`/`runOdd` (`2q` and `2q+1` ticks), the halting run
  `runHalt` (`2N+2` ticks, ctrl `= if M.finish (T.foldl M.step M.init) then 1 else 2`),
  and `ctrl_ge_before` (every pre-halt control is a packed control `≥ 3`).
* `TiedOneTapeSim2` and the general theorem:

  ```lean
  theorem streamingToTiedOneTapeSim (s : Nat → Nat) (M : StreamingAlgorithm s)
      (hK : ∃ K, ∀ n, M.stateBits n ≤ K)
      (hU : ∀ n, 4 ≤ M.updateTime n) :
      ∃ Tz : TiedOneTapeSim2 s, ∀ n Tarr, Tarr.size = 2 ^ n →
        Tz.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n
  ```

  with `steps = 2N + 2`.  `hU : 4 ≤ updateTime` is needed because doubling costs
  `2N + 2`: `2N + 2 ≤ 4N ≤ N * updateTime` for `N ≥ 1`.  `hK` is used exactly
  through `preFold_lt` (i.e. `stateOk` + `stateBits ≤ K`), so the packed state
  always fits in `S = 2^K`.

## R2.4 `#print axioms` verbatim

```
'Sim2.strictOTM2_ctrl_changes' depends on axioms: [propext, Quot.sound]
'Sim2.simDelta_enc0' depends on axioms: [propext, Quot.sound]
'Sim2.simDelta_enc1_same' depends on axioms: [propext, Quot.sound]
'Sim2.simDelta_enc1_delim' depends on axioms: [propext, Quot.sound]
'Sim2.preFold_size' depends on axioms: [propext, Quot.sound]
'Sim2.runEven' depends on axioms: [propext, Quot.sound]
'Sim2.runHalt' depends on axioms: [propext, Quot.sound]
'Sim2.ctrl_ge_before' depends on axioms: [propext, Quot.sound]
'Sim2.streamingToTiedOneTapeSim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All ⊆ `{propext, Classical.choice, Quot.sound}`; grep finds no `axiom`,
`sorry`, `opaque` or `unsafe`.

## R2.5 Compile evidence

```
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
lean paper2\M1B.lean
```

Final successful run: **exit code 0, elapsed 1403 ms** (Stopwatch).

## R2.6 Red team

* **Vacuity of the new machine.** `TiedOneTapeSim2.ties` demands a real
  `OTM2.RunsIn`: a `j ≤ steps` whose prefix has no halt control and whose halt
  control reads the MCSP answer.  The construction supplies `j = 2N+2` and the
  prefix fact is *proved* (`ctrl_ge_before`), not assumed.  A "trivial
  constant-time streamer" does not produce a bogus tie: the answer biconditional
  is discharged by `M.correct`, and the halt control is forced to be the
  `M.finish` value.
* **Step bound for the toy.** M1's `toyStreaming` has `updateTime = 5 ≥ 4`, so
  `hU` holds; `hK` holds with `K = 1` (`toy_hK`).  The theorem therefore applies
  to it (the toy itself lives in `M1.lean`).
* **`haltAbsorb`-analogue.** `OTM2.haltAbsorb` is required only for `c ∈ {1,2}`;
  `strictOTM2` exhibits `3 → 4`, confirming running controls are *not*
  absorbed, while `immOTM` (from M1) shows `1,2` are.

## R2.7 Residual gap

* `OpenPremise_M1` (as defined in M1, over **Paper 1's exact `OTM`**) is **not**
  closed and cannot be by B4: `OTM` cannot carry state in the control, so at
  best a one-state machine is available.  The truthful statement is:

  > `OpenPremise_M1` (OTM version) is refuted-in-spirit by B4; its `OTM2`
  > analogue, `streamingToTiedOneTapeSim`, is now a theorem (under `hU`).

* The remaining honest hypothesis is `hU : ∀ n, 4 ≤ M.updateTime n`.  It is
  *not* implied by A1 (which only upper-bounds `updateTime`), so it is a genuine
  extra assumption, stated in the signature.  Removing it would need an
  `N + O(1)`-cost end-detection (a better delimiter encoding than doubling) or
  the additive bound `steps ≤ 2^n * updateTime n + (2^n + 2)`.

No `P = NP` / `P ≠ NP` claim is made.


---

# Round 3 (compiled instantiation)

<!-- Copyright (C) 2026 Adi (Noor Tauqir) � AGPLv3 -->

`paper2\M1B.lean` now also `import paper2.M1` (oleans built with
`lean -o paper2\M1.olean paper2\M1.lean`) and applies the general theorem to
M1's concrete toy streamer:

```lean
theorem toy_sim_realized :
    ? Tz : TiedOneTapeSim2 (fun _ => 0),
      ? n Tarr, Tarr.size = 2 ^ n ?
        Tz.steps (2 ^ n) Tarr = 2 ^ n * Sim.toyStreaming.updateTime n :=
  streamingToTiedOneTapeSim (fun _ => 0) Sim.toyStreaming Sim.toy_hK toy_hU4
```

with `toy_hU4 : ? n, 4 = Sim.toyStreaming.updateTime n` (updateTime = 5) and
`toy_nonconstant : Sim.toyStreaming.finish 0 ? Sim.toyStreaming.finish 1`
(the toy decides MCSP at threshold 0, so its answer is non-constant).

Verbatim axioms:

```
'Sim2.toy_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sim2.toy_hU4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sim2.toy_sim_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Compile: `lean paper2\M1B.lean` ? **exit 0, 1388 ms** (654 lines total).
No `axiom`/`sorry`/`opaque`/`unsafe`.
