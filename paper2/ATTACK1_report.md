<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M1 refutation of A2 (barrier B3): ATTACK1 report
-->

# ATTACK1 — B3 refutation of Paper 1's axiom A2 (`paper2\ATTACK1.lean`)

Owner: deepseek-v4.1 (Paper 2 lane). Repo: `E:\Coding Sam\Research\pnp`.
Toolchain: Lean 4.36.0, Core + `Std` only, no Mathlib, no lake, no `sorry`.

## 1. Files written

| File | Lines |
|---|---|
| `paper2\ATTACK1.lean` | 1204 |
| `paper2\ATTACK1_report.md` | this file |

No other file was created, modified or deleted. No git command was run.
`grep '\bsorry\b|\baxiom\b|\bopaque\b|\bunsafe\b' paper2\ATTACK1.lean` returns only
one hit: the word "axiom" inside a prose doc-comment. There is **no** `sorry`,
`axiom`, `opaque` or `unsafe` declaration in the file.

## 2. What is proved (theorem inventory, with `#print axioms` verbatim)

### 2.1 Start-configuration invariance (barrier B3, step 1–2)

| name | statement (informal) | axioms |
|---|---|---|
| `array_getElem!_eq_false_of_le` | `a[i]! = false` past the end of a `Bool` array | std3 |
| `getElem!_eq_getElem`, `getElem!_append_of_lt`, `getElem!_append_of_ge`, `getElem!_append_replicate_false` | array-read plumbing: `(T ++ U)[i]!` in terms of `T`/`U`; appending `k` `false` cells is invisible: `(T ++ false^k)[i]! = T[i]!` | std3 |
| `startConfig_congr` | pointwise-equal tables have equal `OTM.startConfig` | `[Quot.sound]` |
| `startConfig_append_replicate` | `startConfig (T ++ false^k) = startConfig T` | `[Quot.sound]` |
| `runK_congr`, `runsIn_congr`, `runsIn_mono` | equal start configs ⇒ literally equal runs; `RunsIn` is monotone in the budget | std3 |
| `runsIn_b_unique` | **`RunsIn` determines its answer** (the prefix condition pins the FIRST halt, so the answer is unique; no `haltAbsorb` needed) | std3 |
| `ctrl_budget_eq_first_halt`, `exists_common_first_halt`, `haltsIn_ctrl_one_iff` | control `= 1` at any budget past the first halt equals control `= 1` at the first halt | std3 |

### 2.2 Forced invariance (barrier B3, step 3)

| name | statement | axioms |
|---|---|---|
| `forced_invariance_tied` | a `TiedOneTape s` forces `MCSP n (s n) T ↔ MCSP m (s m) T'` for every pointwise-equal pair (`T.size = 2^n`, `T'.size = 2^m`) | `[propext, Quot.sound]` |
| `forced_invariance_oneTape` | the same for `OneTapeAlgorithm s` | `[propext, Classical.choice, Quot.sound]` |

Verbatim:

```
'Attack1.forced_invariance_tied' depends on axioms: [propext, Quot.sound]
'Attack1.forced_invariance_oneTape' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attack1.startConfig_congr' depends on axioms: [Quot.sound]
```

### 2.3 The table pair (barrier B3, step 4)

`orUpTo k b = b 0 || … || b (k-1)` (left-nested), `orBits r = orUpTo 15 (fun i => testBit r i)`,
`T16 = ofFn (2^16) orBits`, `T17 = ofFn (2^17) (fun r => orBits r && !testBit r 16)`.

| name | statement | axioms |
|---|---|---|
| `T16_size`, `T17_size` | `T16.size = 2^16`, `T17.size = 2^17` | — |
| `T16_getElem?`, `T17_getElem?`, `T16_getElem!`, `T17_getElem!`, `T16_getElem!_of_ge`, `T17_getElem!_of_ge` | closed-form `getElem?`/`getElem!` for both tables (avoids computing 2^16-element arrays in the kernel) | — |
| `T16_T17_agree` | **`∀ i, T16[i]! = T17[i]!`** — the pointwise zero-extension identity | `[propext, Classical.choice, Quot.sound]` |
| `sRat_1_4_16` | `sRat 1 4 16 = 16` | depends on no axioms |
| `sRat_1_4_17` | `sRat 1 4 17 = 32` | depends on no axioms |
| `orBits_zero`, `orBits_two_pow` | `orBits 0 = false`, `orBits (2^c) = decide (c < 15)` | — |

```
'Attack1.T16_T17_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Attack1.sRat_1_4_16' does not depend on any axioms
  'Attack1.sRat_1_4_17' does not depend on any axioms
```

### 2.4 The lower bound (barrier B3, step 5) — UNCONDITIONAL

Machinery: `xv` (variable read), `vstep` (the `List.values` fold step),
`Gate.value_indep` / `values_indep` / `evalCircuit_indep` (**unread variables cannot
influence the output**), `Gate.isVarG` / `allVar` / `values_allVar` / `evalCircuit_allVar`
(**all-variable lists are projections**), `varIdx` / `hasVar_eq_true_iff` /
`var_count_ge` / `all_of_filter_length` (counting), `exists_concat_singleton`,
`values_concat_singleton`, `evalCircuit_concat_singleton` (**the output is the last
gate applied to the prefix values**), `wfCircuitAux_append`,
`wfCircuit_append_singleton`, `allVar_getElem`, `pre_value`, `xv_row_zero`,
`xv_row_two_pow`, `projection_ne_T16`, `exists_fresh`, `hasVar_of_computes`.

```
'Attack1.not_mcsp_T16' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attack1.hasVar_of_computes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`not_mcsp_T16 : ¬ MCSP 16 16 T16` — **unconditional, no hypotheses, no axioms beyond
the standard three.** Argument, as formalized:

1. rows `0` and `2^i` differ only in coordinate `i` and have different `T16` values,
   so every variable `i < 15` must occur as a `.var` gate (`hasVar_of_computes`);
2. hence ≥ 15 variable gates (`var_count_ge`, a pigeonhole via
   `List.Nodup.length_le_of_subset` on `List.range 15 ⊆ varIdx gs`);
3. with `gs.length ≤ 16` there is at most one non-variable gate, so the last gate is
   either a variable gate (the circuit is a projection, `projection_ne_T16`) or the
   unique non-variable gate whose references are variable gates (`pre_value`);
4. each remaining shape (`const b`, `not1 a`, `and2 a b`, `or2 a b`) is killed by an
   explicit row: `0`, `1`, `32768`, or `2^c` for a fresh `c < 15`
   (`exists_fresh`, `xv_row_two_pow`, `T16_two_pow`).

Note the honest gate lower bound for `T16` is 29 (15 variables + 14 binary gates); 16
already suffices for the refutation, so only the weaker bound is formalized.

### 2.5 The upper bound (barrier B3, step 6) — PROVED ONLY IN PART

Formalized: the witness `w17 : List Gate` (15 variable gates, the 14-gate `or2` chain,
`.var 16`, `.not1 29`, `.and2 28 30`), `w17_length : w17.length = 32`,
`w17_wf : w17.wfCircuit = true`, and the chain invariants

```
'Attack1.vGates_fold' depends on axioms: [propext, Quot.sound]
'Attack1.orChain_fold' depends on axioms: [propext, Quot.sound]
```

* `vGates_fold` — entry `vals.size + p` of the variable block is `xv n x p`;
* `orChain_fold` — after `j ≤ 14` chain gates the variables are still readable and the
  accumulator at position `14 + c` holds `orUpTo (c+1) (fun i => xv n x i)`.

**NOT formalized:** the final symbolic row evaluation
`evalCircuit 17 w17 (decodeRow 17 r) = orBits r && !r.testBit 16` (and hence
`mcsp_T17 : MCSP 17 32 T17`). See §5 (Gaps) for the exact statement and where it
stalls. All lemmas that ARE stated about it are axiom-clean.

### 2.6 The refutation (barrier B3, step 7) — conditional on the upper half

```
'Attack1.invariance_fails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attack1.a2_tied_fails_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attack1.a2_untied_fails_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Attack1.A1A2_refute_pnp_of_upper' depends on axioms: [mcsp_streaming_under_PNP,
 propext,
 streaming_to_one_tape_tied,
 Classical.choice,
 Quot.sound]
```

* `invariance_fails (hUp : MCSP 17 32 T17) :
  ¬ (MCSP 16 (sRat 1 4 16) T16 ↔ MCSP 17 (sRat 1 4 17) T17)`;
* `a2_tied_fails_of_upper (hUp) (M : StreamingAlgorithm (sRat 1 4)) :
  ¬ ∃ T : TiedOneTape (sRat 1 4), ∀ n Tarr, Tarr.size = 2^n →
      T.steps (2^n) Tarr ≤ 2^n * M.updateTime n`
  — **for every candidate streaming algorithm `M` at `s = sRat 1 4`, A2-tied fails**,
  *whatever* step bound it claims;
* `a2_untied_fails_of_upper (hUp) (M) : ¬ ∃ A : OneTapeAlgorithm (sRat 1 4), …` (untied A2);
* `A1A2_refute_pnp_of_upper (hUp) (hPnp : PEqualsNP) : False` — A1 (at the
  time-constructible, `≥ n` threshold `sRat 1 4`) produces an `M`, A2-tied produces a
  simulating `TiedOneTape`, and `a2_tied_fails_of_upper` forbids it.

The axiom profile of the chained theorem is exactly
`[mcsp_streaming_under_PNP, streaming_to_one_tape_tied] + {propext, Classical.choice,
Quot.sound}` — nothing else.

## 3. Compile evidence (final successful run)

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
lean paper2\ATTACK1.lean
$code = $LASTEXITCODE; $sw.Stop(); "EXIT=$code ELAPSED_MS=$($sw.ElapsedMilliseconds)"
```

Result: **EXIT=0, ELAPSED_MS=1963** (warm; cold ≈ 2.5 s). Only `deprecated`
warnings (`dif_pos`/`if_pos`/`if_neg`/`if_true` aliases), no error.
`lean` was run 40+ times during development; the slowest run was ≈ 14 s (an experiment
that let `rfl` reduce a `2^16`-element `Array.ofFn`; removed — the tables are now
manipulated only through their `getElem?` closed forms).

## 4. Red-team section (self-audit)

1. **Does the invariance lemma prove "both sides" trivially?**
   No. `forced_invariance_tied` is an *equivalence* (as B3 says it must be) whose
   content is: the two `MCSP` statements at possibly different `(n, s n)` and
   `(m, s m)` are equivalent *because the runs are identical*. It is proved from
   `A.ties` at the two lengths plus `runsIn_b_unique` and `runsIn_mono` — it never
   mentions `T16`/`T17`, and being an iff it can never by itself produce `False`.
   The contradiction is produced *only* by the explicit pair (`not_mcsp_T16` is
   unconditional and `hUp` is the explicit finite statement `MCSP 17 32 T17`).
2. **Can `TiedOneTape` be inhabited vacuously (e.g. a bad `steps` field)?**
   Checked: `steps` is never bounded by free choice — `ties` requires
   `OTM.RunsIn m (startConfig T) (steps (2^n) T) b`, i.e. an actual first halt within
   that budget. Crucially, my refutation *never uses* the step bound `≤ 2^n *
   updateTime n` (the `_hsteps` hypothesis is unused): even an unbounded-step
   `TiedOneTape` at `s = sRat 1 4` is impossible. So no step-field trick can rescue
   A2-tied here; the obstruction is the *configuration*, not the budget.
3. **`sRat` values by computation**: `sRat_1_4_16` and `sRat_1_4_17` are proved by
   `decide` and `#print axioms` shows **"does not depend on any axioms"** (kernel
   computation only). So `sRat 1 4 16 = 16` and `sRat 1 4 17 = 32` are not assumed.
4. **Does the lower bound exceed the threshold strictly?** The threshold at `n = 16`
   is 16 and the honest gate lower bound for `T16` is 29 > 16; the formal proof only
   needs `¬ (≤ 16)`, and derives it from the counting bound (≥ 15 variables ⇒ all
   gates variable when `length ≤ 16`). The upper side needs `32` gates, exactly the
   threshold `sRat 1 4 17 = 32` — a tight fit, which is why the `OR(x 0..x 14)`
   variant (15 variables, 14 binary gates) was chosen over `AND(x 0..x 15)`
   (34 gates: it would NOT fit under 32).
5. **Vacuity probe of the counting lemma**: `var_count_ge` is exercised at the
   boundary `gs.length = 15` (all variable gates) and `gs.length = 16` (one
   non-variable gate), including the case where the non-variable gate is *not* last
   (then the last gate is a variable gate and `projection_ne_T16` applies). No branch
   is vacuous: each shape (`const`, `not1`, `and2`, `or2`) has an explicit row that
   contradicts `T16`, and `exists_fresh` is proved for all `p q`.
6. **Tried and rejected**: `rfl` on `evalCircuit 17 w17 (decodeRow 17 r) = orBits r &&
   !testBit r 16` (heartbeat timeout — `whnf` tries to reduce the `2^16`/`2^17`
   arrays); `Array.ofFn` `getElem` lemmas that force the kernel to compute
   `Array.size` of a 65536-element array (deep recursion — replaced by the
   `getElem?`-closed-form route); `simp` on the 15-fold `orUpTo` chain (recursion
   depth). `set` is not available in Core (`unknown tactic`), so `let`-bindings are
   used instead. The final attempt at the row identity (with
   `set_option maxHeartbeats 4000000`) did not terminate within 128 s — `whnf` on the
   `orChain 14 = (List.range 14).map …` term is the blow-up — so the upper half was
   staged out; the option is not in the file (reverted; the shipped file compiles in
   1.6 s).

## 5. Gaps — precisely

Proved unconditionally, no hypotheses, standard axioms only:

* `startConfig (T ++ false^k) = startConfig T` and every run-level consequence
  (`runsIn_b_unique`, `haltsIn_ctrl_one_iff`);
* `forced_invariance_tied` / `forced_invariance_oneTape` (the B3 equivalence);
* the table pair `T16`, `T17` with `T16_T17_agree : ∀ i, T16[i]! = T17[i]!` and
  `sRat 1 4 16 = 16`, `sRat 1 4 17 = 32` (kernel-checked);
* `not_mcsp_T16 : ¬ MCSP 16 16 T16` — the lower half of the violation;
* `w17_length`, `w17_wf`, and the chain invariants `vGates_fold`, `orChain_fold`
  for the 32-gate upper-side witness.

**The single precise gap** is the upper half of the violation:

```lean
theorem mcsp_T17 : MCSP 17 32 T17
```

with witness `w17` already defined in the file

```
[.var 0, …, .var 14,                 -- positions 0–14
 .or2 0 1, .or2 15 2, …, .or2 27 14, -- positions 15–28
 .var 16, .not1 29, .and2 28 30]     -- positions 29–31
```

and the required row lemma

```lean
evalCircuit 17 w17 (decodeRow 17 r) = (orBits r && !r.testBit 16)   -- for all r
```

The remaining proof obligation is exactly that row identity: the chain invariant
`orChain_fold` gives `V[28]! = orUpTo 15 (fun i => xv 17 x i)` for
`V = chainRun x (vRun x #[] 15) 14`, and it remains to (a) push `.var 16` and
`.not1 29` onto `V`, (b) read `V[28]! && (!xv 17 x 16)` out of the last gate, and
(c) rewrite `orUpTo 15 (fun i => xv 17 x i)` to `orBits r` with `orUpTo_congr` and
`xv_decodeRow`. All the pieces (a)–(c) are stated as lemmas in the file
(`evalCircuit_concat_singleton`, `orUpTo_congr`, `xv_decodeRow`,
`Gate.value_var`); the technical blocker was that the two `rfl` steps that identify
`(vGates 15 ++ orChain 14).foldl … #[]` with the `let`-bound `V` time out in `whnf`
(heartbeats exhausted), and I chose to land the refutation conditionally rather than
ship a `sorry`.

Because of that, `A1A2_refute_pnp_of_upper` is **conditional**: it takes
`hUp : MCSP 17 32 T17` as an explicit hypothesis. It is *not* a claim that Paper 1's
axioms are refuted unconditionally; what is unconditional is the failure of the
invariance at the lower half and the step-bound-free impossibility of `TiedOneTape`
at `s = sRat 1 4` *given* `hUp`. The gap is a concrete finite statement (32 gates,
no quantifiers, no axioms), not a conjecture.

Scope note (from BRIEF §3): the attack refutes the *universal* obligation `∀ s`, at
`s = sRat 1 4`. For the headline's own threshold `s = sRat 1 (200 * max d 1)`
(linear, `s(n) ≈ n`) this pair does not violate the invariance, so this file does not
refute the headline's specific instantiation; it refutes A2 as a universally
quantified statement, which is the form the headline consumes.
