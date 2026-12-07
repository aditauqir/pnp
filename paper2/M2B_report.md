<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M2B (OTM2 port + non-vacuity witness)
-->

# M2B report — the OTM2 port of M2's palindrome bound, and a non-vacuity witness

**Status:** M2's linear palindrome bound is ported to `OTM2` (`paper2/M2B.lean`,
1535 lines, compiles clean).  The port is **non-vacuous**: an explicit 11-state
`OTM2` satisfies both premises at `m = 1, T = 5`, kernel-checked
(`m2_premises_nonvacuous`).  In Paper 1's `OTM` the same premises are jointly
unsatisfiable for `m ≥ 1` — documented below, not hidden.

**Round-2 update (hy4 round-9 red team, main-agent verified):** the premises
force `T ≥ 3m` (`satisfier_time_lower`), which SUBSUMES the crossing bound
(`bound_of_satisfier_time`); a second kernel witness `mm2` (35 controls,
`m = 2`, `T = 8`) is added.  Full detail in §R5.  The file is now 1799 lines.

## 1. Files written

| Path | Lines | What |
|---|---|---|
| `paper2/M2B.lean` | 1535 | The `OTM2` port of M2's Gap-A machinery + linear palindrome bound, and the witness machine `mm1`. |
| `paper2/M2B_report.md` | this file | Report. |

Nothing else was modified.  (`paper2/M1B.olean` was rebuilt as a prerequisite
with the env-provided command; `paper2/M2B.olean` is the build artifact.)

## 2. The vacuity finding (why this port exists)

**Attribution:** found by the hy4 red-team audit of M2, then confirmed against
`paper1/magnification.lean` by the main agent; restated here.

`OTM.haltAbsorb` is a *field* of Paper 1's machine (magnification.lean L339):

```
∀ c bit, 1 ≤ c → c < states → (delta c bit).1 = c
```

Every `OTM` carries it, so along any run the control is pinned to `0` until the
first halt, and the first non-zero control output is the halt control.  For
`AcceptsAt` (first non-zero control is exactly `1`) the two active rules are
`delta 0 false` and `delta 0 true`.  Case analysis on their next controls
`(a, b) ∈ {0,1,≥2}²`, for `m ≥ 1` (so the family has at least the two members
`x = 0` and `x = 1`):

- `a ≥ 2` or `b ≥ 2`: a member whose cell 0 holds that bit dies at step 1
  (control ≥ 2, never `1`), killing `hacc` (witness `x = 0`, or `x = 2^m−1` for
  the other rule).
- `a = b = 1`: accept at step 1 from *any* tape, so a splice is accepted too,
  killing `hrej`.
- `(a,b) = (1,0)`: accepting on a `0` at cell 0.  `hacc` then forces the
  `true`-rule to be productive on cell 1 (move right into the `1`-block, or write
  a readable `0`), otherwise the member `x = 1^m` never accepts.  But every
  splice `x 1^{2m} ȳ` agrees with its member on cell 0, on the whole `1`-block and
  on the false tail beyond `4m`, so the same walk accepts the splice: `hrej`
  fails.
- `(0,1)`: symmetric.

Hence `hacc ∧ hrej` is unsatisfiable for every Paper-1 `OTM` and every `m ≥ 1`;
only `m = 0` survives, where `hrej` is vacuous and the bound
`1 ≤ 2·(2Q+2)^{T+1}` is tautological.  The theorems are *true* but *vacuous in
the nontrivial regime*.

`OTM2` (`M1B`) keeps `haltAbsorb` only for the halt set `{1, 2}`.  Controls
`≥ 3` are non-absorbing and may carry state, so the acceptance decision can be
deferred past a reject-looking prefix, and the premises become satisfiable.

*Honesty:* this vacuity argument is a meta-argument over the two active rules;
it is **not** formalized as a Lean theorem here.  What is formalized is the
repair and its witness (§4, §5).

## 3. Port table

`M2B` is a self-contained restatement: it does **not** import `paper2.M2`
(which is being extended concurrently); it imports `paper2.M1B`
(which imports Paper 1 unchanged).

| `M2` (Paper-1 `OTM`) | `M2B` (`OTM2`) | Notes |
|---|---|---|
| `initConfig` | `initConfig` | `{ctrl := 0, head := 0, tape := f}` |
| `OTM.runK`/`OTM.tick` | `OTM2.runK`/`OTM2.tick` | from `M1B` |
| `runK_succ`, head-move calculus | `runK_succ`, `tick_*`, `runK_head_le`, `runK_le_head` | reproved (same 1-line inductions) |
| `crossesRight`, `crossesLeft`, `crosses` | `crossesRight`, `crossesLeft`, `crosses` (+ aliases `...2`) | |
| `crossStep`, `crossData`, `crossData_length_le` | same (+ alias `crossData2`) | |
| `AgreeLe`, `AgreeGt`, `tick_agree_left/right` | same | |
| `leftPhase`, `rightPhase` | same | |
| `staysLeft`, `staysRight`, `splice`, `splice_*` | same | |
| `splice_halts_left`, `splice_excursion_right` | same | |
| `leftPhase_preserves_gt`, `rightPhase_preserves_le` | same | |
| `splice_cross_once` | `splice_cross_once` | |
| `encList` … `pigeonhole_crossing_sequences` | verbatim | machine-independent arithmetic |
| `pigeonhole_fires_six/seven` | verbatim | `decide` |
| `HaltsAt` | — | unused in M2; omitted |
| `Accepts` (`AcceptsAt`) | `AcceptsAt2` | `ctrl = 1 ∧ ∀ s < t, ¬ IsHalt (ctrl s)` |
| — | **`acceptsAt2_iff`** (new) | `(∃ t, ctrl t = 1) ↔ ∃ t, AcceptsAt2 … t`; uses that `1`/`2` are absorbing |
| `crossData_eq_nil_iff` … `crosses_shift` | same | first-crossing machinery |
| `leftPhase_lt`, `rightPhase_lt`, `Link`, `link_init` | same | |
| `splice_nil_case`, `splice_accepts` | same | the iterated splice / Gap A |
| `crossData_ctrl_lt`, `crossData_dir_lt` | same | `OTM2.runK_ctrl_lt` instead of `OTM.runK_ctrl_lt` |
| `palTape` | `palTape` | |
| `SpliceProperty` | `SpliceProperty2` | `AcceptsAt2` + `OTM2.runK` |
| `spliceProperty_holds` | **`spliceProperty_holds2`** | Gap A closed for `OTM2` |
| `palindrome_bound` | `palindrome_bound2` | |
| `pow_bound_log` | `pow_bound_log` | verbatim |
| `palindrome_bound_log` | `palindrome_bound_log2` | |
| `palindrome_bound_uncond` | **`palindrome_bound_uncond2`** | `2^m ≤ 2·(2Q+2)^(T+1)`, `Q = mm.states` |
| `palindrome_time_lower` | **`palindrome_time_lower2`** | `m ≤ (T+1)·(log2 (2Q+2)+1)+1` |
| `palindrome_bound_bites/met/small`, `splice_pal_check*`, `palTape_check` | verbatim | arithmetic/`decide`, machine-independent |
| `rightMachine*` sanity checks | — | their only `haltAbsorb` use; not needed |

The quadratic sum of M2 §9 is **not** ported (out of scope for M2B; the
concurrent M2 round 4 owns it).  The linear bound and the whole Gap-A/Gap-B
machinery are ported.

## 4. The witness machine (`mm1`)

`states = 11`, halt set `{1, 2}`.  Controls:

| ctrl | meaning |
|---|---|
| 0 | start (read cell 0) |
| 1 | accept |
| 2 | reject |
| 3 / 4 | walked right after cell 0 was `false` / `true` |
| 5 / 6 | cell 1 verified `true`; at cell 2 |
| 7 / 8 | at cell 3, remembering cell 0 = `false` / `true` |
| 9 / 10 | cell 3 matched; checking cell 4 |

Rules (`(next, move, write)`; unlisted controls keep `(c, stay, b)`):

```
0,false → 3,R   0,true → 4,R
3,true  → 5,R   3,false → 2
4,true  → 6,R   4,false → 2
5,true  → 7,R   5,false → 2
6,true  → 8,R   6,false → 2
7,false → 9,R   7,true  → 2
8,true  → 10,R  8,false → 2
9,false → 1     9,true  → 2
10,false→ 1     10,true → 2
```

At `m = 1`, `palTape 1 x` is `x 1 1 x` on cells 0..3 with `false` beyond, so
members are `{0110, 1111}` and splices (`x ≠ y`) are `{0111, 1110}`.  The machine
accepts iff cell 3 = cell 0 while cells 1, 2 are `true` and cell 4 is `false`.

Traces (kernel `decide`, `paper2/M2B.lean` `mm1_hacc` / `mm1_hrej`):

| tape | controls | outcome |
|---|---|---|
| `0110` (member 0) | 0→3→5→7→9→1 (t=5) | accept |
| `1111` (member 1) | 0→4→6→8→10→1 (t=5) | accept |
| `0111` (splice 0,1) | 0→3→5→7→2 (t=4) | reject, `2` absorbing |
| `1110` (splice 1,0) | 0→4→6→8→2 (t=4) | reject, `2` absorbing |

`rejectsAt2` turns "reached control 2 at t=4 and not 1 before" into "never
control 1" using `OTM2.runK_ctrl_halt_eq` (control 2 is absorbing).

## 5. The non-vacuity theorem

```lean
theorem m2_premises_nonvacuous :
    ∃ (mm : OTM2) (m T : Nat), 1 ≤ m ∧
      (∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf) ∧
      (∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
        ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1)
  := ⟨mm1, 1, 5, by decide, mm1_hacc, mm1_hrej⟩
```

This is the anti-vacuity certificate for `palindrome_bound_uncond2`: its two
premises are simultaneously satisfiable in `OTM2` at `m = 1`.

## 6. Compile evidence

```
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
lean -o paper2\M2B.olean paper2\M2B.lean
```

- Final build: **exit 0**, Stopwatch **2089 ms** (warm), no errors.
- Prerequisite `paper2\M1B.olean`: exit 0, 1431 ms.
- Full axiom sweep (`import paper2.M2B` + `#print axioms` for all 114 declarations):
  exit 0, 923 ms.

Zero `axiom`/`sorry`/`opaque`/`unsafe` in `M2B.lean`.

## 7. Axiom profile (verbatim `#print axioms`, all 114 declarations)

Every declaration is std3-or-weaker (`propext`, `Classical.choice`, `Quot.sound`);
no Paper-1 axiom appears.  The witness chain
`mm1_hacc`, `mm1_hrej`, `m2_premises_nonvacuous` uses only
`[propext, Quot.sound]`; several arithmetic checks are axiom-free.

```
'M2B.initConfig' does not depend on any axioms
'M2B.runK_succ' does not depend on any axioms
'M2B.tick_ctrl_eq' does not depend on any axioms
'M2B.tick_head_eq' does not depend on any axioms
'M2B.tick_tape_eq' does not depend on any axioms
'M2B.tick_head_cases' does not depend on any axioms
'M2B.tick_head_le' does not depend on any axioms
'M2B.head_le_tick_head' depends on axioms: [propext, Quot.sound]
'M2B.runK_head_le' depends on axioms: [propext, Quot.sound]
'M2B.runK_le_head' depends on axioms: [propext, Quot.sound]
'M2B.crossesRight' does not depend on any axioms
'M2B.crossesLeft' does not depend on any axioms
'M2B.crosses' does not depend on any axioms
'M2B.crossesRight_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crossesLeft_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crosses_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crossStep' does not depend on any axioms
'M2B.crossData' does not depend on any axioms
'M2B.crossData_succ' does not depend on any axioms
'M2B.crossStep_length_le' depends on axioms: [propext, Quot.sound]
'M2B.crossData_length_le' depends on axioms: [propext, Quot.sound]
'M2B.AgreeLe' does not depend on any axioms
'M2B.AgreeGt' does not depend on any axioms
'M2B.tick_agree_left' depends on axioms: [propext, Quot.sound]
'M2B.tick_agree_right' depends on axioms: [propext, Quot.sound]
'M2B.leftPhase' depends on axioms: [propext, Quot.sound]
'M2B.rightPhase' depends on axioms: [propext, Quot.sound]
'M2B.staysLeft' depends on axioms: [propext, Quot.sound]
'M2B.staysRight' depends on axioms: [propext, Quot.sound]
'M2B.splice' does not depend on any axioms
'M2B.splice_le' depends on axioms: [propext]
'M2B.splice_gt' depends on axioms: [propext]
'M2B.splice_agree_le' depends on axioms: [propext]
'M2B.splice_agree_gt' depends on axioms: [propext]
'M2B.splice_halts_left' depends on axioms: [propext, Quot.sound]
'M2B.splice_excursion_right' depends on axioms: [propext, Quot.sound]
'M2B.tick_preserves_gt' depends on axioms: [propext, Quot.sound]
'M2B.tick_preserves_le' depends on axioms: [propext, Quot.sound]
'M2B.leftPhase_preserves_gt' depends on axioms: [propext, Quot.sound]
'M2B.rightPhase_preserves_le' depends on axioms: [propext, Quot.sound]
'M2B.splice_cross_once' depends on axioms: [propext, Quot.sound]
'M2B.encList' does not depend on any axioms
'M2B.encList_nil' does not depend on any axioms
'M2B.encList_cons' does not depend on any axioms
'M2B.encList_pos' depends on axioms: [propext, Quot.sound]
'M2B.encList_mod' depends on axioms: [propext]
'M2B.encList_div' depends on axioms: [propext, Quot.sound]
'M2B.encList_cons_ge' depends on axioms: [propext, Quot.sound]
'M2B.encList_inj' depends on axioms: [propext, Quot.sound]
'M2B.encList_lt' depends on axioms: [propext, Quot.sound]
'M2B.nodup_nat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.nodup_map' depends on axioms: [propext, Quot.sound]
'M2B.nodup_lists_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.count_short_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.log2_count_short_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.pairDigit' does not depend on any axioms
'M2B.pairDigit_inj' depends on axioms: [propext, Quot.sound]
'M2B.map_pairDigit_inj' depends on axioms: [propext, Quot.sound]
'M2B.pigeonhole_crossing_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.pigeonhole_fires_six' does not depend on any axioms
'M2B.pigeonhole_fires_seven' does not depend on any axioms
'M2B.AcceptsAt2' does not depend on any axioms
'M2B.ctrl_absorb_of_halt' depends on axioms: [propext, Quot.sound]
'M2B.exists_first_ctrl1' depends on axioms: [propext, Quot.sound]
'M2B.acceptsAt2_iff' depends on axioms: [propext, Quot.sound]
'M2B.AcceptsAt2_shift' depends on axioms: [propext, Quot.sound]
'M2B.first_cross_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crossesRight_not_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crossStep_eq_nil_iff' depends on axioms: [propext]
'M2B.crossStep_of_right' does not depend on any axioms
'M2B.crossStep_of_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crossData_eq_nil_iff' depends on axioms: [propext, Quot.sound]
'M2B.exists_first_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crossData_shift' depends on axioms: [propext, Quot.sound]
'M2B.crossData_first_right' depends on axioms: [propext, Quot.sound]
'M2B.crossData_first_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.first_cross_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.next_cross_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.runK_add_left' depends on axioms: [propext, Quot.sound]
'M2B.crossStep_shift' depends on axioms: [propext, Quot.sound]
'M2B.crosses_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.leftPhase_lt' depends on axioms: [propext, Quot.sound]
'M2B.rightPhase_lt' depends on axioms: [propext, Quot.sound]
'M2B.Link' does not depend on any axioms
'M2B.link_init' depends on axioms: [propext]
'M2B.splice_nil_case' depends on axioms: [propext, Quot.sound]
'M2B.splice_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.crossData_ctrl_lt' depends on axioms: [propext]
'M2B.crossData_dir_lt' depends on axioms: [propext]
'M2B.palTape' depends on axioms: [propext]
'M2B.SpliceProperty2' does not depend on any axioms
'M2B.spliceProperty_holds2' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.palindrome_bound2' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.pow_bound_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.palindrome_bound_log2' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.palindrome_bound_uncond2' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.palindrome_time_lower2' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.palindrome_bound_bites' does not depend on any axioms
'M2B.palindrome_bound_met' does not depend on any axioms
'M2B.palindrome_bound_small' does not depend on any axioms
'M2B.splice_pal_check' depends on axioms: [propext]
'M2B.splice_pal_check_three' depends on axioms: [propext]
'M2B.palTape_check' depends on axioms: [propext]
'M2B.mm1Delta' does not depend on any axioms
'M2B.mm1' depends on axioms: [propext]
'M2B.notHalt_of_ne' does not depend on any axioms
'M2B.rejectsAt2' depends on axioms: [propext, Quot.sound]
'M2B.mm1_hacc' depends on axioms: [propext, Quot.sound]
'M2B.mm1_hrej' depends on axioms: [propext, Quot.sound]
'M2B.m2_premises_nonvacuous' depends on axioms: [propext, Quot.sound]
'M2B.crossesRight2' does not depend on any axioms
'M2B.crossesLeft2' does not depend on any axioms
'M2B.crosses2' does not depend on any axioms
'M2B.crossData2' does not depend on any axioms
```

## 8. Red-team section (self-audit before reporting)

1. **Is `hacc` non-vacuous?** Yes: `x < 2^1` ranges over two members and both
   are explicitly accepted (`mm1_hacc` proves each with `tf = 5`).
2. **Is `hrej` non-vacuous?** The antecedent `x < 2, y < 2, x ≠ y` selects the
   two ordered pairs `(0,1)` and `(1,0)`; both splices are explicitly run to the
   reject control `2` at `t = 4`, and `rejectsAt2` converts that (via halt
   absorption) into "control `1` is never reached".  The rejection is *not*
   obtained from a false premise: `initConfig` has control `0 < 11`.
3. **Consistency with the bound.** At the witness parameters the bound reads
   `2^1 ≤ 2·(2·11+2)^(5+1)`, which is true — as it must be, the bound is an
   upper bound on the number of family members, not a lower one.
4. **Why `m = 1` and not `m = 0`?** At `m = 0` there is a single member and
   `hrej` is vacuous, so the bound is tautological (`1 ≤ 2·(2Q+2)^{T+1}`).  The
   witness deliberately uses `m = 1`, the first nontrivial instance.
5. **The `AcceptsAt2` shape.** `AcceptsAt2` demands the *first* halt be control
   `1`; `acceptsAt2_iff` proves this is equivalent to merely reaching control
   `1`, using absorption of `1` and `2`.  `hrej` is stated with the weaker
   `∃ t, ctrl = 1` form, so it really is the negation of acceptance.
6. **Paper-1 vacuity.** Argued in §2, attributed to the hy4 red-team and the
   main agent's primary-source check; not formalized here (stated as a gap).

## 9. Gaps

- **The per-`m` witness (stretch) is not attempted.** Sketch: let the control
  encode `x ∈ {0,1}^m` (so `2^m` values) together with a phase and a position;
  phases read the `m` prefix cells into the control, verify the `2m` block cells
  are `true`, compare the `m` tail cells against `x` reversed, and check cell
  `4m` is `false`; `states2 = O(2^m · m)`.  This would give
  `premises_satisfiable_all_m`.  The `m = 1` machine already establishes
  non-vacuity, and the general construction is a large encoding/shuttle proof,
  so it is left as an honest sketch rather than a `sorry`.
- **The quadratic sum is not ported** (M2 §9); M2B covers the linear bound and
  the full Gap-A/Gap-B machinery.
- **The Paper-1 vacuity is not a Lean theorem.** It is the case analysis of §2
  over the two active rules; formalizing it (including the "productive rule"
  sub-case) was out of this lane's scope.  The claim is documented, not hidden.
- `HaltsAt` and the `rightMachine` sanity checks are omitted: unused in the
  bound, and the latter's only `haltAbsorb` use is meaningless in `OTM2`.

**Final status:** M2 bound non-vacuous in OTM2; the Paper-1-OTM version is
vacuous for m ≥ 1 — documented, not hidden.

---

# R5. Round 2 (hy4 round-9 red team): the premises force `T ≥ 3m`

All six attacks were checked against primary sources by the main agent
(`OTM2.tick` M1B L45–52, `palTape` M2B L1245–1250, `splice` M2B L325–326,
`mm1Delta` L1380–1418).

## R5.0 Round-9 verdict table

| # | Attack | Verdict | Disposition |
|---|---|---|---|
| A1 | residual vacuity: `states ≤ 3` leaves only running control `0` | CONFIRMED | a satisfier needs `states ≥ 4`; documented (not a theorem) |
| A2 | disjointness: witness slack `2 ≤ 2·24⁶` vs the biting instance `m=7, Q=2, T=1` | CONFIRMED — the "non-vacuous bound" headline is too strong | honest decomposition, R5.1 |
| A3 | `T ≥ 3m` for every premise satisfier | CONFIRMED (gold) | **`satisfier_time_lower`** (kernel) |
| A4/A5 | `mm1` traces, `delta` totality/`ctrlOk`/`haltAbsorb`, `acceptsAt2_iff` | CONFIRMED sound | unchanged |
| A6 | padding: declared `states` can be inflated without changing behaviour | CONFIRMED | label updated in the `M2B.lean` header; quantitative content is machine-specific |
| m=2 sketch | layout `b0 b1 1111 b1 b0`, splices differ at cells 6/7 | plausible, unformalized | **formalized** as `mm2` |

## R5.1 `satisfier_time_lower`, subsumption, honest decomposition

**Mirror lemma** (`mirror_agree_lt`): if `c1`, `c2` have the same control and
head, their tapes agree on cells `< K`, and the `c2`-run stays `< K` for
`s ≤ t`, then the runs agree at `t` on `(ctrl, head, tape < K)`.  It is
`leftPhase` at boundary `K - 1` (the existing phase-determinacy lemma), so it
reuses the round-1 port.  The head reach `(runK m c s).head ≤ c.head + s` is the
existing `runK_head_le`.

**Agreement below `3m`** (`splice_pal_agree_lt`): for `k < 3m`,
`splice (palTape m x) (palTape m y) (2m) k = palTape m x k`; for `k ≤ 2m` by
`splice_le`, for `2m < k < 3m` both sides are `true` in the `1`-block
(`palTape_of_block`).

**Main theorem**

```lean
theorem satisfier_time_lower (mm : OTM2) (m T : Nat) (hm : 1 ≤ m)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt2 mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM2.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    3 * m ≤ T
```

Proof: `x* = 2^(m-1) < 2^m` and `x* ≠ 0`; if `T < 3m`, an accepting member run
`tf ≤ T` has `head ≤ s ≤ tf < 3m` at every `s ≤ tf` (head starts at `0`, moves
by at most one per step).  The member `x*` and the splice with `y = 0` agree on
cells `< 3m`, so the mirror lemma gives the splice run control `1` at `tf`,
contradicting `hrej`.

**Subsumption**

```lean
theorem bound_of_satisfier_time (mm : OTM2) (m T : Nat) (h3m : 3 * m ≤ T) :
    2 ^ m ≤ 2 * (2 * mm.states + 2) ^ (T + 1)
```

`Q ≥ 1`, `m ≤ T + 1`, and `2 ≤ 4 ≤ 2Q+2`: `2^m ≤ 4^m ≤ 4^(T+1) ≤ (2Q+2)^(T+1)
≤ 2·(2Q+2)^(T+1)`.  Corollary `bound_of_premises`: the premises imply the
crossing bound directly.

**Honest decomposition.**  What is actually true:

- the crossing pigeonhole is *valid* (`pigeonhole_crossing_sequences`, std3);
- the premises are *satisfiable* (`mm1` at `m=1`, `mm2` at `m=2`, kernel-decided);
- every satisfier needs `T ≥ 3m` (`satisfier_time_lower`);
- therefore the crossing bound is *subsumed* by `T ≥ 3m` and never bites where
  the premises hold (`bound_of_satisfier_time`).

So "non-vacuous bound" is replaced by: *the bound is non-vacuous, but its
quantitative content under the premises is exactly `T ≥ 3m`*.  The crossing
machinery's value is as a stepping stone (the M3 splice-hard premise + counting,
and the quadratic-sum port), not as the final lower bound.

## R5.2 The `m = 2` witness `mm2`

`mm2 : OTM2`, `states = 35`, halt set `{1, 2}`; control `3 + 8·p + ph` with
`p = 2·b0 + b1 ∈ 0..3`, `ph ∈ 0..7`: phase `1` stores `b1`, phases `2..5` verify
cells `2..5` are `true`, phase `6` compares cell `6` with `b1`, phase `7`
compares cell `7` with `b0`.  Every move is to the right; the tape is
`b0 b1 1111 b1 b0` (cell 8 `false`).

- `mm2_hacc`: all four members accepted at `tf = 8`;
- `mm2_hrej`: all twelve distinct splices reject (control `2` at `t = 8`, then
  absorbing), via `rejects_upto`;
- `premises_nonvacuous_m2`: the `(mm2, m=2, T=8)` instance of the premise pair;
- consistency with `T ≥ 3m`: `mm2_time_consistent : 3 * 2 ≤ 8` (and
  `mm1_time_consistent : 3 * 1 ≤ 5`) are proved by applying
  `satisfier_time_lower` to the witnesses.

## R5.3 New theorem inventory (verbatim `#print axioms`)

```
'M2B.mirror_agree_lt' depends on axioms: [propext, Quot.sound]
'M2B.palTape_of_block' depends on axioms: [propext, Quot.sound]
'M2B.splice_pal_agree_lt' depends on axioms: [propext, Quot.sound]
'M2B.satisfier_time_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.bound_of_satisfier_time' depends on axioms: [propext, Quot.sound]
'M2B.bound_of_premises' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.mm2Step' does not depend on any axioms
'M2B.mm2Step_lt' depends on axioms: [propext, Quot.sound]
'M2B.mm2Delta' does not depend on any axioms
'M2B.mm2' depends on axioms: [propext, Quot.sound]
'M2B.all_range' depends on axioms: [propext, Quot.sound]
'M2B.acceptsAt2_of_check' depends on axioms: [propext, Quot.sound]
'M2B.rejects_upto' depends on axioms: [propext, Quot.sound]
'M2B.mm2_hacc' depends on axioms: [propext, Quot.sound]
'M2B.mm2_hrej' depends on axioms: [propext, Quot.sound]
'M2B.premises_nonvacuous_m2' depends on axioms: [propext, Quot.sound]
'M2B.mm1_time_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2B.mm2_time_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All std3-or-weaker; no Paper-1 axiom; zero new `axiom`/`sorry`/`opaque`/
`unsafe`/`maxHeartbeats`.

## R5.4 Compile evidence (round 2)

```
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
lean -o paper2\M2B.olean paper2\M2B.lean
```

**exit 0**, Stopwatch **2455 ms**, file **1799 lines**.  Every existing round-1
theorem is kept unchanged.

