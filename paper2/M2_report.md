<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M2: crossing sequences. Report.
-->

# M2 — crossing sequences and one-tape lower bounds (`paper2\M2.lean`)

Owner: deepseek-v4.1 (Paper 2 lane). Repo: `E:\Coding Sam\Research\pnp`.
Toolchain: Lean 4.36.0, Core + `Std` only, no Mathlib, no lake, no `sorry`.

Citation for the method: **F. C. Hennie, "One-tape, off-line Turing machine
computations", *Information and Control* 8(6):553–578, 1965** (the source of the
crossing-sequence method; the `Ω(n² / log Q)` palindrome bound is Hennie's §4,
and the splicing lemma is his Theorem 1).

## 1. Files written

| File | Lines |
|---|---|
| `paper2\M2.lean` | 831 |
| `paper2\M2_report.md` | this file |

No other file was created or modified; no git command was run. Forbidden-token
grep (`sorry|axiom|opaque|unsafe|maxHeartbeats`) returns exactly one hit: the
word "axiom" inside the file's own doc-comment. Every declaration compiles, and
`lean` prints **no** `sorryAx` in any `#print axioms`.

## 2. Theorem inventory, with verbatim `#print axioms`

All theorems use only `propext`, `Classical.choice`, `Quot.sound` — nothing else.
(The file has no `axiom` at all, so no Paper-1 axiom is in scope here.)

### 2.1 Head-move calculus (`OTM.tick` semantics)

| name | statement | axioms |
|---|---|---|
| `initConfig` | start configuration on an arbitrary `Nat → Bool` tape; `startConfig T = initConfig (fun i => T[i]!)` (`startConfig_eq_initConfig`) | def |
| `runK_succ` | `runK m c (k+1) = tick m (runK m c k)` | — |
| `tick_ctrl_eq`, `tick_head_eq`, `tick_tape_eq` | the three components of `tick`, definitionally | — |
| `tick_head_cases` | `(tick m c).head ∈ {c.head - 1, c.head + 1, c.head}` (move `0/1/2`) | std3 |
| `tick_head_le` | `(tick m c).head ≤ c.head + 1` | no axioms |
| `head_le_tick_head` | `c.head ≤ (tick m c).head + 1` | `[propext, Quot.sound]` |
| `runK_head_le` | `(runK m c k).head ≤ c.head + k` | `[propext, Quot.sound]` |
| `runK_le_head` | `c.head ≤ (runK m c k).head + k` | `[propext, Quot.sound]` |

### 2.2 Crossings and crossing sequences (BRIEF §4.1–4.2)

| name | statement | axioms |
|---|---|---|
| `crossesRight`, `crossesLeft`, `crosses` | the head crosses boundary `bnd` (between cells `bnd`, `bnd+1`) rightward / leftward / either, at step `k` | def |
| `crossesRight_shape` | rightward crossing ⇔ step from cell `bnd` to cell `bnd + 1` | std3 |
| `crossesLeft_shape` | leftward crossing ⇔ step from cell `bnd + 1` to cell `bnd` | std3 |
| `crosses_unique` | **each step crosses at most one boundary** | std3 |
| `crossStep`, `crossData` | the `(arrival control, direction)` pair of step `k`; the crossing sequence `crossData m c k bnd` over the first `k` steps (`1` = rightward, `0` = leftward) | def |
| `crossData_succ` | `crossData m c (k+1) bnd = crossData m c k bnd ++ crossStep m c k bnd` | no axioms |
| `crossStep_length_le` | one step contributes ≤ 1 crossing | — |
| `crossData_length_le` | **`(crossData m c k bnd).length ≤ k`** | `[propext, Quot.sound]` |

### 2.3 Determinacy (BRIEF §4.3, the heart)

`AgreeLe a b bnd := ∀ k ≤ bnd, a k = b k` and `AgreeGt a b bnd := ∀ k > bnd, a k = b k`
are the left / right side views.

| name | statement | axioms |
|---|---|---|
| `tick_agree_left` | one tick preserves `(ctrl, head, left tape)` when the head is on the left | std3 |
| `tick_agree_right` | one tick preserves `(ctrl, head, right tape)` when the head is on the right | std3 |
| `leftPhase` | **left-side determinacy**: configs agreeing on `(ctrl, head, tape ≤ bnd)`, with the head on the left, run identically on that data as long as the (shared) head stays left | `[propext, Quot.sound]` |
| `rightPhase` | **right-side determinacy**: configs agreeing on `(ctrl, head, tape > bnd)`, with the head on the right, run identically on that data while the head stays right | `[propext, Quot.sound]` |
| `staysLeft` | a run starting left that never crosses stays left | `[propext, Quot.sound]` |
| `staysRight` | a run that is right at time `k` and never crosses again stays right | `[propext, Quot.sound]` |
| `tick_preserves_gt`, `tick_preserves_le` | a step with the head on one side does not touch the other | std3 |
| `leftPhase_preserves_gt`, `rightPhase_preserves_le` | a left phase leaves the right side untouched (and conversely) | `[propext, Quot.sound]` |

### 2.4 Splicing (BRIEF §4.3, the splice)

`splice f g bnd := fun k => if k ≤ bnd then f k else g k` (tape `f` on the left
of `bnd`, `g` on the right); `splice_le`, `splice_gt`, `splice_agree_le`,
`splice_agree_gt` are its projections.

| name | statement | axioms |
|---|---|---|
| `splice_halts_left` | a run that halts with the head on the left and never crosses is reproduced verbatim on `splice f g bnd`: same halt time, same control (`g` invisible) | `[propext, Quot.sound]` |
| `splice_excursion_right` | a right-side excursion is reproduced verbatim from any configuration agreeing on `(ctrl, head, tape > bnd)`: same control at the end | `[propext, Quot.sound]` |
| `splice_cross_once` | **the two-phase composition**: if the `f`-run drops to the right of `bnd` at step `tc` with control `q`, the `g`-run drops at step `tg` with the SAME control `q`, and the `g`-run then stays right for `d` steps, then the spliced run halts after `tc+1+d` steps with the same control as the `g`-run after `tg+1+d` steps | `[propext, Quot.sound]` |

`splice_cross_once` is the first genuinely non-trivial splice: the left phase is
shared with `f`, the right phase with `g`, and the matching arrival control (the
first entry of the common crossing sequence) glues them.

### 2.5 Counting (BRIEF §4.4, the pigeonhole half)

| name | statement | axioms |
|---|---|---|
| `encList`, `encList_nil`, `encList_cons` | base-`B` encoding with a length sentinel (`enc [] = 1`, `enc (a::l) = a + B * enc l`) | def / rfl |
| `encList_pos`, `encList_mod`, `encList_div`, `encList_inj` | positivity, digit recovery (`% B`, `/ B`), and **injectivity** for digits `< B`, `B ≥ 2` | `[propext, Quot.sound]` |
| `encList_lt` | `encList B l + 1 ≤ 2 * B ^ l.length` | `[propext, Quot.sound]` |
| `nodup_nat_le` | a `Nodup` list of naturals all `< N` has length `≤ N` | std3 |
| `nodup_map` | `Nodup` is preserved by a function injective on the list | std3 |
| `nodup_lists_length_le` | **at most `2 * B^(L+1)` pairwise-distinct digit sequences** of length `≤ L`, digits `< B ≥ 2` | std3 |
| `count_short_sequences` | the same for `K` sequences: `K ≤ 2 * B^(T+1)` | std3 |
| `log2_count_short_sequences` | **`log2 K ≤ (T+1) * (log2 B + 1) + 1`**, i.e. `T ≥ log2 K / (log2 B + 1) - 1` | std3 |
| `pairDigit`, `pairDigit_inj`, `map_pairDigit_inj` | the digit `2*ctrl + dir` and its injectivity for `dir < 2` | `[propext, Quot.sound]` |
| `pigeonhole_crossing_sequences` | **`K` distinct crossing sequences of length `≤ T` with entries `(ctrl < Q, dir < 2)` satisfy `K ≤ 2 * (2Q+2)^(T+1)`** | std3 |
| `pigeonhole_fires_six` | `2^6 ≤ 2 * (2*2+2)^2` (arithmetic check) | no axioms |
| `pigeonhole_fires_seven` | `¬ (2^7 ≤ 2 * (2*2+2)^2)` (arithmetic check) | no axioms |

### 2.6 Concrete sanity checks

| name | statement | axioms |
|---|---|---|
| `rightMachine` | the one-control machine that ignores its tape and moves right forever (`haltAbsorb` vacuous) | def |
| `rightMachine_tick_head` | its head strictly increases | rfl |
| `rightMachine_head` | `(runK rightMachine (initConfig (fun _ => false)) k).head = k` | `[propext, Quot.sound]` |
| `rightMachine_crossData_three` | **`crossData rightMachine (initConfig (fun _ => false)) 5 3 = [(0, 1)]`** — computed, not assumed | `[propext, Quot.sound]` |
| `rightMachine_crossData_zero` | `crossData … 5 0 = [(0, 1)]` | `[propext, Quot.sound]` |

Verbatim `#print axioms` (final compile, all 30 printed declarations):

```
'M2.pairDigit_inj' depends on axioms: [propext, Quot.sound]
'M2.map_pairDigit_inj' depends on axioms: [propext, Quot.sound]
'M2.pigeonhole_crossing_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.pigeonhole_fires_six' does not depend on any axioms
'M2.pigeonhole_fires_seven' does not depend on any axioms
'M2.tick_head_eq' does not depend on any axioms
'M2.tick_head_le' does not depend on any axioms
'M2.head_le_tick_head' depends on axioms: [propext, Quot.sound]
'M2.runK_head_le' depends on axioms: [propext, Quot.sound]
'M2.crossesRight_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.crosses_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.crossData_succ' does not depend on any axioms
'M2.crossData_length_le' depends on axioms: [propext, Quot.sound]
'M2.leftPhase' depends on axioms: [propext, Quot.sound]
'M2.rightPhase' depends on axioms: [propext, Quot.sound]
'M2.staysLeft' depends on axioms: [propext, Quot.sound]
'M2.staysRight' depends on axioms: [propext, Quot.sound]
'M2.splice_halts_left' depends on axioms: [propext, Quot.sound]
'M2.splice_excursion_right' depends on axioms: [propext, Quot.sound]
'M2.leftPhase_preserves_gt' depends on axioms: [propext, Quot.sound]
'M2.rightPhase_preserves_le' depends on axioms: [propext, Quot.sound]
'M2.splice_cross_once' depends on axioms: [propext, Quot.sound]
'M2.encList_inj' depends on axioms: [propext, Quot.sound]
'M2.encList_lt' depends on axioms: [propext, Quot.sound]
'M2.nodup_lists_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.count_short_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.log2_count_short_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.rightMachine_head' depends on axioms: [propext, Quot.sound]
'M2.rightMachine_crossData_three' depends on axioms: [propext, Quot.sound]
'M2.rightMachine_crossData_zero' depends on axioms: [propext, Quot.sound]
```

## 3. Compile evidence (final successful run)

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
lean paper2\M2.lean
$code = $LASTEXITCODE; $sw.Stop(); "EXIT=$code ELAPSED_MS=$($sw.ElapsedMilliseconds)"
```

**EXIT=0, ELAPSED_MS=1074** (warm). 831 lines, 0 errors, 0 `sorryAx`. Only
`deprecated` warnings (`if_pos`/`dif_pos` aliases). `lean` was run ~25 times
during development; the slowest run was ≈ 1.2 s (nothing ever came close to the
60 s bisect threshold).

## 4. Red-team section

**(a) Does a constant-time machine satisfy the bound? Could the theorems be
vacuously true?**

* There is no theorem in this file of the form "machine `M` does not decide
  language `L`", so there is nothing whose premise could be vacuous. The
  quantitative statements are *conditional* counting lemmas:
  `pigeonhole_crossing_sequences` takes the list of sequences, its `Nodup`
  hypothesis, entry bounds and length bounds, and concludes an inequality on
  `K`. All hypotheses are satisfiable (e.g. `S = []`, `K = 0`); so the theorem
  is not vacuous, and it cannot be "satisfied" by a machine at all — a machine
  only enters through the sequences it generates.
* A zero-time machine generates crossing sequences of length `0` only, so
  `pigeonhole_crossing_sequences` gives `K ≤ 2 * (2Q+2)`; no contradiction, as
  expected (a zero-time machine genuinely cannot produce many distinct
  sequences). The bound *bites* exactly as intended: `pigeonhole_fires_seven`
  proves concretely that `2` controls and length `≤ 1` admit at most
  `2*(2*2+2)^2 = 72 < 128 = 2^7` distinct sequences.
* The splice theorems are not vacuous either: `splice_halts_left`,
  `splice_excursion_right` and `splice_cross_once` all have satisfiable
  hypotheses (take `f = g`, or the `rightMachine` above), and
  `splice_cross_once`'s conclusion is an equation between two *different* runs'
  controls, not `True`.

**(b) Does the crossing-sequence pigeonhole fire for palindromes at small `n`?**

The *counting* dependence is verified symbolically and by two kernel-computed
checks (`pigeonhole_fires_six`, `pigeonhole_fires_seven`). The *palindrome
instantiation* is exactly the gap (§5): the family `{x 1^{2m} \bar x}` and its
distinctness (`hnd`) are not constructed here, so no claim is made that a
palindrome machine's bound is instantiated. In particular I did **not** assume
the conclusion anywhere: the palindrome step would need the iterated splice
(see (c)).

**(c) Is `crossData` what it claims to be? Could the definitions be circular or
wrong?**

* `crossesRight_shape`/`crossesLeft_shape` prove that a crossing is *exactly* a
  step between the two cells adjacent to the boundary (no off-by-one: the
  move bound `tick_head_le` is used to pin `head_{k} = bnd`, `head_{k+1} = bnd+1`).
* `crosses_unique` proves one boundary per step, which is what makes
  `crossData_length_le` (`|C_k| ≤ k`) meaningful.
* The semantics are *computed* on a concrete machine:
  `rightMachine_crossData_three : crossData rightMachine (initConfig (fun _ =>
  false)) 5 3 = [(0,1)]` and the same for boundary `0`, both by `decide` — so
  the definition does record the arrival control and the direction as documented.
* The direction convention (arrival control; `1` = rightward) is documented on
  `crossData`; note that `crossData` differs from Hennie's original in two
  harmless ways: it is bounded by a horizon `k`, and it records the control on
  *arrival* at the new side rather than at departure.

**(d) Could `leftPhase`/`rightPhase` be accidentally proving both sides, or
proving something weaker than "determinacy"?**

They prove agreement of the *entire side-data* `(ctrl, head, tape on that side)`
at *every* step while the head stays on the side. They do not conclude `False`
and do not assume the answer, so no "both sides" risk. The one asymmetry worth
knowing: the "stays on this side" hypothesis is stated about the **second**
configuration (the reference run); this is deliberate, since the first run's
head is then pinned by the agreement itself (used in `splice_halts_left`,
`splice_cross_once`).

**(e) Does `splice_cross_once` need the "same control" hypothesis to be
satisfiable together with the rest?**

Yes, and it is exactly the first entry of the common crossing sequence: in the
palindrome application the `f`-run and the `g`-run both cross the boundary
rightward for the first time with whatever control the machine carries; the
hypothesis `hctrl` states the two arrivals agree, which is the *content* of
"same crossing sequence". A machine for which no two runs ever share a first
crossing control would make the hypothesis unsatisfiable — but then the
pigeonhole would apply (the sequences would be distinct), which is precisely the
intended use.

## 5. Gaps — precisely

Proved here (unconditional, std-3 axioms only): the head calculus (item 1), the
crossing sequence and its length bound (item 2), both phase determinacy lemmas
and the three splice theorems including the two-phase composition
`splice_cross_once` (item 3), and the full counting/pigeonhole half of item 4.

**Gap A — the iterated splice (the main remaining step of item 3).**
`splice_cross_once` composes exactly *one* left phase and one right phase, with
a shared arrival control. The general splice needs an induction over the common
crossing sequence: after a right phase the two computations must be re-aligned
on the left with the next control, and the *times* of the two reference runs
diverge (the spliced run's left phases are timed by `f`, its right phases by
`g`). The clean formalization needs a phase-indexed invariant (the `k`-th
left-phase start of the `f`-run and the `k`-th right-phase start of the
`g`-run), which is a recursive "phase-start" function built with an explicit
fuel/`Option`, plus the observation that each phase decreases the remaining
halt time of one reference run. I did not formalize that; consequently the
statement

> *two runs whose crossing sequences at `bnd` agree (up to their first halt)
> and both accept have spliced tape accepted*

is **not** proved here.

**Gap B — the palindrome family and the per-boundary bound (item 4).** Given
Gap A, the standard argument is: for the family `F_m = {x 1^{2m} \bar x : x ∈
{0,1}^m}` (all palindromes of length `4m` with a `1`-block centre), any two
distinct members with a common crossing sequence at the centre boundary `2m`
would, by the general splice, give an accepted non-palindrome (the splice of
`u 1^{2m} \bar u` and `v 1^{2m} \bar v` is `u 1^{2m} \bar v`, a palindrome iff
`u = v`); hence the `2^m` centre sequences are pairwise distinct, and
`pigeonhole_crossing_sequences` gives `2^m ≤ 2*(2Q+2)^(T+1)`, i.e.
`T ≥ m / (log2(2Q+2) + 1) - 1` — a **linear** per-boundary bound for `Q` states.
The *quadratic* bound is Hennie's sum over the `m` centre boundaries:
`time ≥ Σ_{j≤m} (j / (log2(2Q+2)+1) - 1)` because on a single input *every*
centre boundary must have a long sequence, which in turn needs the counting
argument over *all* inputs and boundaries (2^m inputs × m boundaries of distinct
sequences vs. the number of short sequences) plus the fact that the total
computation time is the sum of all crossing-sequence lengths. Neither the family
construction, nor the cross-boundary distinctness, nor the sum-over-boundaries
step is formalized. **For fixed `Q` the explicit constant would be
`c = 1/(2 (log2(2Q+2)+1))` in `T ≥ c·n²`.**

**Gap C — initialization and the benchmark model.** Paper 1's `startConfig` is
undelimited and its tape is Boolean; the palindrome family above is stated for
infinite Boolean tapes via `initConfig` (definitely equal to `startConfig` on
array tapes). Nothing here needs `haltAbsorb`, which is convenient: the splice
argument is about the first halt, and I did not use any absorption property.
A v1 lower-bound *statement* for Paper 1's `OTM` would additionally have to fix
the input-length convention (the machine is not told `N`, which is exactly the
B3/ATTACK1 finding) — that choice interacts with the benchmark and is part of
the gap, not of what is proved here.

Despite the gaps, the file does what M2 was meant to establish qualitatively:
Paper 1's `OTM` supports the *mechanism* of real lower bounds — crossings are
counted correctly (`crossData_length_le`), one side of a computation is fully
determined by its side-data (`leftPhase`, `rightPhase`), and a spliced tape
reproduces the two phases (`splice_cross_once`) — with the counting pigeonhole
(`pigeonhole_crossing_sequences`, `log2_count_short_sequences`) ready to be
instantiated once the iterated splice is formalized. Everything is
unconditional and axiom-clean.

---

# Round 2 (Gap A ingredients + Gap B: the palindrome bound)

`paper2\M2.lean` extended in place (1279 lines). No new file; nothing else
touched.

## R2.1 What closed

**Gap A ingredients (the iterated splice, half done).**  The whole *analysis*
of crossings and halting that the iterated splice needs now exists and is
proved:

| name | statement | axioms |
|---|---|---|
| `HaltsAt`, `AcceptsAt` | first-halt / first-accept predicates (control `=1` at `t`, `=0` before) | def |
| `AcceptsAt_shift` | an accepting run restarted `k` steps along still accepts (at `t - k`) | `[propext, Quot.sound]` |
| `crossStep_eq_nil_iff` | `crossStep = [] ↔ ¬ crosses` | `[propext]` |
| `crossStep_of_right`, `crossStep_of_left` | the exact `crossStep` entry in each direction | `[propext]` / std3 |
| `crossesRight_not_left` | the two directions are exclusive | std3 |
| `crossData_eq_nil_iff` | empty crossing sequence ⇔ no crossing in the window | `[propext, Quot.sound]` |
| `exists_first_crossing` | nonempty sequence ⇒ a *first* crossing with its minimality | std3 |
| `crossData_shift` | `crossData m c (k+d) = crossData m c k ++ crossData m (runK m c k) d` | `[propext, Quot.sound]` |
| `crossData_first_right` / `crossData_first_left` | the sequence splits as the first entry plus the restarted sequence | `[propext, Quot.sound]` / std3 |
| `first_cross_right` | from head `0 ≤ bnd` the first crossing is rightward | std3 |
| `first_cross_left` | a run starting right crosses leftward first | std3 |
| `next_cross_left` | after a rightward crossing the next one is leftward | std3 |
| `runK_add_left`, `crossStep_shift`, `crosses_shift` | shift-invariance of the step / crossing predicates (explicit-argument forms that do not mis-rewrite) | std3 |
| `leftPhase_lt`, `rightPhase_lt` | the phase determinacy lemmas with the usable hypothesis `∀ s < t` | `[propext, Quot.sound]` |
| `Link` | the phase-start invariant relating the spliced run to the `cF`/`cG` reference runs | def |

**Gap B (the palindrome instantiation, reduction proved).**

| name | statement | axioms |
|---|---|---|
| `crossData_ctrl_lt` | every crossing-sequence control is `< states` (Paper 1's `runK_ctrl_lt`) | `[propext]` |
| `crossData_dir_lt` | every direction is `< 2` | `[propext]` |
| `palTape` | the family `x 1^(2m) x̄` on an infinite Boolean tape | def |
| `SpliceProperty` | **Gap A as a `Prop`**: two accepting runs with equal crossing sequences at `bnd` have the spliced tape accepted | def |
| `palindrome_bound` | **`SpliceProperty` + (each member accepted within `T`) + (every splice of two distinct members rejected) ⇒ `2^m ≤ 2·(2·states+2)^(T+1)`** | std3 |
| `pow_bound_log` | `2^m ≤ 2·B^(T+1) ⇒ m ≤ (T+1)·(log2 B + 1) + 1` | std3 |
| `palindrome_bound_log` | the logarithmic form: `m ≤ (T+1)·(log2 (2·states+2) + 1) + 1` | std3 |

Verbatim `#print axioms` of the round-2 theorems:

```
'M2.crossesRight_not_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.crossStep_eq_nil_iff' depends on axioms: [propext]
'M2.crossStep_of_right' does not depend on any axioms
'M2.crossStep_of_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.crossData_eq_nil_iff' depends on axioms: [propext, Quot.sound]
'M2.exists_first_crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.runK_add_left' depends on axioms: [propext, Quot.sound]
'M2.crossStep_shift' depends on axioms: [propext, Quot.sound]
'M2.crosses_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.crossData_shift' depends on axioms: [propext, Quot.sound]
'M2.crossData_first_right' depends on axioms: [propext, Quot.sound]
'M2.crossData_first_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.first_cross_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.first_cross_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.next_cross_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.AcceptsAt_shift' depends on axioms: [propext, Quot.sound]
'M2.leftPhase_lt' depends on axioms: [propext, Quot.sound]
'M2.rightPhase_lt' depends on axioms: [propext, Quot.sound]
'M2.crossData_ctrl_lt' depends on axioms: [propext]
'M2.crossData_dir_lt' depends on axioms: [propext]
'M2.palindrome_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.pow_bound_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palindrome_bound_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.splice_pal_check' depends on axioms: [propext]
'M2.splice_pal_check_three' depends on axioms: [propext]
'M2.palTape_check' depends on axioms: [propext]
```

`SpliceProperty` and `palTape` are **definitions** (`def … : Prop` / `def … :
Nat → Bool`), not axioms: the only theorems that mention `SpliceProperty` take
it as an explicit hypothesis (`palindrome_bound`, `palindrome_bound_log`).

## R2.2 Compile evidence (Round 2 final)

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
lean paper2\M2.lean
$code = $LASTEXITCODE; $sw.Stop(); "EXIT=$code ELAPSED_MS=$($sw.ElapsedMilliseconds)"
```

**EXIT=0, ELAPSED_MS=1208** (warm). 1279 lines, 0 errors, 0 `sorryAx`; forbidden
tokens: only the words "axiom"/"unsafe" inside two doc comments. No
`maxHeartbeats` option anywhere.

## R2.3 Red team on the new material

**(a) Does a constant-time or few-state machine satisfy / break the bound?**

* `T = 0` makes `hacc` **unsatisfiable** (an `AcceptsAt` at time `0` would need
  `ctrl = 1` at time `0`, but `initConfig f` has `ctrl = 0`), so the theorem is
  vacuously true at `T = 0` and says nothing there — as it should be, since no
  machine decides the family in zero steps.
* For `Q = 2` states and `T = 1` the counting inequality is *decided by the
  kernel*: `pigeonhole_fires_seven : ¬ (2^7 ≤ 2·(2·2+2)^2)` (round 1), so
  `palindrome_bound` cannot be instantiated at `m = 7, states = 2, T = 1`: the
  bound genuinely bites rather than being vacuous.
* The hypotheses `hacc`/`hrej` are *satisfiable in principle* only for machines
  that really decide the family (`x 1^{2m} ȳ` is a palindrome iff `x = y`), which
  is the intended reading: `hrej` says the machine rejects the `2^m(2^m−1)`
  non-palindromic splices, and `hacc` that it accepts the `2^m` members.

**(b) Does the palindrome distinctness fire at small `m`?**

The *mechanism* is kernel-checked at `m = 2` and `m = 3`:

* `splice_pal_check : splice (palTape 2 1) (palTape 2 2) 4 0 ≠ … 7` — the splice
  of `01 1111 10` and `10 1111 01` is `01 1111 01`, whose cells `0` and `7`
  differ, so the splice is **not** a palindrome;
* `splice_pal_check_three` — the same at `m = 3` (cells `1` vs `10` of the
  length-12 splice);
* `palTape_check : ∀ k < 8, palTape 2 1 k = palTape 2 1 (7-k)` — the members
  themselves **are** palindromes, so the acceptance/rejection hypotheses really
  do separate the members from their splices.

The step from these concrete facts to "the `2^m` centre sequences are pairwise
distinct" is `palindrome_bound`'s proof, and it consumes exactly
`SpliceProperty` (see the gap).

**(c) Is `palindrome_bound` circular or does it assume its conclusion?**

No: it assumes `SpliceProperty` (a statement about *acceptance* of spliced
tapes), the two decision clauses, and produces the numeric inequality. The
numeric part is the counting pigeonhole of round 1 (`pigeonhole_crossing_sequences`
with `K = 2^m`, entry bounds from `crossData_ctrl_lt`/`crossData_dir_lt` and
lengths from `crossData_length_le`); the injectivity of `x ↦ seq(x)` uses the
splice property and `hrej`. Nothing in the proof mentions `2^m ≤ 2·B^(T+1)`.

**(d) Is `SpliceProperty` weaker than Gap A? Could it be satisfied trivially?**

It is exactly the statement "equal crossing sequences + both accepting ⇒ the
spliced tape accepts", quantified over all tapes and times. It is not
trivially satisfiable: for a machine that accepts two tapes with equal
crossing sequences whose splice it rejects, it fails. (Such a machine is
exactly what the palindrome family's decision property would be, so
`SpliceProperty` and `hrej` are *jointly* contradictory — which is the content
of the bound: they cannot both hold for `m` large.)

## R2.4 Final gap status

**What is now proved end-to-end:** the crossing analysis (round 1 + the first/
next-crossing theory of R2.1), the phase determinacy lemmas in their usable
form, the counting pigeonhole, the family `palTape`, and the **reduction**

  `SpliceProperty (2m) + decides-the-family + time bound T ⇒ 2^m ≤ 2(2·states+2)^(T+1)`
  (equivalently `T ≥ m/(log2(2·states+2)+1) − 1`).

**What remains (Gap A, precisely):** the iterated splice itself, i.e. a proof of
`SpliceProperty m bnd`. I wrote out the phase-indexed induction (strong
induction on `tf + tg`, invariant `Link`, consuming one left phase of `cF` and
one right phase of `cG` per round, re-establishing `Link` at each second phase
start). All of its *ingredients* are in the file and proved (R2.1), and the
induction structure is fixed; what resisted was the **index bookkeeping at the
re-alignment**: aligning `runK m c (k + u)` with `runK m (runK m c k) u` (hence
the explicit `runK_add_left`/`crossStep_shift`/`crosses_shift` lemmas now in the
file), and rewriting the *tick* form `tick m (runK m c k)` against the `runK`
form without `rw [runK_succ]` also firing inside a nested `runK` argument. The
attempted proof was removed rather than left as a `sorry`; the file compiles and
every remaining theorem is unconditional.

**Not attempted:** the quadratic sum over the `m` centre boundaries (round-1
“stretch”, item 4). It needs, beyond Gap A, the cross-boundary counting
argument (2^m inputs × m boundaries of distinct sequences vs. the number of
short sequences) and the identity “time = sum of crossing-sequence lengths”,
which is itself a (provable) combinatorial statement about `crossData` over all
boundaries.

So the round-2 deliverable is: **the palindrome bound is reduced to one
explicit, precisely-stated `Prop` (Gap A), with the rest of Hennie's argument,
including the family and the concrete small-`m` distinctness facts, fully
formalized and axiom-clean.**

---

# Round 3 (Gap A closed: the palindrome bound is unconditional)

`paper2\M2.lean` extended in place (1584 lines). No new file.

## R3.1 What closed

**Gap A is closed.**  `SpliceProperty` is now a *theorem*, not a premise:

| name | statement | axioms |
|---|---|---|
| `splice_nil_case` | the base case: an empty crossing sequence means the `cF`-run never crosses, so the spliced run shares its left phase and accepts when it does | `[propext, Quot.sound]` |
| `splice_accepts` | **the iterated splice**: for every list `L`, if the `cF`-run and `cG`-run accept (at `tf`, `tg`) with common crossing sequence `L` at `bnd`, then any run linked to them at a phase start reaches control `1` | `[propext, Classical.choice, Quot.sound]` |
| `spliceProperty_holds` | **`∀ (m : OTM) (bnd : Nat), SpliceProperty m bnd`** | `[propext, Classical.choice, Quot.sound]` |
| `link_init` | the initial link (spliced tape vs. the two reference tapes at any boundary) | `[propext]` |

**The bound is unconditional** (in the splice; `hacc`/`hrej` are the "the machine
decides the family" hypotheses):

| name | statement | axioms |
|---|---|---|
| `palindrome_bound_uncond` | `hacc → hrej → 2^m ≤ 2·(2·states+2)^(T+1)` | std3 |
| `palindrome_time_lower` | `hacc → hrej → m ≤ (T+1)·(log2 (2·states+2) + 1) + 1`, i.e. `T ≥ m/(log2(2Q+2)+1) − 1` | std3 |
| `palindrome_bound_bites` | `¬ (2^7 ≤ 2·(2·2+2)^(1+1))` — the bound bites at `m = 7`, `Q = 2`, `T = 1` | no axioms |
| `palindrome_bound_met` | `2^7 ≤ 2·(2·2+2)^(2+1)` | no axioms |
| `palindrome_bound_small` | `2^3 ≤ 2·(2·2+2)^(0+1)` | no axioms |

Verbatim `#print axioms` of the round-3 theorems:

```
'M2.splice_nil_case' depends on axioms: [propext, Quot.sound]
'M2.splice_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.spliceProperty_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.link_init' depends on axioms: [propext]
'M2.palindrome_bound_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palindrome_time_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palindrome_bound_bites' does not depend on any axioms
'M2.palindrome_bound_met' does not depend on any axioms
'M2.palindrome_bound_small' does not depend on any axioms
```

## R3.2 How the stall was broken (for the record)

The round-2 stall was index bookkeeping.  Four changes fixed it:

1. **Induction measure.**  Structural induction on the common crossing sequence
   `L` (strengthened to `L.length ≤ n` so the recursive call can use the tail
   `L2`: each round consumes exactly two entries, one rightward crossing and the
   next leftward one), instead of strong induction on `tf + tg`.  No time
   arithmetic is needed for the recursion.
2. **Phase steps through `d + 1`, so `tick` never appears.**  A phase of length
   `d` is handled by `leftPhase_lt`/`rightPhase_lt` with `t = d + 1`: the
   crossing step *reads* a cell on the inside of the boundary (`head = bnd` for
   a rightward crossing, `head = bnd+1` for a leftward one), so phase
   determinacy extends over the crossing step itself.  The arrival control and
   the return control then come out of the phase lemma rather than from a
   separate `tick` computation.
3. **Explicitly instantiated `runK_add`.**  Every shift is a rewrite with
   concrete arguments (`OTM.runK_add m c A B`, `runK_add_left m c A B`), so it
   can only fire on the intended occurrence.
4. **One-sided re-alignment.**  `Link` carries `cG.head ≤ bnd` (added in round
   2); the left re-alignment chains `rightPhase_preserves_le` (spliced right
   phase), the left-phase agreement, and `rightPhase_preserves_le` (f-run right
   phase).

## R3.3 Compile evidence (Round 3 final)

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
lean paper2\M2.lean
$code = $LASTEXITCODE; $sw.Stop(); "EXIT=$code ELAPSED_MS=$($sw.ElapsedMilliseconds)"
```

**EXIT=0, ELAPSED_MS=1867** (warm). 1584 lines, 0 errors, 0 `sorryAx`.
**65 `#print axioms` lines, all ⊆ std3-or-weaker** (the non-std3 filter is
empty); forbidden-token grep returns only the words "axiom"/"unsafe" inside two
doc comments; no `maxHeartbeats` option.

## R3.4 Red team on the now-unconditional bound

**(a) Does `palindrome_bound_log` instantiate with the premise discharged?**
Yes: `palindrome_time_lower` is `palindrome_bound_log mm m T
(spliceProperty_holds mm (2*m)) hacc hrej`, so the `SpliceProperty` argument is
now a theorem.  `SpliceProperty` remains a `def` (it is the natural name for the
statement), but nothing assumes it any more: the only conditional forms kept are
`palindrome_bound`/`palindrome_bound_log`, and their premise is discharged.

**(b) Does the bound bite at a small case?  (The suggested `m = 3`, `Q = 2`
does NOT bite.)**

The kernel checks the arithmetic, and it shows the suggested instance is too
small: with `B = 2Q+2 = 6`, `palindrome_bound_small : 2^3 ≤ 2·6^1 = 12`, so
`m = 3`, `Q = 2` holds even for `T = 0` and the bound forces nothing.  The first
biting instance for two states is `m = 7`, `T = 1`:
`palindrome_bound_bites : ¬ (2^7 ≤ 2·6^2)` (`128 > 72`), so any 2-state machine
deciding the family at `m = 7` needs `T ≥ 2`; `palindrome_bound_met` checks
`T = 2` is consistent (`2^7 ≤ 2·6^3 = 432`).  In general the bound reads
`T ≥ m/(log₂(2Q+2)+1) − 1`.

**(c) Is the theorem vacuous?  Can a constant-time machine satisfy it?**

`T = 0` makes `hacc` unsatisfiable (`AcceptsAt` at time `0` would need
`ctrl = 1` at time `0`, but `initConfig` has `ctrl = 0`), so the bound is
vacuously true only in the regime where nothing can decide the family.
`SpliceProperty` itself is not vacuous: it asserts *reaching* control `1` on the
spliced tape, and it is now proved for every machine and boundary.

**(d) Is the splice proof circular?**

No: `splice_accepts` is an induction on the crossing-sequence list, using only
the unconditional phase lemmas and crossing-extraction lemmas (all std3), and
never assumes the conclusion.

## R3.5 Final gap status

* **The linear per-boundary bound is unconditional.**  For the palindrome family
  `{x 1^(2m) x̄}` (`n = 4m` input length), any machine with `Q` states deciding
  the family within `T` steps satisfies
  `T ≥ m/(log₂(2Q+2)+1) − 1 = n/(4(log₂(2Q+2)+1)) − 1`,
  both as `palindrome_bound_uncond` (pow form) and `palindrome_time_lower` (log
  form).  The splice property is proven for *every* boundary
  (`spliceProperty_holds`), so the bound applies at every centre boundary, not
  just one.
* **Remaining: the quadratic sum (item 4).**  Hennie's `Ω(n²/log Q)` (and
  `Ω(n²)` for fixed `Q`) needs (i) the cross-boundary counting argument (`2^m`
  inputs × `m` centre boundaries of pairwise-distinct sequences against the
  number of short sequences) and (ii) the identity "time = sum of the lengths of
  all crossing sequences over all boundaries", which is a provable combinatorial
  statement about `crossData` summed over boundaries.  The splice input is now
  available at every boundary, so this is a counting/summation development on
  top of the present file, not a gap in the crossing-sequence method.

---

# Round 4 (the quadratic sum: Ω(N²) machinery, VACUOUS for the Paper-1 OTM)

`paper2\M2.lean` extended in place (2127 lines). No new file.  Section 9 is new.

## R4.0 Vacuity warning (read first; labelling, not a change to the math)

The quadratic theorem below is, in the technical sense, **unconditional** (no
`SpliceProperty` premise; std3 axioms only).  However, **for Paper 1's `OTM` the
two decision premises `hacc ∧ hrej` are jointly unsatisfiable for every `m ≥ 1`**

* `haltAbsorb` is a *field* of Paper 1's `OTM` (`magnification.lean` L339:
  `∀ c bit, 1 ≤ c → c < states → (delta c bit).1 = c`), so `ctrl` is pinned to
  `0` throughout a run and the first non-zero output must be `1` for
  `AcceptsAt`;
* case analysis on `(delta 0 false, delta 0 true) ∈ {0,1,≥2}²` shows that a
  `≥ 2` output kills `hacc` (member `x = 0` or `x = 2^m−1`), both outputs `1`
  give acceptance at step 1 from *any* tape (so `hrej` fails), and the mixed
  `(1,0)`/`(0,1)` accept-on-0 cases make `hacc` force a productive walk on
  cell 0 + the `1`-block, which every splice shares — again `hrej` fails.
  Only `m = 0` is satisfiable (where `hrej` is vacuous).

This was found by hy4's red-team audit and independently checked against the
primary source (2916 two-rule machines brute-forced; no satisfier at `m = 1,2,3`).
So for the Paper-1 model the bound is **VACUOUS in the nontrivial regime**; it
is *not* an "Ω(N²) OTM lower bound" in the anti-cheat sense.  The machinery is
machine-generic (the only `haltAbsorb` use is the `rightMachine` sanity check,
and the splice/crossing/counting core never needs it), so the meaningful,
non-vacuous form is the OTM2 port (`paper2/M2B.lean`, in progress in parallel).

## R4.1 What was proved

**The quadratic lower bound is now a theorem** (conditionally on
`hacc ∧ hrej`, which — see R4.0 — is unsatisfiable for Paper 1's OTM `m ≥ 1`;
the formal statement is unconditional in the splice and in the axioms).  For
the palindrome family `F_m = {x 1^(2m) x̄ : x < 2^m}` (input length `N = 4m`):

```lean
theorem palindrome_quadratic (mm : OTM) (m T : Nat)
    (hm : 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 ≤ m)
    (hacc : ∀ x, x < 2 ^ m → ∃ tf, tf ≤ T ∧ AcceptsAt mm (initConfig (palTape m x)) tf)
    (hrej : ∀ x y, x < 2 ^ m → y < 2 ^ m → x ≠ y →
      ¬ ∃ t, (OTM.runK mm (initConfig (splice (palTape m x) (palTape m y) (2 * m))) t).ctrl = 1) :
    m * m ≤ 2 * (Nat.log2 (2 * mm.states + 2) + 1) * T
```

i.e. **`T ≥ m² / (2·(log₂(2Q+2)+1))`**, where `Q = mm.states` and
`d := log₂(2Q+2)+1`.  The hypothesis `hm` is the explicit threshold
`m ≥ 2d+4` needed by the counting step (for `Q = 2`, `m ≥ 10`).

Two corollaries, one removing the threshold and one in the input length:

```lean
theorem palindrome_quadratic_all (mm : OTM) (m T : Nat)
    (hacc : ...) (hrej : ...) :
    m * m ≤ 2 * (Nat.log2 (2 * mm.states + 2) + 1) * T
      + (2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4)
        * (2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4)

theorem palindrome_quadratic_N (mm : OTM) (m T : Nat)
    (hm : 2 * (Nat.log2 (2 * mm.states + 2) + 1) + 4 ≤ m)
    (hacc : ...) (hrej : ...) :
    (4 * m) * (4 * m) ≤ 32 * (Nat.log2 (2 * mm.states + 2) + 1) * T
```

So `T ≥ N² / (32·(log₂(2Q+2)+1))` for `N = 4m`, uniformly in `N`.
For fixed `Q` this is `Ω(N²)` with honest constant
`1/(32·(log₂(2Q+2)+1))`; the threshold-free form is
`T ≥ m²/(2d) − O(d²)`.

**The proof ingredients** (all new, all in section 9):

| step | lemma | what it says |
|---|---|---|
| 1 | `splice_pal_boundary` | for every `p ∈ {m−1, …, 3m−1}`, `splice (palTape m x) (palTape m y) p` is the *same* tape as at `2m` — so `hrej` (stated at `2m`) rejects the splice at all `2m+1` boundaries of the `1`-block |
| 2 | `seq_inj_on_boundary` | at each such `p`, `x ≠ y ⇒ cs_p(x) ≠ cs_p(y)`, by `spliceProperty_holds` at `p` and `hrej` |
| 3 | `short_filter_bound` | at most `2^(m−1)` inputs have `|cs_p(x)| ≤ level`, where `level = m/(2d)`; this is `pigeonhole_crossing_sequences` + injectivity + the kernel-checked arithmetic `short_arith` |
| 4 | `boundary_sum_lower` | therefore `Σ_x |cs_p(x)| ≥ 2^(m−1)·(level+1)` at every one of the `2m+1` boundaries `palBoundaries m` |
| 5 | `sum_crossData_le_time` | `Σ_{p ∈ P} |crossData m c K p| ≤ K` for any `Nodup P`: each step crosses at most one boundary (`crosses_unique`), so a run of length `K` cannot have more than `K` crossings across any set of boundaries |
| 6 | Fubini + `final_arith` | the double sum is `≥ (2m+1)·2^(m−1)·(level+1)` and `≤ Σ_x tf(x) ≤ 2^m T`; after cancelling `2^(m−1)` and `2`, `m² ≤ 2dT` |

The boundary count is **`2m+1`** (`palBoundaries_length : (palBoundaries m).length = 2*m+1`),
for `p = m−1, …, 3m−1` inclusive; `mem_palBoundaries` gives the two bounds.

Verbatim `#print axioms` of every round-4 theorem:

```
'M2.sublist_sum_le' depends on axioms: [propext, Quot.sound]
'M2.length_mul_le_sum_filter' depends on axioms: [propext, Quot.sound]
'M2.sum_map_sum_comm' depends on axioms: [propext, Quot.sound]
'M2.level_arith' depends on axioms: [propext, Quot.sound]
'M2.short_arith' depends on axioms: [propext, Quot.sound]
'M2.bound_ge' depends on axioms: [propext, Quot.sound]
'M2.final_arith' depends on axioms: [propext, Quot.sound]
'M2.crosses_of_crossStep_ne_nil' does not depend on any axioms
'M2.crossStep_sum_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.sum_crossData_le_time' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palBoundaries_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.mem_palBoundaries' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palTape_of_block' depends on axioms: [propext, Quot.sound]
'M2.splice_pal_boundary' depends on axioms: [propext, Quot.sound]
'M2.seq_inj_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.short_filter_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.boundary_sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palindrome_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palindrome_quadratic_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.palindrome_quadratic_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'M2.quadratic_bites' does not depend on any axioms
'M2.quadratic_met' does not depend on any axioms
'M2.quadratic_threshold' does not depend on any axioms
```

All 88 `#print axioms` lines in the file are ⊆
`{propext, Classical.choice, Quot.sound}` (the non-std3 filter is empty); no
`sorryAx`, no `axiom`/`opaque`/`unsafe`/`maxHeartbeats`.

## R4.2 Compile evidence (Round 4 final)

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
lean paper2\M2.lean
$code = $LASTEXITCODE; $sw.Stop(); "EXIT=$code ELAPSED_MS=$($sw.ElapsedMilliseconds)"
```

**EXIT=0, ELAPSED_MS=2587** (warm).  2127 lines, 0 errors, 0 `sorryAx`,
88 `#print axioms` lines (65 from rounds 1–3 + 23 new), all std3-or-weaker.
UTF-8 without BOM; watermark "Paper 2 — M2" present; forbidden-token grep hits
only the words in the existing doc comment.

## R4.3 Red team on the quadratic bound

**(i) Does it bite at small `m`?**  For `Q = 2` one has `log₂(2Q+2) = log₂ 6 =
2`, so `d = 3`, the threshold `2d+4` is exactly `10`
(`quadratic_threshold : 2·(log₂ 6+1)+4 = 10`), and the bound is `100 ≤ 6T`.
The kernel checks both sides:

* `quadratic_bites : ¬ (10·10 ≤ 6·16)` — `100 > 96`, so **`T = 16` is
  impossible** (any 2-state machine deciding the family at `m = 10` needs
  `T ≥ 17`);
* `quadratic_met : 10·10 ≤ 6·17` — `T = 17` is consistent (`102 ≥ 100`).

The arithmetic bites at `m = 10`, but by R4.0 no Paper-1 `OTM` satisfies
`hacc ∧ hrej` for `m ≥ 1` at all, so this is the *formal* bound's arithmetic,
not a satisfiable machine instance.  `m = 8` is *below* the threshold for
`Q = 2` (it is `8 < 10`); the threshold-free `palindrome_quadratic_all` gives
only `64 ≤ 6T + 100`, which is vacuous there.  The first biting instance for
two states is `m = 10`.

**(ii) Is the averaging sound?**  We never formalise `max ≥ average`.
We prove the two sides separately:
`Σ_x Σ_p |cs_p(x)| ≥ (2m+1)·2^(m−1)·(level+1)` (step 4 summed over the `2m+1`
boundaries) and `Σ_x Σ_p |cs_p(x)| ≤ Σ_x tf(x) ≤ 2^m·T` (steps 5 and `hacc`).
Cancelling `2^(m−1)` and `2` gives `(2m+1)(level+1) ≤ 2T` and then
`m² ≤ 2dT`.  This is the finite-sum form of `max ≥ average` and needs no
division or max operation.

**(iii) Can a constant-time machine satisfy it?**  `T = 0` makes `hacc`
unsatisfiable: `AcceptsAt c 0` would require `c.ctrl = 1` at time `0`, but
`initConfig` has `ctrl = 0`.  Much more strongly, R4.0 shows `hacc ∧ hrej` is
unsatisfiable for Paper 1's `OTM` for **every** `m ≥ 1` and every `T`, so the
Paper-1 instance is vacuous for all `T`, not only `T = 0`; the hypotheses carry
genuine content only in the OTM2 model.

**(iv) Is the boundary count `2m+1`, not `2m`?**  Yes:
`palBoundaries m = [m−1, m, …, 3m−1]`, `palBoundaries_length` proves its length
is `2m+1`, and `hquad` uses exactly that count.  The two edge boundaries
`m−1` and `3m−1` are the ends of the `1`-block; `splice_pal_boundary` covers
both (`m−1 ≤ p ≤ 3m−1`).

**(v) Is the quantifier honest?**  The theorem's `T` is a *uniform* upper bound
on the accepting time of **every** member (`hacc`).  Its shape is the
worst-case (Hennie) one: `T ≥ c·m²` for every uniform upper bound `T`; no
per-input claim is asserted.  An explicit `∃ x < 2^m` form is semantically
implied by taking `T` to be the maximum accepting time, but the max is not
separately constructed.  (For Paper 1's `OTM` both forms are vacuous by R4.0;
the quantifier shape is what matters for the OTM2 port.)

**(vi) Is it circular?**  No.  Steps 1–5 are unconditional combinatorial
lemmas; `hrej`/`hacc` are the decision hypotheses; `spliceProperty_holds` is
round 3's theorem, applied at each boundary.  Nothing assumes the conclusion.

## R4.4 Final gap status: Build 2's M2 spec

**Build 2's M2 spec ("Ω(N²) or strict > C·N^1.01") is met in the formal
sense — but only vacuously for Paper 1's `OTM` (see R4.0); the non-vacuous
statement is the OTM2 port.**  For the palindrome family on Paper 1's one-tape
OTM we now have, unconditionally in the splice (no `SpliceProperty` premise),

* `palindrome_bound_uncond` / `palindrome_time_lower`: the linear per-boundary
  bound `T ≥ m/(log₂(2Q+2)+1) − 1`;
* **`palindrome_quadratic`**: `m² ≤ 2·(log₂(2Q+2)+1)·T`, i.e.
  `T ≥ m²/(2·(log₂(2Q+2)+1))`, with the explicit range `m ≥ 2d+4`;
* **`palindrome_quadratic_N`**: `N² ≤ 32·(log₂(2Q+2)+1)·T` for `N = 4m`;
* `palindrome_quadratic_all`: the threshold-free form with additive `(2d+4)²`.

Conditionally on the premises, the constant is explicit:
`c = 1/(32·(log₂(2Q+2)+1))` in the `N` form (or `1/(2d)` in the `m` form).
The two decision hypotheses (`hacc`, `hrej`) are exactly what "the machine
decides the family" means — and for Paper 1's `OTM` they are **jointly
unsatisfiable for `m ≥ 1`** (R4.0), so the formal spec is discharged but the
result is vacuous in the nontrivial regime for this model.  No `axiom`,
`sorry`, `opaque` or `unsafe` is used; all 88 axiom prints are standard three or
weaker.  The OTM2 port removes the vacuity (OTM2's `haltAbsorb` is replaced by
a halt set `{1,2}`, `ctrl ≥ 3` non-absorbing, and per-`m` witness machines
exist).

**Remaining honest limitations** (none of them gaps in the crossing-sequence
method):

1. **Vacuity for Paper 1's `OTM`** (the important one): the decision premises
   `hacc ∧ hrej` are jointly unsatisfiable for `m ≥ 1` (R4.0), so the bound is
   vacuously true there.  The machinery is model-generic and the non-vacuous
   statement is the OTM2 port (`paper2/M2B.lean`).
2. The counting step needs `m ≥ 2·(log₂(2Q+2)+1)+4`; for fixed `Q` this is
   `m ≥ O(log Q)`, and `palindrome_quadratic_all` removes it at the cost of an
   additive `O((log Q)²)` term.  The constant is deliberately rough (a factor
   `2` in `m` and `32` in `N`), not optimised.
3. The result is for the specific palindrome family `x 1^(2m) x̄` and the
   one-tape OTM with a Boolean infinite tape, as specified in BRIEF §4; it is
   not stated for arbitrary languages.
4. The `∃`-per-input form is left in the uniform-`T` (worst-case) formulation;
   constructing the finite maximum explicitly would add bookkeeping but no
   mathematical content.

