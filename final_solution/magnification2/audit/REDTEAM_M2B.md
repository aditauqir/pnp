<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M2B red-team audit (OTM2 port + non-vacuity witness)
-->

# Red-team audit — M2B (OTM2 port + non-vacuity witness)

Read only `paper2/M2B.lean`, `paper2/M1B.lean`, `paper2/BRIEF.md`. No Lean file modified, no
git command run. An external Python simulator was used to hand-trace `mm1Delta` (A4); no
compile was needed (gate's exit 0 / axioms std3 accepted as given).

**Headline verdict: the port is sound, the witness is honest, but the *significance* claim
BREAKS.** Three independent findings: (i) the anti-vacuity witness (`m=1, Q=11, T=5`) and
the arithmetic bite (`m=7, Q=2, T=1`) never meet, and **both biting regimes are provably
vacuous** (`Q ≤ 3`, resp. `T = 1`); (ii) **every satisfying machine needs `T ≥ 3m`**, which
subsumes the bound with ≥ `8·64^m` slack, so the theorem is a trivial consequence of a
one-line information-theoretic fact; (iii) the bound depends on the *declared* `states`
field, which any machine can pad arbitrarily. So "M2 bound non-vacuous in OTM2" is an
overclaim if read as "the bound bites non-vacuously"; only "premises satisfiable in OTM2
(at m=1)" is certified.

---

## Attack 1 — Port fidelity: does my M2 vacuity argument survive OTM2?

**Verdict: fails to break for `Q ≥ 4` (mm1 refutes it); BREAKS for `Q ≤ 3`. Port itself sound.**

**Reasoning.**
- In `OTM2` (`M1B.lean` L31–37) `haltAbsorb` covers only `c = 1 ∨ c = 2`; controls `≥ 3`
  are running, so the machine can read cell 0, enter control 3/4, and *defer* the
  accept/reject decision. The M2 step-1 leak (splice cell 0 equal to a member's cell 0 ⇒
  both accept at step 1) disappears: `mm1` on splice `0111` reads cell 0 = 0, goes to ctrl
  3, and rejects at step 4 (A4). So no blanket vacuity.
- **Residual: `states ≤ 3` is still vacuous for all `m ≥ 1`.** Then the only running control
  is `0` (`{1,2}` are the halts; no control `≥ 3` exists), so acceptance can only occur by
  reading a bit `b` with `(delta 0 b).1 = 1`. Let `A = {b | (delta 0 b).1 = 1}`.
  `A = ∅` ⇒ `hacc` fails; `0 ∈ A` ⇒ splice `x=0,y=1` (cell 0 = `testBit 0 0 = 0`) accepts
  at step 1 ⇒ `hrej` fails; `1 ∈ A` ⇒ splice `x=1,y=0` (cell 0 = 1) accepts at step 1 ⇒
  `hrej` fails. (Valid since `0,1 < 2^m` for `m ≥ 1`.) Hence **any satisfier needs
  `states ≥ 4`** — this is exactly the regime the bite theorem does *not* use.
- **Port mimicry verified.** `M2B.tick_ctrl_eq`, `tick_head_eq`, `tick_tape_eq` (L41–53) are
  `rfl` from `OTM2.tick` (`M1B.lean` L45–52), which depends only on `(ctrl, tape[head])`
  and writes only at `head`. `tick_agree_left/right` and `leftPhase`/`rightPhase`
  (L238–272) use only that shape — `haltAbsorb` appears nowhere in §§1–5 or §§7–8 (grep:
  only L689–729 `acceptsAt2_iff` and L1416 the witness). So running controls `≥ 3` carry
  through the phase induction unchanged. `splice_nil_case` / `splice_accepts` /
  `spliceProperty_holds2` (L975–1266) port verbatim. Sound.

## Attack 2 — Non-vacuity / bite DISJOINTNESS (sharpest)

**Verdict: BREAKS the headline "non-vacuous bound" claim; the decomposition
"premises satisfiable (m=1) + bites (m=7)" is correct but the two halves never meet.**

**Reasoning.** `m2_premises_nonvacuous` (L1484–1489) certifies exactly
`∃ (mm,m,T), 1 ≤ m ∧ hacc ∧ hrej`, witnessed by `(mm1, 1, 5)`. It says **nothing** about
the inequality being tight or violated at that point: `2 ≤ 2·(2·11+2)^6 = 382 205 952`
(enormous slack). Meanwhile `palindrome_bound_bites` (L1359) is `¬(2^7 ≤ 2·6^2)`, i.e.
`Q = 2, T = 1` — a regime where premises are unsatisfiable twice over:
1. **`Q ≤ 3` vacuous** (Attack 1), so `Q = 2` can never satisfy `hacc ∧ hrej` at any `m ≥ 1`.
2. **`T = 1` vacuous for every `Q` and every `m ≥ 1`**: `tf ≤ 1` forces `tf = 1`
   (`tf=0` ⇒ `(initConfig f).ctrl = 0 ≠ 1`); acceptance at step 1 depends only on
   `(0, palTape m 0 0) = (0,0)`. `hacc` at `x=0` therefore forces `(delta 0 false).1 = 1`;
   but splice `x=0,y=1` also has cell 0 = 0, so it accepts at step 1 — `hrej` fails.
   `T = 0` is vacuous a fortiori.

**Stronger: the theorem is subsumed.** For any satisfying machine and `m ≥ 1`, compare
the member `x = 2^(m-1)` with the splice `x,y=0`. They agree on every cell `< 3m` (the
ones-block is `true` up to `3m-1`) and first differ at cell `3m`. Since the head starts at
0 and moves ≤1 per step, a run accepting at `tf < 3m` has never read cell `3m`; the
splice run is then identical through `tf` and also accepts — contradiction. So
**`T ≥ 3m` for every satisfier**. With `states ≥ 1`, `2·(2·states+2)^(T+1) ≥ 2·4^(3m+1)
= 8·64^m ≥ 2^m`. Hence whenever the premises hold, the bound holds with ≥ `8·64^m` slack;
it can never bite in a satisfiable regime. Contrapositive-wise, every arithmetic bite
(`T ≤ 1`, or small `Q`) sits in a vacuous regime. Honest status: the port makes the
*premises* non-vacuous (`m=1`); it does **not** make the *bound* informative.

## Attack 3 — Per-`m` witness sketch plausibility (`m = 2`)

**Verdict: needs more info (plausible, unformalized; not kernel-checked).**

**Reasoning.** Tape layout for `m=2` (length 8): cells `0,1 = b0,b1`; cells `2..5 = 1`
(`m .. 3m-1` = 4 ones ✓); cells `6,7 = testBit x (7-k)` = `b1, b0` ✓; cell 8 = false.
Thus "read `b0,b1` → verify cells 2..5 → compare cell 6 with `b1`, cell 7 with `b0` →
check cell 8 false → accept" is the right algorithm and does distinguish every
`splice(x,y)` with `x ≠ y`. Control budget: 4 `(b0,b1)` branches × ~4 phases + 3 halt
controls ≈ 19–25, comfortably within a finite `states`; `delta` can be a total
`match c with … | c => (c,2,b)`, `ctrlOk` discharged pointwise, `haltAbsorb` by `c=1,2`
cases. No hidden trap for family tapes (all length 8, cell 8 false, splices differ in
cells 6/7). Caveats: (a) this is a sketch, not a theorem — only `m=1` is kernel-checked;
(b) `states` must grow with `m` (the sketch has ≈ 20 states at `m=2`, versus 11 at `m=1`),
so the bound is a per-instance relation, not a fixed-state Hennie bound; (c) early halting
on non-family tapes is unconstrained by `hacc/hrej`, which is fine for the premises but
means the "machine decides palindromes" narrative is stronger than what is proved.

## Attack 4 — Witness machine audit (`mm1Delta`, L1393–1418)

**Verdict: fails to break. Every trace, totality, `ctrlOk`, `haltAbsorb` verified.**

**Reasoning.** External simulation of `mm1Delta` (state : head at each time):

| tape | t=0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| member `0110` (`x=0`) | 0 | 3 | 5 | 7 | 9 | **1** (accept) |
| member `1111` (`x=1`) | 0 | 4 | 6 | 8 | 10 | **1** (accept) |
| splice `0111` (`x=0,y=1`) | 0 | 3 | 5 | 7 | **2** (reject, stays) | 2 |
| splice `1110` (`x=1,y=0`) | 0 | 4 | 6 | 8 | **2** (reject, stays) | 2 |

This matches `mm1_hacc` (`tf=5`) and `mm1_hrej` (`ctrl=2` at `t0=4`, no ctrl 1 before,
`rejectsAt2` then rules out all later `t`). `delta` is total via the catch-all
`| c => (c,2,b)`, which also gives `delta 1 b = (1,2,b)`, `delta 2 b = (2,2,b)` ⇒
`haltAbsorb` ✓. For `c < 11` every branch output is in `{1,2,3,4,5,6,7,8,9,10,0} < 11`:
`ctrlOk` ✓. Controls `≥ 11` are unreachable from `initConfig` (never output). Sound.

## Attack 5 — `acceptsAt2_iff` side condition

**Verdict: fails to break. Airtight.**

**Reasoning.** `hc : c.ctrl < m.states` is needed exactly where absorption is invoked and
is available for `initConfig` (`0 < states` by `statesPos`). Forward: `exists_first_ctrl1`
(L697–715) produces the first ctrl-1 time `u`; for `s < u`, ctrl 1 would contradict
minimality and ctrl 2 would freeze by `ctrl_absorb_of_halt` (L689–693, using `hc` and
`OTM2.runK_ctrl_lt`) forcing `ctrl_u = 2`, contradiction — so `¬IsHalt` before `u`, giving
`AcceptsAt2`. Backward is immediate. The proof also relies on `runK_ctrl_lt` before
applying `haltAbsorb` at ctrl 2 (L732–733), which is present. No hole; first-halt
minimality is genuine. Note it is an iff about *existence* of an accept time, not about a
chosen `tf ≤ T`; `hacc`'s `AcceptsAt2` already forces `tf` to be that first time.

## Attack 6 — Carry-overs and new weaknesses

**Verdict: mixed — two confirmed carry-over weaknesses, one NEW decisive weakness.**

- **Carry-over A3 confirmed (`2Q+2` loose).** `crossStep` stores (arrival ctrl `< states`,
  direction `< 2`), so the alphabet is `2Q`; `pairDigit < 2Q` but counting uses
  `B = 2Q+2` and exponent `T+1` instead of the sharp `Σ_{i≤T}(2Q)^i ≤ 2(2Q)^T`. Verdict:
  BREAKS the "right number" claim; valid but loose.
- **NEW: padding attack (BREAKS quantitative significance).** The RHS depends on the
  *declared* `mm.states`, not on the controls actually reachable. Define `mm1pad` with
  `states := 10^6` and the same `delta := mm1Delta`: `ctrlOk` holds for all `c < 10^6`
  (catch-all outputs `(c,2,b) < 10^6`), `haltAbsorb` for `c=1,2`, and the run from
  `initConfig` never touches controls `≥ 11`, so `mm1_hacc`/`mm1_hrej` are unchanged —
  yet the bound becomes `2 ≤ 2·(2·10^6+2)^6 ≈ 1.3·10^38`. Any machine can arbitrarily
  weaken its own bound by padding. A lower bound must use the reachable-control count;
  this one does not.
- **`hrej = "never ctrl 1"` (minor).** A machine that loops forever on splices satisfies
  `hrej` (no ctrl 2 halt required). This makes `hrej` a "no-false-accept recognizer"
  condition rather than a total decider condition. It does not harm soundness (the bound
  applies to *more* machines), but combined with A2 it means the witness proves less than
  "decides palindromes"; label honestly.
- **No new vacuity from `states ≥ 4` alone**: `mm1` shows satisfiability at `Q=11`, and
  Attack 1's `Q ≤ 3` lemma shows the exact threshold, so the port's structural repair is
  real. The defect is that the bound's *biting* regime is below that threshold and its
  *satisfiable* regime is far from biting.

## Bottom line for the main agent

Keep `spliceProperty_holds2` / `palindrome_bound_uncond2` as a correct unconditional
crossing-sequence pigeonhole (axioms std3), but **withdraw "non-vacuous in OTM2" as a
quantitative claim**: `m2_premises_nonvacuous` certifies only satisfiability at `m=1`, the
`m=7/Q=2/T=1` bite is vacuous (`Q≤3` and `T=1` are provably unsatisfiable), every satisfier
has `T ≥ 3m` which subsumes the inequality, and padding `states` is free. Recommended
honest wording: "premises are jointly satisfiable in OTM2 (witness `mm1` at `m=1`); the
crossing-sequence bound holds whenever they are, but it does not bite in any regime where
they are satisfiable, and the quadratic Hennie bound remains open."

<!--
Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3. End of M2B red-team report.
-->
