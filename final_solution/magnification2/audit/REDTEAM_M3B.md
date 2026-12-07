<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — red-team round 13: M3 round 2 + M1C
-->

# Red-team round 13 — M3 round 2 + M1C

## Verdict summary (≤20 lines)

1. **A1 one-pass bound — FAILS TO BREAK (sound, non-vacuous).** `OnePass2` ⇒ head monotone
   (L984–1008) ⇒ crossing length ≤1 (L1030); `nodup_short_one_le` counts exactly 1+2Q
   (L1060–1121); injection via `spliceProperty_holds2` (L1152). Witnesses mm1/mm2 are
   genuinely one-pass (M2B L1401–1412 / L1645–1669; probe 44/44 PASS).
2. **A1 tightness — BREAKS any tightness reading (parity).** `2^m` is even, `1+2Q` odd for
   m≥1, so equality is impossible; the effective bound is `Q ≥ 2^{m−1}`. Asymptotically
   it is within ~2m of a hardwiring construction; the shipped witnesses are slack
   (2 ≤ 23, 4 ≤ 71). A trivial machine cannot satisfy the premises (Q ≥ 4, in practice
   more for one-pass).
3. **A2 phase A — FAILS TO BREAK; my A2/A4/A5/A6 fixes are all in place** (M3 L946/954,
   report §R2 lines 279–313). Caveat: `hn2` is *unused* by `hard_table_sRat`'s proof
   (semantic, not logical), and `hn2 ⇒ hn` only for b ≥ 4 (b=2,3 need both).
4. **A3 MCSP bridge — FAILS TO BREAK** (`tableArray_size`/`mcsp_tableArray_iff` L1328/1333,
   Paper 1 `MCSP : Array Bool` at magnification.lean L161–165). **BREAKS `McspSpliceHard`'s
   quantifier**: `∀ p < 4m` includes `p = 4m−1`, where the splice *is* member `palTape m x`
   (verified for m=1,2,3) — so the premise is self-defeating if members are easy. Fix:
   restrict to `p + 1 < 4m` (or `p ≤ 2m`, the genuine cross region).
5. **A4 M1C — FAILS TO BREAK arithmetically** (`two_mul_add_two_le` L39, `mul_at_zero_iff`
   L49, `add_le_double_mul` L55); hK remains genuine and `openPremise_M1_add_implies_target`
   (L148) is the identity `h s M hK` — M1C delivers **no new step into the ¬PEqualsNP
   chain**; honest, but not a substitute for A2.
6. **A5 interface — FAILS TO BREAK**: imports are M3→M2B→M1B→paper1 and M1C→M1B; all three
   new predicates are `def … : Prop`; no Paper-1 field weakened. Stale header comment
   M3 L10 ("no OTM2/M2B dependency") contradicts L1 — cosmetic fix for M4.

---

## Attack 1 — `onePass2_palindrome_bound : 2^m ≤ 1 + 2·states`

**Verdict: FAILS TO BREAK (theorem sound and non-vacuous); BREAKS a tightness reading.**

### (a) Vacuity

`OnePass2` (L981) is a global condition on `delta` (all c,b, including unreachable states),
so it is *stronger* than "this run never moves left" — sound, slightly restrictive.
`onePass2_head_mono` (L997) and `onePass2_no_cross_left`/`no_cross_after` (L1010/1016)
give `crossData.length ≤ 1` (L1030). Injectivity of `seqOf` uses
`M2B.spliceProperty_holds2` + `hrej` (L1144–1153) exactly as in M2B; `hentry` uses
`crossData_ctrl_lt`/`dir_lt` (L1161–1164). No premise is contradictory in OTM2:
- `mm1` (Q=11, m=1, T=5): every `mm1Delta` move code is 1 or 2 (M2B L1401–1412), so
  `mm1_onePass` (L1192) is correct; probe traces `0 3 5 7 9 1` / `0 4 6 8 10 1` /
  rejects at t=4 confirm `mm1_hacc`/`mm1_hrej`. Bound instance `2 ≤ 23` (L1225).
- `mm2` (Q=35, m=2, T=8): `mm2Step` phases 0–7 all emit 1 or 2 (M2B L1645–1655), and
  `mm2Delta`'s four branches likewise (L1666–1669), so `mm2_onePass` (L1205, via
  `mm2Step_dir` L1199) is correct; probe: 4 members accept at 8, 12/12 splices reject,
  crossing sequences `[(8,1)],[(24,1)],[(16,1)],[(32,1)]` injective, all length 1.
  Bound instance `4 ≤ 71` (L1237). So `OnePass2 ∧ hacc ∧ hrej` is satisfiable — no vacuity.

### (b) Trivial / constant-time machine

`hacc` forces real work. From round-9 A1 (reconfirmed): OTM2 with `states ≤ 3` has only
control 0 running, so acceptance is triggered by reading one bit value and some splice
with that cell-0 bit accepts at step 1 — contradicting `hrej`; hence **Q ≥ 4** for m ≥ 1.
One-pass additionally prevents revisiting the prefix bits, so the control must carry the
prefix while scanning ~2m ones; the shipped Q=11/35 are far from minimal but no O(1)-state
machine can satisfy the premises for all m. Quantitatively the bound itself forces
`Q ≥ (2^m−1)/2` — i.e. exponentially many 1-pass states in m.

### (c) `nodup_short_one_le` (L1060)

Count of length-≤1 sequences over `(p.1 < Q, p.2 < 2)`: 1 empty + 2Q singletons =
`1 + 2Q`. `shortCode [] = 0`, `shortCode [p] = 1 + 2·p.1 + p.2 ∈ [1, 2Q]`; the base-2
encoding is injective under `hentry` (`p.2 < 2`), used in L1072/1087/1104–1108. The
length-≥2 branches are discharged by `simp at h` against `hlen`. `nodup_map` +
`nodup_nat_le` finish. Correct — **fails to break**.

### (d) Tightness

`2^m` is even (m≥1) while `1+2Q` is odd, so `2^m = 1+2Q` is **impossible**; the inequality
is equivalent to `2^m ≤ 2Q`. So the `+1` is pure slack and the bound is never exactly
tight. Asymptotically it is close: hardwiring all `2^m` prefixes into the control gives a
1-pass decider with `Q = O(m·2^m)`, within a polynomial factor; the shipped witnesses
(Q=11 at m=1, Q=35 at m=2) are unoptimized (ratios 2/23 and 4/71). No trivial machine
satisfies the premises, so the theorem is not vacuous-weak. Verdict: **BREAKS tightness,
fails to break soundness**.

## Attack 2 — `hard_table_sRat` / `hard_table_sRat_mu` (round-11 A2 fix)

**Verdict: FAILS TO BREAK; all four round-11 defects fixed; two bookkeeping caveats.**

- `hard_table_sRat` (L946) now takes `hn2 : b(2b+4) ≤ n`; `hard_table_sRat_mu` (L954)
  packages exactly `sRat 1 b n = 2^((n+b−1)/b) ∧ n ≤ b·e ∧ e·b ≤ n+b−1 ∧ ∃T, …`
  via `sRat_max_inactive_S` + `sRat_exponent_bounds` + `hard_table_sRat`. This answers
  round-11 A2 (the `sRat 1 8 40 = 40` counterexample is now excluded). Kernel checks
  L914–924 (`sRat 1 8 40=40`, `1 4 12=12`, `1 4 13=16`, `1 10 50=50`, `1 10 51=64`,
  `1 2 12=64`) agree with my round-11 exact-threshold table (last active n: b=4→12,
  b=8→40, b=10→50, b=2→none).
- **Caveat 1:** the proof of `hard_table_sRat` (L949) never references `hn2`; the existence
  of a hard table holds for all b≥2,n≥40 regardless of max-inactivity. `hn2` is a
  *semantic* hypothesis enforcing the µ = 1/b reading, not a logical necessity. Honest,
  but the report should say so.
- **Caveat 2:** `hn2 ⇒ hn` holds for b ≥ 4 (`b(2b+4) ≥ 48`), but for b=2 (`n ≥ 16`) and
  b=3 (`n ≥ 30`) it does **not** imply `40 ≤ n`; both hypotheses are needed there, while
  the counting inequality actually holds from n=10 (b=2) / n=7 (b≥3). Conservative, safe.
- Round-11 A4/A5/A6 fixes verified in report §2 (exact term `1/b+(b−1)/(bn)`, L52),
  §R2 (Prop. 8 / Def. 13 + Lem. 14–15 / Thm 3/16 / Thm 21 + Cor. 23 / ToCS 68(4),
  L302–307), and §R2 (thresholds "sufficient, not tight", L309–313). No residual break.

## Attack 3 — `McspSpliceHard` + bridge (S1/S2/S3)

**Verdict: bridge FAILS TO BREAK; `McspSpliceHard` quantifier BREAKS (self-defeating at p=4m−1).**

- `tableOf f n = map f (range 2^n)` (L1322), `tableArray = .toArray` (L1326).
  `tableArray_size` (L1328) uses `List.size_toArray`; `mcsp_tableArray_iff` (L1333) rewrites
  Paper 1's `T[r]!` via M3's `toArray_getElem!` (L752–755) to `getD r false`, and supplies
  the size conjunct `rfl`. Paper 1's `MCSP` is indeed `T : Array Bool` (magnification.lean
  L161–165) — BRIEF §10(c)'s "List" was correctly corrected. Sound.
- **Defect:** `McspSpliceHard (n s m)` (L1355) requires hardness for **all** `p < 4m`.
  At `p = 4m−1`, `splice f g (4m−1) k = f k` for k ≤ 4m−1 and `= g k = false = f k`
  for k ≥ 4m, so the "splice" is exactly member `palTape m x` (verified for m=1,2,3:
  `[0,1,1,0]`, `[1,1,1,1]`, `[0,0,1,1,1,1,0,0]`, …). If members are MCSP[s] — the
  intended design ("members accepted by construction") — the premise is *false*, and
  even if members are not in MCSP[s], this boundary supplies no cross-splice information.
  Correct quantifier: `p + 1 < 4m` (or restrict to `p ≤ 2m`, the genuine cross region in
  BRIEF §8's "2m+1 boundaries"). Fix required before M4 uses it as a lower-bound premise.
- S1 sanity: `sRat 1 2 40 = 2^20 = 1,048,576`; splice circuit ~`c·n·m ≤ 400c` for m ≤ 10
  is indeed ≪ s. S2 (window `c·m+g ≤ s < 2c·m+g` empty at exponential s) and S3
  (`Q_m = O(2^m·m)`, `d ≈ m+log m`, `m² ≤ 2dT ⇒ T ≳ m/2`) are arithmetically consistent
  but unformalized, as the report states. No overclaim encountered.

## Attack 4 — M1C additive bound

**Verdict: FAILS TO BREAK (arithmetic honest); significance caveat, not a defect.**

- `two_mul_add_two_le` (L39): from `1 ≤ u`, `N ≤ N·u`, so `2N+2 ≤ N·u + (N+2)`. Correct.
- `mul_at_zero_iff` (L49): at n=0, N=1, `4 ≤ u` exactly — the `hU : 4 ≤ u` tightness
  claim is correct. `add_le_double_mul` (L55): `N+2 ≤ 3N ≤ Nu` for N≥1,u≥3 — correct.
- `streamingToTiedOneTapeSim_add` (L73) reuses M1B's construction, replaces the last
  arithmetic with `two_mul_add_two_le` fed by `workPos+workOk` ⇒ `1 ≤ updateTime`; axioms
  std3, zero forbidden tokens (gate). Honest.
- **Caveat:** `steps ≤ N·u + (N+2)` is not A2's multiplicative shape. Under `u ≥ 3` it
  gives factor 2 (`streamingToTiedOneTapeSim_double`, L105); the additive `+N+2` can be
  absorbed into Paper 1's constant c, so the exponent chain is *not* degraded in
  principle. But `hK : ∃K, ∀n, stateBits n ≤ K` remains a genuine hypothesis: A1 (under
  P=NP) only gives `stateBits n ≤ updateTime n ≤ c(sRat+1)^d`, unbounded in n. And
  `openPremise_M1_add_implies_target` (L148) is literally `h s M hK` — it assumes hK and
  returns the same conclusion; it delivers **nothing new** into the ¬PEqualsNP chain.
  M1B's `simConfig` is a strengthening over Paper 1's `startConfig`, so it cannot replace
  axiom A2 (B3). Report §5 states this honestly. Verdict: no break; do not present M1C
  as closing the magnification gap.

## Attack 5 — Hard-interface rule

**Verdict: FAILS TO BREAK.** M3 L1 imports `paper2.M2B` (→ M1B → paper1); M1C L28 imports
`paper2.M1B`. No Paper-1 structure/field is redefined or weakened; `M3.encList` etc. are
namespace-local duplicates, not Paper-1 names. `OnePass2` (L981), `McspSpliceHard` (L1355)
and `OpenPremise_M1_add` (M1C L137) are all `def … : Prop`, never `axiom`. Forbidden-token
grep clean per gate. One cosmetic issue: M3's header comment L10 still says "model-independent
(only paper1.magnification; no OTM2/M2B dependency)", contradicted by L1 — fix for M4.

## Bottom line for the main agent

All gated theorems survive. Fix before M4: (1) restrict `McspSpliceHard`'s boundary range to
exclude `p = 4m−1` (else the premise demands a member be hard); (2) label `onePass2`
`1+2Q` as a parity-slack bound equivalent to `Q ≥ 2^{m−1}`, not tight; (3) note `hn2` is
semantic/redundant in `hard_table_sRat` and `hn2 ⇒ hn` only for b≥4; (4) fix M3's stale
header comment; (5) do not claim M1C feeds the ¬PEqualsNP chain — hK remains open and the
A2 shape is still missing. No vacuity, no false counting, no axiom leakage found.

<!--
Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3. End of red-team round 13.
-->
