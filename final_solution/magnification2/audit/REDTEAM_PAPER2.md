<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — red-team round 15: audit of main.tex
-->

# Red-team round 15 — Paper 2 manuscript (`paper2/main.tex`)

## Verdict summary (one line per check)

1. **Names/signatures (check 1): FAILS, with one mis-quoted scope** — every theorem name exists
   verbatim, but `McspSpliceHard` is quoted as the *old* range (`p < 4m` in §IX, L186) although
   the gated definition is `p ≤ 2m` (M3 L1395–1397); §VI L148 is correct.
2. **Numbers (check 2): FAILS** — all line counts, witness params, gate counts, census values,
   `2 ≤ 23 / 4 ≤ 71`, `30^49 / 78^193`, kernel values and 44/44 match; but the abstract and
   conclusion drop the `hn2` hypothesis of `hard_table_sRat` (false at b=8, n=40).
3. **No-overclaim (check 3): BREAKS (4 findings)** — L110 halts "may toggle" (false);
   L124 "and can in two" (unsupported); L178 "padding attack fails" (contradicted by audit
   log); L192 "cross-checked against Paper 1's published counts" (different gate model).
4. **Citations (check 4): FAILS, with one exception** — chmy21/hennie65/shannon49/ops21/choprs
   metadata correct, but L104(iii) attributes an "instance header including n and s" to CHMY's
   read-only input tape, which the verified source does not state.
5. **§IX/§X record (check 5): FAILS** — round-8/10/11/12/13 summaries match `audit_log.md`
   except the `McspSpliceHard` range in L186 and the padding verdict in L178; probe claims match.

**Bottom line:** six concrete unsupported statements; the most serious are the abstract's
missing `hn2` and the false "halts may toggle" description of OTM2. All are text fixes; the
Lean artifacts themselves remain as gated.

---

## Detail by section

### Abstract (L54–56) — BREAKS (missing hypothesis)

- L55: "unconditional hard-table existence at $s = 2^{\lceil n/b\rceil}$ for $b\ge 2$,
  $n\ge 40$" — **unsupported.** The gated theorem `M3.hard_table_sRat` (L957–959) requires
  **`hn2 : b(2b+4) ≤ n`** in addition; without it the theorem is about `s = sRat 1 b n`,
  which at `b=8, n=40` is **40**, not `2^5 = 32` (kernel check `sRat_check_8_40`, M3 L914).
  The equality `sRat = 2^{ceil(n/b)}` holds only on the max-inactive range `n ≥ n₀(b)`.
  The body (§VI L146) states this correctly; the abstract does not. Fix: "at the max-inactive
  slice (`n ≥ b(2b+4)`) with `b ≥ 2, n ≥ 40`".
- L55 "both vacuity breaks found are documented and fixed" — round 13's `McspSpliceHard`
  quantifier is a *premise* break, not a theorem vacuity; §IX L188 calls it a vacuity break.
  Mild terminology overreach; label "vacuity/premise breaks".
- L55 numbers (16-gate lower bound, 32-gate witness, Q=11/m=1/T=5, Q=35/m=2/T=8, 44/44,
  n ≤ 5 census, `2^m ≤ 2(2Q+2)^{T+1}`, `T ≥ 3m`, `2^m ≤ 1+2Q`) all match sources ✓.

### §I Question and scope (L62–74) — FAILS (one record error)

- L64 "Sixteen satisfiers attacked every cost field ... and failed at their intended doors" —
  CONFIRMED (`literature_check.md` L61, Paper 1 `obligations.md` §6).
- L74 file inventory: M1 528, M1B 654, M2 2127, M2B 1799, M3 1402, M1C 165, ATTACK1 1393 —
  all match `Get-Content` line counts exactly ✓ (M3 was extended 985→1362→1402 after my
  round-11/13 audits; the paper quotes the current 1402 ✓).
- L74 "Six rounds (8–13) are logged" ✓ (`audit_log.md` rounds 8–13).

### §II Interface (L76–80) — FAILS

- L78 interface statement matches BRIEF §0 and actual imports (M3 L1 `import paper2.M2B`;
  M1C L28 `import paper2.M1B`); all new predicates are `def ... : Prop` ✓.
- L80 `haltAbsorb` description correct for Paper 1's `OTM` (`magnification.lean` L304–405;
  BRIEF §3 B4) ✓.

### §III Refuting the simulation axiom (L82–104) — BREAKS (one unsupported detail)

- L84 A2 tied shape and read-only-tape risk ✓ (Paper 1 L160–165 axiom; BRIEF §3).
- L88–92 `forced_invariance_tied` statement matches ATTACK1 L202–205 exactly, including
  `runsIn_mono`/`runsIn_b_unique` mechanism ✓.
- L94 `sRat 1 4 16 = 16`, `sRat 1 4 17 = 32` ✓ (M3 L896/898).
- L96 `not_mcsp_T16 : ¬ MCSP 16 16 T16` ✓ (ATTACK1 L835); `hasVar_of_computes` (L809),
  15 variable gates (L837–840), last-gate peeling via `exists_concat_singleton` (L842–846),
  29-gate honest bound (ATTACK1 L33/L833) ✓.
- L98 `mcsp_T17 : MCSP 17 32 T17` ✓ (ATTACK1 L1302).
- L100 `B3_pair` (L1332), `invariance_fails_uncond` (L1336), `a2_tied_fails` (L1309),
  `a2_untied_fails` (L1316) ✓.
- L102 `A1A2_refute_pnp : PEqualsNP → False` (ATTACK1 L1326) and axiom list
  `[mcsp_streaming_under_PNP, streaming_to_one_tape_tied, propext, Classical.choice, Quot.sound]`
  ✓ (audit_log round 12; BRIEF §1 Smoke profile). 1393 lines ✓.
- L104(i)–(ii) honest-scope labels ✓ (BRIEF §3 note; `sRat 1 (200·max d 1) 16 = 16`,
  `17 = 17` because b ≫ n).
- **L104(iii) BREAKS (minor):** "CHMY's Lemma 10 machine carries a one-way read-only input
  tape *on which the instance header (including n and s) lives*". The verified source
  (`literature_check.md` L115–126; BRIEF §3) establishes only that the input tape is
  one-way read-only and that the input is delimited (so its length is known). No `n`/`s`
  header is attributed to CHMY; that encoding is Paper 1's `instConfig` / Paper 2's
  `simConfig` strengthening. Fix: delete "(including n and s)" or attribute it to Paper 1.

### §IV OTM2 and the simulation repair (L106–114) — BREAKS (the worst error)

- L108 B4 / `strictOTM2_ctrl_changes` (M1B L132) / `OTM_ctrl_absorb` ✓; `strictOTM2` has
  6 states (M1B L117–130) ✓.
- **L110 BREAKS:** "The halt set is $\{1,2\}$: controls 1 and 2 are halting **but may toggle
  between themselves**, so a machine can encode a one-bit answer in the halt control".
  Directly contradicted by `M1B.lean` L37:
  `haltAbsorb : ∀ c bit, (c = 1 ∨ c = 2) → c < states → (delta c bit).1 = c`.
  Both halt controls are **absorbing**; a run that enters 1 or 2 stays there forever.
  What the repair allows is (a) choosing *which* halt to enter from a running control `≥ 3`,
  and (b) controls `≥ 3` themselves move and carry state — exactly M1B L8–13. The manuscript
  also contradicts its own L108 ("the first control ≥ 1 reached is absorbing forever").
  Fix: "controls 1 and 2 are absorbing halts; the answer is encoded by *which* one is entered,
  and controls ≥ 3 carry the streaming state".
- L112 `enc S ph st pm = 3 + (S·ph + st)·2 + pm` (M1B L147–150) ✓; `4S+3` controls
  (M1B L254) ✓; `streamingToTiedOneTapeSim` under `4 ≤ updateTime` ✓ (M1B L575+);
  `toy_sim_realized` ✓ (M1B L632, via `toy_hU4` L625).
- L114 M1C additive / factor-2 / `mul_at_zero_iff` / `OpenPremise_M1_add` ✓
  (M1C L39/49/55/73/105/137/143); §VIII L158 honesty label ✓.

### §V Crossing sequences (L116–126) — BREAKS ("can in two")

- L118 M2 vacuity round 8 ✓; L120 `palTape`/`splice` semantics ✓ (M2B L1245–1250/L325–326).
- L122 `palindrome_bound_uncond2` and log form ✓ (M2B L1343/L1350); mechanism ✓.
- L124 witnesses ✓ (mm1 11/Q, m=1, T=5; mm2 35, m=2, T=8; 12/12 splices); `palindrome_bound_bites`
  and `palindrome_bound_met` signatures ✓. **But:** "a 2-state machine cannot do $m=7$
  palindromes in one step, **and can in two**" is unsupported. `palindrome_bound_met` is a
  `by decide` arithmetic fact `128 ≤ 432`; it does **not** assert the existence of any machine.
  Moreover Q=2 is doubly vacuous (no running control ≥3, and T=1 forces immediate acceptance
  of a splice — `REDTEAM_M2B.md` A2; audit_log round 9 9.B), so even the "cannot in one step"
  clause is true for a trivial reason. Fix: "the arithmetic bound is satisfied at T=2; no
  existence claim is made — and at Q=2 no machine satisfies the premises at all."
- L126 subsumption ✓ (`satisfier_time_lower` M2B L1588, `bound_of_satisfier_time` L1620;
  audit_log round 9 9.C). Honest label ✓.

### §VI One-pass (L128–138) / §VII slice (L140–150) — FAILS (record mismatch)

- L130 `OnePass2`, `onePass2_crossData_length_le_one` ✓ (M3 L981/L1030);
  `nodup_short_one_le` count `1+2Q` ✓ (M3 L1060–1121).
- L132/134 `onePass2_palindrome_bound` (M3 L1135), `_T` (L1188), state bound
  `Q ≥ (2^m−1)/2` ✓ (M3 L1206 `onePass2_states_lower`).
- L136 parity argument ✓ (M3 L1201–1218); "hardwiring needs `O(m·2^m)` states" is a
  heuristic from my round-13 audit, not formalized — harmless if read as such.
- L138 witnesses and `2 ≤ 23`, `4 ≤ 71` ✓ (M3 L1255/L1267).
- L142 `sRat_max_inactive` threshold and kernel values ✓ (M3 L914–924); µ interval
  `[1/b, 1/b+1/n]` is weaker than the exact `[1/b, 1/b+(b−1)/(bn)]` but implied ✓.
- L144 counting bound and `exists_hard_table` ✓ (M3 L775/L841).
- L146 `hard_table_sRat` + `hn2` caveats ✓; `counting_check_mu_half` / `_near_one`
  (`30^49 < 2^256`, `78^193 > 2^256`) ✓ (M3 L966/973).
- L148 bridge ✓ (`tableArray_size` M3 L1328, `mcsp_tableArray_iff` L1333, Paper 1
  `MCSP : Array Bool` at magnification.lean L161); `McspSpliceHard` range `p ≤ 2m` ✓
  (M3 L1395–1397); collapse checks `collapse_m1`/`collapse_m2`/`collapse4m2` and
  `cross_p2m_ne_member_x/y` exist as kernel checks (M3 doc L1386–1393) ✓.
- L150 S1–S3 honestly labeled "stated; none formalized" ✓; citation of CHMY Def. 13 /
  Lemmas 14–15 / Prop. 8 → Shannon ✓ (round-11 audit; `literature_check.md` L302–307
  of M3_report).

### §VIII chain/residuals (L152–170) — FAILS (no new break)

- L156 `OpenPremise_M1` (M1 L498) and `openPremise_M1_implies_target` (M1 L505) ✓;
  B4 label ✓. L158 M1C honesty ✓ (M1C L148).
- L160 conditional chain statement is phrased hypothetically and with the delimited-start
  proviso ✓; not claimed as a theorem.
- L162–170 residuals (i)–(vii) match the audit history ✓, except (vi) inherits the
  abstract's omission? No — L168 only says McspSpliceHard open ✓.

### §IX red-team record (L172–188) — BREAKS (two record errors)

- L176 round 8 ✓; L180 round 10 ✓; L182 round 11 ✓ (Prop. 8, Def. 13, Lemmas 14–15,
  Thms 3/16/21, Cor. 23, Shannon; all pdftotext-verified per audit_log round 12).
- L184 round 12: "64 axiom outputs all standard-or-weaker" ✓ (audit_log round 12);
  census probe cross-checks ✓.
- **L178 round 9: "a padding attack fails" — WRONG.** `audit_log.md` L604–609 records
  "NEW **padding attack** — declared `states` inflatable (mm1pad, `states := 10⁶`, same
  delta ⇒ same premises, bound ×10³⁸): quantitative content is machine-specific; label",
  i.e. the attack **landed** (CONFIRMED); it was *labeled*, not refuted. My `REDTEAM_M2B.md`
  A6 verdict is "BREAKS quantitative significance". Fix: "a padding attack **landed** on the
  bound's quantitative content (declared `states` inflatable); fixed by honest labeling —
  reachable-control refinement remains future work."
- **L186 round 13: quotes `McspSpliceHard` as range `p < 4m`** ("the quantifier $p < 4m$ includes
  the member-collapse boundary ... fixed to $p \le 2m$"). The *original* range is correctly
  described, but the sentence presents `p < 4m` in the present tense as the auditor's target;
  more importantly, the gated definition is `p ≤ 2m` (M3 L1396) and §VI L148 says so. Add "original" to
  avoid implying the shipped file still has `p < 4m`. The `p = 4m−2` collapse when `x₀ = y₀`
  is confirmed by the `collapse4m2` check (M3 L1389) ✓; the `p+1 < 4m` alternative indeed
  still fails there ✓.
- L188 "Two vacuity breaks ... both fixes re-gated" ✓ as a summary of round 8 and the
  round-13 premise break; "no constant-time machine satisfies any headline" ✓
  (`Q ≥ 4`, `Q ≥ 2^{m−1}`, `T ≥ 3m`).

### §X probes (L190–192) — FAILS

- Census values `D(3,6)=90/256`, `D(3,7)=121`, `D(4,5)=90/65536`, `D(5,4)=92/2^32` ✓
  (`count_hard_tables.exe` output; `probes/count_hard_tables.rs` L191–198).
- **L192 BREAKS:** "cross-checked against Paper 1's published counts" — unsupported and
  misleading. Paper 1's own manuscript explicitly says the published tables are for a
  *different* gate model ("ten non-degenerate binary Boolean functions, free constants, free
  NOT, and free leaves ... validates a related size notion -- the published exact counts --
  rather than the Lean basis itself", `paper1/IEEE_magnification.tex` L38/L58/L100), and
  no census value 90/121/92 appears in `magnification.lean` (grep: no matches). The M4 probe
  cross-check is internal (`D ≤ paths`, leaves = paths−1, concrete hard table), not against
  Paper 1's published counts. Fix: "cross-checked internally (`D ≤ paths`, leaves enumerated
  = paths−1) against Paper 1's gate basis; Paper 1's published counts use a different basis."
- OTM2 probe claims ✓: 44/44, mm1 accept t=5 / splice ctrl 2 at t=4, mm2 4 members t=8 /
  12-of-12 splices, crossing data injective, both one-pass, A3 divergence at config 7
  (tick 6, cell 3m), palindromes m=1..3, 16 distinct tapes, self-bug fixed — all match the
  probe output and `audit_log.md` L775–784.

### §XI–§XII and bibliography (L194–238) — FAILS (inherits abstract overclaim)

- L195 obligations list ✓ (T ≥ 3m, McspSpliceHard, Hennie regime, AND/OR/NOT probe, hK).
- **L198 BREAKS (same as abstract):** "hard tables at every $\mu = 1/b$ slice with $b\ge 2$
  and $n\ge 40$" — again drops `hn2`; false at b=8,n=40. Apply the same fix.
- L203 paper1 bibitem: 1361 lines ✓; tag v1.0.1 ✓ (BRIEF §0).
- L217 `hennie65`: Information and Control 8(6):553–578, 1965 ✓ (BRIEF §4).
- L220 `chmy21`: LIPIcs 187 art. 23 pp. 23:1–23:19, doi 10.4230/LIPIcs.STACS.2021.23;
  numbering Prop. 8 / Def. 13 / Lemmas 14–15 / Thms 3,16,21 / Cor. 23 ✓ (round-11 audit;
  primary PDF pdftotext).
- L223 `onetape22`: ToCS 68(4):868–899 (2024), doi 10.1007/s00224-022-10113-9,
  Lemma 10 + Appendix A Thm 59 numbering ✓ (`literature_check.md` L105–111). Note
  `literature_check.md` marks Paper 1's *attribution of the bound* to this source as
  WRONG (Lemma 10 actually gives `O(N·poly(t(N)))`, not `N·t(N)`); Paper 2's §III L84/L104
  correctly describes the read-only-tape gap rather than repeating the wrong bound, so no
  break here.
- L226 `shannon49`: BSTJ 28(1):59–98, 1949 ✓ (audit_log round 12 ref-resolution).
- L230 `ops21`, L235 `choprs` metadata ✓ (`literature_check.md` L130–144).

## Required text fixes (all editorial; no Lean change)

1. Abstract L55 and conclusion L198: add `n ≥ b(2b+4)` to the hard-table claim.
2. §IV L108/L110: remove "toggle between two halt controls"; halts are absorbing, running
   controls ≥3 carry state, the answer is which halt is entered.
3. §V L124: drop "and can in two"; keep the arithmetic fact only.
4. §IX L178: change "a padding attack fails" to "landed (labeled)".
5. §X L192: replace "cross-checked against Paper 1's published counts" with the internal
   probe cross-checks; note the different published gate basis.
6. §III L104(iii): remove "(including n and s)" from the CHMY input-tape description.
7. §IX L186: say "the *original* range `p < 4m`" (the shipped definition uses `p ≤ 2m`).

<!--
Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3. End of round-15 manuscript audit.
-->
