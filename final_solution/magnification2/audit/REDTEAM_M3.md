<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M3 round-1 red-team audit (CHMY/sRat regime)
-->

# Red-team audit — M3 round 1 (CHMY/sRat regime)

Read `paper2/M3.lean`, `paper2/M3_report.md`, `paper1/magnification.lean` L79–165/L681,
`probes/count_hard_tables.rs` (and ran the exe), plus the primary STACS PDF at
`%TEMP%\opencode\stacs2021_23.pdf` via pdftotext. No Lean file modified, no git command run.
Gate result (exit 0, axioms std3) accepted as given.

**Headline verdict: the Lean is sound — no counting break, no inequality break, no vacuity
of `exists_hard_table`.** Two genuine defects in the *claims around it*: (a) the
unconditional `hard_table_sRat` is the CHMY `s = N^{1/b}` slice only when the max is
inactive; for `b ≳ n/6` it degenerates to `s = n`, so the µ-dictionary interpretation is
not valid over the full stated parameter range; (b) `M3_report.md`'s CHMY citations
(Prop. 7 / Lemmas 13–14 / Theorem 15 / journal "ToC 38") do not match the primary source
(Prop. 8 / Definition 13 + Lemmas 14–15 / Theorem 16 / ToCS 68). Both are fixable in M4.

---

## Attack 1 — Counting soundness vs Paper 1's gate model and the exact census

**Verdict: fails to break.** The bound `2(n+s+6)^{3s+1}` is valid; no census point violates it.

**Reasoning.** Re-derivation from `magnification.lean` L79–165:
- `Gate.value (.var i)` L111 reads `x ⟨i,h⟩` if `i < n`, else `false`; so every `var i ≥ n`
  is semantically `var n` = false. `canonGate` maps those to `.const false`;
  `evalCircuit_canon` proves value preservation. No double-count/undercount from the
  unconstrained `var` indices — the canonical representative set is exactly
  `{const false, const true, var 0..n-1, and2/or2/not1 with refs < s}`, all covered by
  `Gate.digits`: tags `0,1,2,3,4,5` and args `< n` or `< s`, hence `< D = n+s+6`.
- `wfAt` L89–95 leaves const/var unconstrained and forces `a,b < i` for `and2/or2/not1`;
  at list position `i < gs.length ≤ s`, so `CanonGate`'s `a,b < s` is correct.
  `wfCircuitAux_get` extracts exactly this (`canonGate_canonical`, L579–606).
- `evalCircuit` L144–145 is the LAST gate; prefixes of length `k ≤ s` are themselves
  well-formed circuits computing their own last gate. `num_tables_le_of_all_mcsp`
  chooses one witness per table and injects `tables n` via
  `encList_inj ∘ circuitDigits_inj ∘ evalCircuit_canon`; distinct tables cannot share a
  canonical circuit (a circuit has a unique truth table). Prefixes are counted as
  separate circuits, which only makes the bound larger — sound.
- The theorem bounds `(tables n).length = 2^{2^n}` *under the hypothesis that every table
  is MCSP*, i.e. #circuits ≥ #tables. The report's phrase "#easy tables ≤ …" should be
  read with that hypothesis; no error.

Census cross-check (`count_hard_tables.exe`, exit 0): exact D = 90, 121, 90, 92 at the four
points. Evaluating deepseek's bound:

| (n,s) | exact D | paths | `2(n+s+6)^{3s+1}` | log2 bound |
|---|---|---|---|---|
| (3,6) | 90 | 60,770,365 | `2·15^19` | 75.2 |
| (3,7) | 121 | 5,081,142,589 | `2·16^22 = 2^89` | 89.0 |
| (4,5) | 90 | 1,467,348 | `2·15^16` | 63.5 |
| (5,4) | 92 | 47,617 | `2·15^13` | 51.8 |

Bound ≥ paths ≥ D everywhere with ≥ 12 orders of magnitude slack. Probe also printed
concrete hard tables (index 6 at n=3, index 1 at n=4,5), confirming `exists_hard_table`
by hand. Verdict: **fails to break**; only criticism is looseness, not validity.

## Attack 2 — `hard_table_sRat` applicability / crossover

**Verdict: fails to break the inequality; BREAKS the "s = N^{1/b} slice" interpretation
outside the max-inactive regime.**

**Reasoning.**
- `counting_ineq_sRat` (b ≥ 2, n ≥ 40) is proved by explicit arithmetic (`poly128`:
  `128n² ≤ 2^{n/2}`; `n ≤ 2^{n/4}`; `sRat ≤ n·2^{n/2+1}`; `D ≤ 2^{n+3}`,
  `E ≤ n·2^{n/2+3}`, `(n+3)E ≤ 2^{n-2}`), **not by `decide`** — no hidden kernel-size
  limit. Independent log-space check: b=2,n=40 gives log2(LHS) ≈ 6.3·10⁷ vs RHS exponent
  2⁴⁰ ≈ 1.1·10¹²; holds with room. No counterexample found for b=2..40, n=40..100.
- The threshold `n ≥ 40` is *sufficient, not tight*: exact last failing n (log-space)
  is **9 for b=2** (holds from n=10) and **6 for b≥3** (holds from n=7). The report's
  "n ≥ 40 for some case" is conservative but safe.
- **Real gap:** `hard_table_sRat` assumes only `b ≥ 2, n ≥ 40`; it does not assume
  `n ≥ n₀(b) = b(2b+4)`. When the max is active, `sRat 1 b n = n = log₂ N`, not
  `N^{1/b}`. Example `n = 40, b = 8`: `e = ceil(40/8) = 5`, `2^e = 32 < 40`, so
  `sRat = 40`. For every `b ≥ 8` at `n=40` the theorem gives `∃T, ¬MCSP 40 40 T` — a
  true but *polynomial-size* statement, not the CHMY exponential slice. At `b=4` (the
  M3 target) `e=10`, `2^10=1024 ≥ 40`, so that slice is fine. Fix: state the CHMY
  interpretation only under `n ≥ n₀(b)` (or the sharper threshold of Attack 6), or add
  that hypothesis to the headline.

## Attack 3 — Vacuity protocol: what M3 hands items 1/3

**Verdict: fails to break (honest, but limited significance).**

**Reasoning.** `hard_table_sRat` is unconditional and *non-vacuous* (the census exhibits
concrete hard tables at small n; counting gives existence at large n). But the hard
table is an unstructured `Array Bool`; M3 hands items 1/3 only:
(i) the exponent dictionary `s = N^{1/b + O(1/n)}` (under max-inactivity),
(ii) cardinality `∃T ∉ MCSP n s` for the slice.
It gives **no** link to any spliced table produced by a reduction. As `M3_report.md` §6
states explicitly, `McspSpliceHard` — "the specific spliced tables lie outside MCSP[s]" —
is a complexity lower bound (CHMY's local HSG/PRG), not a counting fact. So current
significance: the cardinality half of CHMY is formalized; the machine/magnification
chain is not. No overclaim in the Lean; the report is candid. Verdict: fails to break.

## Attack 4 — µ-dictionary encoding and off-by-one

**Verdict: fails to break the Lean theorem; minor imprecision in the report's informal line.**

**Reasoning.** `sRat_mu_dictionary` is `n ≤ b·e ∧ e·b ≤ n+b−1` for `e=(n+b−1)/b`, giving
`µ = e/n ∈ [1/b, 1/b + (b−1)/(b·n)] ⊆ [1/b, 1/b + 1/n]`. M4's stated interval
`[1/b, 1/b+1/n]` is correct. The report's line 45 writes `1/b + 1/n − 1/n²`; that is a
*weaker* upper bound when `b ≤ n` (since `1/(bn) ≥ 1/n²`), hence still true in the CHMY
regime (b fixed, n large) — but it is strictly **false** when `b > n` (e.g. n=2, b=100:
`µ = 1/2 > 0.26`). Since the theorem additionally requires `sRat 1 b n = 2^e`, which
fails in that max-active regime, no formal inconsistency arises; still, M4 should quote
the exact `(b−1)/(b·n)` term. Also note the hypothesis `h : sRat 1 b n = 2^e` is *unused*
in the proof (the conclusion is pure ceil-arithmetic) — harmless, but the name oversells:
the "dictionary" is about `ceil(n/b)`, not about `sRat`'s active max. The small corrections
in the file (`sRat 1 4 1 = 2`, `sRat 1 4 3 = 3`) are verified: `(1+3)/4 = 1 ⇒ max 1 2 = 2`;
`3 = max 3 2 = 3`. No off-by-one that would embarrass M4 if the interval is quoted exactly.

## Attack 5 — CHMY fidelity (primary-source extraction)

**Verdict: BREAKS the report's citation labels; content claims otherwise correct.**

**Reasoning.** pdftotext of the LIPIcs 187 art. 23 PDF (the exact source in the prompt):
- Counting step is **`▶ Proposition 8 ([36])`** (p. 23:8): `s(n)=o(2^n/n) ⇒
  Pr_{x∼{0,1}^{2^n}}[CC(x) ≤ s(n)] = o(1)`. The report says "Prop. 7" — wrong for this
  version (may be the ECCC full version's number; if so, say "ECCC TR20-103, Prop. 7"
  explicitly and don't attach it to the LIPIcs pagination). The M3.lean comment at L14–23
  correctly describes the argument; only the report citation is off.
- §2.6 "MCSP lower bounds from local HSGs" contains **`▶ Lemma 14`** (local HSG ⇒
  `MCSP[s(n)] ∉ coC`) and **`▶ Lemma 15`** (local PRG ⇒ `MCSP[s(n)] ∉ BPTIME1[t(N)]`).
  **`Definition 13`** is the "q-state time-t RTM PRG" definition — not a lemma. The
  report's "Lemmas 13–14" therefore cites one definition and misses Lemma 15.
- Theorem 2: `∃ 0 < µ < 1, MCSP[2^{µn}] ∉ BPTIME1[N^1.99]`; the text says explicitly
  "we will choose µ to be some constant **close to 1**" (p. 23:4), so µ₂ > µ₁ is
  **near 1**, not merely bounded away from it; Theorem 3 (restated as **Theorem 16**)
  gives `∀ 1/2 < µ < 1`, `MCSP[2^{µn}] ∉ BPTIME^O N^{2(µ'−o(1))}` with queries of length
  `N^{o(1)}`. The report's "Theorem 3/15" should be "Theorem 3 / Theorem 16"; the local
  PRG ingredients are **Theorem 21** (Forbes–Kelley) and **Corollary 23**, not
  "Theorems 20/23" (Theorem 20 is the ROBP-simulation lemma).
- Journal: report line 111 says "ToC 38 (2024) 868–899"; correct is **Theory of Computing
  Systems 68(4):868–899 (2024)** (user's verification). "ToC" is ambiguous (could read as
  ACM TOCT); write the full journal name in M4's bib. LIPIcs 187, article 23, pp. 23:1–23:19
  and DOI 10.4230/LIPIcs.STACS.2021.23 are correct as stated.
- CHMY vs CHOPRS distinction (report §5) is correct; keep it.

## Attack 6 — Is `n₀(b) = b(2b+4)` tight? Does it matter downstream?

**Verdict: fails to break (sufficient, not necessary); looseness is large and should be
labelled.**

**Reasoning.** `n₀(b)` is only a sufficient threshold for "max inactive"
(`2^{ceil(n/b)} ≥ n`). Exact last n where the max is ACTIVE (`2^{ceil(n/b)} < n`), by
enumeration: b=1: 0; b=2: 0 (max inactive for all n ≥ 1); b=3: 9; b=4: 12; b=5: 20;
b=6: 24; b=7: 35; b=8: 40; b=10: 50. Compare `n₀`: 6, 16, 30, 48, 70, 96, 126, 160, 240.
So the sufficient threshold is ~5× too large for b ≥ 3 and vacuous for b ≤ 2. Similarly
the counting crossover is n=10 (b=2) / n=7 (b≥3), not 40. Consequences:
- No soundness impact: `sRat_max_inactive_S` is stated with the sufficient hypothesis,
  and `hard_table_sRat` does not use it at all.
- The report's "The threshold is explicit: n₀(b)=b(2b+4)" should read "a convenient
  sufficient threshold"; the true eventual thresholds above are the exact ones.
- Downstream ATTACK1 uses b=4, n=16,17 — both above the true threshold 12, so unaffected.
- The looseness *does* feed Attack 2: users of the headline may assume `n ≥ n₀(b)` is
  needed for the counting step, when in fact counting needs only n ≥ 40; the two
  thresholds serve different purposes and should be presented separately.

## Bottom line for the main agent

Keep all four headline theorems — counting bound, `exists_hard_table`, `hard_table_sRat`,
`hard_table_muSlice` — as correct std3-axiom results; my attacks found no false premise
and no vacuity. Required corrections before M4: (1) qualify the µ-slice interpretation of
`hard_table_sRat` with max-inactivity (or restrict b relative to n); (2) quote the exact
µ interval `1/b + (b−1)/(bn)`; (3) fix the CHMY bib/citations to Prop. 8, Def. 13 +
Lemmas 14–15, Thm 3 / Thm 16, Thm 21 + Cor. 23, "Theory of Computing Systems 68(4)"
and note µ₂ near 1; (4) label `n₀(b)=b(2b+4)` and `n ≥ 40` as sufficient, not tight.
The real remaining gap is unchanged from the report: `McspSpliceHard` (the local
HSG/PRG step), which M3 does not and cannot prove by counting.

<!--
Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3. End of M3 red-team report.
-->
