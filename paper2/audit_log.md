# Paper 2 Audit Log (red-team loop, Build 2)

Copyright (C) 2026 Adi (Noor Tauqir). AGPLv3.

Every milestone: `lower-bound-builder` compiles -> `red-team-auditor` gets ONLY the
theorem signatures + `#print axioms` output and tries to prove a premise `False` (vacuity)
or satisfy the bound for a trivial constant-time language (overly weak machine). No
advance until the auditor fails to break it and the audit is logged here.

## Round 0 — vault + import channel + barrier derivation (main agent, 2026-12-06)

- **Vault**: `paper1/` copies byte-identical to `final_solution/magnification/`
  (SHA256 magnification.lean `820A9E64...13732F59107FBC13`, vacuity_test.lean
  `70E17222...3CF9491F4E`); git tag `v1.0-paper1`.
- **Import channel**: `paper2\Smoke.lean` — `import paper1.magnification`, exit 0;
  `#print axioms oneTape_magnification_tied` = `[mcsp_streaming_under_PNP, propext,
  streaming_to_one_tape_tied, Classical.choice, Quot.sound]` (exactly Paper 1's
  profile — no leakage, no loss through the import).
- **Audit attack 0.1 (self)**: does the import weaken anything? No — Smoke restates the
  headline verbatim and re-derives it from the imported axiom; axioms identical.
- **Audit attack 0.2 (self, NEW — the B3 discovery)**: tried to break the plan by
  asking whether `TiedOneTape` can be vacuously inhabited. Found the false-extension
  invariance: `startConfig T = startConfig (T ++ false^k)` pointwise (out-of-bounds
  `get!` = false), so any tied structure forces `MCSP n (s n) T ↔ MCSP m (s m) T̂`.
  Concrete violation at `sRat 1 4`: n=16 (s=16), m=17 (s'=32), f = OR(x0..x14):
  `¬ MCSP 16 16 T` (minsize 29 via deps <= B+1) and `MCSP 17 32 T̂` (explicit 32-gate
  witness). => A2-tied refutable => `A1 + A2 ⊢ ¬ PEqualsNP`. Diagnosis: Paper 1's
  `startConfig` tie lost the input length N that the real ToCS Lemma 10 machine has.
  **This is a red-team SUCCESS against Paper 1's axiom set** — logged here per Build 2
  §"Sub-Agent Loop"; the fix is the Paper 2 M1 strengthening (delimited init).
- **Status**: vault frozen; ATTACK1.lean (deepseek) formalizes 0.2; M1.lean (savant)
  builds the hypothesized simulation; M2.lean crossing sequences.

## Round 1 — literature audit + M1/ATTACK1 gates (main agent, 2026-12-07)

### 1.A Literature/source audit (hy4-flash dual brief; main-agent primary-source re-verification)

- Reports: `paper2/literature_check.md` (283 lines) + `paper2/source_legitimacy.md`
  (191 lines). Scope: 11 bibitems + 17 in-text claims vs the frozen `paper1/` manuscript.
- Verdicts: CONFIRMED 6+13; WRONG 2 (`onetape22`, `seidler23`); MINOR 1; SUSPECT 1
  (`saarinen`, deleted); REAL-UNRESOLVED 1 (`pich`); plus 2 internal errors in the audit
  route itself ("every b ≥ 4", Hennie "1967").
- **Primary-source re-verification (main agent, downloaded PDFs + pdftotext):**
  - STACS 2021 (Dagstuhl, LIPIcs 187, 793673 bytes) → **Lemma 10 verbatim**: "Any
    one-pass streaming algorithm with t(N) update time, on inputs of length N, can be
    simulated by a one-tape Turing machine **with a one-way read-only input tape**
    running in time O(N·poly(t(N)))" (txt L569). ⇒ the A2 correction is CONFIRMED, and
    the read-only input tape is exactly the input-length knowledge `startConfig` drops —
    the literature route and the B2/B3 startConfig route independently identify the same
    gap (corroborates M1's `simConfig` fix).
  - Hennie crossing sequences = **1965** (*Inf. Control* 8(6):553–578), via the STACS
    paper's own reference [17] (DBLP bot-walled). The audit's "1967" was wrong.
  - Rutgers SLP.pdf (Seidler, 294701 bytes): "MINIMAL CIRCUITS FOR BOOLEAN FUNCTIONS OF
    FEW VARIABLES"; table row `… 10624 24184 24784 2944 65536` (txt L631) ⇒ n=4 row ends
    `24784 2944`, NOT Knuth's `25008/2720`. Audit CONFIRMED.
  - Oxford RS2024.pdf (Pich, 230620 bytes): "RESEARCH STATEMENT, JAN PICH, November 2024"
    ⇒ entry replaced (the cited "2026 Feasible complexity theory" does not exist).
  - msoeken.github.io/papers/2017_ismvl.pdf (208854 bytes): authors are **Haaswijk,
    Testa, Soeken, De Micheli** (EPFL) — the audit's "N. Msoeken and R. Wille" was WRONG;
    content claim CONFIRMED: Table I "combinational complexity of all 4-input functions
    using 2-input operators [Knuth]" contains `25008`/`2720` (txt L58–59).
- Corrections applied (vault patch v1.0.1): tex §2 probe claim (n=4 through five gates),
  §5 A2 attribution (Lemma 10 + read-only tape + Thm 59 folding), §7 "every b ≥ 4" →
  "this threshold b", bibitems (`seidler23` corrected, `saarinen` deleted, `haaswijk17`
  added, `pich`/`knuth4a` fixed); `obligations.md` A2 paragraph + new §7 audit section;
  `statement.md` overstatement. PDF rebuilt (2 passes, exit 0, 4 pages, no undefined
  citations; pdftotext spot-checks hit every correction). **Lean byte-identical**
  (hashes in `paper1/PROVENANCE.md`).

### 1.B M1 gate (savant-1.4#high → `paper2/M1.lean`, 528 lines)

- Main-agent compile: **EXIT 0, 893 ms** (warm). Forbidden-token grep: 3 hits, all
  comment prose. 13 `#print axioms` lines, every one ⊆ {propext, Classical.choice,
  Quot.sound}; `openPremise_M1_implies_target` → [propext] only. Clean `def OpenPremise`
  packaging, no axiom.
- **New barrier B4 (savant's discovery, main-agent verified):** `OTM.haltAbsorb` absorbs
  EVERY control ≥ 1, so along any run ctrl = 0 until the first halt; `delta` then has two
  active rules and the running machine is a two-rule scanner (`run_determined_by_ctrl0`).
  The streaming state cannot live in the control; the general bounded-state simulation
  needs a Paper 2 machine with halt set {1,2}.
- Landed: `simConfig` (delimited init — the B2 fix) + layout lemmas, `TiedOneTapeSim`
  (next to `TiedOneTape`, same `RunsIn` tie), B1 barrier theorem, B3
  `startConfig_append_false`, a concrete bounded-state toy streaming algorithm
  (`toy_hK`/`toy_hU`, proved correct), a genuine `TiedOneTapeSim` witness for
  stateBits ≡ 0 (`simulate_of_stateBits_zero`), and the step-bound arithmetic
  `2^n + (n+1) ≤ 2^n·u` under `hU : 2 ≤ updateTime` (documented: `updateTime = 1` is
  admissible, so `hU` is a real hypothesis).
- Gap (stated precisely): general bounded-state sim ⇒ the {1,2}-halt Paper 2 machine.

### 1.C ATTACK1 gate (deepseek-v4.1#flash → `paper2/ATTACK1.lean`, 1204 lines)

- Main-agent compile: **EXIT 0, 1375 ms**. Forbidden-token grep: 1 hit, comment prose.
  12 `#print axioms` lines ⊆ standard three, EXCEPT `A1A2_refute_pnp_of_upper` →
  [mcsp_streaming_under_PNP, streaming_to_one_tape_tied, propext, Classical.choice,
  Quot.sound] — exactly the allowed A1 + A2-tied profile for the conditional corollary.
- **Unconditional theorem landed**: `not_mcsp_T16 : ¬ MCSP 16 16 T16` — no hypotheses,
  standard axioms only. The first unconditional MCSP lower bound in the gate model
  (dependence rows force ≥ 15 variable gates; ≤ 16 gates ⇒ projection or one binary
  gate; each shape killed by an explicit row). Honest note: the tight bound is 29; 16
  suffices for the refutation.
- B3 machinery complete: `startConfig_append_replicate`, `runsIn_b_unique` (first-halt
  uniqueness — no haltAbsorb needed), `forced_invariance_tied`/`oneTape`, `T16_T17_agree`,
  `sRat 1 4 16 = 16` / `sRat 1 4 17 = 32` (kernel `decide`, zero axioms), the 32-gate
  witness `w17` + chain invariants `vGates_fold`/`orChain_fold`.
- **Single gap**: `mcsp_T17 : MCSP 17 32 T17` (the upper half). Blocker: `whnf` timeout
  on the fold identity `(vGates 15 ++ orChain 14).foldl … #[]` vs the let-bound V. The
  refutation `A1A2_refute_pnp_of_upper` is staged on the explicit finite hypothesis
  `hUp : MCSP 17 32 T17` — honest, no sorry. Closing hUp makes the refutation
  unconditional ⇒ deepseek second pass (next).

### 1.D Red-team attacks (round 1)

- **Attack 1.1** (ATTACK1, self + main): does `forced_invariance` prove both sides
  trivially? No — it is an iff proved from the tie + run uniqueness, never mentions
  T16/T17; the contradiction comes only from the explicit pair. And the refutation path
  never uses the step-bound hypothesis: even an unbounded-step `TiedOneTape` at
  `sRat 1 4` is impossible — the obstruction is the configuration (B3), not the budget.
- **Attack 1.2** (M1, self): can `TiedOneTapeSim` be vacuously inhabited? A genuine
  witness exists for stateBits ≡ 0 (`simulate_of_stateBits_zero`), so the structure is
  inhabited — but the barrier theorem shows the general case needs the {1,2}-halt
  machine; the `OpenPremise` packaging is a `def`, never an axiom.
- **Attack 1.3** (main): vacuity of `not_mcsp_T16` — could a trivial constant-time
  circuit satisfy `MCSP 16 16 T16`? T16 = the OR(x0..x14) table; rows 0 vs 2^i force
  every variable i < 15 to appear as a `.var` gate; the four gate shapes each have an
  explicit killing row (0, 1, 32768, 2^c fresh). No vacuous branch.
- **Status**: both milestones through the gate. Next: deepseek closes `mcsp_T17`
  (unconditional refutation), then M2 crossing sequences (Hennie 1965).

<!-- Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3 -->