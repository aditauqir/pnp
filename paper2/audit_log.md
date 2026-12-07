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

## Round 2 — ATTACK1 upper bound closed: unconditional A1+A2 refutation (main agent gate, 2026-12-07)

### 2.A The gap closed

`mcsp_T17 : MCSP 17 32 T17` proved (deepseek round 2, `paper2/ATTACK1.lean`
1204 → 1393 lines). The whnf blocker was removed *structurally*, not by heartbeats:
the post-29-gate state is passed as an explicit array argument `C` (`w17_peel`), so
array rewrites are about a variable; `w17_block` is the single `foldl_append + rfl`
bridge stated on named defs; the last three gates peel via `values_concat_singleton`
+ three tiny `getElem!_push_*` lemmas; `decodeRow`/`xv` stay symbolic. No
`maxHeartbeats` in the file.

### 2.B Main-agent gate (independent)

- Compile: **EXIT 0, 1452 ms** warm; 1393 lines; 0 errors; 0 sorryAx.
- Forbidden-token grep: 1 hit, comment prose (L47). `w17_wf` is a real `decide`.
- 27 `#print axioms` lines. The twelve Round-2 theorems all ⊆ standard three
  (`w17_block` → [propext, Quot.sound] only).
- **`A1A2_refute_pnp` → exactly [mcsp_streaming_under_PNP, propext,
  streaming_to_one_tape_tied, Classical.choice, Quot.sound]** (full multi-line entry
  read from my capture, not the report).
- Source-level checks: `A1A2_refute_pnp (hPnp : PEqualsNP) : False :=
  A1A2_refute_pnp_of_upper mcsp_T17 hPnp` — no `hUp` in the statement; `hUp`
  occurrences (L1141–1183) confined to the reusable `_of_upper` helpers;
  `mcsp_T17` discharges the existential with the constant `w17`
  (`refine ⟨T17_size, w17, ?_, w17_wf, ?_⟩`); `B3_pair = ⟨not_mcsp_T16, mcsp_T17⟩`.

### 2.C Red-team attacks (round 2)

- **Attack 2.1** (deepseek + main): could `mcsp_T17` be satisfied by a *wrong*
  32-gate list? No — `w17` is a closed constant, `w17_wf` is a `decide` over all 32
  gates (a forward reference would fail it), `w17.length = 32` and `T17.size = 2^17`
  are pinned, and `w17_eval` is stated about `w17` itself for arbitrary `r`.
- **Attack 2.2** (main): vacuity — is the pair trivial? Non-vacuity theorems land:
  `T17_row_one : T17[1]! = true`, `w17_row_one : evalCircuit 17 w17 (decodeRow 17 1)
  = true`, `T16_row_one : T16[1]! = true`. The table is non-constant, the circuit
  non-stuck.
- **Attack 2.3** (main): is the violation literal? `T17_eq_T16_append : T17 =
  T16 ++ Array.replicate (2^16) false` — the zero-extension is proved as a list
  equality, not just pointwise (`T16_T17_agree` remains the pointwise form feeding
  `forced_invariance_tied`).
- **Attack 2.4** (main): does the refutation chain leak? `a2_tied_fails` ranges over
  EVERY `M : StreamingAlgorithm (sRat 1 4)`; A1 supplies such an M under PEqualsNP;
  A2-tied supplies a TiedOneTape for it; `a2_tied_fails` forbids it. The only
  non-standard axioms doing work are A1 and A2-tied — exactly the intended profile.

### 2.D Honest scope (unchanged, report §6.5)

The refutation is `A1 + A2-tied ⊢ ¬PEqualsNP`: it refutes A2 **as stated** (∀ s,
undelimited `startConfig`) at `s = sRat 1 4`. It does NOT refute the headline's own
`s = sRat 1 (200·max d 1)` instantiation. The cited STACS-2021 Lemma 10 runs on a
machine with a one-way read-only input tape — precisely the input-length knowledge
`startConfig` drops — so the refutation indicts the formalization's initialization,
not the cited theorem. **B3 is now formalized end-to-end.**

### 2.E Next

M2 crossing sequences (`paper2/M2.lean`, deepseek): Hennie, *Inf. Control*
8(6):553–578, **1965**; per BRIEF §4. The M1 {1,2}-halt machine remains the open
repair for A2's realization (`OpenPremise_M1`).

## Round 3 — M2 gate: crossing-sequence machinery (main agent, 2026-12-07)

### 3.A What landed

`paper2/M2.lean` (831 lines, deepseek round 3) — the crossing-sequence machinery
for Paper 1's exact `OTM`, per BRIEF §4. Citation: Hennie, *Inf. Control*
8(6):553–578, **1965** (splice = his Thm 1; Ω(n²/log Q) = his §4).

- **Item 1** head calculus: `tick_head_cases`, `runK_head_le`/`runK_le_head`.
- **Item 2** crossings: `crossesRight/Left`, `crosses_unique` (one boundary per
  step), `crossData` + `crossData_length_le` (|sequence| ≤ time).
- **Item 3** determinacy + splice: `leftPhase`/`rightPhase` (full side determinacy),
  `staysLeft/Right`, `splice_halts_left`, `splice_excursion_right`, and
  **`splice_cross_once`** (two-phase composition glued by the matching arrival
  control — the first genuinely non-trivial splice).
- **Item 4** counting: base-B sentinel encoding (`encList`, injective),
  `nodup_lists_length_le`, `count_short_sequences`, `log2_count_short_sequences`,
  **`pigeonhole_crossing_sequences`** (`K ≤ 2·(2Q+2)^(T+1)`), kernel checks
  `pigeonhole_fires_six` (2⁶ ≤ 72) / `pigeonhole_fires_seven` (¬2⁷ ≤ 72).
- Concrete semantics: `rightMachine_crossData_three : crossData … 5 3 = [(0,1)]`
  by `decide` — the definition is computed, not assumed.

### 3.B Main-agent gate (independent)

- Compile: **EXIT 0, 1080 ms** warm; 831 lines; 0 errors; 0 sorryAx.
- Forbidden-token grep: 1 hit, doc comment (L52).
- **30 `#print axioms` lines, every one ⊆ {propext, Classical.choice, Quot.sound}
  or weaker** — my non-std3 filter returned empty; targeted grep for
  `mcsp_streaming_under_PNP|streaming_to_one_tape` in the capture → **no hits**
  (the file imports the vault for `OTM`/`runK`/`tick`/`startConfig` but chains
  ZERO Paper-1 axioms). This is M2's whole point: Paper 1's OTM supports real
  lower bounds *unconditionally*.
- Source-level statement checks: `crossData` def + `crossData_length_le` (L198/215),
  `splice_cross_once` (L463), `pigeonhole_crossing_sequences` (L732),
  `pigeonhole_fires_six … by decide` (L759), `rightMachine_crossData_three … by
  decide` (L791).

### 3.C Red-team attacks (round 3, deepseek (a)–(e) + main)

- **(a) vacuity**: no "machine M doesn't decide L" theorem exists yet, so nothing
  is vacuously true; the quantitative theorems are conditional counting lemmas with
  satisfiable hypotheses (S = [], K = 0). A zero-time machine generates length-0
  sequences → K ≤ 2(2Q+2), no contradiction, as intended.
- **(b) palindrome pigeonhole**: counting dependence verified symbolically + 2
  kernel checks; the *instantiation* is the declared gap (not assumed).
- **(c) crossData correctness**: `crossesRight/Left_shape` pin the off-by-one via
  `tick_head_le`; semantics computed on `rightMachine`.
- **(d) both-sides risk**: `leftPhase`/`rightPhase` prove side-data agreement, not
  False; the "stays on side" hypothesis is on the reference run (deliberate).
- **(e) splice_cross_once satisfiability**: the same-arrival-control hypothesis is
  exactly the first entry of the common crossing sequence; a machine where no two
  runs share it makes the hypothesis unsatisfiable → pigeonhole applies.
- **Main addition**: axiom-leakage grep (3.B) — no Paper-1 axiom in any of the 30.

### 3.D Gaps (report §5, honest)

- **Gap A — iterated splice**: `splice_cross_once` composes ONE left + ONE right
  phase. The general splice needs a phase-indexed invariant (k-th left-phase start
  of the f-run, k-th right-phase start of the g-run), a recursive phase-start
  function with fuel/Option, and "each phase decreases one reference run's
  remaining halt time". The statement "two runs with agreeing crossing sequences
  (up to first halt), both accept ⇒ spliced tape accepted" is NOT proved.
- **Gap B — palindrome family + bound**: F_m = {x 1^{2m} x̄}, centre-boundary
  distinctness (splice of u1^{2m}ū, v1^{2m}v̄ = u1^{2m}v̄, palindrome iff u=v),
  then 2^m ≤ 2(2Q+2)^(T+1) ⇒ T ≥ m/(log2(2Q+2)+1) − 1 (linear per boundary);
  the quadratic bound needs Hennie's sum over m centre boundaries + counting over
  all inputs × boundaries. Fixed-Q constant would be c = 1/(2(log2(2Q+2)+1)).
- **Gap C — init convention**: Paper 1's `startConfig` is undelimited (the B3/
  ATTACK1 finding); a v1 lower-bound *statement* must fix the input-length
  convention. Nothing in M2 needs `haltAbsorb` (convenient).

### 3.E Next

M2 round 2 (deepseek): Gap A iterated splice + Gap B palindrome instantiation →
the first concrete unconditional OTM lower bound. M1 completion (savant, parallel):
the {1,2}-halt machine realizing `TiedOneTapeSim` generally (B4 repair).

## Round 4 — M2 round-2 gate: the palindrome bound reduced to one Prop (main agent, 2026-12-07)

### 4.A What landed

`paper2/M2.lean` 831 → **1279 lines** (deepseek round 4, in place). The palindrome
bound is now **proved conditional on `SpliceProperty`**, packaged as a
`def … : Prop` (never an axiom) — the Build 2 OpenPremise pattern.

- **Gap A ingredients (all proved)**: `HaltsAt`/`AcceptsAt` + `AcceptsAt_shift`;
  the first/next-crossing theory (`crossStep_eq_nil_iff`, `crossData_eq_nil_iff`,
  `exists_first_crossing`, `crossData_shift`, `crossData_first_right/left`,
  `first_cross_right/left`, `next_cross_left`, `crossesRight_not_left`);
  shift-invariance (`runK_add_left`, `crossStep_shift`, `crosses_shift`);
  usable phase lemmas (`leftPhase_lt`, `rightPhase_lt`); the phase invariant `Link`.
- **Gap B (reduction proved)**: `crossData_ctrl_lt`/`crossData_dir_lt`, the family
  `palTape` (x 1^{2m} x̄), **`SpliceProperty`** (Gap A as a Prop), and
  **`palindrome_bound`**: SpliceProperty(2m) + every member accepted within T +
  every splice of two distinct members rejected ⇒ `2^m ≤ 2·(2·states+2)^(T+1)`;
  plus `pow_bound_log` / `palindrome_bound_log` (`T ≥ m/(log₂(2Q+2)+1) − 1`).
- **Kernel-checked distinctness at m=2,3**: `splice_pal_check`,
  `splice_pal_check_three` (the splices 01 1111 01 etc. are NOT palindromes —
  cells 0 vs 7, 1 vs 10 differ), `palTape_check` (members ARE palindromes on all
  8 cells).

### 4.B Main-agent gate (independent)

- Compile: **EXIT 0, 1198 ms** warm; 1279 lines; 0 errors; 0 sorryAx; no
  maxHeartbeats.
- Forbidden-token grep: 2 hits, both doc comments (L52, L1067).
- **56 `#print axioms` lines, every one ⊆ std3-or-weaker** (non-std3 filter empty).
- `SpliceProperty` is a `def … : Prop` (L1072), `palTape` a `def` (L1060);
  `palindrome_bound` (L1090) / `palindrome_bound_log` (L1160) take it as an
  explicit hypothesis — verified at source level.

### 4.C Red-team attacks (round 4, deepseek (a)–(d) + main)

- **(a) vacuity**: T=0 makes `hacc` unsatisfiable (initConfig ctrl = 0), so the
  theorem is vacuously true at T=0 and silent there — as intended. Q=2, T=1 bites
  (`pigeonhole_fires_seven`: ¬2⁷ ≤ 72), so `palindrome_bound` can't be
  instantiated at m=7, Q=2, T=1.
- **(b) distinctness**: kernel-checked at m=2,3 (splice cells differ; members are
  palindromes).
- **(c) circularity**: `palindrome_bound` assumes SpliceProperty + the two decision
  clauses and produces the numeric inequality; nothing in the proof mentions the
  conclusion.
- **(d) SpliceProperty triviality**: it is exactly "equal crossing sequences + both
  accepting ⇒ spliced tape accepts"; not trivially satisfiable, and jointly with
  `hrej` contradictory for m large — the content of the bound.
- **Main addition**: source-level check that SpliceProperty/palTape are defs and
  the bound theorems take SpliceProperty as hypothesis (not baked in).

### 4.D Gap status

- **Gap A (SpliceProperty itself) — OPEN, precisely diagnosed**: the phase-indexed
  induction (strong induction on tf+tg, invariant Link, one left phase of cF + one
  right phase of cG per round) is written with all ingredients proved, but stalls on
  **index bookkeeping at the re-alignment**: aligning `runK m c (k+u)` with
  `runK m (runK m c k) u`, and rewriting the tick form `tick m (runK m c k)` against
  the runK form without `rw [runK_succ]` firing inside nested runK arguments.
  Removed rather than sorry'd.
- **Quadratic sum** (Hennie's Σ over m centre boundaries): not attempted.
- Closing Gap A upgrades the bound from conditional to **unconditional** — M2's
  "genuine unconditional lower bound". ⇒ deepseek round 3.

## Round 5 — M1 completion gate: OTM2 + the general bounded-state simulation (main agent, 2026-12-07)

### 5.A What landed

`paper2/M1B.lean` (627 lines, savant round 2, design choice (a)) — a new machine
`OTM2`, identical to Paper 1's `OTM` except `haltAbsorb` is required only on the
halt set `{1,2}` (`IsHalt c := c = 1 ∨ c = 2`). Imports `paper1.magnification`
unchanged (vault untouched). The B4 repair.

- `OTM2` + `tick`/`runK`/`RunsIn2`, `runK_ctrl_lt`, halt-absorption, run composition.
- **Strictness**: `strictOTM2_ctrl_changes` exhibits a running `3 → 4` transition —
  impossible in Paper 1's `OTM` (`OTM_ctrl_absorb` absorbs every ctrl ≥ 1). So OTM2
  is genuinely stronger: **B4 is not just a barrier — the general bounded-state tied
  simulation is impossible inside Paper 1's exact OTM.**
- Packed control `enc S ph st pm = 3 + (S*ph + st)*2 + pm` + decode lemmas +
  transition lemmas (`simDelta_enc0/_enc1_same/_enc1_delim`).
- **Doubled delimited init** `dblTape`/`simInit`: `T ++ T` interleaved as `(b,b)`
  pairs + a `(true,false)` delimiter, detectable because aligned pairs are never
  `(true,false)` — removes the B2 end-detection wall at factor-2 cost.
- Run invariant `runEven`/`runOdd`, halting run `runHalt` (2N+2 ticks),
  `ctrl_ge_before` (every pre-halt control is packed, ≥ 3).
- **`streamingToTiedOneTapeSim`**: under `hK : ∃ K, ∀ n, stateBits n ≤ K` and
  `hU : ∀ n, 4 ≤ updateTime n`, a `TiedOneTapeSim2 s` with `steps = 2N+2 ≤ 2^n ·
  updateTime n`.

### 5.B Main-agent gate (independent)

- Compile: **EXIT 0, 1101 ms** warm; 627 lines; 0 errors; 0 sorryAx.
- Imports: `paper1.magnification` only (standalone; M1.olean not required).
- Forbidden-token grep: 1 hit, comment (L617).
- **9 `#print axioms` lines, all ⊆ std3** (non-std3 filter empty);
  `streamingToTiedOneTapeSim` → [propext, Classical.choice, Quot.sound].
- Source-level: `OTM2` (L30), `IsHalt` (L39), `strictOTM2_ctrl_changes` (L131),
  `TiedOneTapeSim2` (L566), `streamingToTiedOneTapeSim` (L578).

### 5.C Red-team attacks (round 5, savant + main)

- **(vacuity)** `TiedOneTapeSim2.ties` demands a real `OTM2.RunsIn`; the prefix
  no-halt fact is *proved* (`ctrl_ge_before`), not assumed; the answer biconditional
  is discharged by `M.correct`; the halt control is forced to `M.finish`. A trivial
  constant-time streamer produces no bogus tie.
- **(step bound)** M1's toy has `updateTime = 5 ≥ 4`, `K = 1` — hU/hK hold, so the
  theorem is instantiable (non-vacuous hypotheses).
- **(haltAbsorb-analogue)** `strictOTM2` exhibits 3→4 (running controls not absorbed);
  `immOTM` (M1) shows 1,2 are.
- **Main observation (minor gap)**: `streamingToTiedOneTapeSim` is proved but not
  *compiled-applied* to a concrete streamer in a single file — the toy lives in
  `M1.lean`, M1B imports only the vault. Non-vacuity is argued (hK/hU satisfiable)
  but a compiled instantiation (restate the toy in M1B, or import M1) would close it.
  Flagged for a micro-follow-up (savant).

### 5.D Residual gap (report R2.7, honest)

- `OpenPremise_M1` over **Paper 1's exact OTM** is **not closed and cannot be** by
  B4: OTM cannot carry state in the control. Truthful statement: the OTM-version
  premise is refuted-in-spirit by B4; its **OTM2 analogue** `streamingToTiedOneTapeSim`
  is now a theorem under hU.
- The remaining honest hypothesis is `hU : ∀ n, 4 ≤ updateTime n` — NOT implied by
  A1 (which only upper-bounds updateTime). Removing it needs N+O(1) end-detection
  (a better delimiter than doubling) or the additive bound `steps ≤ 2^n·updateTime n
  + (2^n + 2)`.
- No P=NP / P≠NP claim.

## Round 6 — M1B compiled instantiation gate (main agent, 2026-12-07)

### 6.A What landed

`paper2/M1B.lean` 627 → **654 lines** (savant round 3). M1B now also
`import paper2.M1` (olean built) and **applies** `streamingToTiedOneTapeSim`
to M1's concrete toy streamer, closing the vacuity-by-construction item from
§5.C:

- `toy_hU4 : ∀ n, 4 ≤ Sim.toyStreaming.updateTime n` (updateTime = 5).
- `toy_nonconstant : Sim.toyStreaming.finish 0 ≠ Sim.toyStreaming.finish 1`
  (the toy's answer depends on the state — not a constant-answer streamer).
- `toy_sim_realized : ∃ Tz : TiedOneTapeSim2 (fun _ => 0), ∀ n Tarr,
  Tarr.size = 2 ^ n → Tz.steps (2 ^ n) Tarr ≤ 2 ^ n * updateTime n`, produced
  by `streamingToTiedOneTapeSim (fun _ => 0) Sim.toyStreaming Sim.toy_hK toy_hU4`.

### 6.B Main-agent gate (independent)

- Build `paper2/M1.olean` (exit 0), then compile: **EXIT 0, 1073 ms** warm;
  654 lines; 0 errors; 0 sorryAx.
- Imports: `paper1.magnification` + `paper2.M1` (verified).
- Forbidden-token grep: 1 hit, comment (L641).
- **12 `#print axioms` lines, all ⊆ std3**; the three new theorems each →
  `[propext, Classical.choice, Quot.sound]` (captured independently).
- Source-level: `toy_nonconstant` (L621), `toy_hU4` (L625), `toy_sim_realized`
  (L632); application site verified.

### 6.C Red-team: is the tie non-vacuous?

Paper 1's `MCSP n s T` (L161–165) is the **full-truth-table** definition:
`T.size = 2^n ∧ ∃ gs, gs.length ≤ s ∧ wfCircuit ∧ ∀ r < 2^n, evalCircuit n gs
(decodeRow n r) = T[r]!`. At `s = 0` the only circuit list is `[]`, which
evaluates to `false` everywhere, so **`MCSP n 0 T` ⟺ T is the all-false table**
— non-constant in T. The tied `OTM2` must genuinely distinguish the all-false
table from every other 2^n-table: the tie is non-vacuous, and the toy is a
genuine 1-state "all-false detector" (`finish 0 = false`, `finish 1 = true`).

## Round 7 — M2 round-3 gate: the palindrome bound is UNCONDITIONAL (main agent, 2026-12-07)

### 7.A What landed

`paper2/M2.lean` 1279 → **1584 lines** (deepseek round 5, in place). **Gap A is
closed**: `SpliceProperty` is now a theorem, so the palindrome bound is
unconditional — Build 2's first concrete unconditional OTM lower bound.

- `splice_nil_case` (base: empty crossing sequence ⇒ shared left phase);
  `splice_accepts` (**the iterated splice**: structural induction on the common
  crossing sequence, each round consuming one rightward + one leftward crossing);
  **`spliceProperty_holds : ∀ (m : OTM) (bnd : Nat), SpliceProperty m bnd`**.
- Stall-break record (report R3.2): (1) induction on the sequence list (not
  tf+tg); (2) phase steps through `d+1` so `tick` never appears; (3) explicitly
  instantiated `runK_add`; (4) one-sided re-alignment chaining
  `rightPhase_preserves_le` (spliced) → left-phase agreement →
  `rightPhase_preserves_le` (f-run).
- **Unconditional bound**: `palindrome_bound_uncond` (`2^m ≤ 2·(2Q+2)^(T+1)`)
  and `palindrome_time_lower` (`T ≥ m/(log₂(2Q+2)+1) − 1`), both discharging
  the splice premise via `spliceProperty_holds`.
- **Gap C resolved**: `initConfig (f : Nat → Bool)` with
  `startConfig_eq_initConfig : OTM.startConfig T = initConfig (fun i => T[i]!)
  := rfl` — the bound lives on infinite tapes; `palTape m x` is the explicit
  `x 1^{2m} x̄` tape (false beyond 4m).
- Kernel red-team checks: `palindrome_bound_bites` (¬2⁷ ≤ 2·6², 128 > 72),
  `palindrome_bound_met` (2⁷ ≤ 2·6³), `palindrome_bound_small` (2³ ≤ 2·6¹ —
  the honest correction that m=3 does NOT bite; first biting 2-state instance
  is m=7, T=1), `splice_pal_check(_three)`, `palTape_check`.

### 7.B Main-agent gate (independent)

- Compile: **EXIT 0, 1569 ms** warm; 1584 lines; 0 errors; 0 sorryAx; no
  maxHeartbeats.
- Forbidden-token grep: 2 hits, both doc comments (L52, L1315).
- **65 `#print axioms` lines, every one ⊆ std3-or-weaker** (non-std3 filter
  empty); targeted grep for `mcsp_streaming_under_PNP|streaming_to_one_tape`
  in the capture → **zero hits** (no Paper-1 axiom leakage).
- Headline axioms verbatim: `splice_accepts`, `spliceProperty_holds`,
  `palindrome_bound_uncond`, `palindrome_time_lower` all →
  `[propext, Classical.choice, Quot.sound]`; `splice_nil_case` →
  `[propext, Quot.sound]`; `link_init` → `[propext]`; the three arithmetic
  checks depend on no axioms.
- Source-level: `spliceProperty_holds` (L1327), `palindrome_bound_uncond`
  (L1430), `palindrome_time_lower` (L1440), `palindrome_bound_bites` (L1450),
  `initConfig` (L65) + `startConfig_eq_initConfig` (L67), `palTape` (L1308),
  `SpliceProperty` (L1320).

### 7.C Red-team attacks (round 7, deepseek R3.4 + main)

- **(a) premise discharged**: `palindrome_time_lower` = `palindrome_bound_log
  mm m T (spliceProperty_holds mm (2*m)) hacc hrej` — nothing assumes the
  splice any more.
- **(b) does it bite**: m=7, Q=2, T=1: 128 > 72 ⇒ no 2-state machine decides
  F_7 within one step; T=2 is consistent (432 ≥ 128). m=3 does NOT bite
  (8 ≤ 12 even at T=0) — honest correction, kernel-checked.
- **(c) vacuity**: T=0 makes `hacc` unsatisfiable (initConfig ctrl = 0, and
  `haltAbsorb` pins ctrl = 0 while running) — vacuous only where nothing can
  decide the family. `SpliceProperty` asserts *reaching* ctrl 1 on the spliced
  tape and is proved for every machine/boundary.
- **(d) circularity**: `splice_accepts` is an induction on the crossing
  sequence using only the unconditional phase/crossing lemmas (all std3).
- **(e) main addition — MCSP non-vacuity** (ties to §6.C): the toy tie is
  non-vacuous because `MCSP n 0 T` is the all-false table (full-truth-table
  def), so the tied machine must discriminate inputs.

### 7.D Honest scope + remaining gap

- **Proved**: for the family F_m = {x 1^{2m} x̄} (input length N = 4m), any
  Q-state machine accepting every member within T and rejecting every
  cross-splice x 1^{2m} ȳ (x ≠ y) satisfies **T ≥ m/(log₂(2Q+2)+1) − 1** —
  a genuine unconditional (linear per-boundary) lower bound on Paper 1's exact
  OTM, zero Paper-1 axioms.
- **Remaining (report R3.5)**: the quadratic sum — Hennie's Ω(n²/log Q)
  (Ω(n²) for fixed Q) needs (i) cross-boundary counting (2^m inputs × m centre
  boundaries of pairwise-distinct sequences vs. short-sequence counting) and
  (ii) "time = Σ boundary crossing-sequence lengths". The splice is now
  available at EVERY boundary, so this is a counting/summation development.
- No P=NP claim yet (M2 is the lower-bound machinery; the Paper 1 chain still
  needs the MCSP push, M3).

## Round 8 — M2 red-team: the vacuity attack SUCCEEDS (hy4-flash audit + main-agent primary-source verification, 2026-12-07)

- **Auditor**: hy4-flash (fresh red-team session; signatures + `#print axioms` only)
  → `paper2/REDTEAM_M2.md`. Six attacks on `palindrome_bound_uncond` /
  `palindrome_time_lower` (the round-7 unconditional bound).
- **Attack 8.A (vacuity of hacc ∧ hrej) — BREAKS (decisive).** Claim: the premises
  are jointly UNSATISFIABLE for every Paper-1 `OTM` and every m ≥ 1, so the bound
  is true but vacuous in the nontrivial regime. hy4 brute force: 2916 two-rule
  machines, 0 satisfiers at m=1,2,3; only m=0 is satisfiable (hrej vacuous,
  bound the tautology 1 ≤ …).
- **Main-agent primary-source verification** (auditor reports are audited too):
  - `haltAbsorb` is a FIELD of Paper 1's `OTM` structure (magnification.lean
    L339: `∀ c bit, 1 ≤ c → c < states → (delta c bit).1 = c`) — not a property
    of a special machine. Every OTM has it ⇒ ctrl is pinned to 0 during any run
    (`tick_ctrl_absorb`, `runK_ctrl_halt_eq`) ⇒ for `AcceptsAt` the FIRST
    ctrl ≠ 0 output must be exactly 1.
  - Exhaustive case analysis on (delta 0 false, delta 0 true) ∈ {0,1,≥2}²
    (independent of hy4; covers writes/moves):
    - some output ≥ 2: member x=0 (resp. x=2^m−1) reads cell 0 at step 1 →
      absorbed at ctrl ≥ 2 ≠ 1 → hacc fails;
    - both = 1: accept at step 1 from ANY tape → every splice accepts → hrej fails;
    - (1,0) accept-on-0: hacc forces delta 0 true to be *productive* on 1 (else
      member x=1^m never accepts — loops on cell 0). Productive = move right
      toward the 1-block, or write a readable 0. EVERY splice x 1^{2m} ȳ shares
      cell 0 + the entire 1-block + false-beyond-4m with its member ⇒ the same
      productive walk accepts it ⇒ hrej fails;
    - (0,1) accept-on-1: symmetric (splice x[0]=1 accepts at step 1; x[0]=0
      walks right into the 1-block).
  - Root cause = barrier **B4** (M1 round 1): absorbing halts ⇒ no running state
    in ctrl ≥ 1 ⇒ delta 0's two outputs decide everything ⇒ the uniform 1-block
    + false-beyond structure makes the accept trigger forceable from every
    splice. **The premises are unsatisfiable, not the proofs**: M2's only
    `haltAbsorb` use is the `rightMachine` sanity check (M2.lean L1486–1492);
    the splice/crossing/counting core is machine-generic.
- **Attacks 8.B–8.F**: (B) cheap machine — subsumed by A. (C) counting alphabet
  — CONFIRMED minor: crossData entries are (arrival ctrl < Q, direction < 2) ⇒
  ≤ 2Q per position; the bound's 2(2Q+2)^{T+1} is valid but ~9× looser at Q=2
  (sharpening optional, noted for M2B). (D) hidden weakenings — CONFIRMED sound:
  `AcceptsAt` really is first-halt-accept; `states` is the true bound; hrej
  geometry is x 1^{2m} ȳ; reject-all fails hacc, accept-all fails hrej.
  (E) arithmetic — CONFIRMED: m=3 does not bite (8 ≤ 12 even at T=0); m=4,5,6
  at T=1 give 16/32/64 ≤ 72; first bite m=7, T=1 (128 > 72) — but vacuous per A.
  (F) misc: T=0 escape (vacuous per A); stale header comment L44–50 still calls
  the iterated splice an unclaimed gap despite §8 → fix dispatched to deepseek.
- **Verdict**: M2 rounds 1–3 theorems: TRUE, std3 axioms, **VACUOUS for m ≥ 1
  in Paper 1's OTM** (premises jointly unsatisfiable). Not hidden — labeled
  here, in `REDTEAM_M2.md`, and (via the round-6 addendum) in M2_report round 4.
- **Repair dispatched (parallel, 2 lanes)**:
  - **deepseek (M2.lean, round 4)**: completes the quadratic sum WITH honest
    vacuity labeling + fixes the stale header. Machine-generic ⇒ portable.
  - **savant (M2B.lean, new lane)**: the OTM2 port — `AcceptsAt2` = first halt
    is ctrl 1; OTM2's `haltAbsorb` covers only {1,2}; ctrl ≥ 3 is non-absorbing
    and carries state ⇒ the acceptance decision is DEFERRED ⇒ the premises
    become satisfiable — plus the **non-vacuity witness**: an explicit 11-control
    OTM2 machine for m=1 (accepts {0110, 1111}, rejects {0111, 1110}, T=5) with
    kernel-checked `mm1_hacc` / `mm1_hrej` / `m2_premises_nonvacuous` by
    `decide` — the anti-vacuity certificate. Stretch: per-m witness (ctrl
    remembers x ∈ {0,1}^m; states2 = O(2^m·m)).
- **Status**: round 8 closes with a red-team SUCCESS against M2's regime — the
  second after round 0's B3 against Paper 1's axiom set; both logged per Build 2
  §"Sub-Agent Loop". Next gates: M2_report round 4 (deepseek) + M2B (savant)
  → audit round 9.

## Round 9 — M2B red-team: the port is sound, the SIGNIFICANCE headline breaks (hy4-flash audit + main-agent verification, 2026-12-07)

- **Auditor**: hy4-flash (continuing red-team session; signatures +
  `#print axioms` only) → `paper2/REDTEAM_M2B.md` (169 lines). Six attacks
  on the M2B port + non-vacuity witness (`mm1`, m=1, T=5, Q=11).
- **Attack 9.A (residual vacuity) — CONFIRMED**: `states ≤ 3` ⇒ only running
  ctrl is 0 ⇒ acceptance decided by `(delta 0 false).1 = 1` (cell 0 of every
  palTape; splice cell 0 = member cell 0) ⇒ A = ∅ kills hacc (x=0), 0 ∈ A
  kills hrej (splice (0,1)), 1 ∈ A kills hrej (splice (1,0)). Satisfier needs
  **states ≥ 4**. Port fidelity: tick ctrl/head/tape_eq are rfl from
  `OTM2.tick`; `haltAbsorb` appears nowhere in §§1–5/7–8 ⇒ phase machinery
  carries through unchanged.
- **Attack 9.B (disjointness) — BREAKS the headline**: witness (m=1, Q=11)
  has slack 2 ≤ 2·24⁶; the bite instance (m=7, Q=2, T=1) is DOUBLY
  unsatisfiable: Q ≤ 3 (9.A), and T=1 forces `(delta 0 false).1 = 1` ⇒
  splice (0,y) also accepts at step 1 (cell 0 shared). "Non-vacuous bound"
  → honest decomposition: premises satisfiable; bound subsumed (9.C).
- **Attack 9.C (T ≥ 3m) — CONFIRMED, gold**: pair x\* = 2^{m−1}, y = 0
  (palTape LSB-first — verified L1245–1250): member vs splice(·,·,2m) agree
  on cells 0..3m−1 (cells ≤ 2m copied; 2m+1..3m−1 both true — 1-block),
  first differ at cell 3m. `tick`: head ∈ {h−1, h+1, h} (M1B L48–51,
  verified; Nat truncation) ⇒ head at step s ≤ s ⇒ T < 3m ⇒ the accepting
  member run (tf ≤ T) never leaves [0,3m) ⇒ mirror-run induction (tick reads
  tape[head], writes head only) ⇒ splice run has ctrl 1 at tf ⇒ hrej fails.
  **Every satisfier: T ≥ 3m** ⇒ 2(2Q+2)^{T+1} ≥ 8·64^m ≥ 2^m: the crossing
  bound is SUBSUMED wherever the premises hold.
- **9.D/E (witness + acceptsAt2_iff) — fail to break**: mm1 traces verified
  (accept t=5: 3→5→7→9→1 / 4→6→8→10→1; reject t=4 via ctrl 2; delta total,
  ctrlOk < 11, haltAbsorb {1,2}); `acceptsAt2_iff` airtight given `hc`
  (holds at initConfig via statesPos); first-halt minimality genuine.
- **9.F (carry-overs + NEW)**: alphabet 2Q vs 2Q+2 loose (carry-over from
  8.C); NEW **padding attack** — declared `states` inflatable (mm1pad,
  states := 10⁶, same delta ⇒ same premises, bound ×10³⁸): quantitative
  content is machine-specific; label (reachable-control refinement = future
  lane). hrej = "never ctrl 1" (a looping machine satisfies it) —
  recognizer, not decider; label.
- **Verdict**: M2B theorems TRUE, std3, port faithful, witness honest; but
  "M2 bound non-vacuous in OTM2" overclaims if read as "bites" — correct
  reading: premises satisfiable (m=1), bound subsumed by T ≥ 3m.
- **Repair dispatched (savant, M2B round 2, BRIEF §9)**: mirror lemma +
  `runK_head_le`; `satisfier_time_lower : 3*m ≤ T`; subsumption
  `bound_of_satisfier_time`; m=2 kernel witness `mm2` (35 controls, T=8,
  encoding §9(d)); report §R5 honest decomposition + header labels.

## Round 10 — M3 round-1 gate: sRat/µ regime + CHMY counting (main agent, 2026-12-07)

- **Builder**: deepseek → `paper2/M3.lean` (985 lines) + `M3_report.md`
  (262 lines); Build 2 M3 item 2 (model-independent regime formalization).
- **Gate**: `lean paper2\M3.lean` → EXIT 0 / 1504 ms; 0 errors; 23 axiom
  outputs, unique = {propext, Classical.choice, Quot.sound}; only
  `import paper1.magnification`; forbidden tokens comment-only (L25–26).
- **Inventory**: `sRat_max_inactive` (threshold n₀(b) = b(2b+4)),
  `sRat_one_one_S` (sRat 1 1 n = 2^n), `sRat_exponent_bounds`,
  `sRat_mu_dictionary` (n ≤ b·e ∧ e·b ≤ n+b−1: the µ = 1/b slice,
  s = N^µ); kernel checks sRat 1 4 16 = 16 / 1 4 17 = 32 (the B3 pair) /
  1 2 8 = 16 / 1 4 3 = 3 (max-active) / 1 4 1 = 2. Builder caught a spec
  typo: the max-active case is n=3, not n=1 (2^{⌈1/4⌉} = 2 ≥ 1 ⇒ max
  inactive at n=1). Counting: `num_tables_le_of_all_mcsp` (≤
  2(n+s+6)^{3s+1}), `exists_hard_table`, **`hard_table_sRat`
  (UNCONDITIONAL, b ≥ 2, n ≥ n₀(b))**, `hard_table_muSlice` (conditional,
  µ < 1 fixed); kernel counting checks n=8: µ=1/2 holds, µ=3/4 fails
  (small-n artifact; asymptotically fine for every fixed µ < 1).
- **CHMY attribution — main-agent verified vs primary source**: the temp-dir
  PDF `stacs2021_23.pdf` IS the paper: Cheraghchi–Hirahara–Myrisiotis–
  Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for
  MCSP", STACS 2021, LIPIcs 187, article 23, pp. 23:1–23:19 (doi
  10.4230/LIPIcs.STACS.2021.23); journal version **Theory of Computing
  Systems 68(4):868–899 (2024)** — the builder's "ToC 2024" is slightly off
  (TCS, not Theory of Computing). NOT CHOPRS (ITCS 2020). Abstract verified:
  MMW19 implicit magnification (MCSP[2^{μ₁n}] vs time N^{1.01} ⇒ P≠NP);
  CHMY new: randomized two-sided-error 1-tape TM, MCSP[2^{μ₂n}], time
  N^{1.99}, μ₂ > μ₁; BP size o(N^{1.5}/log N) vs MKTP (Nečiporuk);
  NP∘coNP/parity BP size N^{1.5−o(1)} vs MCSP. M4 bib: add a `chmy21`
  bibitem.
- **M4 census probe ✅** (main agent): `probes/count_hard_tables.rs` —
  exact D(n,s) census of Paper 1's gate model (DFS over well-formed
  circuits, u128 gate-value matrix, little-endian decodeRow):
  D(3,6) = 90/256 (hard 166), D(3,7) = 121/256, D(4,5) = 90/65536,
  D(5,4) = 92/2^32; concrete hard tables (n=4: index 1 = 4-var minterm,
  needs ≥ 7 gates; n=3: index 6 = (x₀⊕x₁)∧¬x₂, needs ≥ 9); cross-checks
  leaves = paths−1 ✓ and D ≤ paths ✓ at every (n,s). Feeds M4 and
  cross-checks M3's counting bound (red-team attack below).
- **Status**: round 10 closes with M3 item 2 gated. In flight: M2B round 2
  (savant, §9) + M3 red-team (hy4 → `REDTEAM_M3.md`, round 11). Then M3
  items 1/3 (deepseek, post-M2B) + M4.

## Round 11 — M2B round-2 gate + M3 red-team: four citation/interpretation breaks (hy4-flash audit + main-agent verification, 2026-12-07)

- **M2B round 2 gate (main agent) — PASS**: `lean -o paper2\M2B.olean` →
  EXIT 0 / 2946 ms; 41 axiom outputs + 7 axiom-free; unique = {propext,
  Classical.choice, Quot.sound}; `satisfier_time_lower` / `bound_of_premises`
  / `mm1_time_consistent` / `mm2_time_consistent` = std3; `mm2_hacc` /
  `mm2_hrej` / `premises_nonvacuous_m2` / `mirror_agree_lt` = [propext,
  Quot.sound]; `mm2Step`/`mm2Delta` axiom-free; all six round-1 theorems
  preserved (uncond2, time_lower2, spliceProperty_holds2,
  m2_premises_nonvacuous, acceptsAt2_iff, bound2). Proof verification:
  `satisfier_time_lower` (M2B L1588–1615) implements the round-9 A3
  argument verbatim — `Nat.lt_or_ge` split; x\* = 2^{m−1} (hx, hne);
  `runK_head_le` ⇒ head < 3m for s ≤ tf; `mirror_agree_lt` +
  `splice_pal_agree_lt` ⇒ splice ctrl at tf = member ctrl = 1 ⇒ hrej
  contradiction. `mm2`: states = 35, m = 2, T = 8; `mm2Step` phase encoding
  matches BRIEF §9(d); `mm*_time_consistent` apply `satisfier_time_lower`
  to the witnesses (3·1 ≤ 5, 3·2 ≤ 8).
- **M3 red-team (hy4, continuing session) → `REDTEAM_M3.md`**: six attacks.
  - **A1 counting — fails to break**: hy4 re-derived the gate count from
    Paper 1 L79–165 (var i ≥ n ≡ const false, L111; prefixes legitimately
    counted; injection via encList∘circuitDigits∘evalCircuit_canon) and ran
    the exact census probe: 2(n+s+6)^{3s+1} at (3,6) ≈ 2⁷⁵, (3,7) ≈ 2⁸⁹,
    (4,5) ≈ 2⁶³·⁵, (5,4) ≈ 2⁵¹·⁸ — all ≫ exact D = 90/121/90/92 and ≥
    paths. No violation.
  - **A2 inequality — fails; INTERPRETATION — BREAKS**: `counting_ineq_sRat`
    proved by arithmetic lemmas (poly128, n ≤ 2^{n/4}), not decide; holds
    ∀ b ≥ 2, n ≥ 40 (true crossover: n=10 for b=2, n=7 for b ≥ 3 — 40
    loose but safe). But `hard_table_sRat` (M3 L929) has hypotheses only
    (2 ≤ b, 40 ≤ n): at n=40, b ≥ 8 the max is still ACTIVE. Main-agent
    kernel checks: `sRat 1 8 40 = 40 = log₂N` (not N^{1/8}); `sRat 1 4 12 =
    12`, `sRat 1 4 13 = 16`; `sRat 1 10 50 = 50`, `sRat 1 10 51 = 64`;
    `sRat 1 2 12 = 64` (b=2 never active). **Fix**: strengthen hypotheses
    with `b*(2*b+4) ≤ n` + package the µ-slice conclusion (sRat = 2^e via
    sRat_max_inactive + sRat_mu_dictionary).
  - **A3 vacuity — fails to break**: non-vacuous hard-table existence;
    report honestly names `McspSpliceHard` (local HSG/PRG) as the missing
    half.
  - **A4 µ-dictionary — Lean fine; report prose wrong**: `1/b + 1/n − 1/n²`
    is false for b > n (b=100, n=1: exact e/n = 1 > 0.01); the exact term
    is `(b−1)/(bn)`, i.e. e/n ≤ (n+b−1)/(bn) = 1/b + (b−1)/(bn).
  - **A5 CHMY fidelity — BREAKS the citations**: main-agent pdftotext of
    `stacs2021_23.pdf` confirms hy4: the paper has **Proposition 8** (L486,
    attributed to CHMY's ref [36]: s(n) = o(2^n/n) ⇒ random tables outside
    MCSP[s] — resolve [36] for M4's bib), **Definition 13** (L687),
    **Lemmas 14–15** (L713/L728), **Theorem 3** (L200) / **Theorem 16**
    (L759, restatement), **Theorem 21** (L899) + **Corollary 23** (used in
    the proof of Thm 16, L1021). "Prop. 7 / Lemmas 13–14 / Thm 15 / Thms
    20/23" do not exist (Thm 15 appears only as a cited [24, Thm 15.1]).
    Journal = **ToCS 68(4):868–899 (2024)**. µ₂ "close to 1" (Thm 2) / any
    (1/2, 1) (Thm 3).
  - **A6 n₀ — sufficient, not tight**: exact last active n: b=2 → none;
    b=4 → 12 (vs n₀ = 48); b=10 → 50 (vs n₀ = 240). Harmless downstream
    (ATTACK1's B3 pair b=4, n=16/17 lies past 12 ⇒ max inactive there ✓) —
    label both thresholds "sufficient".
- **Verdict**: M3 round 1 mathematically sound (std3; counting verified
  against the exact census); fixes = hypothesis strengthening (A2) + report
  prose (A4/A5/A6). **Fixes + items 1/3 dispatched to deepseek (BRIEF §10,
  phases A/B/C).**

## Round 12 — M3 round-2 gate + M1C gate + probe fix (main agent, 2026-12-07)

- **M3 round 2 gate (main agent) — PASS**: `lean -o paper2\M3.olean` →
  EXIT 0 / 1727 ms; 0 errors; 47 axiom outputs + 17 axiom-free; unique =
  {propext, Classical.choice, Quot.sound}; NON-STD3 LINES = 0; forbidden
  tokens comment-only (L25–26 header, L1352 docstring); all seven round-1
  theorems preserved. 1362 lines, report 455 lines (§R2 fixes + §R3 items).
  - **Phase A proof verification**: `hard_table_sRat` (M3 L946) now takes
    `(hb : 2≤b) (hn : 40≤n) (hn2 : b*(2*b+4)≤n)` — answers round-11 A2
    (`sRat 1 8 40 = 40` kernel check, L914); `hard_table_sRat_mu` (L954)
    packages `sRat 1 b n = 2^((n+b−1)/b)` ∧ `n ≤ b·e` ∧ `e·b ≤ n+b−1` ∧
    hard table via `sRat_max_inactive_S` + `sRat_exponent_bounds` +
    `hard_table_sRat` — the conclusion is now really the µ = 1/b slice.
    Honest kernel pair: `counting_check_mu_half` (30^49 < 2^256, decide) /
    `counting_check_mu_near_one` (78^193 > 2^256, decide — small-n artifact).
  - **Phase B proof verification**: `OnePass2 m := ∀ c b, dirCode ∈ {1, 2}`
    (L981) ⇒ head monotone (`onePass2_head_mono`) ⇒ crossing count ≤ 1
    (`onePass2_crossData_length_le_one`); injectivity of `seqOf` via
    `M2B.spliceProperty_holds2` + `hrej` (L1144–1153); `nodup_short_one_le`
    ⇒ **`onePass2_palindrome_bound : 2^m ≤ 1 + 2·states`** (L1125) —
    constant in m and T (deepseek's honest correction to BRIEF §10(b)'s
    linear-in-m suggestion). Real constraint: a 1-pass OTM2 deciding the
    palindrome premises at parameter m needs `states ≥ (2^m − 1)/2`.
    Non-vacuous: `mm1_onePass : OnePass2 M2B.mm1` (L1192),
    `mm2_onePass : OnePass2 M2B.mm2` (L1205, via `mm2Step_dir`); instance
    table mm1 (2 ≤ 23), mm2 (4 ≤ 71) + log forms + `bound_of_premises`
    combos + `mm*_satisfier : 3m ≤ T` reuse.
  - **Phase C proof verification**: `tableOf`/`tableArray` (L1322/1326),
    `tableArray_size` + `mcsp_tableArray_iff` (L1328/1333, both [propext]),
    `McspSpliceHard : Prop` (L1355, def — never an axiom) over
    `tableArray (M2B.splice (palTape m x) (palTape m y) p) n`. **Interface
    fact (main-agent verified, magnification.lean L161)**: Paper 1's `MCSP`
    takes `T : Array Bool` — BRIEF §10(c)'s "List Bool" was WRONG; the
    bridge lands on Paper 1's exact type; Hard Interface Rule intact.
    S1/S2/S3 stall analysis stated in report §R3 with explicit inequalities
    (not formalized): S1 splices of the palTape family are EASY (c·n·m ≪
    sRat) ⇒ `McspSpliceHard` fails for this family; the open step is CHMY's
    local PRG/HSG route (Def. 13, Lemmas 14–15).
- **CHMY ref [36] resolved**: `stacs2021_23.pdf` bibliography (pdftotext)
  ends with **C. E. Shannon, "The synthesis of two-terminal switching
  circuits", Bell Syst. Tech. Journal 28:59–98, 1949** — the counting
  source behind LIPIcs Proposition 8 (ECCC version: Prop. 7). deepseek's
  attribution verified.
- **M1C gate (main agent) — PASS** (savant, `paper2/M1C.lean` 165 lines +
  `M1C_report.md` 122 lines): EXIT 0 / 833 ms; 0 errors; 10 axiom outputs,
  unique std3; ZERO forbidden tokens (not even comments).
  `streamingToTiedOneTapeSim_add : steps ≤ 2^n·updateTime n + (2^n + 2)`
  under `hK` ALONE — M1B's exact construction, final arithmetic replaced by
  `two_mul_add_two_le` fed by `1 ≤ updateTime`. **`hU` site pinned +
  tightness**: M1B's last calc `2N+2 ≤ 4N ≤ N·u`; `mul_at_zero_iff` shows
  the multiplicative form needs `4 ≤ u` exactly (n=0: 4 ≤ u). Bridges:
  `streamingToTiedOneTapeSim_double` (factor-2 A2 under `3 ≤ updateTime`),
  `toy_sim_realized_add/_double` (toy needs no hU), `OpenPremise_M1_add`
  (def) + `openPremise_M1_add_holds` PROVED + `_implies_target`. Remains:
  OTM-version `OpenPremise_M1` (B4 — no OTM2→OTM simulation); multiplicative
  A2 shape needs the floor; `hK` genuine.
- **Probe `probes/otm2_sim.rs`** (main agent, M4): OTM2 simulator over
  M2B's exact tick/palTape/splice/crossData semantics + mm1Delta/mm2Step.
  44 checks, ALL PASS. Probe-self-bug found and fixed during gating: the
  A3 mirror check compared FULL tapes across configs, but cells 3m..4m−1
  differ from config 0 (never visited before tick 3m) — the A3 invariant
  is ctrl + head + cells 0..3m−1; first full divergence is exactly config
  7 (tick 6 reads cell 3m: member bit 1, splice bit 0). Verified: mm1
  accepts at 5 / splices ctrl 2 at 4; mm2 4 members accept at 8, 12/12
  splices reject ≤ 8; cs injective (4 ≥ 2^m) + 1-pass; palTape palindromes
  m=1..3; 16 distinct tapes.

## Round 13 — M3 round-2 + M1C red-team: one quantifier break, fixed (hy4 audit + main-agent verification, 2026-12-07)

- **M3 round-2 + M1C red-team (hy4, continuing session) → `REDTEAM_M3B.md`**
  (173 lines, 5 attacks). Verdicts:
  - **A1 `onePass2_palindrome_bound` — FAILS TO BREAK**: OnePass2 ⇒ head
    monotone ⇒ cs length ≤ 1; `nodup_short_one_le` counts exactly 1+2Q;
    injection via `spliceProperty_holds2`; mm1/mm2 genuinely 1-pass (delta
    tables + probe 44/44); premises non-vacuous (2≤23, 4≤71); Q ≥ 4 for any
    satisfier (round-9 A1 reconfirmed). **TIGHTNESS BREAKS (parity)**: 2^m
    even vs 1+2Q odd ⇒ equality impossible; effective bound Q ≥ 2^{m−1}.
  - **A2 phase A — FAILS TO BREAK**: all round-11 fixes in place; caveats:
    `hn2` unused in `hard_table_sRat`'s proof term (semantic: existence
    follows from counting alone; hn2 is the µ-slice reading) and `hn2 ⇒ hn`
    only for b ≥ 4 (b ∈ {2,3} need both). Main agent confirmed: the proof
    term at L949 is `exists_hard_table ... (counting_ineq_sRat b n hb hn)`.
  - **A3 bridge — FAILS TO BREAK** (tableArray lands on Paper 1's
    `Array Bool`); **`McspSpliceHard` BREAKS**: `∀ p < 4m` includes
    `p = 4m−1` where the splice IS the member `palTape m x` (cells ≥ 4m
    false in both tapes) — self-defeating when members are easy (the hacc
    side). hy4's alternative `p+1 < 4m` is ALSO insufficient: `p = 4m−2`
    collapses conditionally when `x₀ = y₀`. Main-agent kernel checks (all
    [propext], bounded-decide form): `collapse_m1`, `collapse_m2`,
    `collapse4m2` (p=4m−2 collapses for x=1,y=3), `cross4m2_cell7`
    (p=4m−2 genuine when x₀≠y₀), `cross_p2m_ne_member_x/y` (p=2m genuinely
    cross: cell 6 rev-region vs member x, cell 0 bits vs member y). No
    combined hacc∧McspSpliceHard theorem exists yet (Phase C is scaffolding
    + report S1–S3), so the break is of the def's intended MEANING, not a
    live vacuity — but M4 must not use it as a premise unfixed.
  - **A4 M1C — FAILS TO BREAK arithmetically** (two_mul_add_two_le,
    mul_at_zero_iff, add_le_double_mul all correct); significance caveat:
    `openPremise_M1_add_implies_target` is literally `h s M hK`; hK genuine;
    **M1C delivers no new step into the ¬PEqualsNP chain** — do not present
    it as closing the magnification gap or replacing A2.
  - **A5 interface — FAILS TO BREAK**: M3→M2B→M1B→paper1, M1C→M1B; all new
    predicates `def … : Prop`; only stale M3 header L10 ("no OTM2/M2B
    dependency" vs L1 import).
- **Fixes applied (main agent, 5)**: (1) `McspSpliceHard` quantifier
  `p < 4m` → **`p ≤ 2m`** (the genuine cross region: differs from member x
  on rev block, from member y on bit block; = the crossing machinery's
  `bnd = 2m`) + docstring with the collapse facts; (2) new
  **`onePass2_states_lower : 2^(m−1) ≤ mm.states`** (parity form, omega +
  `Nat.pow_succ` + `Nat.succ_eq_add_one` + `Nat.sub_add_cancel`); (3)
  `hard_table_sRat` docstring: hn2 labelled semantic; (4) M3 header fixed
  (import chain + hn2 in the instantiation note); (5) `M3_report.md` §R3.2
  quoted def + round-13 fix paragraph + §R3.1 parity bullet + **§R3.4 fix
  log** (incl. the M1C significance label).
- **Re-gate**: `lean -o paper2\M3.olean` → EXIT 0 / 1714 ms; 0 errors; 48
  axiom outputs; unique = {propext, Classical.choice, Quot.sound};
  `onePass2_states_lower` = std3; 1402 lines. First attempt failed on
  `Nat.sub_add_cancel` pattern vs `(m−1).succ` — fixed with the
  `Nat.succ_eq_add_one` bridge (documented in the proof).
- **Verdict**: M3 round 2 + M1C cleared for M4. All gated theorems survive;
  no vacuity, no false counting, no axiom leakage. Remaining open frontier
  (unchanged): `McspSpliceHard` at the sRat regime — CHMY's local PRG/HSG
  route (Def. 13, Lemmas 14–15); Prop. 8's counting source = Shannon 1949.

## Round 14 — M4: Paper 2 manuscript drafted, compiled, watermark-verified (main agent, 2026-12-07)

- **`paper2/main.tex`** (IEEEtran conference, 6 pages): Paper 1's
  `\AddWatermarkBG` tikz hook (eso-pic absent); 12 bibitems --- Paper 1's
  minus the three probe-only rows, plus `chmy21` (STACS 2021, LIPIcs 187
  art. 23, verified numbering: Prop. 8 / Def. 13 / Lemmas 14--15 / Thms
  3, 16, 21 / Cor. 23), `hennie65` (F. C. Hennie, ``One-tape, off-line
  Turing machine computations,'' Inf. Control 8(6):553--578, 1965 ---
  verified against the scanned PDF; crossing sequences = Section II of
  the paper), `shannon49` (Bell Syst. Tech. J. 28(1):59--98, 1949 ---
  CHMY Prop. 8's counting source), and the `paper1` self-citation.
  Structure: §I scope + the three milestones; §II interface rule +
  anti-cheat audit; §III the A2 refutation (B3 pair, forced invariance,
  `A1A2_refute_pnp`, three honest-scope labels: conjunction not A1
  alone; small-n end of the b=4 slice; CHMY's read-only tape resolves
  it); §IV OTM2 + B4 + the tied simulation + the additive budget; §V
  crossing sequences, witnesses, subsumption; §VI one-pass regime +
  parity; §VII sRat slice, counting, the tableArray bridge, stall
  S1--S3; §VIII the chain + residuals (i)--(vii); §IX red-team rounds
  8--13; §X probes; §XI status; §XII conclusion.
- **Compile (MiKTeX pdflatex, two passes)**: two defect classes found
  and fixed.  (1) Text-mode unicode: ↦ ↔ ⇒ ∃ ₂ ≤ ≥ ∧ not set up by this
  tree's utf8enc (→ · × ¬ are) → eight `\DeclareUnicodeCharacter`
  declarations in the preamble.  (2) Text-mode `^` (catcode 7): errors
  inside `\texttt{}` on four signature lines; bisected with minimal
  repros (`\texttt{2^m}` fails with or without T1/textcomp; `≤`-only
  spans fine) → name/formula split `\texttt{NAME}~:~$FORMULA$` on the
  four affected lines.  Final gate: exit 0 / 0 errors / 6 pages / 0
  undefined refs / 0 overfull > 15pt.
- **Watermark verification**: pdftotext drops the rotated 45° overlay
  (Paper 1 control: also 0 ``AGPL'' in the text layer).  Content-stream
  inflation (zlib): the rotation matrix `0.7071 0.7071 -0.7071 0.7071`
  occurs exactly 4× per page --- 24 hits / 6 pages (Paper 1: 16 / 4) ---
  with opacity 0.12, 33.873pt font, and text fragments beginning ``Ad'':
  the watermark is drawn on every page of both PDFs.
- **Deliverables**: `final_solution/magnification2/` assembled
  (manuscript tex+pdf, statement ~54 words, README, lean/ artifact in
  build order, probes/ sources, audit/ record); `final_solution/README.md`
  updated.
- **LANDED**: hy4 paper red-team (round 15) — see next round.

## Round 15 — Paper 2 manuscript red-team: seven editorial breaks, all fixed (hy4 audit + main-agent verification, 2026-12-07)

- **Auditor**: hy4-flash, paper-audit lane (`paper2/main.tex` only, no
  Lean, no git) → `paper2/REDTEAM_PAPER2.md` (231 lines).  Five checks:
  names/signatures, numbers, no-overclaim, citations, §IX/§X record.
- **Verdict**: every theorem name and number matches the sources; seven
  BREAKs, **all editorial** (the gated Lean artifacts are untouched):
  1. **Abstract + conclusion — missing `hn2`.**  Hard-table claim stated
     at $s = 2^{\lceil n/b\rceil}$ for $b\ge 2$, $n\ge 40$, but
     `hard_table_sRat` requires `hn2 : b(2b+4) ≤ n`; kernel check
     `sRat_check_8_40 : sRat 1 8 40 = 40` ≠ $2^5$ (M3 L917, L956–959).
     Fixed: claim restated at $s = \texttt{sRat}\,1\,b\,n$, with the
     $\mu$-identification on the max-inactive range $n \ge b(2b+4)$.
  2. **§IV — "halts may toggle between themselves" (false).**  M1B L37:
     `haltAbsorb` on {1,2} makes both absorbing; L108 self-contradicted.
     Fixed: absorbing halts, controls ≥ 3 carry the state, the answer is
     *which* halt is entered; L108 "toggling" → "entering one of two".
  3. **§V — "and can in two" (unsupported).**  `palindrome_bound_met`
     is `by decide` arithmetic; $Q \le 3$ vacuous (9.A), $T=1$ doubly
     unsatisfiable (9.B).  Fixed: slack-not-witness phrasing with the
     shared-cell-0 mechanism.
  4. **§IX round 9 — "a padding attack fails" (flipped).**  Audit 9.F:
     mm1pad, `states := 10^6`, same delta, bound ~$10^{38}$ — the attack
     **landed**, labeled.  Fixed: "lands" + labeled residuals + the
     recognizer caveat ($h_{\mathrm{rej}}$ admits looping machines).
  5. **§X — "cross-checked against Paper 1's published counts".**
     Paper 1 tex L58/L100: published tables use a different gate basis
     (free leaves, free NOT); census values absent from
     `magnification.lean` (grep: 0).  Fixed: internal cross-checks
     ($D \le$ analytic path bound, leaves $=$ paths $- 1$) + basis note.
  6. **§III label (iii) — "(including $n$ and $s$)" (unattributed).**
     `literature_check.md` L115–126 verifies only the one-way read-only
     input tape + two-way work tape; no header is attributed to CHMY.
     Fixed: header claim dropped.
  7. **§IX round 13 — `p < 4m` in the present tense.**  The shipped def
     is `p ≤ 2m` (M3 L1395–1397).  Fixed: "the *original* quantifier".
- **Terminology**: "two vacuity breaks" → "two breaks — one vacuity,
  one premise" (abstract, §I, §IX score); round 13's was a premise
  break, not a vacuity break.
- **Verification protocol**: every finding re-checked against primary
  sources (M3.lean, M1B.lean, audit_log 9.A/9.B/9.F, REDTEAM_M2B.md,
  paper1/IEEE_magnification.tex L38/58/100, literature_check.md
  L110–126) **before** applying; 11 edits total.
- **Re-gate**: pdflatex ×2 — one new defect, the same catcode-7 trap as
  round 14: text-mode `^` in `\texttt{states := 10^6}` →
  `\texttt{states} := $10^6$`.  Final: exit 0 / 0 errors / 6 pages /
  0 undefined refs / 0 overfull > 15pt / watermark rotation matrix
  24 = 4×/page.  Stale-claim sweep: all six wrong phrases at 0.
- **Artifact verification (round-14 close-out, same session)**:
  standalone rebuild of `final_solution/magnification2/lean/` in a
  scratch dir: **8/8 exit 0**; 219 `#print axioms` outputs, unique
  tokens {propext, Classical.choice, Quot.sound} — except ATTACK1's
  two refutation theorems carrying Paper 1's A1 ×2 + A2-tied ×2
  (A2-untied ×0); 17/17 deliverable copies SHA256-identical to source.

<!-- Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3 -->