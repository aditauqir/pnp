<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Hardness magnification for MCSP: Lean formalization + sharing probe

## Route

The LOWER lane of `P=NP.txt` (NUDGE 7(b)): formalize MCSP hardness
magnification in Lean — a weak one-tape `N^{1.01}` lower bound for MCSP at
size `2^{n/b}` would imply strong complexity-class separations — and
base-check the circuit/formula size machinery with Rust probes at `n = 3, 4`.
Chosen over the SAT/RH lanes because the magnification skeleton (verifier →
streaming → one-tape → `N^{1.01}`) fits Lean core + Std with no Mathlib and
reduces the external surface to two cited axioms.

## Round history

**Round 1 (committed).**  The artifact plus a gate-sharing regression test
(formula vs DAG vs depth), a first execution-relation layer (`OTMConfig`/`OTM`/
`tick`/`runK`, `HaltsIn`/`RunsIn`, `TiedOneTape`, `TiedDecider`), and the
scoping of the fixed-`n` experiment.

**Round 2 (committed).**  The DeepSeek re-check (`proof_review.md`) found
three structural flaws and a set of notes:

- **C1.**  `PEqualsNP`'s decider `D` could be *any* Boolean-valued language:
  `run := decide(MCSP)`, `steps := 0` satisfied everything vacuously.
- **C2.**  Same hole at the `PolynomialDecider` level (`TiedDecider.decides`).
- **C3.**  `StreamingAlgorithm`'s `init`/`step`/`finish` were free, so a
  streamer could buffer the whole truth table under `updateTime := 0` (the
  reviewer's satisfier), and `stateBits` was untied from the state's size.
- **N1.**  The verifier shape was decorative until `PEqualsNP` demanded
  poly cert/step bounds.  **N2.**  `obligations.md` described the probe
  circuit model, not the Lean `Gate` model.  **N3.**  The contrapositive of
  `∃ b, 4 ≤ b` is `∀ b`, not "for some `b ≥ 4`".  **S1–S6.**  Line drift,
  structure descriptions, and doc fixes.

### The C1–C3 refactor (in `magnification.lean`, 1229 lines)

- **Section 4 — the machine.**  New `OTMConfig` (control, head, tape), `OTM`
  (line 312) with a FINITE control set `states`, `delta`, per-tick `work`,
  and `ctrlOk` pinning control to `[0, states)`; `tick` (323), `runK` (333);
  two canonical starts, both `ctrl := 0`, reading only the input:
  `startConfig T` (342) and `instConfig n s T` (359) with `instSize` (350);
  `HaltsIn`/`RunsIn` (371/377).  `State := Nat` for the streamer kills the
  free-`encode` hole; `stateOk` (∀ k ≤ T.size, state < 2^stateBits) is the
  prefix bound that kills buffer-then-collapse.
- **Section 5 — `PEqualsNP`.**  `PolyTimeVerifier` (385) now carries poly
  `certBits`/`stepBits` bounds over size `2^n + s + 1`; `PEqualsNP` (409)
  demands a decider whose runtime is `RunsIn`-tied to a machine started in
  `instConfig n s T`.  `mcspVerifier` (421) discharges the verifier side with
  `certBits_poly`/`stepBits_poly` (483/502), so `mcsp_poly_decidable` (524)
  is a theorem of `PEqualsNP` alone.
- **Sections 6/10/10.5 — the ties.**  `StreamingAlgorithm` (588) with
  `workOk`/`workPos`/`stateBits`/`stateBitsOk`/`stateOk`/`correct`;
  `OneTapeAlgorithm` (617) carries `m`, with `steps` the halting time of
  `m` in `startConfig T`; `TiedOneTape` (1055) + the tied axiom
  `streaming_to_one_tape_tied` (1075) + the tied headline
  `oneTape_magnification_tied` (1089) reuse `core_bound`/`sRat_pow_regime1/2`
  unchanged; `TiedDecider` (1175) + `tiedDecider_runCost` (1201) fix C2 and
  export the `RunsIn` tie itself, with no external axiom.

### The vacuity re-test

All 13 of the reviewer's satisfiers were re-run against the refactored
interfaces (appended to a copy of `magnification.lean`; every one must FAIL
to compile, each at its intended field).  **All 13 fail:**

| attack | form | fails at |
|---|---|---|
| `pEqualsNP_true` | `time := 1` | `RunsIn` tie: `⊢ V.lang n s T` |
| `pEqualsNP_true0` | `time := 0` | halting (`0 ≠ 0`) + tie `⊢ ¬V.lang n s T` |
| `mcsp_poly_decidable_trivial` | `time := 1` | tie: `⊢ MCSP n s T` |
| `mcsp_poly_decidable_trivial0` | `time := 0` | halting + tie `⊢ ¬MCSP n s T` |
| `everything_untied_trivial` | `steps := 0` | halting + correct |
| `everything_tied_trivial` | `steps := 0` | ties-halting + tie `⊢ ¬MCSP n (s n) T` |
| `everything_tied_trivial2` | `steps := 1` | b-tie: `⊢ MCSP n (s n) T` |
| `trivialDecider` | `time := 0` | halting + decides |
| `trivialDecider2` | `time := 1` | decides: `⊢ lang n T` |
| `streaming_to_one_tape_provable` | `steps := 0` | halting + correct |
| `mcsp_streaming_under_PNP_provable` | last-bit streamer, `updateTime := 1` | **correct only** |
| `..._provable2` | `updateTime := 0`, `work := 0` | `workPos` + correct |
| `..._provable3` | buffering streamer, `updateTime := 1` | **`stateOk` + correct** |

The last-bit streamer (V7) is the load-bearing check: its `stateOk` passes
(`foldl` of last bits is in `{0,1}`), its `updateTime := 1` is legal, and
only `correct` fails — proving the ties are satisfiable and `correct` is the
door that actually carries content.  The buffer streamer (V7c) dies at
`stateOk` (`stateBits := 1` cannot hold `2^k` values) and at `correct`,
proving the state-bound tie kills buffering.  Two blemish fixes landed
along the way: `omega` does not beta-reduce substituted `fun _ => 1`
(bound proofs use `Nat.le_refl`), and `simp` does not delta-reduce the
private streamer defs (bounds use `simp [atkStream]`).

**Round 3 (this round).**  A second DeepSeek re-check against the frozen
reviewer spec found three satisfiers that SURVIVED the C1–C3 refactor — the
free-`steps` / free-`j` attacks (attacks 14/14b/15) — and the structural
circuit & formal-witness lane was built out in parallel by subagents.

### The round-3 hole fix (in `magnification.lean`, now 1361 lines)

The re-check's attacks used a TOGGLING machine (states 3, `delta 1 = 2`,
`delta _ = 1`) whose control alternates 1↔2, steering the halt bit by the
answer, with a free run-length witness `j`.  Two new OTM fields and a tightened
`RunsIn` close this:

- **`statesPos : 0 < states`** (line 332) and **`haltAbsorb : ∀ c bit, 1 ≤ c →
  c < states → (delta c bit).1 = c`** (line 339): once a run reaches a nonzero
  control it STAYS there.  The toggling machine is rejected at the OTM
  structure's own `haltAbsorb` field (a halting control cannot bounce back).
- **Prefix-pinned `RunsIn`** (line 402): `RunsIn m c k b` now requires
  `∃ j ≤ k, (∀ j' < j, (runK m c j').ctrl = 0) ∧ (runK m c j).ctrl ≠ 0 ∧ …` —
  the witness `j` is pinned to the FIRST halt.  The answer-steering `j = 2`
  choice dies at the prefix component (`j' = 1` already has control `1 ≠ 0`).

Supporting lemmas (hand-written, since `Nat.find`/`Nat.find_spec`/`Nat.find_min'`
do NOT exist in Lean 4.36 core+Std): `OTM.runK_ctrl_lt`, `OTM.tick_ctrl_absorb`,
`OTM.runK_add`, `OTM.runK_ctrl_halt_eq`, and `OTM.exists_first_halt` (via
`Nat.strongRecOn`).  `tiedDecider_runCost`'s third bullet was rewritten with the
first-halt witness.  The file grew 1229 → 1361 lines; `lean magnification.lean`
still exits 0 with the same axiom profile.

### The vacuity re-test, now 16 attacks

The three round-3 attacks were adapted to the ABSORBING `atkOTM` (the toggling
machine dies at `haltAbsorb`) and appended to `vacuity_test.lean` (now 554
lines).  Re-run against the hole-fixed interfaces, **all 16 fail** (27 error
sites, one per intended door; assembled lines 1509–1915):

| attack | form | fails at |
|---|---|---|
| **`everything_untied_trivial_freeSteps`** (V8) | `steps := if MCSP then 1 else 2` | `correct` tie: MCSP-false branch forces `MCSP` from `1 = 1` |
| **`everything_tied_trivial_freeSteps`** (V8b) | `steps := 2`, witness `j` by the answer | `RunsIn` prefix pins `j`: `⊢ 1 = 0` |
| **`pEqualsNP_true_freeJ`** (V9) | `time := 2`, `RunsIn` witness `j` by `V.lang` | prefix `⊢ 1 = 0` + tie `⊢ V.lang n s T` |

V8 is the load-bearing round-3 check: with the absorbing machine the halt
control is `1` at BOTH steps 1 and 2, so `correct` in the MCSP-false branch
must prove `MCSP` from nothing — the exact door the free-`steps` attack used.
V8b/V9 die at the prefix (the `j = 2` witness is rejected because `j' = 1`
already halts).  The 13 C1–C3 satisfiers still fail at their original fields.

### The structural circuit & formal-witness lane (parallel)

Built by subagents (Rust/Python search + SystemVerilog + iverilog/yosys +
Lean): `rtl/`, `custom_cells/`, `search/`, `witnesses/`, `tb/`, `scripts/`,
`Makefile`, `verify.ps1`.  `make verify` = 4 stages (netlist lint → iverilog
exhaustive equivalence → yosys `stat`/`synth_ice40` SB_LUT4 → Lean
`wfCircuit`/`evalCircuit` row check).  Targets at `n = 4` (16-bit tables, ten
non-degenerate binary ops + free NOT/const, canonicalized `min(t, t ^ 0xFFFF)`):

| target | min_tree | min_dag | ice40 LUT4 | Lean witness |
|---|---|---|---|---|
| `0x377a` | 7 | 6 | 1 | `MCSP 4 18 T` |
| `0x6996` (parity4) | 3 | 3 | 1 | `MCSP 4 19 T` |
| `0x29D6` (concat-hard, R = 19) | 5 | 5 | 1 | `MCSP 4 21 T` |

All three: lint PASS, iverilog 16/16 rows, `synth_ice40` → 1 SB_LUT4, Lean
`#print axioms` = `[propext]` only.  0x29D6 is the surprise: concatenation rank
19 (the maximum) yet a 5-gate circuit — rank and gate count are different
measures.  See `witnesses/lane_report.md`, `witnesses/d0x29d6_report.md`, and
`search/results.md`.

## Files changed

All under `final_solution/magnification/`:

- `magnification.lean` (1229 lines) — the artifact, Sections 0–10.5.
- `mcsp_probe_sharing.rs` (684 lines) — gate-sharing regression test.
- `mcsp_probe_knuth.rs` (224 lines) — formula-size oracle, `n = 3, 4`.
- `mcsp_sharing_fixture.txt` — frozen witness + assertions.
- `vacuity_test.lean` (373 lines, new this round) — the reviewer's 13
  satisfiers, re-run against the refactored interfaces; header documents the
  assembly command and the expected 13-failure error map.
- `IEEE_magnification.tex` / `.pdf` (new this round) — IEEE-format paper
  (MiKTeX; eso-pic missing, so the shipout watermark is reimplemented on the
  kernel's `\@begindvi`/`\@begindvibox` pair with a tikz overlay); 3 pages,
  zero errors, zero overfull boxes.
- `statement.md` (new this round) — the ~50-word plain-language statement.
- `probe_results.md`, `obligations.md`, `README.md` — documentation.
  `obligations.md` rewritten this round: N2 (probe vs Lean circuit model,
  size units in gates vs leaves), N3 (contrapositive `∀ b`), new line
  numbers, machine-model section, axiom audit, vacuity re-test table.
- `agent_reports/README.md` — index line.

**Round 3 (this round)** adds:

- `magnification.lean` 1229 → 1361 lines: `statesPos`/`haltAbsorb` on `OTM`,
  prefix-pinned `RunsIn`, first-halt machinery (`runK_ctrl_lt`,
  `tick_ctrl_absorb`, `runK_add`, `runK_ctrl_halt_eq`, `exists_first_halt` via
  `Nat.strongRecOn`), rewritten `tiedDecider_runCost` third bullet.
- `vacuity_test.lean` 373 → 554 lines: attacks 14/14b/15 (V8/V8b/V9) on the
  absorbing `atkOTM`; 68-line header with the 16-attack error map.
- Root `README.md` rewritten (status, repository map, lanes, guardrail,
  reproducibility).
- `IEEE_magnification.tex`: 13 → 16 attacks, machine-model fields, circuit-lane
  paragraph; citations verified against the web (OS18 pp. 65--76 /
  doi 10.1109/FOCS.2018.00016; MMW19 pp. 1215--1225; CHMY22 =
  Cheraghchi--Hirahara--Myrisiotis--Yoshida, ToCS 68(4) 868--899, 2024;
  CHOPRS = L. Chen et al., ``Beyond natural proofs: hardness magnification and
  locality'', JACM 69(4) art. 25; the unverifiable `das` bibitem replaced by
  Oliveira--Pich--Santhanam, Theory of Computing 17(11) 2021; `pich` → J.
  Pich).
- Circuit lane (new): `Makefile`, `verify.ps1`, `tb/`, `scripts/`,
  `custom_cells/`, `rtl/` (3 netlists), `witnesses/` (3 Lean witnesses +
  netlist copies + reports + logs), `search/` (`mcsp_search.rs`, `results.md`,
  `witness_gates.txt`, `d0x29d6/dag0x29d6.rs`).
- `obligations.md`, `statement.md`, this report: 13 → 16, line refs refreshed.

## Evidence

**Lean compiles clean.**  `lean magnification.lean` → exit 0, ~1.5 s, zero
errors, zero warnings, zero `sorry`.  Axiom audit (`#print axioms`, post-
refactor):

```text
mcsp_poly_decidable        ← [propext, Quot.sound]
oneTape_magnification      ← [mcsp_streaming_under_PNP, streaming_to_one_tape,
                              propext, Classical.choice, Quot.sound]
oneTape_magnification_tied ← [mcsp_streaming_under_PNP, streaming_to_one_tape_tied,
                              propext, Classical.choice, Quot.sound]
tiedDecider_runCost        ← [propext, Classical.choice, Quot.sound]
```

Supporting: `if_ctrl_eq`, `sRat_timeConstructible` have no axioms;
`core_bound`, `finish_le`, `verifyMCSP_true_iff`,
`mcsp_iff_exists_verify`, `mcspVerifier_certBits_poly`,
`mcspVerifier_stepBits_poly` are `[propext, Quot.sound]`; `sRat_pow_regime1/2`
add only `Classical.choice`.  The headline depends on *exactly* the two
cited external axioms; the decider tie is pure Lean.

**Vacuity re-test.**  13/13 attacks fail at their intended fields; full
error list captured (assembled file, error lines − 1229 = block lines):
V1 tie at 1299, V1a halting+tie at 1318/1319, V2 tie at 1344, V2a at
1367/1368, V3 halting+correct at 1381/1384, V4 ties at 1399/1400, V4b b-tie
at 1412, V5 halting+decides at 1428/1431, V5b decides at 1444, V6 at
1453/1456, V7 correct-only at 1485, V7b at 1506/1510, V7c stateOk+correct at
1537/1538.  The `2 ^ n` atom in some omega counterexample reports is the
`T.size = 2 ^ n` hypothesis in scope; the "No usable constraints" messages
are the atom-free false goals left after the machine's start control `0` is
substituted.

**Probes pass.**  `mcsp_probe_knuth.exe` → `n=3: 8 30 114 80 24` (sum 256),
`n=4: 10 60 456 2474 10624 24184 24640 3088` (sum 65536), `BOTH
VALIDATIONS: PASS`.  `mcsp_probe_sharing.exe` → `RESULT: ALL PASS`:
formula distribution reproduced; `DAG≤4 == formula≤4` (13624) and
`DAG≤5 == formula≤5` (37808) as set equalities; witness `w = 0x377a` with a
6-gate DAG (`g1 = NOR(x2,x3)` fans out to `g2`, `g3`), `distF[w] = 7`,
`∉ formula≤6`, `∈ formula≤7`; `parity4 = 0x6996` with 3 gates / depth 2.

**Reconciliation.**  The sharing probe reports sizes in GATES; the knuth
probe and the published Knuth–Saarinen–Seidler tables count LEAVES, with
`leaves = gates + 1`.  So `13624` (published ≤5 leaves) and `37808`
(published ≤6 leaves) are the same set-equality facts in the two labelings;
formula and DAG agree through five gates and first diverge at six, by
`25008 − 24640 = 368` functions.  No bug in either probe.

**Round-3 evidence.**  `lean magnification.lean` → exit 0, 1361 lines, same
axiom profile.  Assembled vacuity file (1915 lines) → exit 1, 189 error lines
at 27 sites landing on exactly the 16 intended declarations (assembled lines
1509--1915; map in the attack file's header).  `make verify-all` → 3 targets ×
4 stages PASS (`witnesses/logs/summary.log`):

```text
target_hex | n | basis    | min_tree | min_dag | ice40_lut4 | lean_checked
0x377a     | 4 | RTL-10op | 7        | 6       | 1          | YES
0x6996     | 4 | RTL-10op | 3        | 3       | 1          | YES
0x29d6     | 4 | RTL-10op | 5        | 5       | 1          | YES
```

## Limits

- The 4-input experiment is a **fixed-`n` base check** of the size machinery,
  not the asymptotic MCSP lower bound magnification needs.  The asymptotic
  content enters only through axioms A1/A2 (the published magnification
  theorems).  Pinned in `obligations.md` §1.
- The Lean `Gate` basis is AND/OR/NOT with counted `const`/`var` entries; the
  probes use the published ten-op/free-NOT model.  An AND/OR/NOT probe for
  the Lean basis is future work (reviewer N2).
- The DAG search dedups states and sweeps depth 5–6 lazily, so it exhibits
  one witness rather than enumerating all 368.  The ≤4/≤5 set equalities are
  exhaustive.
- The Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam locality barrier
  (ITCS 2020 / JACM 2022) means direct oracle lower-bound lifts do not reach
  the magnification frontier — which is why A1/A2 are cited rather than
  re-derived.  `obligations.md` §4.
- No `P = NP` claim and no `solved_*` folder: the route is magnification,
  honest-labeled per `P=NP.txt`.

## Next step

Round-3 push to `origin` (vacuity round, docs, circuit lane, search +
`0x29d6`); optional third DeepSeek re-check against the frozen spec (the
16-attack file is the standing record); delete the 585 MB `oss-cad.tgz` and
this round's temp files in the approved scratch dir.  Future work unchanged:
an AND/OR/NOT probe for the Lean gate basis; realizing A1/A2 by concrete
machines.