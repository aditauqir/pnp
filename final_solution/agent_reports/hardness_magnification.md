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

**Round 2 (this round).**  The DeepSeek re-check (`proof_review.md`) found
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

Push to `origin` (three commits staged locally; the machine's network was
down at commit time); fresh DeepSeek re-check against the frozen spec;
delete this round's temp files in the approved scratch dir.