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

This round also landed the reviewer-driven fixes: a gate-sharing regression
test (formula vs DAG vs depth), the execution-relation layer tying cost
fields to actual runs, and the scoping of the fixed-`n` experiment.

## Files changed

All under `final_solution/magnification/`:

- `magnification.lean` (1022 lines) — the artifact.  This round appended
  **Section 9 (execution relations)**: `OTMConfig`/`OTM`/`tick`/`runK`,
  `HaltsIn`/`RunsIn`, `TiedOneTape`, `InOneTape101Tied`, the tied axiom
  `streaming_to_one_tape_tied`, the tied headline `oneTape_magnification_tied`
  (reusing `core_bound`/`sRat_pow_regime1/2` unchanged), and Section 9.5's
  decider-level tie `TiedDecider` + `tiedDecider_runCost`.  Also fixed the
  `TiedDecider.decides` field to read the halt control at the *full budget*
  (the earlier witness-indexed form was vacuously satisfiable by an
  always-accept machine with `lang ≡ false`), and rebuilt `run` with
  `ite` so the tie needs no `decide`/`beq` lemma dependencies.
- `mcsp_probe_sharing.rs` (684 lines, new) — the gate-sharing regression
  test: Part A formula oracle, Part B available-set DAG search, Part C the
  witness, plus the parity4 depth check.  Built by a hy4-flash subagent.
- `mcsp_probe_knuth.rs` (224 lines, rewritten) — was a buggy level-set BFS
  that conflated gate layers with gate counts (printed `10/60/1458/...`);
  now a correct size-class formula oracle validated at `n = 3` and `n = 4`.
- `mcsp_sharing_fixture.txt` (new) — frozen witness + assertions.
- `probe_results.md`, `obligations.md`, `README.md` (new) — documentation.
- `agent_reports/README.md` — index line added.

(`mcsp_probe.rs`, 182 lines, the concatenation-`R` cross-check, was already
present from the prior round.)

## Evidence

**Lean compiles clean.**  `lean magnification.lean` → exit 0, ~1.3–1.8 s,
zero errors, zero warnings, zero `sorry`.  Axiom audit (`#print axioms`):

```text
mcsp_poly_decidable        ← [propext, Quot.sound]
oneTape_magnification      ← [mcsp_streaming_under_PNP, streaming_to_one_tape,
                              propext, Classical.choice, Quot.sound]
oneTape_magnification_tied ← [mcsp_streaming_under_PNP, streaming_to_one_tape_tied,
                              propext, Classical.choice, Quot.sound]
tiedDecider_runCost        ← [propext, Classical.choice, Quot.sound]
```

The headline depends on exactly the two cited external axioms; the decider
tie is pure Lean.

**Probes pass.**  `mcsp_probe_knuth.exe` → `n=3: 8 30 114 80 24` (sum 256),
`n=4: 10 60 456 2474 10624 24184 24640 3088` (sum 65536), `BOTH
VALIDATIONS: PASS`.  `mcsp_probe_sharing.exe` → `RESULT: ALL PASS`:
formula distribution reproduced; `DAG≤4 == formula≤4` (13624) and
`DAG≤5 == formula≤5` (37808) as set equalities; witness `w = 0x377a` with a
6-gate DAG (`g1 = NOR(x2,x3)` fans out to `g2`, `g3`), `distF[w] = 7`,
`∉ formula≤6`, `∈ formula≤7`; `parity4 = 0x6996` with 3 gates / depth 2.

**Reconciliation.**  The probes count gates; the published tables count
leaves (size = gates + 1).  So `13624` (my spec's figure) and `37808` (the
probe's) are the same set-equality fact in the two labelings — cumulative
through four vs five gates.  Formula and DAG size agree through five gates
and first diverge at six, by `25008 − 24640 = 368` functions; the witness
falls in that window.  No bug in either probe.

## Limits

- The 4-input experiment is a **fixed-`n` base check** of the size machinery,
  not the asymptotic MCSP lower bound magnification needs.  The asymptotic
  content enters only through axioms A1/A2 (the published magnification
  theorems).  Pinned in `obligations.md` §1.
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

IEEE-format LaTeX paper (MiKTeX `pdflatex` available) describing the
formalization, the execution-relation fix, and the sharing regression test,
plus the ~50-word plain statement; then commit in ~200–300-line chunks and
push to `origin`; delete the generated `.exe`/`.rcgu.o` artifacts.