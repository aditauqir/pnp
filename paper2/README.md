# Paper 2 — workspace (Build 2, "Attacking the One-Tape Premise")

Copyright (C) 2026 Adi (Noor Tauqir). AGPLv3.

Paper 1 (the magnification formalization) is FROZEN in `paper1/` (git tag
`v1.0-paper1`). Everything new lives here. Read `BRIEF.md` first — it is the shared
operational brief (environment, verified import channel, exact Paper 1 signatures,
the M1 barrier analysis, the invariance attack spec, the M2 crossing-sequence spec).

## Layout

```
paper1/                  vault (frozen baseline; see PROVENANCE.md)
  magnification.lean     byte-identical to final_solution/magnification/magnification.lean
  magnification.olean    compiled olean (gitignored; rebuild: lean -o paper1\magnification.olean paper1\magnification.lean)
  vacuity_test.lean, IEEE_magnification.tex/.pdf, obligations.md, README.md,
  statement.md, mcsp_sharing_fixture.txt, PROVENANCE.md
paper2/
  BRIEF.md               shared builder brief (START HERE)
  README.md              this file
  audit_log.md           red-team audit log (Build 2 sub-agent loop)
  Smoke.lean             import-channel smoke test (exit 0, axioms verified)
  ATTACK1.lean           B3: false-extension invariance refutes A2/A2-tied
  M1.lean                streaming->OTM simulation under explicit hypotheses
  M2.lean                crossing sequences (first unconditional OTM lower bound)
  *_report.md            per-agent reports
  literature_check.md    hy4-flash literature proofread of the Paper 1 manuscript
  source_legitimacy.md   per-bibitem source check
  main.tex               Paper 2 manuscript (Milestone 4)
```

## Hard interface rule (Build 2, Step 0)

Paper 2 imports Paper 1's exact `OTM`, `RunsIn`, `sRat`, `MCSP`, `PEqualsNP` via
`import paper1.magnification` (LEAN_PATH = repo root) and may NOT weaken a single
field. Strengthenings (new defs/structures on top, e.g. a delimited `simConfig`) are
allowed; edits to `paper1/` are not.

## Anti-cheat rules

1. Zero new `axiom` / `sorry` / `opaque` / `unsafe` in `paper2/`.
2. `#print axioms` on every theorem: only `propext`, `Classical.choice`, `Quot.sound`
   (+ A1/A2 only for the final conditional corollary).
3. Open conjectures are packaged as `def OpenPremise : Prop := ...` (never `axiom`),
   with `OpenPremise -> ¬ PEqualsNP` proved cleanly and small-n falsification probes.

## Ladder

- **M1** — eliminate/replace axiom A2 (concrete single-tape simulation; barriers B1/B2/B3
  in BRIEF.md §3; the refutation lives in ATTACK1.lean).
- **M2** — first unconditional super-linear OTM lower bound via crossing sequences
  (BRIEF.md §4).
- **M3** — push crossing sequences against MCSP; pinpoint the stall.
- **M4** — small-n falsification probes + `paper2/main.tex`.

<!-- Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3 -->