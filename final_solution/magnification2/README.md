<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 deliverables -- magnification2
-->

# Paper 2 deliverables (magnification2)

Paper 2 of the hardness-magnification program for MCSP, in Lean 4.36.0
(core plus Std, no Mathlib).  No P=NP claim: the headline is a
**refutation of the simulation axiom A2** (in its tied shape, at the
`sRat 1 4` threshold: `A1A2_refute_pnp : PEqualsNP -> False`), an
**OTM2 machine repair** carrying the general bounded-state streaming
simulation, **unconditional crossing-sequence lower bounds** with
machine-checked witnesses, and **hard truth tables** on the `sRat`
slice.  Every open conjecture is a `def ... : Prop`, never an axiom.

## Contents

- `IEEE_paper.tex` / `IEEE_paper.pdf` -- the manuscript (6 pages,
  IEEEtran conference, watermark on every page via the tikz
  `\AddWatermarkBG` hook).  Build: `pdflatex IEEE_paper.tex` twice
  (MiKTeX; needs tikz, amsmath, amssymb; the preamble declares the
  eight text-mode unicode symbols this tree's utf8enc lacks).
- `statement.md` -- the ~50-word statement.
- `lean/` -- the complete proof artifact, byte-identical copies:
  - `paper1/magnification.lean` (1361 lines, vaulted Paper 1)
  - `paper2/M1.lean` (528) -- OTM-version open premise + implication
  - `paper2/M1B.lean` (654) -- OTM2, the B4 impossibility, the tied
    simulation (multiplicative budget)
  - `paper2/M1C.lean` (165) -- additive budget, hU tightness, the
    proved OTM2 open premise
  - `paper2/M2.lean` (2127) -- Paper-1-OTM crossing port (vacuous for
    m >= 1, labeled, kept as scaffold)
  - `paper2/M2B.lean` (1799) -- OTM2 port, witnesses mm1/mm2, the
    T >= 3m subsumption
  - `paper2/M3.lean` (1402) -- sRat slice, counting, one-pass regime,
    the tableArray bridge, McspSpliceHard
  - `paper2/ATTACK1.lean` (1393) -- the A2 refutation
  Build order (import chain): paper1 -> M1 -> M1B -> {M1C, M2B -> M3};
  M2 and ATTACK1 need only paper1.  With `LEAN_PATH` set to the folder
  containing `paper1/` and `paper2/`:
  `lean -o paper1\magnification.olean paper1\magnification.lean`, then
  `lean -o paper2\M1.olean paper2\M1.lean`, ..., `lean -o paper2\M3.olean
  paper2\M3.lean`.  Every file gates at exit 0 with axiom profiles in
  {propext, Classical.choice, Quot.sound} (plus Paper 1's A1/A2 only in
  the final conditional corollaries).
- `probes/` -- Rust probe sources (no executables shipped):
  - `count_hard_tables.rs` -- exhaustive hard-table census at n <= 5
    (D(3,6)=90/256, D(3,7)=121, D(4,5)=90/65536, D(5,4)=92/2^32)
  - `otm2_sim.rs` -- OTM2 semantic simulator over M2B's exact
    tick/palTape/splice/crossData semantics; 44/44 checks
  Run: `rustc -O probes\count_hard_tables.rs` (then execute the
  binary; same for `otm2_sim.rs`).
- `audit/` -- the red-team record: `audit_log.md` (rounds 0--15) and
  the five red-team reports: `REDTEAM_M2.md` (round 8), `REDTEAM_M2B.md`
  (round 9), `REDTEAM_M3.md` (round 11), `REDTEAM_M3B.md` (round 13),
  `REDTEAM_PAPER2.md` (round 15, the manuscript audit itself: seven
  editorial breaks, all verified against primary sources and fixed).

## Watermark and licence

Copyright (C) 2026 Adi (Noor Tauqir).  AGPL-3.0-only throughout: Lean
`/-! -/` headers, Rust headers, every PDF page (tikz overlay, verified
in the content stream), markdown footers.

<!-- Adi (Noor Tauqir) — AGPL-3.0-only -->
