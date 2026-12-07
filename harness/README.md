<!-- Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only -->
# `harness/` — Actual Alignment oversight pipeline

A reference-free, zero-false-positive scalable-oversight harness for the Lean
artifacts in this repository. Each stage is a subcommand of
`python -m harness.actual_align`.

| Stage | Command | What it does |
| :-- | :-- | :-- |
| 1 — Gate | `gate <file.lean>` | Requires `lean <file>` to exit 0 (with timeout), bans `sorry`/`unsafe`/`opaque`/`admit` outside comments, audits `#print axioms` against `propext`, `Classical.choice`, `Quot.sound` plus the two cited magnification axioms A1/A2. |
| 2 — Firewall | `firewall <file.lean> [--anonymize] [--out f]` | Strips comments, private declarations and all theorem/lemma proof bodies; keeps signatures and public definitions. `--anonymize` alpha-renames declarations (`thm_1`, `fn_1`, `struct_1`, …). |
| 3 — Attack | `attack <file.lean> [--corpus f]` | Appends the attack corpus (`vacuity_test.lean` beside the file) to the module, runs Lean once, and classifies errors by corpus line. The corpus header's documented line map identifies the attacks; helper declarations are reported as scaffolding. Exit 1 if any attack compiles. |
| 4 — Probe | `probe` | Builds and runs `probes/otm2_sim.rs` and `probes/count_hard_tables.rs` with the installed GNU Rust toolchain; checks documented markers (44/44 checks; the four hard-table census values). Scratch binaries are removed afterwards. |

Run `bash harness/demo_end_to_end.sh` for the full pipeline.

Python 3.10+, Lean 4.36 (elan), and a Rust GNU toolchain with `C:\mingw64\bin`
on `PATH` are expected. All scratch artifacts live under `probes/bin/`
inside this repository.
