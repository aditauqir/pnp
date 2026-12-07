<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Hardness magnification for MCSP — Lean formalization + probes

Lean 4 formalization of the MCSP hardness-magnification route (`P=NP.txt`,
NUDGE 7(b), the LOWER lane), plus the Rust probes that base-check its size
machinery.  **Core + Std only** — Lean 4.36.0 (see `lean-toolchain` at the
repo root), no Mathlib.

## The route in one paragraph

Hardness magnification: a *weak* lower bound on one resource (here, a
one-tape `N^{1.01}` algorithm for MCSP at size `2^{n/b}`) would imply *strong*
separations of complexity classes.  Formalized contrapositively: if
`P = NP`, then MCSP at size `sRat 1 b` has a one-tape `N^{1.01}` algorithm —
so any unconditional such lower bound forces `P ≠ NP`.  The `N^{1.01}` is
encoded by 200th powers (`time^200 ≤ C^200 · N^202`) so every exponent stays
a natural number.  The two external inputs (streaming under P=NP; the
streaming-to-one-tape simulation) are named axioms with citations; everything
else — the `sRat` arithmetic, the power manipulation, the execution tie — is
proven.

## Files

| file | lines | role |
|---|---|---|
| `magnification.lean` | 1361 | the artifact: `MCSP` predicate, verifier, `sRat` arithmetic, headline theorem, `OTM` machine model (`statesPos`/`haltAbsorb`) + prefix-pinned `RunsIn` execution ties (Sections 4, 10, 10.5) |
| `mcsp_probe.rs` | 182 | concatenation `R` model (independent cross-check + spot values) |
| `mcsp_probe_knuth.rs` | 224 | formula-size oracle; `n = 3` and `n = 4`, validated against published counts |
| `mcsp_probe_sharing.rs` | 684 | gate-sharing regression test: formula vs DAG vs depth; finds the witness |
| `mcsp_sharing_fixture.txt` | 13 | frozen witness (`0x377a`) + its six gates + assertions |
| `vacuity_test.lean` | 554 | the reviewer's satisfiers + the re-check's 3 round-3 attacks re-run against the refactored interfaces; all 16 must fail (see `obligations.md` §6) |
| `probe_results.md` | — | probe models, results, literature cross-check, limits |
| `obligations.md` | — | exact theorem statement, axioms A1/A2, machine-model description, vacuity re-test, locality barrier |
| `IEEE_magnification.tex/.pdf` | — | IEEE-format paper: the formalization, the machine model + execution ties, the vacuity re-test |
| `statement.md` | — | ~50-word plain-language statement |

## Build and run

**Lean** (from this directory; elan on `PATH`):

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
lean magnification.lean        # exit 0, ~2 s, no sorry, no warning
```

**Rust** (GNU target — the MSVC toolchain here has no linker; gcc at
`C:\mingw64\bin`):

```powershell
rustup run stable-x86_64-pc-windows-gnu rustc -O mcsp_probe_knuth.rs    -o mcsp_probe_knuth.exe
rustup run stable-x86_64-pc-windows-gnu rustc -O mcsp_probe_sharing.rs  -o mcsp_probe_sharing.exe
.\mcsp_probe_knuth.exe         # n=3 and n=4 formula distributions: BOTH VALIDATIONS: PASS
.\mcsp_probe_sharing.exe       # RESULT: ALL PASS
```

(PowerShell prints red `NativeCommandError` on any stderr even on success —
judge by exit code and output text.)

## Results at a glance

- **Lean.**  `oneTape_magnification` and `oneTape_magnification_tied` compile
  clean; axiom audit shows the headline depends on exactly the two cited
  external axioms (`mcsp_streaming_under_PNP`, `streaming_to_one_tape[_tied]`)
  plus Lean's standard `propext`/`Quot.sound`/`Classical.choice`.  The
  decider-level execution tie `tiedDecider_runCost` needs no external axiom.
- **Machine model + execution ties.**  Every cost field (`steps`, `time`,
  `updateTime`, `stateBits`) is the halting time of a concrete `OTM` started
  in a canonical start (`startConfig`/`instConfig`), tied by `RunsIn` — so
  `steps = 0`/`time = 0` is impossible (the start control is `0`) and the
  `StreamingAlgorithm` prefix state bound (`stateOk`) kills the buffer-then-
  collapse attack.  The round-3 hole fix adds `statesPos`/`haltAbsorb` (the
  halt control absorbs, killing the 1↔2 toggling machine) and a prefix-pinned
  `RunsIn` (the witness `j` is the FIRST halt), closing the re-check's
  free-`steps`/free-`j` doors.
- **Vacuity re-test.**  The reviewer's satisfiers (free `run`/`cost`,
  `steps := 0`, `time := 0`, `updateTime := 0`, last-bit/buffer streamers) plus
  the DeepSeek re-check's 3 round-3 attacks (free-`steps`/free-`j`) were re-run
  against the refactored interfaces; **all 16 fail to compile**, each at its
  intended field (see `obligations.md` §6).
- **Formula sizes** reproduced exactly: `n = 3` → `8 30 114 80 24`;
  `n = 4` → `10 60 456 2474 10624 24184 24640 3088`.
- **Sharing regression.**  `DAG≤5 == formula≤5` as sets (37808 functions);
  witness `w = 0x377a` with a 6-gate DAG (one gate fans out) and formula
  size 7 — one of the 368 functions where sharing first helps.  `parity4`
  confirms depth (2) is measured separately from gate count (3).

## Honest status

This is **hardness magnification**, not a proof of `P = NP` and not a
one-direction claim: a weak MCSP lower bound *would* imply strong
separations.  The fixed-`n` probes are base checks of the size machinery, not
asymptotic lower bounds; the asymptotic side is carried by the cited
obligations.  The two external axioms are machine-carrying (they output
concrete `OTM`/`OneTapeAlgorithm` machines), so the tied and untied headlines
share one honesty contract.  See [`obligations.md`](obligations.md) §3 for
the machine model and execution ties, §4 for the
Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam locality-barrier caveat, §5
for the proven-vs-obligated table, and §6 for the vacuity re-test.  No
`solved_*` folder is claimed.