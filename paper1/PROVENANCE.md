# Paper 1 Vault — Provenance (Step 0)

Copyright (C) 2026 Adi (Noor Tauqir). AGPLv3.

Frozen baseline for the two-paper program (`P=NP Build 2.txt`, Step 0).
Everything in `paper1/` is byte-identical to `final_solution/magnification/`
as of git commit `bd20141` (branch `main`, 2026-12-06).

## Freeze statement

- `paper1/magnification.lean` (1361 lines) is FROZEN. Paper 2 imports it via
  `import paper1.magnification` (LEAN_PATH = repo root) and may not weaken a
  single field of `OTM`, `RunsIn`, `sRat`, `MCSP`, `PEqualsNP` (Hard Interface
  Rule). Strengthenings = new defs on top (e.g. a delimited `simConfig`),
  living in `paper2/`. No file here is ever edited; if the vault must change,
  it becomes Paper 1 v1.1 with a new tag.
- Git tag `v1.0-paper1` marks the freeze.

## SHA256 manifest (computed 2026-12-06, vault copies)

| File | SHA256 |
|---|---|
| magnification.lean | `820A9E641333141D1EE4023F3AD6DFFE79DB91D0C3C5E53B93732F59107FBC13` |
| vacuity_test.lean | `70E172224A06631005BC2EB4EF47224034E4CF4F719551C630CA7E3CF9491F4E` |
| IEEE_magnification.tex | `EE801596D74490AD65A56E83550D42FC14C541DB5041C55F24586BF7B994366B` |
| IEEE_magnification.pdf | `25F38CC2C3B06EF36803A307E8DE8AA98367CC8963F7C97D2CA6AF711DBDC64E` |
| obligations.md | `3F30CF34CFF0C05EBC7B7DBAF558E979E5611CC14513A3680001750589C4C2D4` |
| README.md | `07B7E202EF7CFAEBDF3C2213B341254DBB767BBD8CCB27EDB6C2635B222129C4` |
| statement.md | `5690E69A2C9313A98BD280A6F2C806E5E44BA48CA10F7E119B1A2E5A37C6BF34` |
| mcsp_sharing_fixture.txt | `7C4BBD1537D3D837F2A00668646EFF59A13FF5EFA7AE513658EA561DF8C4EA35` |
| magnification.olean | `0647A221BDCA901E540E707883C680C8975AD23CEE5483C91999F6A3B1CA05B3` (build artifact, gitignored) |

The `.olean` is not tracked; rebuild with:

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
lean -o paper1\magnification.olean paper1\magnification.lean   # bare `lean` writes NO olean
```

Lean 4.36.0 (elan), Core + Std only. Cold ~14 s, warm ~1.5 s.

## Verification history (rounds 1–3, recorded in final_solution/agent_reports/)

- `magnification.lean` compiles exit 0; 16-attack vacuity suite
  (`vacuity_test.lean`, 554 lines + error map) — no attack lands.
- Circuit lane: 3/3 targets × 4 stages PASS (`verify.ps1`, Rust + iverilog/yosys).
- IEEE 4-page paper built with MiKTeX pdflatex, 2 passes, watermark overlay
  verified per page (tikz, "Adi (Noor Tauqir)", AGPLv3).
- Axiom profile of the headline:
  `oneTape_magnification_tied` → `[mcsp_streaming_under_PNP (A1), propext,
  streaming_to_one_tape_tied (A2-tied), Classical.choice, Quot.sound]`;
  `oneTape_magnification` → same with `streaming_to_one_tape` (A2).
- Import channel re-verified 2026-12-06 through `paper2/Smoke.lean` (exit 0,
  identical axiom profile through the import).

<!-- Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3 -->
