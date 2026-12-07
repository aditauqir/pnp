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

## Patch v1.0.1 (2026-12-07) — literature/source audit, manuscript only

The 2026-12-07 dual audit (`paper2/literature_check.md` +
`paper2/source_legitimacy.md`, hy4-flash; re-verified by the main agent against
downloaded primary sources) corrected the manuscript: A2's cited Lemma 10
states `O(N·poly(t(N)))` on a machine with an additional one-way read-only
input tape (not `N·updateTime` on a single tape); the Seidler entry (B. A.
Seidler, *Minimal Circuits for Boolean Functions of Few Variables*, 2022,
Table 4 — the n=4 row ends `24184 24784 2944`, not Knuth's `25008/2720`);
the deleted placeholder "Saarinen" entry (the published n=4 DAG row is Knuth's,
reproduced as Table I of Haaswijk–Testa–Soeken–De Micheli, ISMVL 2017); the
Pich entry (verified November 2024 research statement); and the "every
b ≥ 4" overclaim (the Lean headline proves `∃ b`). Full list: §7 of
`obligations.md`. **Lean untouched**: `magnification.lean`,
`vacuity_test.lean`, `mcsp_sharing_fixture.txt`, `README.md` hashes below are
byte-identical to v1.0. Git tag `v1.0.1-paper1`.

## SHA256 manifest — v1.0.1 (computed 2026-12-07, vault copies)

| File | SHA256 | vs v1.0 |
|---|---|---|
| magnification.lean | `820A9E641333141D1EE4023F3AD6DFFE79DB91D0C3C5E53B93732F59107FBC13` | unchanged |
| vacuity_test.lean | `70E172224A06631005BC2EB4EF47224034E4CF4F719551C630CA7E3CF9491F4E` | unchanged |
| IEEE_magnification.tex | `5E0C3870C319B9D55239EEA8E89A7D988E22FCDC77A028C9B9067A774C27FBDE` | patched |
| IEEE_magnification.pdf | `CCFA3AF15AC7D764998B3B3ACF61B14A5FEE044E33CAA60D0F599CAE20AC5F0E` | patched (rebuilt, 4 pp.) |
| obligations.md | `BD20D899BA52C7834092172DD33AC04D0B08E0CC4E152637AA749F2BAFB2ABD8` | patched (+ §7) |
| README.md | `07B7E202EF7CFAEBDF3C2213B341254DBB767BBD8CCB27EDB6C2635B222129C4` | unchanged |
| statement.md | `07AA4FEEF9A9B3F66EBDE981248D6AAFCB1D7DB6CE5915A3DECA5F831E1F9F64` | patched |
| mcsp_sharing_fixture.txt | `7C4BBD1537D3D837F2A00668646EFF59A13FF5EFA7AE513658EA561DF8C4EA35` | unchanged |
| magnification.olean | `0647A221BDCA901E540E707883C680C8975AD23CEE5483C91999F6A3B1CA05B3` | unchanged (artifact, gitignored) |

## SHA256 manifest — v1.0 freeze (computed 2026-12-06; historical)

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
