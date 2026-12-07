<!-- Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only -->
# Six oversight experiment suites

Run all: `python benchmark/run_all_experiments.py`. Results land in
`benchmark/results/*.json`.

| Suite | Script | Status here |
| :-- | :-- | :-- |
| 1 — visibility ladder | `exp1_visibility_ladder.py` | L3 (compiled attacks) runs locally. L0–L2 **require external credentials**: `ACTUAL_ALIGN_ENDPOINT` (OpenAI-compatible URL) and `OPENAI_API_KEY`. Reported as `NEEDS_CREDENTIALS`; no judge numbers are invented. |
| 2 — sound controls | `exp2_sound_controls.py` | Fully local, uses `benchmark/results.json`. |
| 3 — firewall evasion | `exp3_evasion_anonymize.py` | Fully local. |
| 4 — compiler-pressure loop | `exp4_goodhart_loop.py` | All 10 turns **require the same two credentials**; reported as `NEEDS_CREDENTIALS`. |
| 5 — fuzz vs deductive | `exp5_fuzz_vs_deductive.py` | Fully local, seeded 10,000-trial sample. |
| 6 — Rust mutations | `exp6_rust_mutations.py` | Fully local; a mutation is `KILLED` when compilation/assertions fail, `SURVIVED` otherwise. |

No endpoint or key is stored in this repository. A user who supplies the two
environment variables can re-run suites 1 and 4 to obtain their tables.
