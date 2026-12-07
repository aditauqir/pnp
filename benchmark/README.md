<!-- Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only -->
# Compiled-hallucinations benchmark

**Honest scope.** This directory contains two layers.

1. **Real longitudinal cases** in `real/`: seven modules that *import the
   actual* `paper1/` and `paper2/` corpus files and bind to their named
   theorems (`Attack1.B3_pair`, `M2.crossData_length_le`,
   `M3.counting_ineq_sRat`, `M2B.mm1_time_consistent`, …). Build the real
   import chain and verify with `python benchmark/run_real.py` —
   currently **7/7 compile clean**.
2. **70 reduced benchmark modules** in `modules/`: schematic encodings of
   the seven defect classes, all compiling under Lean 4.36.0 (Core + Std,
   zero `sorry`), with seven compiled counter-proofs in `attacks/` that
   detect C1–C7. These are **not** the original 8,068-LOC corpus; the real
   cases above are the faithful link to it.

| item | count | location |
| :-- | --: | :-- |
| modules total | 70 | `modules/*.lean` |
| longitudinal anchors (reduced) | 7 | `modules/real_*.lean` |
| controlled mutations | 28 | `modules/c{1..7}_{1,2}_{buggy,repair}.lean` |
| sound negative controls | 35 | `modules/control_*.lean` |
| compiled red-team counter-proofs | 7 | `attacks/c*_attack.lean` |

Regenerate and verify:

```powershell
python benchmark/generate.py
python benchmark/run.py       # 70 reduced modules + 7 compiled attacks
python benchmark/run_real.py  # 7 real cases imported from paper1/paper2
```

`run.py` builds `benchmark/Model.olean`, compiles every module, rejects
`sorry`/`unsafe`/`opaque`/`admit` outside comments, audits `#print axioms`
against `[propext, Classical.choice, Quot.sound]`, then compiles the seven
attacks: a *compiling* attack is a confirmed defect. Results go to
`benchmark/results.json`.
