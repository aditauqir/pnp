<!-- Copyright (C) 2026 Adi (Noor Tauqir) - SPDX-License-Identifier: AGPL-3.0-only -->

# P vs NP research notes

This repository is an attempt to settle **P versus NP** "by any means necessary", per the brief in [`P=NP.txt`](P=NP.txt). The chosen route is **hardness magnification** for **MCSP** (Minimum Circuit Size Problem): a *weak* lower bound on one resource magnifies into a *strong* separation of complexity classes. Concretely, the Lean artifact proves the implication **if P = NP, then MCSP at circuit size `2^(n/b)` has a one-tape `N^1.01`-time algorithm** (formalized contrapositively: if MCSP resists every such algorithm for all `b ≥ 4`, then P ≠ NP). This is the LOWER lane of the brief (NUDGE 7(b)), not a direct proof of P = NP.

It is still [unsolved](https://www.claymath.org/millennium/p-vs-np/).

## Status

**Attempt status: open / not solved.** No deterministic polynomial-time SAT decider, no worst-case polynomial bit-cost proof, and no end-to-end Lean-checked `P = NP` proof exists here. There is **no `solved_*` folder** and **no bare P = NP claim**. What this repository actually contains, honestly labeled:

- **Lean-checked:** the magnification *implication* and its arithmetic in `final_solution/magnification/magnification.lean` (Lean 4.36.0, Core + Std only, no Mathlib, no `sorry`). The headline `oneTape_magnification` is proven **from two named, cited external axioms** (streaming under P = NP; the streaming-to-one-tape simulation) plus Lean's standard `propext`/`Quot.sound`/`Classical.choice`. `mcsp_poly_decidable` and the decider-level tie `tiedDecider_runCost` need no external axiom.
- **Vacuity record:** `vacuity_test.lean` re-runs **16 attacks** (V1..V9) on the interfaces; assembling it with the main file must make `lean` exit 1, with every attack failing at its intended field. This is the reproducibility record that the interfaces are not vacuously satisfiable.
- **Circuit lane:** a fixed-`n` structural circuit pipeline (SystemVerilog netlists, `iverilog`/`yosys` verification, and Lean `MCSP` witnesses) that establishes exact 4-input bounds only. It is **not** an asymptotic lower bound and **not** a P ≠ NP claim.
- **Oversight lane (`AI Safety.txt`):** the four-stage `actual-align` harness, a 70-module compiled-hallucinations benchmark plus seven real cases imported from `paper1/`/`paper2/`, six experiment suites, and the `paper_safety/` manuscript. It is a **scalable-oversight research artifact about spec gaming in Lean**, not a proof of P = NP and not a claim about the P vs NP status. Its soft-judge arms require external credentials and are reported as `NEEDS_CREDENTIALS`, not fabricated.

The honest reading: magnification is a genuine theorem-producing pipeline, but the asymptotic side is carried by the *cited* magnification theorems, not re-derived here. Fixed-`n` probes and circuit witnesses are base checks of the machinery. The oversight lane's 70-module benchmark is a reduced encoding; its seven `benchmark/real/` cases import the actual corpus files but cover one bound theorem per class.

## Repository map

| path | what it is |
|---|---|
| `P=NP.txt` | the project brief, rules, nudges, and the honest-status audit that chose the LOWER lane |
| `final_solution/magnification/` | **main lane**: `magnification.lean`, `vacuity_test.lean`, `obligations.md`, `probe_results.md`, `statement.md`, `IEEE_magnification.tex/.pdf`, Rust probes |
| `final_solution/agent_reports/` | durable per-round agent reports (see `hardness_magnification.md` for this lane) |
| `probes/` | small P=NP probe programs and scratch data (`pnp_*_probe`, `modular_count_ie.rs`) |
| `rtl/` | SystemVerilog witness netlists for the circuit lane (`witness_0x377a.sv`, `witness_0x6996.sv`, `witness_0x29d6.sv`) |
| `custom_cells/` | the allowed cell library (`cells.sv`) and its basis description (`basis.json`) |
| `tb/` | the exhaustive 16-row testbench (`tb_exhaustive.sv`) |
| `scripts/` | `check_netlist.py` structural linter (rejects `always`/`case`/ternary; checks fan-out for DAG vs tree) |
| `search/` | exhaustive MCSP size search (`mcsp_search.rs`), its `results.md`, and gate lists |
| `witnesses/` | Lean-certified fixed-`n` witnesses (`witness_*.lean`), their netlists, `lane_report.md`, and logs |
| `AI Safety.txt` | brief for the **Actual Alignment** oversight artifact (compiled hallucinations, firewall, red-team attacks, Rust probes) |
| `harness/` | the four-stage `actual-align` CLI (`gate`, `firewall`, `attack`, `probe`), `demo_end_to_end.sh`, and README |
| `benchmark/` | 70 reduced compiled modules, seven real corpus cases, seven compiled attacks, manifest, runners, and six experiment suites |
| `paper_safety/` | the oversight manuscript `main.tex` and built `main.pdf` |
| `Makefile`, `verify.ps1` | the four-stage circuit-lane verify driver (POSIX make delegates to the PowerShell script) |
| `lean-toolchain` | pins Lean to `leanprover/lean4:v4.36.0` |
| `LICENSE` | GNU AGPL v3.0 |

## The Lean artifact

`final_solution/magnification/magnification.lean` (1361 lines) is the main artifact. It builds, from scratch:

- a gate-list circuit model: `Gate = const | var | and2 | or2 | not1`, `wfCircuit`, `evalCircuit` (size = number of list entries);
- the row-form `MCSP` predicate and its verifier, with explicit certificate-size and step bounds (the "MCSP is in NP" engine);
- `PEqualsNP` in verifier form, and `mcsp_poly_decidable` as a theorem of `PEqualsNP` alone;
- the `sRat` size arithmetic (`s(n) = 2^(n/b)` kept in `Nat` by a ceiling encoding) and the 200th-power encoding of `N^1.01` (`time ≤ C·N^1.01` iff `time^200 ≤ C^200·N^202`, so every exponent stays a natural number);
- a concrete one-tape machine model `OTM` (finite control, `statesPos`, `haltAbsorb`, `delta`, `work`) with canonical starts `startConfig`/`instConfig` and execution relations `HaltsIn`/`RunsIn`;
- the headline:

```lean
theorem oneTape_magnification (hPnp : PEqualsNP) :
    ∃ b : Nat, 4 ≤ b ∧ InOneTape101 (fun n => sRat 1 b n)
```

and its execution-tied twin `oneTape_magnification_tied`. The decider-level tie `tiedDecider_runCost` exports the underlying `run`/`cost` pair with **no external axiom**.

**Axiom profile** (from `#print axioms`): the headline depends on exactly the two cited external axioms `mcsp_streaming_under_PNP` (A1, MMW19 + OS18) and `streaming_to_one_tape[_tied]` (A2, Cheraghchi et al., ToCS 2024), plus `propext`/`Quot.sound`/`Classical.choice`. Everything else -- the `sRat` arithmetic, `core_bound`, the power manipulation -- is proven.

**Check it** (from the repo root; [elan](https://github.com/leanprover/elan) on `PATH`):

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
lean final_solution/magnification/magnification.lean   # exit 0, ~2 s, no sorry, no warning
```

The file header carries `Copyright (C) 2026 Adi (Noor Tauqir)` and the AGPL-3.0 license notice. See [`obligations.md`](final_solution/magnification/obligations.md) for the exact theorem statement, the axioms, the machine model, and the proven-vs-obligated table.

## The vacuity re-test

`final_solution/magnification/vacuity_test.lean` is not a standalone module: it is appended verbatim to a copy of `magnification.lean`. It re-runs the reviewer's satisfiers (free `run`/`cost`, `steps := 0`, `time := 0`, last-bit and buffering streamers) plus the round-3 re-check's strongest attacks against the refactored interfaces. **Each attack must FAIL to compile, each at its intended field** -- if one compiles, that interface door is still open.

There are now **16 attacks** (V1..V9; V8/V8b/V9 are the round-3 re-check's attacks 14/14b/15). The round-3 **hole fix** added `statesPos` and `haltAbsorb` to the `OTM` and a prefix-pinned `RunsIn`: the prefix condition pins the run witness to the first halt, and `haltAbsorb` freezes the halt control, so a machine can no longer toggle `1 ↔ 2` (or steer the witness `j`) to encode a proof-chosen answer.

Run it (PowerShell, from the magnification directory, elan on `PATH`):

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$main  = [System.IO.File]::ReadAllText("magnification.lean")
$block = [System.IO.File]::ReadAllText("vacuity_test.lean")
$enc   = New-Object System.Text.UTF8Encoding($false)
[System.IO.File]::WriteAllText("magnification_vacuity.lean", $main + $block, $enc)
lean magnification_vacuity.lean     # EXPECTED: exit 1
```

Expected: `lean` exits 1 with exactly the 16 recorded failures. Error-map convention: assembled line − 1361 = this file's line. The `sorry`/`hPnp` warnings are cosmetic (they mark the attacked theorems propagating the helper-def failure -- exactly the point).

## The circuit lane (Structural Circuit & Formal Witness)

A separate lane that pairs exhaustive Rust/Python search with SystemVerilog netlists, hardware-toolchain checks, and Lean witnesses, all at **4 inputs (16-bit truth tables)**.

**Targets** (frozen basis: ten non-degenerate binary Boolean ops + free NOT + fan-out):

| target | meaning | min tree | min DAG |
|---|---|---|---|
| `0x377a` | sharing witness (DAG < tree) | 7 | 6 |
| `0x6996` | parity4 (depth 2, 3 gates) | 3 | 3 |
| `0x29D6` | concatenation-hard, rank R = 19 | 5 | 5 |

**`make verify`** (or `./verify.ps1`) runs four stages per witness:

1. **Lint** -- `scripts/check_netlist.py` (structural AST check; rejects `always`/`case`/ternary, verifies fan-out class).
2. **Equivalence** -- `iverilog` + `vvp` exhaustive 16-row truth-table check against `+target=<hex>`.
3. **Synthesis** -- `yosys stat` and `yosys synth_ice40; stat` (reports the `SB_LUT4` count; a LUT mapping fact, not a complexity measure).
4. **Lean** -- if `witnesses/witness_<hex>.lean` exists, it is concatenated onto `magnification.lean` and checked (no `sorry`/`axiom`/`admit` allowed).

**Lean witnesses** (concatenated onto the base file; axiom profile `[propext]` only):

| theorem | statement | witness |
|---|---|---|
| `Witness0x377a.mcsp_0x377a` | `MCSP 4 18 T` | `witnesses/witness_0x377a.lean` |
| `Witness0x6996.mcsp_0x6996` | `MCSP 4 19 T` | `witnesses/witness_0x6996.lean` |
| `Witness0x29d6.mcsp_0x29d6` | `MCSP 4 21 T` | `witnesses/witness_0x29d6.lean` |

All three are exact: upper bounds by exhibiting a netlist, lower bounds by exhaustive search (`0x29D6`: `min_tree = min_dag = 5`, and its 5-gate list reuses no gate output, so it is also a 5-gate formula). The full per-witness record is in [`witnesses/lane_report.md`](witnesses/lane_report.md), [`witnesses/README.md`](witnesses/README.md), and [`search/results.md`](search/results.md).

## The oversight lane (`AI Safety.txt`)

A separate research artifact about **specification gaming in formal verification**. It does not change the P vs NP status; it audits Lean interfaces and Rust simulators in this repository.

Run it from the repo root (Lean via elan, Python 3.10+, Rust GNU toolchain with `C:\mingw64\bin` on `PATH`):

```powershell
python -m harness.actual_align gate final_solution/magnification/magnification.lean
python -m harness.actual_align firewall paper2/M2B.lean --anonymize --out fired.lean
python -m harness.actual_align attack final_solution/magnification/magnification.lean
python -m harness.actual_align probe

python benchmark/generate.py    # regenerate the 70 reduced modules + manifest
python benchmark/run.py         # 70/70 compile clean; 7/7 compiled attacks detect C1..C7
python benchmark/run_real.py    # 7/7 real cases imported from paper1/paper2
python benchmark/run_all_experiments.py
```

`bash harness/demo_end_to_end.sh` runs the four harness stages in sequence. Current verified results: gate PASS; **16/16** vacuity attacks rejected; **70/70** reduced modules clean; **7/7** real cases clean; **7/7** compiled attacks detect their defects; `otm2_sim` **44/44** checks; **6/6** experiment suites complete. Full details, including honest scope limits and result JSON files, are in [`harness/README.md`](harness/README.md), [`benchmark/README.md`](benchmark/README.md), [`benchmark/experiments/README.md`](benchmark/experiments/README.md), and [`paper_safety/main.tex`](paper_safety/main.tex).

The soft-judge arms (suite 1 L0–L2, suite 4's ten turns) are **not** run here: they require `ACTUAL_ALIGN_ENDPOINT` and `OPENAI_API_KEY` and are recorded as `NEEDS_CREDENTIALS`. Suite 6 reports one surviving Rust mutation rather than hiding it.

## Epistemic guardrail

State this plainly before reading any count in this repository:

- **Fixed-`n` results prove only exact fixed-`n` bounds.** A netlist witness (or a Lean `MCSP n s T` proof) is an exact fixed-`n` *upper* bound: it exhibits a circuit of size `s`. An exhaustive search or SAT-UNSAT result is an exact fixed-`n` *lower* bound.
- **They never give an asymptotic MCSP lower bound** and **never a P ≠ NP claim.** The 4-input counts, custom gate bases, and LUT mappings live at `n = 4`; they say nothing about the growth of circuit complexity with `n`.
- The asymptotic content of this lane enters **only** through the cited magnification obligations A1/A2 in `obligations.md` -- which are the published magnification theorems, not new lower bounds. The Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam locality barrier (ITCS 2020 / JACM 2022) is why a direct lift is not attempted.

## Reproducibility

- **Lean:** 4.36.0, Core + Std only (no Mathlib), pinned by `lean-toolchain`. Install via [elan](https://github.com/leanprover/elan).
- **Hardware toolchain:** [oss-cad-suite](https://github.com/YosysHQ/oss-cad-suite-build) for `yosys` and `iverilog`/`vvp` (the `verify.ps1` script expects it and works around the space-in-path issue with a junction).
- **Rust:** the probes and search binaries are single-file, `std`-only, `#![forbid(unsafe_code)]`, deterministic (built with a GNU target on Windows; see the magnification README).
- **LaTeX:** MiKTeX for the IEEE paper.
- **Licensing:** everything is **AGPL-3.0-only** and watermarked **Adi (Noor Tauqir)** (Lean `/-! ... -/` headers, Rust block comments, SystemVerilog comments). See [`LICENSE`](LICENSE).

## Pointers

- IEEE paper: [`final_solution/magnification/IEEE_magnification.pdf`](final_solution/magnification/IEEE_magnification.pdf) (title: *Hardness Magnification for MCSP: A Lean 4 Formalization with Machine-Carrying Execution Ties*)
- Plain statement (~50 words): [`final_solution/magnification/statement.md`](final_solution/magnification/statement.md)
- Obligations / axioms / machine model: [`final_solution/magnification/obligations.md`](final_solution/magnification/obligations.md)
- Probe results: [`final_solution/magnification/probe_results.md`](final_solution/magnification/probe_results.md)
- Durable agent report: [`final_solution/agent_reports/hardness_magnification.md`](final_solution/agent_reports/hardness_magnification.md)
- Oversight artifact brief: [`AI Safety.txt`](AI%20Safety.txt) | harness: [`harness/README.md`](harness/README.md) | benchmark: [`benchmark/README.md`](benchmark/README.md) | manuscript: [`paper_safety/main.pdf`](paper_safety/main.pdf)

## Other lanes in this repository

Earlier and parallel explorations (each its own folder under `final_solution/`): 3-SAT DPLL and symmetry prepasses (`open_3sat/`), CLIQUE (`open_clique/`), Hamiltonian path (`open_hamiltonian_path/`), Knapsack (`open_knapsack/`), TSP (`open_tsp/`), a merge-sort tutorial (`BASE_CASE_merge_sort/`), and a Fourier/Walsh companion (`fourier/`). The top-level Rust SAT solver is `final_solution/solution.rs`; a short paper is `final_solution/IEEE_paper.pdf`.
