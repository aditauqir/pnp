<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Structural Circuit & Formal Witness lane — verification report

Driver: `mingw32-make verify` (equiv. `./verify.ps1`). Full logs: `witnesses/logs/`.
Every source file carries `Adi (Noor Tauqir)` + `AGPL-3.0-only`.

## Tooling notes (Windows)

- iverilog 14 calls its helpers through an unquoted shell command, so the
  installed path `E:\Coding Sam\Research\oss-cad-suite` (spaces) breaks it.
  `verify.ps1` creates a junction `C:\oss-cad-suite` and uses that.
- `libvvp-1.dll` needs `<suite>\lib` on PATH; both `bin` and `lib` are added.
- yosys 0.71+211, Lean 4.36, Python 3.13, mingw32-make all verified present.

## Per-witness results

### 0x377a — DAG-vs-tree witness

- Lint: `cells=11` (AND2 x3, NOT1 x5, OR2 x2, XOR2 x1), `binary_gates=6`
  (NOT1 weighted 0 in the frozen free-NOT basis), `max_fanout=2`,
  class **DAG**. Fan-out 2 comes from `g1` (feeds `inv_g1` and `gate_g3`)
  and from `n_x2`/`n_x3` (each feeds `gate_g1` and `gate_g4`).
- Equivalence: `iverilog -g2012` + `vvp ... +target=377a` → `PASS: target=377a
  rows=16 errors=0`. A wrong target (`+target=6996`) produces 10 row failures
  and exit 1, so the check is sensitive.
- Synthesis: `proc; splitnets; stat` → 11 submodules (3 AND2, 5 NOT1, 2 OR2,
  1 XOR2); `synth_ice40; stat` → **1 SB_LUT4** (any 4-in/1-out function fits
  one LUT4 — this is a mapping fact, not a complexity measure).
- Lean: `witnesses/witness_0x377a.lean` concatenated with
  `final_solution/magnification/magnification.lean` → exit 0. It proves
  `wfCircuit`, all 16 rows, and `MCSP 4 18 T`. `#print axioms` shows only
  the standard `propext`; no `sorry`, `axiom`, or `admit` in the witness.

### 0x6996 — parity4 depth-vs-count witness

- Lint: `cells=3` (XOR2 x3), `binary_gates=3`, `max_fanout=1`, class **TREE**.
- Equivalence: `PASS: target=6996 rows=16 errors=0`.
- Synthesis: `stat` → 3 XOR2 submodules; `synth_ice40; stat` → **1 SB_LUT4**.
- Lean: `witnesses/witness_0x6996.lean` concatenated with the base file →
  exit 0; `#print axioms` shows only `propext`; no sorry/new axioms.

## Required table

```
target_hex | n | basis | min_tree | min_dag | ice40_lut4 | lean_checked | lower_bound_method
0x377a | 4 | 10 nondeg binary + free NOT | 7 | 6 | 1 | YES | exhaustive DAG search + formula Dijkstra (fixture)
0x6996 | 4 | 10 nondeg binary + free NOT | 3 | 3 | 1 | YES | exhaustive enumeration (fixture)
```

`min_tree`/`min_dag` are fixture values (`mcsp_sharing_fixture.txt`,
`probe_results.md`), NOT counts derived from the SV netlists. The SV gate
counts are 6 binary cells (+ 5 explicit inverters) and 3 binary cells.

## Epistemic guardrail

Finite-n counts, custom-gate bases, and LUT mappings prove ONLY exact
fixed-n upper bounds (here: exhibiting a netlist) or exact fixed-n lower
bounds (exhaustive search / SAT UNSAT). They do NOT establish an asymptotic
MCSP lower bound and do NOT constitute a `P != NP` claim.

## Negative controls

- `python scripts/check_netlist.py` on a netlist containing `assign t = x0 & x1`
  exits 1 with four violation messages.
- `vvp` with a wrong `+target` exits 1 and reports all mismatching rows.
