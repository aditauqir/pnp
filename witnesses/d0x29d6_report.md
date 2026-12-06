<!-- Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only -->

# Witness report — 4-input table `0x29d6`

Focused minimum-DAG search, SystemVerilog netlist and Lean-certified witness
for the concatenation-hard table `0x29d6` (`n = 4`, 16-bit truth table,
`T[r]` = bit `r` of `0x29d6`, little endian).

## Result

| quantity | value |
|---|---|
| `min_dag` (binary gates, DAG) | **5** |
| `min_tree` (binary gates, formula) | **5** |
| iCE40 `SB_LUT4` | 1 |
| Lean gate-list length | 21 |
| Lean theorem | `MCSP 4 21 T` |

## The minimum circuit (5 binary gates)

Search output (`search/d0x29d6/dag0x29d6.rs`, self-checked: output rep
`0x29d6` = target):

```
g1 = XOR  (~x3, ~x2)  -> 0x0ff0
g2 = OR   (~x2, ~x1)  -> 0x3f3f
g3 = XOR  (g1, ~x1)   -> 0x3cc3
g4 = AND  (g2, ~x0)   -> 0x1515
g5 = XOR  (g4, g3)    -> 0x29d6   (= target)
```

No gate output is reused (fan-out of the gate wires is 1 everywhere; only the
input leaves `~x1`, `~x2` fan out to 2).  So this is simultaneously a
five-gate formula.  Because NOT is free, `~x3,~x2` in `g1` is `XOR(x3,x2)`,
`OR(~x2,~x1)` is `NAND(x2,x1)`, and `XOR(g1,~x1)` is `XNOR(g1,x1)`; the RTL
netlist uses those cells and a single explicit inverter `~x0`.

## Lower bound (why 5 is minimum)

- The formula-size oracle (size-class Dijkstra, `dag0x29d6.rs` Part 1) gives
  formula size of `0x29d6` = **5**, so a 5-gate tree exists and
  `min_tree = 5`.
- The available-set DAG BFS expands every state of depth ≤ 3, generating and
  checking every available-set of depth ≤ 4; the target is absent through
  depth 4.  Hence no DAG of ≤ 4 binary gates computes `0x29d6`, so
  `min_dag ≥ 5`.
- The witness above has 5 gates, so `min_dag = 5`.

This is consistent with the frozen-model fact that DAG size and formula size
agree through 5 gates (probe_results.md, Part B).

## Gate list

- RTL / DAG (5 binary gates, NOT free): `XOR(x3,x2)`, `NAND(x2,x1)`,
  `XNOR(g1,x1)`, `AND(g2,~x0)`, `XOR(g4,g3)`.
- Lean (21 entries over `{var, and2, or2, not1}`), positions 0–20:

```
 0 var 0      x0            11 not1 10     ~(x3&x2)
 1 var 1      x1            12 and2 9 11   g1 = XOR(x3,x2)
 2 var 2      x2            13 or2 12 5    g1 | ~x1
 3 var 3      x3            14 and2 12 5   g1 & ~x1
 4 not1 0     ~x0           15 not1 14     ~(g1 & ~x1)
 5 not1 1     ~x1           16 and2 13 15  g3 = XOR(g1,~x1)
 6 and2 2 1   x2 & x1       17 or2 8 16    g4 | g3
 7 not1 6     g2 = NAND     18 and2 8 16   g4 & g3
 8 and2 7 4   g4            19 not1 18     ~(g4 & g3)
 9 or2 3 2    x3 | x2       20 and2 17 19  g5 = output
10 and2 3 2   x3 & x2
```

Lean length 21 counts every entry, including the four variables and the
negations; negations `~x0`, `~x1` are shared.

## Verification status

| check | result |
|---|---|
| `python scripts/check_netlist.py rtl/witness_0x29d6.sv` | **OK** — cells=6, binary_gates=5, weighted_cost=5, max_fanout=2, class=DAG (`AND2:1, NAND2:1, NOT1:1, XNOR2:1, XOR2:2`) |
| iverilog + vvp exhaustive equivalence (`tb/tb_exhaustive.sv`, `+target=29d6`) | **PASS** — `target=29d6 rows=16 errors=0` |
| yosys `read_verilog -sv …; proc; splitnets; stat` | 6 cell instances (`AND2 1, NAND2 1, NOT1 1, XNOR2 1, XOR2 2`) |
| yosys `synth_ice40 -top circuit; stat` | **1 × `SB_LUT4`** (the function has 4 inputs, so it fits one LUT4) |
| Lean `#print axioms Witness0x29d6.mcsp_0x29d6` | `[propext]` only — **no `sorry`, no new axioms**; `lean` exit 0 |

The copy `witnesses/witness_0x29d6.sv` is byte-identical to
`rtl/witness_0x29d6.sv`.

## Summary table row

```
target_hex | n | basis                          | min_tree | min_dag | ice40_lut4 | lean_checked          | lower_bound_method
0x29d6     | 4 | 10 binary fns + free NOT/const | 5        | 5       | 1          | yes (MCSP 4 21, propext) | exhaustive DAG BFS to depth 4 + formula oracle
```

## Epistemic guardrail

A Lean witness and a netlist prove only an exact fixed-`n` **upper** bound
(`MCSP 4 s T` for the exhibited `s`) by exhibiting a circuit.  The exhaustive
available-set search gives exact fixed-`n` bounds (`min_dag = min_tree = 5`
at `n = 4`).  None of this is an asymptotic MCSP lower bound and it is not a
`P ≠ NP` claim.
