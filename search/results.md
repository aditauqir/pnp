<!-- Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only -->

# MCSP exhaustive search results — 4-input Boolean functions

Exhaustive minimum-size search over the frozen gate model of
[`../final_solution/magnification/probe_results.md`](../final_solution/magnification/probe_results.md),
tracking **FORMULA (tree) size** and **DAG (circuit) size** separately.
Source: [`mcsp_search.rs`](mcsp_search.rs) (single file, Rust, `std` only,
`#![forbid(unsafe_code)]`, deterministic, single-threaded).
Gate lists: [`witness_gates.txt`](witness_gates.txt).

## Frozen model

- n inputs; truth table `2^n` bits, bit `r` = output on assignment `r`
  (little-endian). n = 4: `u16` tables (65536 functions); n = 3: `u8` (256).
- Gates: the ten non-degenerate binary Boolean functions
  `{a&b, a&!b, !a&b, !a&!b, a|b, a|!b, !a|b, !a|!b, a^b, a^!b}`,
  with free constants `0`/`1`, free `NOT`, unrestricted fan-out.
- Canonicalisation: `min(t, t ^ mask)`, `mask = 0xFFFF` (n = 4) / `0xFF` (n = 3).
- Size = binary gates counted. Published tables label the ten leaf functions
  as size 1, so **published size k = (k−1) gates here**; both labelings are
  reported.
- **Formula (tree) size**: no gate sharing; computed by size-class Dijkstra
  over disjoint size classes.
- **DAG (circuit) size**: gate outputs may fan out; computed by the
  available-set search (state = sorted set of canonical tables available,
  one step adds one gate, states deduplicated). Depth ≤ 4 is fully
  materialised (492570 states); the 13,695,941 unique depth-5 states are
  swept on the fly (128-bit state hashes, open addressing) for sixth-gate
  outputs. Every count below is exhaustive.

## Build and run

```powershell
$env:Path = "$env:USERPROFILE\.cargo\bin;" + $env:Path
rustup run stable-x86_64-pc-windows-gnu rustc -O search/mcsp_search.rs -o mcsp_search.exe
cd search; ..\mcsp_search.exe      # writes witness_gates.txt into the current directory
```

Exits non-zero on any validation mismatch.

## Validation output (reproduced exactly)

```text
[A] FORMULA (tree) size -- no gate sharing
  n = 3 (256 functions), gate counts 0..4 (published leaf labels 1..5):
    computed :      8     30    114     80     24
    published:      8     30    114     80     24
    sum = 256 (expected 256): PASS
  n = 4 (65536 functions), gate counts 0..7 (published leaf labels 1..8):
    computed :     10     60    456   2474  10624  24184  24640   3088
    published:     10     60    456   2474  10624  24184  24640   3088
    sum = 65536 (expected 65536): PASS
    max formula size = 7 gates

[B] DAG (circuit) size -- available-set search, sharing aware
  state BFS: 492570 states materialised through depth 4
  DAG<=4 == formula<=4 (SET equality): PASS   |DAG<=4| = 13624 (expected 13624)
  DAG<=5 == formula<=5 (SET equality): PASS   |DAG<=5| = 37808 (expected 37808)
  depth-5 states (unique): 13695941
  exactly 6 gates: 25008 (expected 25008)   exactly 7 gates: 2720 (expected 2720)
  first divergence window: formula 6 gates = 24640, DAG 6 gates = 25008 (gap 368)
  formula 7 gates = 3088, DAG 7 gates = 2720 (DAG <= formula, both exhaustive)
  divergence window (formula 7 / DAG 6): 368 tables = 184 canonical reps, 0x01e9 .. 0x7f68

[C] targets
  0x377a frozen fixture: six gates evaluate to 0x377a (expected 0x377a): PASS
  0x377a: min_tree = 7, min_dag = 6, not in formula<=6: true, in formula<=7: true: PASS
  0x377a search witness: 6 gates, evaluates to 0x377a: PASS
  0x6996 parity4: table 0x6996, gates = 3, depth = 2, min_tree = 3, min_dag = 3: PASS
  0x29D6 (rank R = 19): min_tree = 5, min_dag = 5, witness = 5 gates: PASS

[E] witness_gates.txt written: PASS
RESULT: ALL PASS
```

All published counts are reproduced exactly (n = 3 and n = 4 formula rows,
both DAG set equalities through five gates, and the 6-/7-gate DAG buckets).
Runtime ≈ 6 s on one core.

## Exact size distributions (both labelings)

n = 4 (65536 functions):

| published leaf size | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| gate count | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| **formula** | 10 | 60 | 456 | 2474 | 10624 | 24184 | 24640 | 3088 |
| **DAG** | 10 | 60 | 456 | 2474 | 10624 | 24184 | **25008** | **2720** |

n = 3 (256 functions):

| published leaf size | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| gate count | 0 | 1 | 2 | 3 | 4 |
| **formula** | 8 | 30 | 114 | 80 | 24 |

The DAG 7-gate bucket is `65536 − |DAG≤6| = 2720`: the formula search shows
every function has formula size ≤ 7 gates, and DAG size ≤ formula size, so
every function is DAG-reachable within 7 gates. The two equalities at ≤4 and
≤5 gates are **set** equalities, not merely equal cardinalities.

## Per-experiment table

| target_hex | n | basis | min_tree | min_dag | ice40_lut4 | lean_checked | lower_bound_method |
|---|---|---|---|---|---|---|---|
| 0x377a | 4 | frozen 10-op basis | 7 | 6 | TBD | TBD | exhaustive depth-5 sweep for 6th-gate outputs |
| 0x6996 | 4 | frozen 10-op basis | 3 | 3 | TBD | TBD | exhaustive state BFS to depth 4 |
| 0x29D6 | 4 | frozen 10-op basis | 5 | 5 | TBD | TBD | exhaustive 5th-gate sweep; DAG≤5 == formula≤5 |
| 0x01e9 | 4 | frozen 10-op basis | 7 | 6 | TBD | TBD | exhaustive depth-5 sweep for 6th-gate outputs |
| 0x7f68 | 4 | frozen 10-op basis | 7 | 6 | TBD | TBD | exhaustive depth-5 sweep for 6th-gate outputs |

`basis` = the ten non-degenerate binary ops with free 0/1, NOT and fan-out.
`min_tree` / `min_dag` are gate counts. 0x01e9 and 0x7f68 are the smallest and
largest canonical representatives of the 368-table (184 canonical) first
divergence window.

## Witness gate lists

[`witness_gates.txt`](witness_gates.txt) holds machine-readable gate lists.
Convention (documented in its header): `gN <OP> <argA> <argB> -> <output>`,
args are exact literals (`0, 1, x0..x3, ~x0..~x3, g1.., ~g1..`), and `OP` is
one of the ten ops (`AND, GT=a&~b, LT=~a&b, NOR, OR, GE=a|~b, LE=~a|b,
NAND, XOR, XNOR=a^~b`) applied to the literal values.

- **0x377a** (min_tree 7 / min_dag 6): the frozen six-gate fixture
  `g1 AND ~x3 ~x2`, `g2 LT ~g1 ~x1`, `g3 XOR g1 ~x0`, `g4 OR ~x3 ~x2`,
  `g5 AND g4 g3`, `g6 OR g5 g2` → `0x377a`. (The fixture writes g2 as
  `AND(~g1,~x1)`; `LT ~g1 ~x1` is the same function.) It is not in formula≤6,
  is in formula≤7, and DAG≤5 == formula≤5 rules out any five-gate DAG.
- **0x6996** (parity4): `g1 XOR ~x0 ~x1`, `g2 XOR ~x2 ~x3`, `g3 XOR g1 g2`
  → `0x6996`; gate count 3, **depth 2**, formula size 3. Depth is measured
  separately from gate count: a depth-2 circuit can still need three gates.
- **0x29D6**: `g1 XOR ~x3 ~x2`, `g2 OR ~x2 ~x1`, `g3 XOR g1 ~x1`,
  `g4 AND g2 ~x0`, `g5 XOR g4 g3` → `0x29D6`; min_tree = min_dag = 5.
- **0x01e9, 0x7f68**: six-gate DAG witnesses (formula size 7), the extremes
  of the divergence window.

## Epistemic guardrail

Finite-n counts / custom gate sets / LUT mappings prove **only** exact
fixed-n upper bounds (exhibiting a netlist) or exact fixed-n lower bounds
(exhaustive search / SAT UNSAT). They are **never** an asymptotic MCSP lower
bound and never a P≠NP claim. The asymptotic side is carried by the cited
obligations in [`../final_solution/magnification/obligations.md`](../final_solution/magnification/obligations.md).

## Notes

- **0x29D6** is the concatenation-hard function (rank R = 19, first attained
  there, per `probe_results.md`), yet its circuit size is small:
  min_tree = min_dag = 5. Concatenation rank and gate count are different
  measures; hardness in the R model does not imply a large circuit.
- The first formula/DAG divergence is at 6 gates: 368 tables (184 canonical
  reps) have formula size 7 but DAG size 6, i.e. sharing saves one gate.
  Formula and DAG agree exactly through 5 gates.
- The DAG search's depth-5 dedup uses 128-bit hashes; a collision would
  under-count depth-5 states. The exact match of all published DAG counts
  (13624, 37808, 25008, 2720) is the empirical check against that risk.
