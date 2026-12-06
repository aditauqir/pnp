<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# MCSP probe results — 4-input circuit and formula sizes

Companion to [`magnification.lean`](magnification.lean).  The Lean file's
`MCSP` predicate talks about gate-list circuits over a truth table; these
probes test that size machinery at the smallest non-trivial input counts,
independently of Lean.  All three are single-file Rust, `std`-only,
`#![forbid(unsafe_code)]`, deterministic.

## The frozen model

- **n inputs.**  A Boolean function is its truth table: `2^n` bits, bit `r`
  = output on assignment `r` (with `r` the little-endian index of the
  `n`-bit input).  `n = 4` gives `u16` tables; `n = 3` gives `u8`.
- **Gates.**  The ten non-degenerate binary Boolean functions
  `{a&b, a&!b, !a&b, !a&!b, a|b, a|!b, !a|b, !a|!b, a^b, a^!b}`,
  with free constants `0`/`1`, free `NOT`, and unrestricted fan-out.
- **Canonicalization.**  `t` and `t ^ mask` are the same function up to a
  global `NOT`; the canonical representative is `min(t, t ^ mask)`.
  `mask = 0xFFFF` for `n = 4`, `0xFF` for `n = 3`.
- **Size units.**  The probes count **binary gates**.  The published tables
  of Knuth–Saarinen–Seidler label the ten leaf functions
  (`0, 1, ±x0, ±x1, ±x2, ±x3`) as *size 1*, so their size-`k` bucket is the
  probes' `(k−1)`-gate bucket.  Both labelings are reported below.

## Probe 1 — `mcsp_probe.rs` (concatenation `R` model)

A different size notion (the concatenation rank `R` used in the
magnification notes), kept as an independent cross-check and for spot
values.  It does not compute formula or DAG size.

```text
distribution:  R = 0 .. 19
max R = 19,  first attained at table 0x29D6
spot checks:   R(x0 XOR x1) = 4,  R(parity4) = 18,  R(majority4) = 7
```

Build/run (from this directory):

```powershell
rustup run stable-x86_64-pc-windows-gnu rustc -O mcsp_probe.rs -o mcsp_probe.exe
.\mcsp_probe.exe
```

## Probe 2 — `mcsp_probe_knuth.rs` (formula-size oracle)

A single-table size-class Dijkstra for **formula** size (trees, no gate
sharing).  `L_0` is the five canonical leaves `{0, x0, x1, x2, x3}` (each
together with its complement, ten functions); each round pairs `L_i × L_j`
over the ten ops, canonicalizes, and assigns the first discovery round its
size.  Because pairing is over *disjoint* size classes and a table is never
reused, this is formula size, not DAG size — the distinction the earlier
level-set BFS got wrong (it paired levels and charged `i+j+1`, conflating
gate *layers* with gate *counts*; that bug printed `10/60/1458/56456/7552`
for `n = 4`).

Validated against published exact counts; the program exits non-zero on a
mismatch:

```text
n = 3 (256 functions), sizes 1..5 (published, leaf-labeled):
    8  30  114  80  24                       sum = 256    PASS
n = 4 (65536 functions), sizes 1..8 (published, leaf-labeled):
    10  60  456  2474  10624  24184  24640  3088
                                             sum = 65536  PASS
```

The `n = 3` row is Seidler's exact count; the `n = 4` row is the
reviewer's independent enumeration and matches Knuth's circuits through
size 5.  An earlier draft of this probe (the level-set BFS) is what exposed
the layer/count conflation; the rewrite is the corrected oracle.

## Probe 3 — `mcsp_probe_sharing.rs` (gate-sharing regression test)

The reviewer's regression test: distinguish **depth**, **formula size**, and
**DAG size**, which an earlier probe conflated.  Three parts.

**Part A — formula oracle.**  The same size-class Dijkstra as Probe 2, at
`n = 4`; reproduces `10 60 456 2474 10624 24184 24640 3088` (sum `65536`).

**Part B — available-set DAG search.**  State = the sorted set of canonical
tables available so far, starting from the five leaves; one step adds one
gate (a pair plus one of the ten ops), canonicalizing the new wire.  Dedup
on states.  This is sharing-aware: a gate may read any earlier gate's output
for free.  Verified:

```text
DAG<=4  ==  formula<=4   (13624 functions, both, SET equality)
DAG<=5  ==  formula<=5   (37808 functions, both, SET equality)
```

The two cardinalities are the same fact in the two size labelings:
`13624` is the cumulative through four gates (published size 5), `37808`
through five gates (published size 6).  Formula and DAG size agree exactly
up to five gates and first diverge at six.

**Part C — the witness.**  A function with DAG size 6 but formula size 7,
i.e. one of the `25008 − 24640 = 368` functions that sharing helps:

```text
w = 0x377a
  g1: AND(~x3, ~x2)  -> 0x000f      (NOR of x2, x3)
  g2: AND(~g1, ~x1)  -> 0x3330      (g1 fans out to g2 and g3)
  g3: XOR(g1, ~x0)   -> 0x555a
  g4: OR (~x3, ~x2)  -> 0x0fff
  g5: AND(g4, g3)    -> 0x055a
  g6: OR (g5, g2)    -> 0x377a      = target
```

`g1` is reused by `g2` and `g3` — a fan-out no formula (tree) can replicate.
All assertions pass: the six gates evaluate to `0x377a`; `w ∉ formula≤6`,
`w ∈ formula≤7`, `distF[w] = 7`; the six-gate DAG gives `min_dag_size = 6`.
Because `DAG≤5 == formula≤5` was verified as a *set* equality, `w ∉ formula≤5`
also rules out any 5-gate DAG for `w` — the "not 5-DAG-reachable" clause of
the regression spec, without a separate SAT call.

**Parity check (depth vs count).**  `parity4 = 0x6996 = x0⊕x1⊕x2⊕x3` needs
3 gates but only depth 2 (`(x0⊕x1) ⊕ (x2⊕x3)`), formula size 3.  This is
the check that depth is measured separately from gate count: a depth-2
circuit can still need three gates.

Build/run:

```powershell
rustup run stable-x86_64-pc-windows-gnu rustc -O mcsp_probe_sharing.rs -o mcsp_probe_sharing.exe
.\mcsp_probe_sharing.exe        # RESULT: ALL PASS
```

The frozen witness and its six gates are also written to
[`mcsp_sharing_fixture.txt`](mcsp_sharing_fixture.txt) so the regression can
be re-checked without recompiling.

## Literature cross-check

| size (gates) | formula (tree) | DAG (circuit) | source |
|---|---|---|---|
| 0 | 10 | 10 | leaves |
| 1 | 60 | 60 | |
| 2 | 456 | 456 | |
| 3 | 2474 | 2474 | |
| 4 | 10624 | 10624 | |
| 5 | 24184 | 24184 | agrees through here |
| 6 | 24640 | **25008** | first divergence, gap 368 |
| 7 | 3088 | 2720 | |

Knuth–Saarinen–Seidler (2023) give the exact `n = 4` counts; Seidler gives
the `n = 3` row `8 30 114 80 24`.  The probes reproduce every entry.  The
368-function gap at six gates is exactly the window the witness `0x377a`
falls in.

## Limits

- These are **fixed-`n` base checks** of the size machinery (`n = 3, 4`),
  not asymptotic MCSP lower bounds.  What they certify is that the size
  definitions the Lean file uses compute the published values and that
  depth, formula size, and DAG size are genuinely three different notions.
  The asymptotic side of the magnification theorem is carried by the cited
  obligations in [`obligations.md`](obligations.md), not by these probes.
- The DAG search dedups states and sweeps depth 5–6 lazily, so it exhibits
  *one* witness rather than enumerating all 368.  The set equalities at
  ≤4 and ≤5 gates are exhaustive.