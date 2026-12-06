# Circuit witnesses (Lean-certified)

<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

Machine-checked, fixed-`n` MCSP witnesses for the 4-input functions profiled
in [`../final_solution/magnification/probe_results.md`](../final_solution/magnification/probe_results.md).

Each `witness_<hex>.lean` block is **not** a standalone module.  It is checked
by concatenating it onto `final_solution/magnification/magnification.lean`,
which supplies `Gate`, `List.wfCircuit`, `evalCircuit`, `decodeRow`, and
`MCSP`:

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$main = [System.IO.File]::ReadAllText("final_solution\magnification\magnification.lean")
$w    = [System.IO.File]::ReadAllText("witnesses\witness_0x377a.lean")
$enc  = New-Object System.Text.UTF8Encoding($false)
[System.IO.File]::WriteAllText("$env:TEMP\witness_check.lean", $main + $w, $enc)
lean "$env:TEMP\witness_check.lean"        # EXPECTED: exit 0
```

Swap `witness_0x377a.lean` for `witness_0x6996.lean` or `witness_0x29d6.lean`
for the second/third witness.
The block does not `import Std` (that would duplicate the header); each block
ends with `#print axioms <theorem>`.

## Statements proved

All three are of the form `MCSP 4 s T` with `T` the 16-entry truth table of the
target, entry `r` = output on `decodeRow 4 r` (little endian, bit `r` of the
hex value).

| theorem | statement | gate-list length | witness file |
|---|---|---|---|
| `Witness0x377a.mcsp_0x377a` | `MCSP 4 18 T` | **18** | `witness_0x377a.lean` |
| `Witness0x6996.mcsp_0x6996` | `MCSP 4 19 T` | **19** | `witness_0x6996.lean` |
| `Witness0x29d6.mcsp_0x29d6` | `MCSP 4 21 T` | **21** | `witness_0x29d6.lean` |

Each block proves, for its exhibited `gs : List Gate`:

- `T.size = 2 ^ 4` (`decide`);
- `gs.length = s` and hence `gs.length ≤ s` (`decide`);
- `gs.wfCircuit = true` — every gate references only strictly earlier positions
  (`decide`);
- all 16 row equalities `evalCircuit 4 gs (decodeRow 4 r) = T[r]!`.

### Row-check method

The 16 row equalities are packaged as one `Fin 16` quantifier,

```lean
theorem rows : ∀ r : Fin 16, evalCircuit 4 gs (decodeRow 4 r.val) = T[r.val]! := by
  decide
```

`decide` runs the whole thing as a single closed kernel computation (the gate
list is concrete, `decodeRow` uses `Nat.testBit`, `evalCircuit` folds the list).
A one-line bridge `rows'` turns `∀ r : Fin 16` into the
`∀ r < 2 ^ 4` shape `MCSP` expects.  No `native_decide`, no `simp` lemmas, no
`sorry`.

### Axioms

`#print axioms` reports exactly:

```
'Witness0x377a.mcsp_0x377a' depends on axioms: [propext]
'Witness0x6996.mcsp_0x6996' depends on axioms: [propext]
'Witness0x29d6.mcsp_0x29d6' depends on axioms: [propext]
```

No new axioms, no `sorry`, no `native_decide`/`Lean.trustCompiler`.

## Netlists (Lean basis `{const, var, and2, or2, not1}`)

Lean has no XOR/NOR gate, so the RTL gates are expanded:

- `NOR(a,b) = not1 (or2 a b)`
- `XOR(a,b) = or2 (and2 a (not1 b)) (and2 (not1 a) b)`

**`0x377a`** — 6-gate RTL DAG becomes an 18-entry Lean list.  `g1` fans out to
`g2` and `g3`; `not1 g1` is shared; `XOR(g1, ~x0)` uses `x0` directly for
`not1 (not1 x0)`.  Positions: vars `0..3`, negations `4..7`,
`or2 2 3` at 8, `g1 = not1 8` at 9, `~g1` at 10, `g2 = and2 10 5` at 11,
`XOR(g1,~x0) = or2 (and2 9 0) (and2 10 4)` at 14, `g4 = or2 7 6` at 15,
`g5 = and2 15 14` at 16, `g6 = or2 16 11` at 17 (output).

**`0x6996`** — parity4 XOR tree, 3 RTL XOR gates becomes a 19-entry Lean list:
`p = x0 XOR x1` (positions 8–10), `q = x2 XOR x3` (11–13), `~p,~q` (14–15),
`p XOR q` (16–18, output).

**`0x29d6`** — 5-gate RTL list (`XOR(~x3,~x2)`, `OR(~x2,~x1)`, `XOR(g1,~x1)`,
`AND(g2,~x0)`, `XOR(g4,g3)`) becomes a 21-entry Lean list: the XOR expansions
share the negation entries, and no gate output is reused anywhere, so the Lean
list is formula-shaped as well.  Exact positions: `d0x29d6_report.md`.

## Table

`min_tree`/`min_dag` are gate counts in the **RTL probe basis** (the ten
non-degenerate binary Boolean functions `{a&b, a&~b, ~a&b, ~a&~b, a|b, a|~b,
~a|b, ~a|~b, a^b, a^~b}` plus free `NOT`/constants, leaf-labeled as in
Knuth–Saarinen–Seidler); see `probe_results.md`.  The `Lean list` column is the
length of the witness netlist in the Lean basis `{and2, or2, not1, const, var}`,
which counts every variable, negation, and gate entry.  `ice40_lut4` was measured with `yosys synth_ice40` (stage 3 of
`verify.ps1`); all three targets map to a single `SB_LUT4` — a mapping fact,
not a complexity measure.

| target_hex | n | basis | min_tree | min_dag | ice40_lut4 | lean_checked | lower_bound_method |
|---|---|---|---|---|---|---|---|
| `0x377a` | 4 | RTL-10op | 7 | 6 | 1 | YES | exhaustive formula-size Dijkstra + DAG≤5 ≡ formula≤5 set equality (Probe 3, Parts A–B) |
| `0x6996` | 4 | RTL-10op | 3 | 3 | 1 | YES | XOR-tree depth/count check (Probe 3, parity) |
| `0x29d6` | 4 | RTL-10op | 5 | 5 | 1 | YES | formula-size oracle = 5 + available-set DAG BFS exhausts all depth ≤ 4 (`search/d0x29d6/`) |

`0x377a` is the sharing witness: DAG size 6 but formula size 7 (one of the
368-function gap at six gates); `g1` is reused by `g2` and `g3`, a fan-out no
tree can replicate.  The Lean list length (18) and the RTL DAG size (6) are
different size measures in different bases and are not meant to agree.

## `0x29d6` (landed)

The concat-hard slot is filled: `0x29D6` (maximum concatenation rank `R = 19`
in Probe 1) has minimum tree size 5 and minimum DAG size 5, via
`search/d0x29d6/dag0x29d6.rs` (formula-size oracle 5; the available-set DAG BFS
expands every state of depth ≤ 3, so every available-set of depth ≤ 4 was
checked and the target is absent — no ≤4-gate DAG).  Its 5-gate list reuses no
gate output, so it is also a 5-gate formula; in the Lean basis it is
`witness_0x29d6.lean` (`MCSP 4 21 T`, 21 entries, `[propext]` only).  Record:
`d0x29d6_report.md`.

## Epistemic guardrail

A Lean witness proves an **exact fixed-`n` upper bound**: `MCSP n s T` for the
exhibited `s`, i.e. it exhibits a netlist of that size.  It is **not** an
asymptotic lower bound, **not** a separation, and **not** a `P ≠ NP` claim.
The lower-bound side (`min_dag`/`min_tree`) lives in the probe artifacts and is
stated in a different gate basis; the asymptotic magnification content is
carried by the cited obligations in `../final_solution/magnification/obligations.md`.
