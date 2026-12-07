<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M1C (additive simulation bound, `hU` eliminated)
-->

# M1C report — the `hU` residual: an additive simulation bound

**Result:** `M1B.streamingToTiedOneTapeSim` needed `hU : ∀ n, 4 ≤ updateTime n`.
The same construction now yields the **additive** bound

```
steps ≤ 2^n * updateTime n + (2^n + 2)
```

under `hK` alone (`streamingToTiedOneTapeSim_add`).  Hence `hU` is eliminated
from the simulation itself; it survives only in the *multiplicative* A2 shape,
where it is provably tight at `n = 0` (`mul_at_zero_iff`).

## 1. Where `hU` was used (exact site)

In `M1B.streamingToTiedOneTapeSim`, the step bound is the last `calc`:

```lean
show 2 * 2 ^ n + 2 ≤ 2 ^ n * M.updateTime n
calc 2 * 2 ^ n + 2 ≤ 2 * 2 ^ n + 2 * 2 ^ n := by omega
  _ = 4 * 2 ^ n := by omega
  _ ≤ M.updateTime n * 2 ^ n := Nat.mul_le_mul_right _ hu
  _ = 2 ^ n * M.updateTime n := Nat.mul_comm _ _
```

`hU` is used only to replace the factor `4` by `updateTime`.  It is tight:
`mul_at_zero_iff u : (2 * 2^0 + 2 ≤ 2^0 * u) ↔ 4 ≤ u`.  But `workPos` +
`workOk` already give `1 ≤ updateTime`, and

```lean
two_mul_add_two_le (N u) (hu : 1 ≤ u) : 2 * N + 2 ≤ N * u + (N + 2)
```

is the additive replacement.  The construction (`simOTM`, `simInit`,
`steps = 2N + 2`, the tie proof via `runHalt`/`ctrl_ge_before`/`preFold_lt`) is
byte-for-byte `M1B`'s; only this arithmetic changes.

## 2. Theorem inventory + verbatim `#print axioms`

| Declaration | Statement |
|---|---|
| `two_mul_add_two_le` | `1 ≤ u → 2N + 2 ≤ N·u + (N + 2)` |
| `mul_at_zero_iff` | `(2·2^0 + 2 ≤ 2^0·u) ↔ 4 ≤ u` (the `hU` usage is tight) |
| `add_le_double_mul` | `1 ≤ N → 3 ≤ u → N·u + (N+2) ≤ 2·(N·u)` |
| `streamingToTiedOneTapeSim_add` | `hK → ∃ Tz, ∀ n Tarr, steps ≤ 2^n·updateTime n + (2^n + 2)` |
| `streamingToTiedOneTapeSim_double` | `hK → (∀ n, 3 ≤ updateTime n) → ∃ Tz, steps ≤ 2·(2^n·updateTime n)` |
| `toy_sim_realized_add` | the `M1` toy satisfies the additive bound, no `hU` |
| `toy_sim_realized_double` | the toy gets the factor-2 bound, no `hU` |
| `OpenPremise_M1_add` | the `OTM2` additive open premise (a `def`, not an axiom) |
| `openPremise_M1_add_holds` | **`OpenPremise_M1_add` is proved** |
| `openPremise_M1_add_implies_target` | its target-shape consequence |

Verbatim `#print axioms` (final build):

```
'M1C.two_mul_add_two_le' depends on axioms: [propext, Quot.sound]
'M1C.mul_at_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'M1C.add_le_double_mul' depends on axioms: [propext, Quot.sound]
'M1C.streamingToTiedOneTapeSim_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'M1C.streamingToTiedOneTapeSim_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'M1C.toy_sim_realized_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'M1C.toy_sim_realized_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'M1C.OpenPremise_M1_add' depends on axioms: [propext]
'M1C.openPremise_M1_add_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'M1C.openPremise_M1_add_implies_target' depends on axioms: [propext]
```

All std3-or-weaker.  `openPremise_M1_add_implies_target` lists `[propext]`
because its axiom-carrying premise `h` is an argument, not a dependency of the
proof term.  Zero new `axiom`/`sorry`/`opaque`/`unsafe`/`maxHeartbeats`.

## 3. Compile evidence

```
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
lean -o paper2\M1C.olean paper2\M1C.lean
```

Final successful run: **exit 0, Stopwatch 1009 ms** (165 lines).

## 4. How this feeds the corollary chain

The A2-tied interface asks for the multiplicative `steps ≤ 2^n * updateTime n`.
The additive theorem is one step away:

* unconditionally: `steps ≤ N·u + (N + 2)`, i.e. the A2 budget plus `O(N)`;
* for `3 ≤ updateTime`: `steps ≤ 2·(N·u)` (`streamingToTiedOneTapeSim_double`)
  — a factor-2 A2 bound under a strictly weaker hypothesis than `M1B`'s `hU`;
* for `4 ≤ updateTime`: `M1B`'s exact multiplicative bound (already proved
  there, not reproved here).

So any downstream corollary that can absorb an additive `O(N)` (or a factor 2)
plug the additive simulation in without `hU`; a corollary that needs the exact
A2 shape at `updateTime ≤ 3` cannot, and `mul_at_zero_iff` shows that is not an
artifact of the construction.

## 5. What remains (honest)

* **The OTM-version `OpenPremise_M1` is still not closed and cannot be by B4.**
  `OTM` absorbs every control `≥ 1`, so a running machine is effectively
  one-state; the `OTM2` analogue is what `M1B`/`M1C` prove.  There is no
  `OTM2 → OTM` simulation in the development that would transfer the result.
* The additive bound does not remove the need for `hU` in the *exact*
  multiplicative statement (`mul_at_zero_iff`), only in the simulation and in
  the factor-2 form.
* `hK` (bounded streaming state) remains a genuine hypothesis of this route;
  it is not implied by A1 either.

No `P = NP` / `P ≠ NP` claim is made.

<!--
Copyright (C) 2026 Adi (Noor Tauqir) — Licensed under AGPLv3.
-->
