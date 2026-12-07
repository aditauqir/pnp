# Paper 2 — M3 (regime formalization)

**Build 2, Milestone 3, item 2** — the `sRat` / CHMY regime, model-independent.
Owner: Adi (Noor Tauqir).  File: `paper2/M3.lean` (new, 985 lines); this report.
Imports only `paper1.magnification` (no OTM2/M2B dependency).

License: GNU Affero General Public License v3.0 only (AGPL-3.0-only).
No `axiom`, `sorry`, `opaque`, `unsafe`, or `maxHeartbeats`; every theorem's
axioms are among `propext`, `Classical.choice`, `Quot.sound` (verbatim prints
below).  UTF-8 without BOM.  No git mutation.

---

## 1. `sRat` arithmetic (`sRat 1 b n = max n (2^{ceil(n/b)})`)

`paper1/magnification.lean` L681 defines
`sRat a b n = max n (2^((a*n + (b-1))/b))`.

| name | statement | axioms |
|---|---|---|
| `sRat_max_inactive` | `b ≥ 1`, `n ≥ b(2b+4)` ⇒ `max n (2^((n+b−1)/b)) = 2^((n+b−1)/b)` | `[propext, Quot.sound]` |
| `sRat_max_inactive_S` | the same in `sRat` form: `sRat 1 b n = 2^((n+b-1)/b)` | `[propext, Quot.sound]` |
| `sRat_max_inactive_exists` | `∃ n₀, ∀ n ≥ n₀, sRat 1 b n = 2^((n+b-1)/b)` (witness `n₀ = b(2b+4)`) | `[propext, Quot.sound]` |
| `sRat_one_one` | `max n (2^n) = 2^n` | none |
| `sRat_one_one_S` | `sRat 1 1 n = 2^n` (all `n`) | `[propext]` |
| `ceil_mul_ge` | `n ≤ b*((n+b−1)/b)` (`b ≥ 1`) | `[propext, Quot.sound]` |
| `sRat_exponent_bounds` | `n ≤ b*e ∧ e*b ≤ n+b−1`, `e = (n+b−1)/b` | `[propext, Quot.sound]` |

The threshold is explicit: **`n₀(b) = b·(2b+4)`** (for `b ≥ 1`).
The proof is a two-line domination: writing `q = n/b`, `n ≥ b(2b+4)` gives
`q ≥ 2b+4`; a discrete induction proves `b(q+1) ≤ 2^q`, hence
`n ≤ b(q+1) ≤ 2^q = 2^{n/b} ≤ 2^{ceil(n/b)}`.  No `Nat.find`/choice is used
for the threshold.

**Correction to the prompt's small check.**  `sRat 1 4 1` is **2**, not 3:
`(1·1 + 3)/4 = 1`, so `max 1 (2^1) = 2`.  The max is active at `n = 3`:
`sRat 1 4 3 = max 3 (2^1) = 3` (`sRat_check_max_active`).

## 2. The `mu`-dictionary

With `N = 2^n` and `s = 2^e` (`e = ceil(n/b)`), the two sides
`n ≤ b·e` and `e·b ≤ n+b−1` say

```
e/n ∈ [1/b, 1/b + 1/n − 1/n²] ,      i.e.  s = N^{mu},  mu = 1/b + O(1/n).
```

| name | statement | axioms |
|---|---|---|
| `sRat_mu_dictionary` | `e = (n+b−1)/b` and `sRat 1 b n = 2^e` ⇒ `n ≤ b·e ∧ e·b ≤ n+b−1` | `[propext, Quot.sound]` |

This is the formal `mu = 1/b` slice of the CHMY curve.  For `b ≥ 2`,
`mu ≤ 1/2`; for `b = 4`, `s = N^{1/4}` (the M3 target slice).

## 3. The counting argument

Paper 1's gate model: a circuit is a list of `Gate` (`const b | var i |
and2 a b | or2 a b | not1 a`), `wfCircuit` requires references only to earlier
positions, size is `gs.length`, and `MCSP n s T` says `T.size = 2^n` and some
`gs` with `gs.length ≤ s`, `gs.wfCircuit = true` computes all `2^n` rows
(`magnification.lean` L79–165).

**The exact bound.**  For a size-`s` circuit over `n` variables:

* canonicalize `var i` with `i ≥ n` to `const false` (`canonGate`); this
  preserves `wfCircuit` and the value of every gate (`evalCircuit_canon`);
* encode each canonical gate by **three digits** `[tag, arg1, arg2]`
  (`Gate.digits`), all `< D := n+s+6` (tags `< 6`; `var < n`; references
  `< s`);
* a circuit of length `k ≤ s` becomes a digit list of length `3k ≤ 3s`;
  `encList` injects such lists into `Nat`, and `encList_lt` gives the value
  `< 2·D^{3s+1}`;
* hence, for **any** `Nodup` list of pairwise-distinct canonical circuits,
  its length is `≤ 2·(n+s+6)^{3s+1}`.

The number of `n`-variable truth tables is `2^{2^n}` (`tables n`, enumerated
by `x < 2^{2^n}` and `Nat.testBit`; distinctness is `tableList_inj` via
`Nat.eq_of_testBit_eq`).  If every table had a size-`s` circuit, choosing one
canonical witness per table would inject `tables n` into the circuit codes
(`num_tables_le_of_all_mcsp`).  Therefore

| name | statement | axioms |
|---|---|---|
| `num_tables_le_of_all_mcsp` | all tables have size-`s` circuits ⇒ `(tables n).length ≤ 2(n+s+6)^{3s+1}` | std3 |
| `exists_hard_table` | `2(n+s+6)^{3s+1} < 2^{2^n}` ⇒ `∃ T, T.size = 2^n ∧ ¬MCSP n s T` | std3 |
| `hard_table_sRat` | `b ≥ 2`, `n ≥ 40` ⇒ `∃ T, T.size = 2^n ∧ ¬MCSP n (sRat 1 b n) T` | std3 |
| `hard_table_muSlice` | at `s = muSlice a b n = 2^{(a·n)/b}`, conditional on the counting inequality | std3 |

The counting instantiation for `sRat` is a genuine arithmetic theorem
(`counting_ineq_sRat`, `n ≥ 40`, `b ≥ 2`), not a hypothesis: it bounds
`s = sRat 1 b n ≤ n·2^{n/2+1}`, `D ≤ 2^{n+3}`, `3s+1 ≤ n·2^{n/2+3}`, and
uses the kernel-proved growth lemmas `128n² ≤ 2^{n/2}` (`n ≥ 40`) and
`n ≤ 2^{n/4}` to get the exponent `≤ 2^{n−2} < 2^n`.

Small kernel checks: `sRat 1 4 16 = 16`, `sRat 1 4 17 = 32` (the ATTACK1 B3
pair), `sRat 1 2 8 = 16`, `sRat 1 4 3 = 3`, `sRat 1 4 1 = 2`,
`sRat 1 1 8 = 2^8`; `muSlice 1 2 8 = 16`, `muSlice 3 4 8 = 64`.

**The `mu`-near-1 slice.**  For `s = 2^{mu·n}` with any fixed `mu < 1`,
`2(n+s+6)^{3s+1} < 2^{2^n}` holds for all sufficiently large `n`
(`3s·O(n) = O(n·2^{mu n}) << 2^n`), so `exists_hard_table` applies there too.
The kernel check at the small instance `n = 8`, `mu = 3/4` shows the coarse
count is already `> 2^256` (`counting_check_mu_near_one`); that is a small-`n`
artifact, not a failure for fixed `mu < 1` at large `n`.  The non-trivial
CHMY obstruction is elsewhere — see §4.

## 4. The exact CHMY step at `mu` near 1

The relevant CHMY paper is **Cheraghchi–Hirahara–Myrisiotis–Yoshida**,
*One-tape Turing machine and branching program lower bounds for MCSP*,
STACS 2021, LIPIcs 187, 23:1–23:19 (ECCC TR20-103; ToC 38 (2024) 868–899).
The key steps (checked against the ECCC full version, §2.6, Prop. 7,
Lemmas 13–14, Theorems 2–3/15):

1. **Counting (Proposition 7).**  For `s(n) = o(2^n/n)`,
   `Pr_{x∈{0,1}^{2^n}}[CC(x) ≥ s(n)] = o(1)`: a random truth table is a **NO**
   instance of `MCSP[s(n)]`.
2. **Reduction/lower bound (Lemmas 13–14).**  If there is a *local*
   hitting-set generator (or local PRG) `G : {0,1}^{s(n)} → {0,1}^{2^n}`
   — local means every output of `G` has circuit complexity `≤ s(n)`, i.e.
   lies in `MCSP[s(n)]` — that fools the class `C`, then `MCSP[s(n)] ∉ coC`
   (and `∉ BPTIME1[t]` for the PRG version).  Proof: the range of `G` is in
   the YES set, a random string is in the NO set with probability `1−o(1)`,
   so a decider would accept the range and reject random strings, contradicting
   the generator's security.
3. **The `mu`-near-1 regime.**  `MCSP[2^{mu n}]` with `1/2 < mu < 1` is handled
   by *local PRGs for read-once oblivious branching programs* (Theorems 20/23
   of the full version), not by the counting alone.  Their Theorem 2 gives
   some `0 < mu < 1` with `MCSP[2^{mu n}] ∉ BPTIME1[N^{1.99}]`; Theorem 3/15
   gives, for every `1/2 < mu < 1`, a nearly quadratic lower bound
   `N^{2mu−o(1)}` against one-tape oracle randomized machines with short
   queries.  This is the “almost-linear / `mu` near 1” regime.

**Versus this file.**  `exists_hard_table` formalizes exactly step 1: the
counting half, producing *some* table outside `MCSP n s`.  It does **not**
formalize the local HSG/PRG of step 2, so it does not give a lower bound
against an algorithm/machine class.  At the `sRat` slice `s = N^{1/b}`
(`mu = 1/b ≤ 1/2`) the counting is unconditional (`hard_table_sRat`); at the
`mu`-near-1 slice the same counting gives a hard table, but the CHMY lower
bound additionally needs the local generator.  This is the precise boundary
between what M3 formalizes and what CHMY use.

The other paper in this area, **CHOPRS** = Chen–Hirahara–Oliveira–Pich–
Rajgopal–Santhanam, *Beyond Natural Proofs: Hardness Magnification and
Locality*, ITCS 2020, LIPIcs 151, 70:1–70:48, is a *different* paper: its
Theorem 1 gives equivalences for approximate/worst-case MCSP against
**almost-linear size** circuits (no natural proofs, learning, PRFs), and
its locality barrier (Theorem 2) explains why lower-bound techniques extend
to small-fan-in oracle circuits.  It is not the one-tape `2^{mu n}`,
`mu > 1/2` result.

## 5. Attribution flag: is “CHMY” = CHOPRS?

**Verdict: no.**  “CHMY” is the standard shorthand for
**Cheraghchi–Hirahara–Myrisiotis–Yoshida**, STACS 2021 (above); “CHOPRS” is
Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam, ITCS 2020.  Paper 1 has no
bibliographic item named “CHMY”: its bib keys are `os18`, `mmw19`, `ops21`,
etc.  M4's source-legitimacy pass should add a new bibitem for CHMY
(STACS 2021 / ECCC TR20-103 / ToC 2024) and must **not** cite CHOPRS as
“CHMY”.  The Build-2 phrasing “CHMY (`MCSP[2^{mu n}]`, `mu` near 1)” matches
CHMY; the “almost-linear size / locality” language matches CHOPRS.  Both are
legitimate sources, but they are distinct.

## 6. Scope notes for items 1 and 3 (post-M2B)

* **What this file gives item 1 (1-pass / state-bounded OTM2).**  The
  exponent dictionary `s = N^{mu}` with `mu = 1/b`, and the counting side
  `∃ T, ¬MCSP n (sRat 1 b n) T` for `b ≥ 2`, `n ≥ 40`.  Together with M2B's
  crossing-sequence machinery the `sRat` slice is the natural
  `s = N^{1/b}` target.  What is still missing for a machine lower bound is
  the `McspSpliceHard` premise: that the *specific* spliced tables produced
  by the reduction have circuit complexity `> s`.  Counting gives existence
  of hard tables, not hardness of those tables; CHMY bridge this with a local
  HSG/PRG.
* **What this file gives item 3 (the stall).**  The counting inequality
  `2^{2^n} > 2(n+s+6)^{3s+1}` holds for the `sRat` slice and for every fixed
  `mu < 1` at large `n`, so the *cardinality* side of the CHMY argument is
  available.  The precise stall is not that inequality; it is the
  splice-hardness premise at every one of the `2m+1` boundaries, which is a
  complexity lower bound, not a counting fact.  In the M2/M2B palindrome
  argument `hrej` was free (cross-splices are structurally non-palindromes);
  against MCSP it becomes “the spliced table has no size-`s` circuit”, which
  must be proved (or obtained from a generator) rather than counted.

## 7. Compile evidence (M3 round 1 final)

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
lean paper2\M3.lean
$code = $LASTEXITCODE; $sw.Stop(); "EXIT=$code ELAPSED_MS=$($sw.ElapsedMilliseconds)"
```

**EXIT=0, ELAPSED_MS=1795** (warm).  985 lines, 0 errors, 0 `sorryAx`,
**34 `#print axioms` lines, all ⊆ `{propext, Classical.choice, Quot.sound}`**
(the non-std3 filter is empty).  UTF-8 without BOM; watermark
“Paper 2 — M3 (regime formalization)” and “Adi (Noor Tauqir)” present;
forbidden-token grep only hits the doc comment.

Verbatim `#print axioms`:

```
'M3.sRat_max_inactive' depends on axioms: [propext, Quot.sound]
'M3.sRat_one_one' does not depend on any axioms
'M3.ceil_mul_ge' depends on axioms: [propext, Quot.sound]
'M3.sRat_max_inactive_S' depends on axioms: [propext, Quot.sound]
'M3.sRat_max_inactive_exists' depends on axioms: [propext, Quot.sound]
'M3.sRat_one_one_S' depends on axioms: [propext]
'M3.sRat_exponent_bounds' depends on axioms: [propext, Quot.sound]
'M3.sRat_mu_dictionary' depends on axioms: [propext, Quot.sound]
'M3.sRat_check_16' does not depend on any axioms
'M3.sRat_check_17' does not depend on any axioms
'M3.sRat_check_2_8' does not depend on any axioms
'M3.sRat_check_max_active' does not depend on any axioms
'M3.sRat_check_one' does not depend on any axioms
'M3.sRat_check_one_one' does not depend on any axioms
'M3.muSlice_half_check' does not depend on any axioms
'M3.muSlice_near_one_check' does not depend on any axioms
'M3.hard_table_muSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.hard_table_sRat' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.counting_check_mu_half' does not depend on any axioms
'M3.counting_check_mu_near_one' does not depend on any axioms
'M3.encList_inj' depends on axioms: [propext, Quot.sound]
'M3.encList_lt' depends on axioms: [propext, Quot.sound]
'M3.nodup_map' depends on axioms: [propext, Quot.sound]
'M3.canonGate_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.evalCircuit_canon' depends on axioms: [propext]
'M3.circuitDigits_inj' depends on axioms: [propext, Quot.sound]
'M3.tableList_inj' depends on axioms: [propext, Quot.sound]
'M3.tables_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.num_tables_le_of_all_mcsp' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.exists_hard_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.poly128' depends on axioms: [propext, Quot.sound]
'M3.n_le_two_pow_quarter' depends on axioms: [propext, Quot.sound]
'M3.sRat_bound' depends on axioms: [propext, Quot.sound]
'M3.counting_ineq_sRat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 8. Red-team notes

* **Is `sRat 1 4 1 = 3`?**  No — it is `2`; the prompt's instance is off by
  the ceiling.  The max-active example is `n = 3` (`3`); both are kernel
  checked.
* **Is the counting bound too weak?**  The base `D = n+s+6` and the
  three-digit gate encoding are deliberately loose (roughly `3·` the shannon
  exponent, plus `log n`); the arithmetic is still strong enough for every
  fixed `mu < 1` at large `n`, which is what the CHMY counting needs.
* **Is `exists_hard_table` vacuous?**  No: it is the standard
  random-function/`CC` counting, and the instantiation `hard_table_sRat`
  proves the inequality for `n ≥ 40`, `b ≥ 2`; `hard_table_muSlice` is
  conditional because the kernel cannot decide the huge powers, not because
  the statement is false.
* **Does the file use `haltAbsorb`/OTM2?**  No.  It imports only
  `paper1.magnification`; `Gate`, `evalCircuit`, `MCSP`, `sRat` are the
  Paper-1 definitions.

---

Copyright (C) 2026 Adi (Noor Tauqir).  Licensed under the GNU Affero General
Public License, version 3 (AGPL-3.0-only).
