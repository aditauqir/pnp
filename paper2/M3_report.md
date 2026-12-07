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

The threshold `n₀(b) = b·(2b+4)` and `n ≥ 40` are **sufficient, not tight**.
Exact last active `n` (where `2^{ceil(n/b)} < n`): `b = 2`: none (inactive for
all `n ≥ 1`); `b = 4`: `12`; `b = 8`: `40`; `b = 10`: `50`.  The counting
crossover is `n = 10` (`b = 2`) / `n = 7` (`b ≥ 3`), not `40`.  The two
thresholds serve different purposes: `n₀(b)` is for max-inactivity, `40` is
for the coarse counting arithmetic.  Kernel checks: `sRat 1 8 40 = 40`
(max active), `sRat 1 4 12 = 12` / `13 → 16`, `sRat 1 10 50 = 50` / `51 → 64`,
`sRat 1 2 12 = 64`.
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
e/n ∈ [1/b, 1/b + (b−1)/(b·n)] ,      i.e.  s = N^{mu},  mu = 1/b + O(1/n).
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
| `hard_table_sRat` | `b ≥ 2`, `n ≥ 40`, `b(2b+4) ≤ n` ⇒ `∃ T, T.size = 2^n ∧ ¬MCSP n (sRat 1 b n) T` | std3 |
| `hard_table_sRat_mu` | the same plus `sRat 1 b n = 2^e` and `n ≤ b·e`, `e·b ≤ n+b−1` (`e = ceil(n/b)`) — the `µ = 1/b` package | std3 |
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
STACS 2021, LIPIcs 187, 23:1–23:19 (ECCC TR20-103; Theory of Computing
Systems 68(4):868–899 (2024)).  The key steps (LIPIcs numbering; the ECCC
full version numbers the counting as Prop. 7):

1. **Counting (Proposition 8; ref. [36] = Shannon 1949).**  For
   `s(n) = o(2^n/n)`,
   `Pr_{x∈{0,1}^{2^n}}[CC(x) ≥ s(n)] = o(1)`: a random truth table is a **NO**
   instance of `MCSP[s(n)]`.
2. **Reduction/lower bound (Definition 13 + Lemmas 14–15).**  If there is a
   *local* hitting-set generator (or local PRG) `G : {0,1}^{s(n)} → {0,1}^{2^n}`
   — local means every output of `G` has circuit complexity `≤ s(n)`, i.e.
   lies in `MCSP[s(n)]` — that fools the class `C`, then `MCSP[s(n)] ∉ coC`
   (and `∉ BPTIME1[t]` for the PRG version).  Proof: the range of `G` is in
   the YES set, a random string is in the NO set with probability `1−o(1)`,
   so a decider would accept the range and reject random strings, contradicting
   the generator's security.
3. **The `mu`-near-1 regime.**  `MCSP[2^{mu n}]` with `1/2 < mu < 1` is handled
   by *local PRGs for read-once oblivious branching programs* (Theorem 21 +
   Corollary 23 of the full version), not by the counting alone.  Their
   Theorem 2 gives some `0 < mu < 1` with `MCSP[2^{mu n}] ∉ BPTIME1[N^{1.99}]`,
   and the text says the constant is chosen **close to 1**; Theorem 3/16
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
  `∃ T, ¬MCSP n (sRat 1 b n) T` for `b ≥ 2`, `n ≥ 40` and
  `b(2b+4) ≤ n`.  Together with M2B's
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
  proves the inequality for `n ≥ 40`, `b ≥ 2`, `b(2b+4) ≤ n`; `hard_table_muSlice` is
  conditional because the kernel cannot decide the huge powers, not because
  the statement is false.
* **Does the file use `haltAbsorb`/OTM2?**  No.  It imports only
  `paper1.magnification`; `Gate`, `evalCircuit`, `MCSP`, `sRat` are the
  Paper-1 definitions.

---

# Round 2 (round-11 fixes + items 1/3)

`paper2/M3.lean` extended in place (1362 lines; round 1 was 985).  It now
imports `paper2.M2B` (round-2 gated) for item 1/3; no other file touched.

## R2. Round-11 fixes (phase A)

**A2 — `hard_table_sRat` hypothesis strengthening (IN PLACE).**  The old
signature `(hb : 2 ≤ b) (hn : 40 ≤ n)` is replaced by

```lean
theorem hard_table_sRat (b n : Nat) (hb : 2 ≤ b) (hn : 40 ≤ n)
    (hn2 : b*(2*b+4) ≤ n) :
    ∃ T : Array Bool, T.size = 2^n ∧ ¬ MCSP n (sRat 1 b n) T
```

The extra `hn2` is exactly max-inactivity.  Without it the conclusion can be
a polynomial statement: `sRat 1 8 40 = 40` (max active), so `b = 8, n = 40`
is *not* the `N^{1/b}` slice.  Added the `µ`-slice package:

```lean
theorem hard_table_sRat_mu (b n) (hb : 2 ≤ b) (hn : 40 ≤ n) (hn2 : b*(2*b+4) ≤ n) :
    sRat 1 b n = 2^((n+b-1)/b) ∧ n ≤ b*((n+b-1)/b) ∧
      ((n+b-1)/b)*b ≤ n+b-1 ∧ ∃ T, T.size = 2^n ∧ ¬MCSP n (sRat 1 b n) T
```

**A4 — exact error term.**  The `µ` interval is
`[1/b, 1/b + (b−1)/(b·n)]`, not `1/b + 1/n − 1/n²` (the latter is false for
`b > n`: `n=2, b=100`).  The report §2 now quotes the exact term.

**A5 — CHMY citations (pdftotext-verified).**  LIPIcs STACS 2021 numbering:
**Proposition 8** ([36] = **Shannon 1949**; ECCC full version numbers it
Prop. 7), **Definition 13 + Lemmas 14–15**, **Theorem 3 / Theorem 16**,
**Theorem 21 + Corollary 23**; journal **Theory of Computing Systems
68(4):868–899 (2024)** (not “ToC 38”).  The `µ` constant in Theorem 2 is
chosen **close to 1**.  Report §4/§5 updated; CHMY ≠ CHOPRS remains.

**A6 — thresholds labelled sufficient, not tight.**  `n₀(b) = b(2b+4)` and
`n ≥ 40` are sufficient.  Exact last active `n`: `b=2` none, `b=4` 12,
`b=8` 40, `b=10` 50; counting crossover `n=10` (`b=2`) / `n=7` (`b≥3`).
New kernel checks: `sRat 1 8 40 = 40`, `1 4 12 = 12`, `1 4 13 = 16`,
`1 10 50 = 50`, `1 10 51 = 64`, `1 2 12 = 64`.

New `#print axioms` (phase A):

```
'M3.sRat_check_8_40' does not depend on any axioms
'M3.sRat_check_4_12' does not depend on any axioms
'M3.sRat_check_4_13' does not depend on any axioms
'M3.sRat_check_10_50' does not depend on any axioms
'M3.sRat_check_10_51' does not depend on any axioms
'M3.sRat_check_2_12' does not depend on any axioms
'M3.hard_table_sRat_mu' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## R3. Item 1 (1-pass OTM2) and item 3 (MCSP stall)

### R3.1 Item 1: the 1-pass regime

`OnePass2 m : Prop` says every transition emits direction code `1` (right) or
`2` (stay).  `mm1` and `mm2` are verified 1-pass (`mm1_onePass`,
`mm2_onePass`; `mm2Step_dir` first).

* `onePass2_crossData_length_le_one` — every crossing sequence has length
  `≤ 1` (no left crossings; at most one right crossing).
* `nodup_short_one_le` — at most `1 + 2Q` pairwise-distinct length-`≤1`
  sequences (empty or one `(ctrl < Q, dir < 2)`).
* **`onePass2_palindrome_bound`** — `2^m ≤ 1 + 2Q`, constant in `m` and `T`.
* `onePass2_palindrome_log` — `m ≤ log₂(1 + 2Q)`.
* Parity (round-13, hy4 attack 1(d)): `2^m` even vs `1+2Q` odd ⇒ equality
  impossible; the bound is equivalent to `Q ≥ 2^{m−1}` — machine-checked as
  `onePass2_states_lower`.  Not tight, but asymptotically close to a
  hardwiring construction (`Q = O(m·2^m)`); no O(1)-state machine can
  satisfy the premises for growing `m`.
* `onePass2_palindrome_bound_T` — `2^m ≤ 1 + (T+1)·2Q` (the weaker form the
  BRIEF anticipates; no linear-in-`m` content: the sharp form is constant).
* Instance table (`#print` verified):

| machine | `Q` | `m` | `T` | 1-pass | `2^m ≤ 1+2Q` | crossing bound | `T ≥ 3m` |
|---|---|---|---|---|---|---|---|
| `mm1` | 11 | 1 | 5 | yes | `2 ≤ 23` | `2 ≤ 2·24^6` | `3 ≤ 5` |
| `mm2` | 35 | 2 | 8 | yes | `4 ≤ 71` | `4 ≤ 2·72^9` | `6 ≤ 8` |

The 1-pass result is thus *sharper* than the BRIEF's `2^m ≤ 1+(T+1)2Q`
suggestion: no `T` factor is needed.  The honest note is the opposite of
“linear in `m`”: for fixed `Q`, 1-pass machines cannot decide the family
beyond `m ≈ log₂(2Q)`.

### R3.2 Item 3: `McspSpliceHard` and the stall

Formalized scaffolding (all std3):

```lean
def tableOf (f : Nat → Bool) (n : Nat) : List Bool := (List.range (2^n)).map f
def tableArray (f : Nat → Bool) (n : Nat) : Array Bool := (tableOf f n).toArray
theorem tableArray_size : (tableArray f n).size = 2^n
theorem mcsp_tableArray_iff : MCSP n s (tableArray f n) ↔ ∃ gs, ... = (tableOf f n).getD r false
def McspSpliceHard (n s m : Nat) : Prop :=
  ∀ x y < 2^m, x ≠ y → ∀ p ≤ 2m,
    ¬ MCSP n s (tableArray (M2B.splice (M2B.palTape m x) (M2B.palTape m y) p) n)
```

`McspSpliceHard` is a **`def ... : Prop`, never an axiom**.  The `mcsp_tableArray_iff`
bridge is the List/`Nat → Bool`/`Array` conversion.

**Round-13 fix (hy4 attack 3).**  The original range `p < 4m` was
self-defeating: at `p = 4m−1` the splice *is* the member `palTape m x`
(cells `≥ 4m` are false in both tapes — kernel-checked `collapse_m1` /
`collapse_m2`, m=1,2), and at `p = 4m−2` it collapses whenever `x₀ = y₀`
(`collapse4m2`; at `p = 4m−2` with `x₀ ≠ y₀` it is still genuinely cross —
`cross4m2_cell7`).  The range `p ≤ 2m` is the genuine cross region: the
splice differs from member `x` on the reversed block (`rev y ≠ rev x`) and
from member `y` on the bit block (kernel-checked `cross_p2m_ne_member_x/y`),
and it is exactly the boundary the crossing machinery works at (`bnd = 2m`).

**Stall verdicts (S1–S3): all three are stated in this report; none is
formalized.**  The formalized part of item 3 is only the predicate + bridge.

* **S1 (splices of the `palTape` family are EASY).**  A splice
  `[x bits][1^{2m}][y-derived rev]` has a circuit of size
  `≤ c·n·m` (hardwire `x,y`: `2m` constants, `~2n` region comparisons,
  `~2n` mux/minterm glue per region cell).  For `n=40`, `b=2`, `m≤10` this is
  `~400c`, while `sRat 1 2 40 = 2^20 = 1,048,576`.  Hence for every `sRat`
  regime with `b≥2` and `n` large, `McspSpliceHard` **FAILS** on this family
  (the splices are easy, not hard).  The crossing push against MCSP stalls:
  an MCSP decider rejects only hard splices, and these splices are easy; a
  machine rejecting them must check structure.  `satisfier_time_lower`
  (`T ≥ 3m`) is exactly the statement that it must reach cell `3m`.
  *Formalization would be a circuit construction (hardwired minterms/mux);
  not attempted here.*
* **S2 (window analysis).**  If members have size `≤ c·m+g` and splices
  `≤ 2c·m+g`, then splice-hardness at size `s` requires the thin window
  `c·m + g ≤ s < 2c·m + g`.  At the `sRat` slice `s=N^{1/b}` this window is
  empty for large `n` because `s` is exponentially larger than `c·m`.
  Stated, not formalized.
* **S3 (state-growth eat).**  The per-`m` witness has
  `Q_m = O(2^m·m)`; with `d = log₂(2Q_m+2) ≈ m + log m`, M2B's quadratic
  bound `m² ≤ 2dT` gives `T ≥ m²/(2(m+log m)) ≈ m/2` — **linear**, not
  quadratic.  The quadratic bound bites only at fixed/poly(`m`) `Q` with `m`
  growing (the Hennie regime), which needs a fixed-state family decider
  (cross-off palindrome algorithm with a tape-resident binary counter,
  `O(m²)` time, `Q=O(1)` in principle).  Stated, not formalized.

**Stall pinpoint (explicit).**  The exact missing premise for items 1/3 is
`McspSpliceHard n (sRat 1 b n) m`: for every cross-splice the table must be
outside `MCSP n (sRat 1 b n)`.  S1 shows this is **false** for the
`palTape` family in the `sRat` regime.  The literature answer is CHMY's local
PRG/HSG route (Definition 13 + Lemmas 14–15 in LIPIcs; Prop. 8/ECC): make the
generated instances hard by pseudorandomness rather than by construction.
That is the remaining open step; this file does not and cannot prove it by
counting.

### R3.3 Current compile evidence

```powershell
cd "E:\Coding Sam\Research\pnp"
$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
$env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
lean paper2\M3.lean
$code = $LASTEXITCODE; $sw.Stop(); "EXIT=$code ELAPSED_MS=$($sw.ElapsedMilliseconds)"
```

**EXIT=0, ELAPSED_MS=2052** (warm), 1362 lines, 0 errors, 0 `sorryAx`,
**64 `#print axioms` lines, all ⊆ `{propext, Classical.choice, Quot.sound}`**.
UTF-8 no BOM; no `axiom`/`sorry`/`opaque`/`unsafe`/`maxHeartbeats`.

New phase-B/`McspSpliceHard` prints:

```
'M3.onePass2_tick_head_mono' depends on axioms: [propext, Quot.sound]
'M3.onePass2_head_le_succ' depends on axioms: [propext, Quot.sound]
'M3.onePass2_head_mono' depends on axioms: [propext, Quot.sound]
'M3.onePass2_no_cross_left' depends on axioms: [propext, Quot.sound]
'M3.onePass2_no_cross_after' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.onePass2_crossData_length_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.nodup_short_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.onePass2_palindrome_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.onePass2_palindrome_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.onePass2_palindrome_bound_T' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm1_onePass' depends on axioms: [propext]
'M3.mm2Step_dir' depends on axioms: [propext]
'M3.mm2_onePass' depends on axioms: [propext, Quot.sound]
'M3.mm1_onePass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm1_onePass_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm1_bound_of_premises' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm1_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm2_onePass_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm2_onePass_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm2_bound_of_premises' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.mm2_satisfier' depends on axioms: [propext, Classical.choice, Quot.sound]
'M3.tableArray_size' depends on axioms: [propext]
'M3.mcsp_tableArray_iff' depends on axioms: [propext]
```

### R3.4 Round-13 fix log (main agent, after hy4's `REDTEAM_M3B.md`)

All five fixes applied; re-gated (see `audit_log.md` round 13):

1. `McspSpliceHard`: quantifier `p < 4m` → `p ≤ 2m` (member collapse at
   `p = 4m−1`, conditional collapse at `p = 4m−2`; genuine-cross witnesses
   kernel-checked at m=2).
2. `onePass2_states_lower : 2^(m−1) ≤ mm.states` added (parity form of the
   1-pass bound; `omega` + `Nat.pow_succ`).
3. `hard_table_sRat` docstring: `hn2` labelled *semantic* (unused in the
   proof term; `hn2 ⇒ hn` only for b ≥ 4).
4. M3 header: stale "model-independent (no OTM2/M2B dependency)" → the
   import chain M3 → M2B → M1B → Paper 1, counting core uses Paper 1 only.
5. M1C significance labelled (report + audit log): the additive bound is
   honest but `openPremise_M1_add_implies_target` is the identity
   `h s M hK`; `hK` remains genuine; **M1C is not a step into the
   ¬PEqualsNP chain** and does not replace axiom A2.

---

Copyright (C) 2026 Adi (Noor Tauqir).  Licensed under the GNU Affero General
Public License, version 3 (AGPL-3.0-only).
