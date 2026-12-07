<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Obligations of the magnification formalization

What [`magnification.lean`](magnification.lean) proves, what it assumes, and
exactly what the fixed-`n` probes do and do not certify.  Written against
the reviewer's three flaws: (1) formula vs DAG size, (2) cost fields untied
from runs, (3) the scope of the 4-input experiment — and updated after the
C1–C3 refactor that made every cost field the halting time of a concrete
machine, the DeepSeek re-check's round-3 hole fix (`statesPos` + `haltAbsorb`
on the OTM, prefix-pinned `RunsIn`), and the vacuity re-test (§6) that re-runs
the reviewer's satisfiers — now 16 attacks — against the new interfaces, and the
2026-12-07 literature/source audit (§7) that corrected the A2 attribution, the
Seidler entry, and the $n=4$ probe claim.

## 1. The exact theorem statement (flaw #3, scoping)

**Problem (MCSP).**  Given a truth table `T` of `2^n` bits and a size bound
`s`, decide whether `T` has a circuit of at most `s` gates.  In Lean
(line 161):

```lean
def MCSP (n s : Nat) (T : Array Bool) : Prop :=
  T.size = 2 ^ n ∧
    ∃ gs : List Gate,
      gs.length ≤ s ∧ gs.wfCircuit = true ∧
        ∀ r < 2 ^ n, evalCircuit n gs (decodeRow n r) = T[r]!
```

- **Circuit class (Lean).**  Gate-list DAG: `List Gate` with `wfCircuit`,
  `Gate = const | var | and2 | or2 | not1` (line 79) — the AND/OR/NOT basis
  with free constants and variables — and unrestricted fan-out.  **Size =
  `gs.length` = number of gates**, counting every list entry including
  `const`/`var` (the header comment at line 75 says so).
- **Circuit class (probes).**  The Rust probes use the *published* model:
  the ten non-degenerate binary Boolean functions, free `NOT`, and leaves
  free (`mcsp_probe_knuth.rs` lines 12–20, `mcsp_probe_sharing.rs` lines
  56–78).  So the probes validate a *related* size notion — the published
  exact counts at `n = 3, 4` — not the Lean `Gate` basis itself; an
  AND/OR/NOT probe for the Lean basis is future work.  (Reviewer N2.)
- **Size units.**  The sharing probe reports sizes in GATES; the knuth probe
  and the published Knuth and Seidler tables count LEAVES, with
  `leaves = gates + 1` (knuth header: size 1 = free leaves, 0 gates).  So
  the sharing probe's ≤4-gate set (13624) is the published ≤5-leaf set, its
  ≤5-gate set (37808) the published ≤6-leaf set, and its six-gate
  divergence (DAG 25008 vs formula 24640, gap 368) is the published size-7
  divergence.  The knuth probe reproduces the published per-leaf distribution's first
  six entries at n = 4 (`10 60 456 2474 10624 24184`); its last two
  (`24640 3088`) are the repository's own tree-formula enumeration -- the
  published DAG row is `25008 2720` (Knuth, TAOCP 4A §7.1.2, reproduced as
  Table I of Haaswijk--Testa--Soeken--De Micheli, ISMVL 2017).
- **Size parameter.**  `s(n) = 2^{β n}` with `β = 1/b`, kept in `Nat` by the
  ceiling encoding (line 681):

  ```lean
  def sRat (a b n : Nat) : Nat := max n (2 ^ ((a * n + (b - 1)) / b))
  ```

  padded so `s(n) ≥ n` (which obligation A1 requires) and written with the
  ceiling *inside* the numerator so it is literally in the closure system of
  `TimeConstructible` (no subtraction of a variable).
- **Conclusion.**  `N^{1.01}` is encoded by 200th powers so every exponent
  stays a natural number: `time ≤ C·N^{1.01}` iff `time^200 ≤ C^200·N^202`
  (line 748):

  ```lean
  def InOneTape101 (s : Nat → Nat) : Prop :=
    ∃ M : OneTapeAlgorithm s, ∃ C n0,
      ∀ n N T, n0 ≤ n → N = 2 ^ n → T.size = N →
        (M.steps N T) ^ 200 ≤ C ^ 200 * N ^ 202
  ```

- **The headline** (line 1077, and its execution-tied twin at line 1201):

  ```lean
  theorem oneTape_magnification (hPnp : PEqualsNP) :
      ∃ b : Nat, 4 ≤ b ∧ InOneTape101 (fun n => sRat 1 b n)
  ```

  Read contrapositively: if `MCSP[2^{n/b}]` has **no** one-tape `N^{1.01}`
  algorithm for **all** `b ≥ 4` (equivalently, for the specific
  `b = 200 · max d 1` that `P = NP` would produce), then `P ≠ NP`.
  Constructively, `P = NP` produces such an algorithm at
  `b = 200 · max d 1`, where `(c, d)` is the uniform polynomial from
  obligation A1.  (Reviewer N3: the contrapositive of `∃ b` is `∀ b`, not
  "for some `b ≥ 4`" — the weaker premise does not follow as written.)

**Scope of the probes.**  The 4-input experiment (`mcsp_probe_sharing.rs`,
`mcsp_probe_knuth.rs`) measures per-function formula and DAG size at
**fixed `n = 4`** (and `n = 3`).  It is a *base check of the size machinery*:
it certifies that the gate-list/DAG/formula definitions compute the published
exact counts and that depth, formula size, and DAG size are distinct.  It is
**not** the asymptotic MCSP lower bound that magnification needs.  The
asymptotic content enters only through the two cited axioms below.

## 2. The two external axioms

**A1 — `mcsp_streaming_under_PNP`** (line 1042, an `axiom`).

```lean
axiom mcsp_streaming_under_PNP (hPnp : PEqualsNP) :
    ∃ c d : Nat, ∀ s : Nat → Nat, TimeConstructible s →
      (∀ n, n ≤ s n) →
      ∃ M : StreamingAlgorithm s,
        ∀ n, M.updateTime n ≤ c * (s n + 1) ^ d
```

`P = NP` implies MCSP has a one-pass streaming algorithm whose per-bit update
time is a fixed polynomial in the size parameter.  Source: McKay–Murray–
Williams STOC 2019 (Thms 1.2–1.3) plus the PH collapse and a POLY-LEVELING
argument; Oliveira–Santhanam FOCS 2018, §2.

**A2 — `streaming_to_one_tape`** (line 1058, an `axiom`).  Machine-carrying
after the refactor:

```lean
axiom streaming_to_one_tape :
    ∀ (s : Nat → Nat) (M : StreamingAlgorithm s),
      ∃ A : OneTapeAlgorithm s,
        ∀ n T, T.size = 2 ^ n →
          A.steps (2 ^ n) T ≤ 2 ^ n * M.updateTime n
```

The streaming-to-one-tape simulation: a concrete one-tape machine `A.m`
reading the `2^n`-bit truth table from the canonical start, with total step
count at most `N · updateTime n`.  Source: "One-Tape Turing Machine and
Branching Program Lower Bounds for MCSP" (Cheraghchi--Hirahara--Myrisiotis--
Yoshida, STACS 2021 / ToCS 2024), Lemma 10 and appendix A (Thm 59).  Lemma 10
(verified verbatim from the STACS PDF, 2026-12-07): a one-pass streaming
algorithm with `t(N)` update time is simulated in time `O(N · poly(t(N)))` by
a one-tape Turing machine **with an additional one-way read-only input tape**;
Thm 59 writes `N · p(s(n))` by folding the polynomial overhead into `p`.  A2
encodes the contracted single-tape `N · updateTime` form, so its realization is
a stated obligation: the cited machine's read-only input tape is exactly the
input-length knowledge that `startConfig` drops (Paper 2 barriers B2/B3 in
`paper2/BRIEF.md` §3, plus B4: `haltAbsorb` collapses Paper 1's running
machine to a two-rule scanner).

**Axiom audit** (`#print axioms`, Lean 4.36.0, core + Std only, post-refactor):

```text
mcsp_poly_decidable        ← [propext, Quot.sound]
oneTape_magnification      ← [mcsp_streaming_under_PNP, propext,
                              streaming_to_one_tape, Classical.choice, Quot.sound]
oneTape_magnification_tied ← [mcsp_streaming_under_PNP, propext,
                              streaming_to_one_tape_tied, Classical.choice, Quot.sound]
tiedDecider_runCost        ← [propext, Classical.choice, Quot.sound]
```

Plus the supporting audits: `if_ctrl_eq` and `sRat_timeConstructible` have no
axioms; `core_bound`, `finish_le`, `mcspVerifier_certBits_poly`,
`mcspVerifier_stepBits_poly`, `mcsp_iff_exists_verify`,
`verifyMCSP_true_iff` are `[propext, Quot.sound]`; `sRat_pow_regime1/2` add
only `Classical.choice`.

So the headline depends on *exactly* the two cited external axioms (plus
Lean's standard `propext`/`Quot.sound`/`Classical.choice`); everything else
— the `sRat` arithmetic, `core_bound`, the `N^{1.01}` power manipulation —
is proven.  `mcsp_poly_decidable` (MCSP is poly-time decidable) is itself
proven, depending on no external axiom.

## 3. The machine model and the execution ties (flaw #2 + C1–C3)

Every resource bound is a *field* of a structure.  Left abstract, such a
field is untethered from the computation it bounds: for any Boolean-valued
language one can take `run := language` and `cost := fun _ => 0` and satisfy
`correct` and `costBound` at once.  The refactor (C1–C3) makes every cost
field the halting time of a concrete machine read from a canonical start.

**The machine (Section 4, lines 308–419).**  `OTMConfig` (control, head,
tape `Nat → Bool`); `OTM` (line 324) with a FINITE control set (`states`),
transition `delta : Nat → Bool → Nat × Nat × Bool`, per-tick work `work`,
`ctrlOk` keeping the control inside `[0, states)`, and — added by the round-3
hole fix — `statesPos : 0 < states` (332) and `haltAbsorb : ∀ c bit, 1 ≤ c →
c < states → (delta c bit).1 = c` (339): once a run reaches a nonzero control
it STAYS there, so no run can toggle between two halting controls to encode an
answer.  `tick` (342), `runK` (352).  Two canonical starts, both `ctrl := 0`,
`head := 0`, reading ONLY the input: `startConfig T` (361) loads `T` into
cells `0 .. T.size - 1`; `instConfig n s T` (378) loads `T`, a `true` marker,
`n` in unary, a `false` marker, and `s` in unary (length `instSize n s T =
T.size + n + s + 2`, line 369).  `HaltsIn`/`RunsIn` (390/402) are the
execution relations: `RunsIn m c k b` asserts an actual run of length `j ≤ k`
that halts and reads answer `b`, with the round-3 prefix condition
`∀ j' < j, (runK m c j').ctrl = 0` pinning `j` to the FIRST halt — so `k` is a
real run length and `j` the first halting step, not free fields.

**P = NP (Section 5, lines 494–634).**  `PolyTimeVerifier` (494): language,
acceptance on a witness gate list, poly `certBits`/`stepBits` bounds, and the
verifier's own `correct`/`stepOk`.  `PEqualsNP` (519): every such verifier
language has a decider `D` whose runtime is the halting time of a one-tape
machine started in `instConfig n s T`, tied by `RunsIn` at
`time (instSize n s T)`.  `mcspVerifier` (531) discharges the verifier side
with `certBits`/`stepBits` polynomial in `2^n + s + 1` (lines 593/612), so
`mcsp_poly_decidable` (634) is a theorem of `PEqualsNP` alone.

**Streaming (Section 6, lines 698–725).**  `StreamingAlgorithm s` with state
`Nat` (so its size is its bit-length), per-bit `step`/`finish`, and the ties:
`workOk` (`work n ≤ updateTime n`), `workPos` (`1 ≤ work n` — the machine
really reads the table), `stateBits`/`stateBitsOk`/`stateOk` (after reading
any prefix `k ≤ T.size` the state is `< 2 ^ stateBits n ≤ 2 ^ updateTime n` —
the prefix bound that rules out buffering the whole table under a
sub-exponential update time).

**One-tape (Section 6, lines 727–751).**  `OneTapeAlgorithm s` carries the
machine `m`; `steps (2^n) T` is the halting time of `m` started in
`startConfig T`; `halts` ties the budget to an actual run (`∃ j ≤ steps`,
control ≠ 0); `correct` reads the MCSP answer at the budget.  `C = 0` and
`steps := 0` are now impossible (the start control is `0`).

**Tied structures (Sections 10/10.5, lines 1167–1330).**  `TiedOneTape`
(1167) upgrades `OneTapeAlgorithm` so `steps` is the halting time of a
concrete machine and `ties` packages the tie via `RunsIn`;
`InOneTape101Tied` (1176); the tied axiom `streaming_to_one_tape_tied`
(1187); the tied headline `oneTape_magnification_tied` (1201) reuses the
*same* arithmetic (`core_bound`, `sRat_pow_regime1/2`) unchanged.
`TiedDecider` (1287) does the same at the decider level, fixing
`PolynomialDecider`'s `run`/`cost` independence; `tiedDecider_runCost`
(1313) exhibits the underlying `run`/`cost` pair from a `TiedDecider`, with
**no external axiom**, and now exports the `RunsIn` tie itself (witness
`j := time T.size`).

**The obligation this discharges.**  The cited simulations (MMW19's streaming
construction; the STACS 2021 / ToCS 2024 one-tape simulation) must be realizable
by concrete machines, so that the tied axiom is exactly as honest as the untied
one.  The 2026-12-07 audit (§7) sharpens A2's obligation: the cited Lemma 10
machine carries an additional one-way read-only input tape and the bound is
`O(N · poly(t))`, while A2 states `N · updateTime` on a single-tape `OTM` whose
running control is pinned to `0` by `haltAbsorb` -- Paper 2's M1 milestone
(barriers B1--B4) is the program that closes this gap.

## 4. The locality-barrier caveat

The magnification frontier is not reachable by a direct lower-bound lift of
the current oracle circuit lower bounds.  Chen–Hirahara–Oliveira–Pich–
Rajgopal–Santhanam (ITCS 2020 / JACM 2022) give oracle formulas of fan-in
`N^ε` with `SIZE3 ≤ N^{2−ε}` and adaptivity `o(log N / log log N)`; lifting
these to unconditional MCSP lower bounds falls short of the magnification
frontier.  This is why the asymptotic side is carried by the *cited*
obligations A1/A2 (which are the published magnification theorems, not new
lower bounds) rather than by re-deriving a lower bound here.  The fixed-`n`
probes are honest about their scope for the same reason.

## 5. What is proven vs obligated

| component | status |
|---|---|
| `MCSP` predicate, gate-list circuits, `evalCircuit` | proven (Lean) |
| `mcspVerifier` + `mcsp_poly_decidable` | proven, no external axiom |
| `sRat` + `TimeConstructible` closure | proven |
| `core_bound`, `sRat_pow_regime1/2`, the `N^{1.01}` arithmetic | proven |
| `OTM` machine model, `startConfig`/`instConfig`, `RunsIn` | proven (Lean) |
| `oneTape_magnification` / `_tied` | proven **from A1 + A2 (+ tied A2)** |
| `TiedOneTape`, `TiedDecider`, `tiedDecider_runCost` | proven (execution tie) |
| A1: streaming under P=NP | **obligated** (MMW19 + OS18) |
| A2 / A2-tied: streaming-to-one-tape | **obligated** (ToCS 2022) |
| size machinery at `n = 3, 4` | **probes** (published counts reproduced) |

## 6. Vacuity re-test (the satisfiers, old + new interfaces)

The review's C1–C3 satisfiers, plus the DeepSeek re-check's three strongest
round-3 attacks (free-`steps` / free-`j` satisfiers found AFTER the C1–C3
refactor), were re-run against the refactored interfaces.  The 554-line attack
file is preserved as [`vacuity_test.lean`](vacuity_test.lean) — append it to a
copy of `magnification.lean` and compile; each attack must FAIL to compile,
each at its intended field.  All **16** fail — 27 error sites, one per intended
door (assembled lines 1509–1915; convention `assembled − 1361 = this-file
line`, the map in `vacuity_test.lean`'s header):

| attack | form | fails at |
|---|---|---|
| `pEqualsNP_true` | `time := 1` | `RunsIn` tie: `⊢ V.lang n s T` |
| `pEqualsNP_true0` | `time := 0` | halting (`0 ≠ 0`) + tie `⊢ ¬V.lang n s T` |
| `mcsp_poly_decidable_trivial` | `time := 1` | tie: `⊢ MCSP n s T` |
| `mcsp_poly_decidable_trivial0` | `time := 0` | halting + tie `⊢ ¬MCSP n s T` |
| `everything_untied_trivial` | `steps := 0` | halting + correct (`0 = 1 ↔ MCSP`) |
| `everything_tied_trivial` | `steps := 0` | ties-halting + tie `⊢ ¬MCSP n (s n) T` |
| `everything_tied_trivial2` | `steps := 1` | b-tie: `⊢ MCSP n (s n) T` |
| `trivialDecider` | `time := 0` | halting + decides (`0 = 1 ↔ lang`) |
| `trivialDecider2` | `time := 1` | decides: `⊢ lang n T` |
| `streaming_to_one_tape_provable` | `steps := 0` | halting + correct |
| `mcsp_streaming_under_PNP_provable` | last-bit streamer, `updateTime := 1` | correct only |
| `..._provable2` | `updateTime := 0`, `work := 0` | `workPos` + correct |
| `..._provable3` | buffering streamer, `updateTime := 1` | `stateOk` + correct |
| **`everything_untied_trivial_freeSteps`** (V8) | `steps := if MCSP then 1 else 2` | `correct` tie: MCSP-false branch forces `MCSP` from `1 = 1` |
| **`everything_tied_trivial_freeSteps`** (V8b) | `steps := 2`, witness `j` by the answer | `RunsIn` prefix pins `j` to the first halt: `⊢ 1 = 0` |
| **`pEqualsNP_true_freeJ`** (V9) | `time := 2`, `RunsIn` witness `j` by `V.lang` | prefix `⊢ 1 = 0` + tie `⊢ V.lang n s T` |

**The round-3 hole fix.**  The re-check's original toggling machine (states 3,
`delta 1 = 2`, `delta _ = 1`) is now rejected at the OTM structure's own
`haltAbsorb` field (line 339), so each of V8/V8b/V9 uses the ABSORBING
`atkOTM` (states 2, every transition lands on the absorbing control `1`) and
chooses the run-length witness `j` by the answer.  Two fields close the door:
`haltAbsorb` (the halt control absorbs, so a run cannot toggle 1 ↔ 2 to encode
an answer) and the prefix-pinned `RunsIn` (line 402), which requires
`∀ j' < j, ctrl = 0` — pinning `j` to the FIRST halt.  The answer-steering
`j = 2` choice therefore dies at the prefix component (`j' = 1` already has
control `1 ≠ 0`, goal `1 = 0`); V8's constant-`steps` variant dies one layer
up, at the `correct` tie (the absorbing control is `1` whatever the answer, so
the MCSP-false branch must prove `MCSP` from nothing).

The `2 ^ n` atom in some omega counterexample reports is just the
`T.size = 2 ^ n` hypothesis in scope; the "No usable constraints" messages
are the atom-free false goals left after the machine's start control `0` is
substituted — omega handles `Ne` goals, it just has nothing left to prove
once the control is pinned to `0`.

## 7. Literature and source audit (2026-12-07)

Two audits ran against the frozen `paper1/` copy (reports:
`paper2/literature_check.md`, `paper2/source_legitimacy.md`): 11 bibliography
items + 17 in-text claims, web-verified, then re-verified by the main agent
against primary sources (downloaded PDFs).  Findings applied in this patch
(vault tag `v1.0.1-paper1`):

- **A2 source corrected.**  Lemma 10 of Cheraghchi--Hirahara--Myrisiotis--
  Yoshida (verified verbatim from the STACS 2021 PDF) states `O(N · poly(t(N)))`
  on a machine with an additional one-way read-only input tape; the old text
  claimed it stated `N · updateTime` on a single tape.  Thm 59 folds the
  polynomial into `p`.
- **Seidler corrected.**  B. A. Seidler, *Minimal Circuits for Boolean
  Functions of Few Variables* (2022), Table 4: the n=4 row ends `24184 24784
  2944` (verified from the downloaded PDF).  The old entry said "J. Seidler,
  2023" and attributed Knuth's `25008/2720` row to it.
- **Saarinen deleted** (no web hit; placeholder-shaped).  The n=4 published
  row is attributed to Knuth, reproduced as Table I of Haaswijk--Testa--
  Soeken--De Micheli, ISMVL 2017 (`25008`/`2720`, verified from the
  downloaded PDF; the audit report initially misattributed the paper to
  "Msoeken and Wille" -- corrected).
- **Pich entry** replaced with the verified November 2024 research statement
  (`users.ox.ac.uk/~coml0742/RS2024.pdf`, downloaded; the 2026 "Feasible
  complexity theory" document does not exist).
- **"every b ≥ 4" → "this threshold b"** in §2: the Lean headline proves
  `∃ b = 200 · max d 1`; the ∀-form survives only as the contrapositive.
- **Hennie crossing sequences are 1965** (*Inf. Control* 8(6):553--578,
  verified via the STACS paper's own reference list), not 1967 -- Paper 2's
  M2 milestone cites 1965.

The Lean file is untouched by this audit: `magnification.lean` and
`vacuity_test.lean` hashes are unchanged; only the manuscript, this document,
and `statement.md` changed.

No `solved_*` folder, no P = NP claim: the route is hardness *magnification*
— a weak MCSP lower bound would imply strong class separations — formalized
end-to-end in Lean with its external inputs named, cited, and axiom-bounded.
