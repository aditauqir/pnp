<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Obligations of the magnification formalization

What [`magnification.lean`](magnification.lean) proves, what it assumes, and
exactly what the fixed-`n` probes do and do not certify.  Written against
the reviewer's three flaws: (1) formula vs DAG size, (2) cost fields untied
from runs, (3) the scope of the 4-input experiment.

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

- **Circuit class.**  Gate-list DAG (`List Gate` with `wfCircuit`): the ten
  non-degenerate binary Boolean functions, free constants, free `NOT`,
  unrestricted fan-out.  **Size = `gs.length` = number of gates.**
- **Size parameter.**  `s(n) = 2^{β n}` with `β = 1/b`, kept in `Nat` by the
  ceiling encoding (line 354):

  ```lean
  def sRat (a b n : Nat) : Nat := max n (2 ^ ((a * n + (b - 1)) / b))
  ```

  padded so `s(n) ≥ n` (which obligation A1 requires) and written with the
  ceiling *inside* the numerator so it is literally in the closure system of
  `TimeConstructible` (no subtraction of a variable).
- **Conclusion.**  `N^{1.01}` is encoded by 200th powers so every exponent
  stays a natural number: `time ≤ C·N^{1.01}` iff `time^200 ≤ C^200·N^202`
  (line 391):

  ```lean
  def InOneTape101 (s : Nat → Nat) : Prop :=
    ∃ M : OneTapeAlgorithm s, ∃ C n0,
      ∀ n N T, n0 ≤ n → N = 2 ^ n → T.size = N →
        (M.steps N T) ^ 200 ≤ C ^ 200 * N ^ 202
  ```

- **The headline** (line 720, and its execution-tied twin at line 899):

  ```lean
  theorem oneTape_magnification (hPnp : PEqualsNP) :
      ∃ b : Nat, 4 ≤ b ∧ InOneTape101 (fun n => sRat 1 b n)
  ```

  Read contrapositively: if `MCSP[2^{n/b}]` has **no** one-tape `N^{1.01}`
  algorithm for some `b ≥ 4`, then `P ≠ NP`.  Constructively, `P = NP`
  produces such an algorithm at `b = 200 · max d 1`, where `(c, d)` is the
  uniform polynomial from obligation A1.

**Scope of the probes.**  The 4-input experiment (`mcsp_probe_sharing.rs`,
`mcsp_probe_knuth.rs`) measures per-function formula and DAG size at
**fixed `n = 4`** (and `n = 3`).  It is a *base check of the size machinery*:
it certifies that the gate-list/DAG/formula definitions compute the published
exact counts and that depth, formula size, and DAG size are distinct.  It is
**not** the asymptotic MCSP lower bound that magnification needs.  The
asymptotic content enters only through the two cited axioms below.

## 2. The two external axioms

**A1 — `mcsp_streaming_under_PNP`** (line 685, an `axiom`).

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

**A2 — `streaming_to_one_tape`** (line 699, an `axiom`).

```lean
axiom streaming_to_one_tape :
    ∀ (s : Nat → Nat) (M : StreamingAlgorithm s),
      ∃ run steps,
        (∀ N T, T.size = N → run N T = M.finish (T.foldl M.step M.init)) ∧
        (∀ n T, T.size = 2 ^ n → steps (2 ^ n) T ≤ 2 ^ n * M.updateTime n)
```

The streaming-to-one-tape simulation: total one-tape steps at most
`N · updateTime n`.  Source: "One-Tape Turing Machine and Branching Program
Lower Bounds for MCSP", ToCS 2022, Lemma 10 and appendix A (Thm 59), which
state the bound as `N · updateTime`.

**Axiom audit** (`#print axioms`, Lean 4.36.0, core + Std only):

```text
mcsp_poly_decidable        ← [propext, Quot.sound]
oneTape_magnification      ← [mcsp_streaming_under_PNP, streaming_to_one_tape,
                              propext, Classical.choice, Quot.sound]
oneTape_magnification_tied ← [mcsp_streaming_under_PNP, streaming_to_one_tape_tied,
                              propext, Classical.choice, Quot.sound]
tiedDecider_runCost        ← [propext, Classical.choice, Quot.sound]
```

So the headline depends on *exactly* the two cited external axioms (plus
Lean's standard `propext`/`Quot.sound`/`Classical.choice`); everything else
— the `sRat` arithmetic, `core_bound`, the `N^{1.01}` power manipulation —
is proven.  `mcsp_poly_decidable` (MCSP is poly-time decidable) is itself
proven, depending on no external axiom.

## 3. Execution relations (flaw #2, tying cost to runs)

Every resource bound above is a *field* of a structure: `PEqualsNP`'s
`time`, `StreamingAlgorithm`'s `updateTime`, `OneTapeAlgorithm`'s `steps`,
and `PolynomialDecider`'s `cost` in the public file
`complexity_transfer.lean`.  Left abstract, such a field is untethered from
the computation it bounds: for any Boolean-valued language one can take
`run := language` and `cost := fun _ => 0` and satisfy `correct` and
`costBound` at once.  Section 9 of the Lean file closes this.

**The machine.**  A one-tape machine `OTM` over the Boolean truth-table
input: `OTMConfig` (control, head, tape `Nat → Bool`), transition
`delta : Nat → Bool → Nat × Nat × Bool`, primitive step `tick`, and
`runK` for the configuration after `k` steps.  `HaltsIn`/`RunsIn` (lines
848–856) are the execution relations: `RunsIn m c k b` asserts an actual run
of length `j ≤ k` that halts and reads answer `b`, so `k` is a real run
length, not a free field.

**The tied structures.**  `TiedOneTape` (line 862) upgrades `OneTapeAlgorithm`
so that `steps` is the halting time of a concrete machine and the halt
control after exactly `steps (2^n) T` ticks reads the MCSP answer.
`TiedDecider` (line 979) does the same at the decider level, fixing
`PolynomialDecider`'s `run`/`cost` independence; `tiedDecider_runCost`
(line 998) exhibits the underlying `run`/`cost` pair from a `TiedDecider`,
with **no external axiom**.

**Tied obligation A2 — `streaming_to_one_tape_tied`** (line 885).  The same
simulation as A2, but carried out by a concrete one-tape machine `M` whose
halting time is `steps`, tied by `TiedOneTape.decides`.  Same source as A2.

**The obligation this discharges.**  The cited simulations (MMW19's streaming
construction; the ToCS 2022 one-tape simulation) must be realizable by
concrete machines, so that the tied axiom is exactly as honest as the untied
one.  The tied headline `oneTape_magnification_tied` reuses the *same*
arithmetic (`core_bound`, `sRat_pow_regime1/2`) unchanged; only the meaning
of the step field is upgraded from "a free natural number" to "the halting
time of this machine".  The decider-level ties (`PEqualsNP.time`,
`PolynomialDecider`, `StreamingAlgorithm.updateTime`) drop onto the same
`runK`/`HaltsIn`/`RunsIn` package verbatim.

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
| `mcsp_poly_decidable` | proven, no external axiom |
| `sRat` + `TimeConstructible` closure | proven |
| `core_bound`, `sRat_pow_regime1/2`, the `N^{1.01}` arithmetic | proven |
| `oneTape_magnification` / `_tied` | proven **from A1 + A2 (+ tied A2)** |
| `TiedOneTape`, `TiedDecider`, `tiedDecider_runCost` | proven (execution tie) |
| A1: streaming under P=NP | **obligated** (MMW19 + OS18) |
| A2 / A2-tied: streaming-to-one-tape | **obligated** (ToCS 2022) |
| size machinery at `n = 3, 4` | **probes** (published counts reproduced) |

No `solved_*` folder, no P = NP claim: the route is hardness *magnification*
— a weak MCSP lower bound would imply strong class separations — formalized
end-to-end in Lean with its external inputs named, cited, and axiom-bounded.