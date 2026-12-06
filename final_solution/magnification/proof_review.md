<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Proof review: MCSP hardness magnification (DeepSeek V4.1 Flash 1017)

## Verdict

This is a solid first skeleton, and most of it does what it says. The Lean compiles clean
(exit 0, ~1.6 s, no warnings, no `sorry`), the axiom audit is exactly the one documented,
the `sRat`/`core_bound` exponent arithmetic is correct, and all four Rust probes reproduce
the expected numbers (the `0x377a` witness checks out on all 16 assignments). The one thing
that keeps the headline from meaning what the README says is an interface issue, not a math
error: the cost fields (`steps`, `updateTime`, `time`) and the machine initializer (`init`)
are free, so they can be set to `0` / made to encode the answer. That makes the "external"
axioms and the headline provable inside the formal model. This is a very common first-pass
gap when formalizing complexity, and the arithmetic underneath is fine; tighten the
interface and the same skeleton will carry the intended claim.

## Method

- Copied the artifact and context to a temp workdir first; the live `magnification.lean` was
  1022 lines and its SHA-256 matched the copy, so no truncated state was reviewed.
- Lean 4.36.0 via elan (pinned by the copied `lean-toolchain`).
  `lean magnification.lean` → exit 0, 1636 ms, clean. `lean fourier.lean` → exit 0, 1201 ms,
  audit printed.
- Appended `#print axioms` to a copy, then appended small scratch proofs
  (`pEqualsNP_true`, `mcsp_poly_decidable_trivial`, `everything_untied_trivial`,
  `everything_tied_trivial`, `trivialDecider`, and `*_provable` versions of A1/A2/A2-tied)
  and compiled them on the copy. These are reviewer probes, not changes to the repo.
- Built and ran `mcsp_probe_knuth`, `mcsp_probe_sharing`, `mcsp_probe`, and `fourier_probe`
  with the GNU target; all exited 0.
- Read the whole Lean file, both READMEs, `probe_results.md`, `obligations.md`, the agent
  report, `complexity_transfer.lean`, and the relevant `P=NP.txt` nudges.
- Hand-checked the exponent algebra on samples and hand-evaluated the six witness gates.

## Findings

### Core (the one thing to fix before the headline says what the prose says)

**C1. The cost fields are free, so the algorithmic objects are satisfied too easily.**
`OneTapeAlgorithm` (`magnification.lean:382-386`) has a free `run` and a free `steps`;
`InOneTape101` (`391-394`) only bounds `steps`, and `C = 0` is allowed. So
`run := decide(MCSP ...)`, `steps := 0` satisfies it, and `0^200 ≤ 0^200 · N^202`. I
compiled `everything_untied_trivial : InOneTape101 s` for arbitrary `s` with only the
standard three axioms. The same thing happens one level up: `StreamingAlgorithm.updateTime`
(`371-380`) is not tied to `step`/`finish`, so buffering the whole table and setting
`updateTime := 0` satisfies A1; `streaming_to_one_tape` (`699-705`) is satisfied with
`steps := 0`; and the tied version (`885-889`) is satisfied by the `0`-step machine below.
I compiled all three "external" facts from the definitions:

```text
streaming_to_one_tape_provable      ← [propext]
mcsp_streaming_under_PNP_provable   ← [propext, Classical.choice, Quot.sound]
streaming_to_one_tape_tied_provable ← [propext, Classical.choice, Quot.sound]
```

So the audit is accurate as a list of declared `axiom`s, but the headline does not actually
need MMW19/ToCS 2022 in this formalization — the cited facts are redundant theorems of the
current interfaces. That is the gap between the Lean and the README paragraph.

**C2. `PEqualsNP` is a tautology.** `magnification.lean:260-281` leaves `certBits` and
`stepBits` unconstrained (no polynomial requirement) and never ties `time` to `D` (the
`∀ m, time m ≤ k·(m+1)^k` uses a free `m`). For any `V`, `D := decide(V.lang)` and
`time := 0` proves it; I compiled `pEqualsNP_true` with the standard three axioms. The
definition currently captures "every verifier language is classically decidable with an
unrelated polynomial attached", not P = NP. `mcsp_poly_decidable` (`314-320`) inherits this:
its conclusion is provable without `hPnp` (`mcsp_poly_decidable_trivial`), so "MCSP is
poly-time decidable" in the docs (`obligations.md:114-115`, `README.md:63`) reads stronger
than the Lean says.

**C3. The Section 9 tie blocks the old always-accept trick but not a `0`-step initializer.**
`TiedOneTape` (`863-871`) and `TiedDecider` (`984-992`) have `init : ... → OTMConfig` as a
free function, and nothing requires `init`'s tape to contain `T`. So `init` can set the
control to `1` iff the answer is true and `2` otherwise, and `steps = 0` (`time = 0`) makes
`decides` hold with witness `j = 0`. I compiled
`everything_tied_trivial : InOneTape101Tied s` for every `s` and
`trivialDecider : TiedDecider lang` for every `lang`, standard axioms only. The full-budget
biconditional is a real improvement over the witness-indexed form (it does kill the
always-accept machine), but the free `init` is the remaining door. Relatedly, the `OTM`
(`820-840`) has an infinite control set and an arbitrary `delta`/`tape`, so it is not quite
a Turing machine; that matters once `init` is constrained, because an infinite control can
still hold a lookup table.

A constructive fix that keeps the current arithmetic: define `init` as a fixed term that
only loads `T` into cells `0..N-1` and starts at control `0`, make the control set finite,
bound the state size (for streaming) and the per-step work (for `updateTime`), and make
`steps` the halting time of that fixed start. Then `core_bound`, `sRat_pow_regime1/2`, and
the probes all slot in unchanged.

### Next pass (worth tightening, not blocking the exploration)

**N1. The verifier engine is not connected to the headline.** `PEqualsNP` never uses
`V.correct`, `V.stepOk`, `V.certBits`, or `V.stepBits` (`276-281`), and
`mcsp_streaming_under_PNP` (`685-689`) does not mention the verifier. So Sections 1–3 are
correct but not load-bearing for `oneTape_magnification`. Once `PEqualsNP` gets a real
"verifier with polynomial cert/step bounds" shape, the gate-list/`verifyMCSP` work becomes
the engine it is meant to be.

**N2. `obligations.md:24-26` describes the probe model, not the Lean model.** It says
`List Gate` is "the ten non-degenerate binary Boolean functions, free `NOT`". The Lean
`Gate` (`79-85`) is `const | var | and2 | or2 | not1`: AND/OR/NOT, `not1` is a counted
gate, and `MCSP` (`161-165`) counts every list entry including `const`/`var`. The probes
(`mcsp_probe_knuth.rs:146-158`, `mcsp_probe_sharing.rs:56-78`) use the ten-op, free-NOT,
leaves-free model. So the probes validate a related size notion, not the Lean `Gate` size
notion. Either say that explicitly or add an AND/OR/NOT probe for the Lean basis.

**N3. The contrapositive wording in `obligations.md:55-58` is off.** Lean gives
`PEqualsNP → ∃ b, 4 ≤ b ∧ InOneTape101 (sRat 1 b)` (`720-721`). The contrapositive is
"for all `b ≥ 4`" (or the specific `b = 200·max d 1`), not "for some `b ≥ 4`". The "for
some" premise is weaker and does not follow as written.

### Small stuff (docs and polish)

**S1. Line-number drift.** `TiedOneTape` is cited at `obligations.md:135` as line 862; the
structure is at `magnification.lean:863`. `TiedDecider` is cited at `obligations.md:138` as
line 979; the structure is at `984`. The rest of the cited list matches.

**S2. `RunsIn` is unused and is the weaker witness-indexed shape.** `magnification.lean:854-856`
reads the control at the witness index, but `TiedOneTape`/`TiedDecider` use the full-budget
read instead, and `RunsIn` is not referenced after its definition. `obligations.md:130-133`
presents it as "the execution relation"; either use it or mark it as an illustrative helper.

**S3. `tiedDecider_runCost` discards the halting witness and does not export the tie.**
The proof drops `∃ j ≤ time T.size, ctrl_j ≠ 0` (`1007`), and the conclusion (`999-1002`)
does not say `run` is the machine's output at `cost`. As a type it is satisfiable by
`run := decide(lang)`, `cost := D.time`; the machine derivation lives in the proof term
only. That is fine as a demonstration, but the doc's "exhibits the underlying run/cost pair"
reads stronger than the statement.

**S4. `probe_results.md:89-96` says `DAG≤4 == formula≤4` as a set equality.** The code
asserts the `≤5` set equality (`mcsp_probe_sharing.rs:572`); for `≤4` it prints the DAG
count only. The equality is still true (because `formula≤4 ⊆ DAG≤4` and the counts are both
13624), but the probe does not directly assert it. A one-line `fle4` comparison would make
the report exact.

**S5. Fourier sign convention.** `fourier.lean:124` uses `F j k = i^{j·k}`, i.e. the
positive-sign/inverse-DFT convention, while `fourier_probe.rs:74` uses `e^{-2πi kr/N}`. The
unitarity identities and the delta round trip are convention-independent and correct; just
state the sign in the README so the Lean and the probe are visibly the same object.

**S6. `mcsp_probe.rs` builds with a Rust warning** about an unused format placeholder
(`mcsp_probe.rs:118`). Harmless, but worth a one-character fix so the probe log is clean.

## Axiom audit (verified)

Exact observed output (appended to the 1022-line copy):

```text
'mcsp_poly_decidable' depends on axioms: [propext, Quot.sound]
'oneTape_magnification' depends on axioms: [mcsp_streaming_under_PNP,
 propext, streaming_to_one_tape, Classical.choice, Quot.sound]
'oneTape_magnification_tied' depends on axioms: [mcsp_streaming_under_PNP,
 propext, streaming_to_one_tape_tied, Classical.choice, Quot.sound]
'tiedDecider_runCost' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This matches `obligations.md:100-109` and `README.md:59-63` exactly. Extra audits:
`core_bound` and `finish_le` are `[propext, Quot.sound]`; `sRat_timeConstructible` has no
axioms; `sRat_pow_regime1/2` add only `Classical.choice`. The arithmetic is clean.

## Probe verification

- **`mcsp_probe_knuth`** (exit 0): `n = 3` → `8 30 114 80 24` (sum 256, PASS), `n = 4` →
  `10 60 456 2474 10624 24184 24640 3088` (sum 65536, PASS), `BOTH VALIDATIONS: PASS`.
- **`mcsp_probe_sharing`** (exit 0, `RESULT: ALL PASS`): formula distribution PASS; DAG≤4 =
  13624; DAG≤5 = 37808 = Fle5 (set equality PASS); witness `0x377a` with 6 gates;
  `distF[w] = 7`; `w ∉ formula≤6`, `w ∈ formula≤7`; parity4 `0x6996` 3 gates / depth 2;
  fixture written.
- **Witness hand check** (all 16 assignments): `g1 = ~x2 & ~x3 = 0x000f`,
  `g2 = ~g1 & ~x1 = 0x3330`, `g3 = g1 ^ ~x0 = 0x555a`, `g4 = ~x2 | ~x3 = 0x0fff`,
  `g5 = g4 & g3 = 0x055a`, `g6 = g5 | g2 = 0x377a`. `parity4 = 0x6996`. Confirmed.
- **`mcsp_probe`** (exit 0): `R = 0..19`, max 19, hardest `0x29D6`, spot checks `4 / 18 / 7`
  for `x0⊕x1` / `parity4` / `majority4`, matching `probe_results.md:33-37`.
- **`fourier_probe`** (exit 0): dijkstra 1.95 s; Walsh == naive OK; conjugate symmetry OK;
  Parseval errors `0.000e0` (Walsh) and `6.459e-16` (DFT); table and correlations
  (`+0.0005`, `+0.0948`, `−0.0692`, `+0.0000`) match `fourier/README.md:82-136`.
- **Fourier Lean**: exit 0, 1201 ms; audit exactly `i_mul_i` none and the other five
  `[propext, Quot.sound]`, matching `fourier/README.md:167-174`.

## Could this support P ≠ NP?

Not yet — and the reason is fixable, not fatal. The arithmetic (`sRat`, `core_bound`, the
two regimes) is the right engine, and the probes are a good base check. What is missing is
an interface that makes "algorithm" mean "a machine that reads the input and spends the
claimed steps". Right now `steps`/`updateTime` are free, `PEqualsNP` is a tautology, and
`init` can write the answer, so the formal headline is true but does not say what the prose
says. Tighten those four fields (canonical input-loading `init`, finite control, state-size
bound, and `steps` tied to the run), and the existing `core_bound`/`sRat` proof should carry
the intended magnification statement almost unchanged. As it stands, the artifact is a good
exploration skeleton and a correct arithmetic/probe package; it is not yet a formal
magnification theorem, and it does not claim P = NP (which is the right call).
