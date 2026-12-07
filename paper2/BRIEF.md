# Paper 2 Builder Brief (shared context for all subagents)

Copyright (C) 2026 Adi (Noor Tauqir). AGPLv3.

You are a subagent on the **Paper 2** lane of a two-paper Lean 4 research program.
Mission file: `E:\Coding Sam\Research\pnp\P=NP Build 2.txt` (read it first, ~175 lines).
Repo root: `E:\Coding Sam\Research\pnp` (Windows, PowerShell).

## 0. Ground rules (ALL agents)

- **Ownership**: each agent writes ONLY its assigned file(s) under `paper2/` (plus its
  report). Read anything. Never mutate git (no add/commit/push/checkout). Never touch
  `paper1/`, `final_solution/`, `rtl/`, `tb/`, `search/`, `witnesses/`, or root files.
- **Anti-cheat** (Build 2, non-negotiable): ZERO new `axiom`, `sorry`, `opaque`, `unsafe`
  in `paper2/`. Every theorem must pass `#print axioms` using ONLY `propext`,
  `Classical.choice`, `Quot.sound` — plus Paper 1's `mcsp_streaming_under_PNP` (A1) and
  `streaming_to_one_tape` / `streaming_to_one_tape_tied` (A2, A2-tied) ONLY when chaining
  the final conditional corollary. An open mathematical conjecture must be packaged as
  `def OpenPremise : Prop := ...` (never as an `axiom`), with `OpenPremise -> ¬ PEqualsNP`
  proved cleanly and falsification probes attempted at small n.
- **Watermark** every file you write:
  - Lean: header block `/-! ... -/` containing `Copyright (C) 2026 Adi (Noor Tauqir)`,
    `Licensed under the GNU Affero General Public License, version 3.`,
    `SPDX-License-Identifier: AGPL-3.0-only`, and a line `Paper 2 — <milestone>`.
  - Markdown: same name + AGPLv3 line as an HTML comment at top or a footer.
- **Honest labeling**: a theorem is labelled by what it proves. Never dress a conditional
  result as unconditional; never claim P=NP or P!=NP from a partial milestone. State
  exactly which axioms each theorem uses (run `#print axioms` and paste the output).
- **Timer discipline**: time every `lean` invocation with a Stopwatch
  (`$sw = [System.Diagnostics.Stopwatch]::StartNew()`). Paper 1 compiles in ~14 s cold /
  ~1.5 s warm. A check over 60 s means you broke something — bisect, don't stare.
- **Encoding**: write files UTF-8 **no BOM**:
  `[System.IO.File]::WriteAllText($path, $text, (New-Object System.Text.UTF8Encoding($false)))`
  (or the write tool). Use absolute paths. PowerShell renders stderr as red
  NativeCommandError even on success — judge by `$LASTEXITCODE`.
## 1. Environment + the import channel (VERIFIED working)

- Lean 4.36.0, Core + `Std` ONLY (no Mathlib, no sorry, no lake). Per shell:
  `$env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path`
- **Paper 1 vault**: `paper1\magnification.lean` is byte-identical to
  `final_solution\magnification\magnification.lean` (SHA256
  `820A9E641333141D1EE4023F3AD6DFFE79DB91D0C3C5E53B93732F59107FBC13`).
  Its olean is already built at `paper1\magnification.olean`. Rebuild only if needed:
  `lean -o paper1\magnification.olean paper1\magnification.lean` (bare `lean` writes NO
  olean; you need `-o`).
- **Paper 2 files start with** `import paper1.magnification` and compile with:
  ```powershell
  cd "E:\Coding Sam\Research\pnp"
  $env:Path = "$env:USERPROFILE\.elan\bin;" + $env:Path
  $env:LEAN_PATH = "E:\Coding Sam\Research\pnp"
  lean paper2\M1.lean        # + Stopwatch timing
  ```
  Verified end-to-end by `paper2\Smoke.lean` (exit 0): it imports the vault, restates the
  headline, and `#print axioms oneTape_magnification_tied` prints exactly
  `[mcsp_streaming_under_PNP, propext, streaming_to_one_tape_tied, Classical.choice, Quot.sound]`.
- **Toolchain quirks (verified by earlier rounds)**: `Nat.find`, `by_contra`,
  `Nat.strongInductionOn` are MISSING; `Nat.strongRecOn`, `rcases`, `obtain`, `by_cases`,
  `split`, `omega`, `decide`, `Nat.exists_eq_add_of_le`, `Array.take/foldl`,
  `List.foldl_cons` EXIST. `simp` does NOT delta-reduce private defs. `omega` does not
  beta-reduce substituted `fun _ => 1`. Known-good lemmas: `Nat.log2_two_pow`,
  `Nat.pow_two/succ`, `Nat.mul_left_comm`, `Nat.one_le_pow`, `Nat.le_log2`,
  `Nat.div_add_mod`, `Nat.mod_lt`, `Nat.le_div_iff_mul_le`, `Nat.pow_mul`,
  `Nat.pow_le_pow_left/right`, `Nat.two_pow_pos`, `Nat.one_le_two_pow`, `Nat.pow_pos`,
  `Nat.le_mul_of_pos_right`, `decide_eq_true_eq`, `ite_eq_left/right`.
- Other lanes (only if your task needs them): Rust `rustup run stable-x86_64-pc-windows-gnu
  rustc -O` (gcc at `C:\mingw64\bin`); python 3.13 on PATH; MiKTeX pdflatex at
  `C:\Users\Adi Tauqir\AppData\Local\Programs\MiKTeX\miktex\bin\x64`; iverilog/yosys via
  junction `C:\oss-cad-suite` (paths with spaces break them).
## 2. Paper 1 interface — the exact signatures you build on

All live in `paper1\magnification.lean` (1361 lines; read the file itself for full doc
comments — line refs below). Circuit model (Section 1–2, lines 79–165):

```lean
inductive Gate where
  | const (b : Bool) | var (i : Nat) | and2 (a b : Nat) | or2 (a b : Nat) | not1 (a : Nat)
def Gate.wfAt (g : Gate) (i : Nat) : Bool        -- refs must be < i
def List.wfCircuit (gs : List Gate) : Bool
def Gate.value (g : Gate) (n : Nat) (x : Fin n → Bool) (vals : Array Bool) : Bool
def List.values (n : Nat) (x : Fin n → Bool) (gs : List Gate) : Array Bool
def evalCircuit (n : Nat) (gs : List Gate) (x : Fin n → Bool) : Bool  -- value of LAST gate; [] = false
def decodeRow (n r : Nat) : Fin n → Bool          -- fun i => Nat.testBit r i.val
def MCSP (n s : Nat) (T : Array Bool) : Prop :=
  T.size = 2 ^ n ∧ ∃ gs : List Gate,
    gs.length ≤ s ∧ gs.wfCircuit = true ∧
      ∀ r < 2 ^ n, evalCircuit n gs (decodeRow n r) = T[r]!
```

Machine model (Section 4, lines 304–405):

```lean
structure OTMConfig where  ctrl : Nat;  head : Nat;  tape : Nat → Bool
structure OTM where
  states : Nat
  delta : Nat → Bool → Nat × Nat × Bool   -- (ctrl,bit) ↦ (nextCtrl, move, writeBit); 0=left,1=right,2=stay
  work : Nat
  statesPos : 0 < states
  ctrlOk : ∀ c bit, c < states → (delta c bit).1 < states
  haltAbsorb : ∀ c bit, 1 ≤ c → c < states → (delta c bit).1 = c
def OTM.tick (m : OTM) (c : OTMConfig) : OTMConfig   -- delta sees ONLY (c.ctrl, c.tape c.head)
def OTM.runK (m : OTM) (c : OTMConfig) : Nat → OTMConfig
def OTM.startConfig (T : Array Bool) : OTMConfig     -- ctrl 0, head 0, tape := fun i => T[i]!
def OTM.instSize (n s : Nat) (T : Array Bool) : Nat  -- T.size + n + s + 2
def OTM.instConfig (n s : Nat) (T : Array Bool) : OTMConfig
  -- T at [0,size-1], true marker at size, unary n, false marker, unary s; ctrl 0, head 0
def OTM.HaltsIn (m : OTM) (c : OTMConfig) (k : Nat) : Prop   -- ∃ j ≤ k, ctrl_j ≠ 0
def OTM.RunsIn (m : OTM) (c : OTMConfig) (k : Nat) (b : Bool) : Prop :=
  ∃ j ≤ k, (∀ j' < j, (runK m c j').ctrl = 0) ∧ (runK m c j).ctrl ≠ 0 ∧
    ((b = true) ↔ (runK m c j).ctrl = 1)
```

Key OTM lemmas: `runK_add`, `runK_ctrl_halt_eq` (freeze past a halt), `exists_first_halt`,
`runK_ctrl_lt`, `tick_ctrl_absorb` (lines 407–488).

Verifier / P=NP (Section 5, lines 494–647): `PolyTimeVerifier`, `def PEqualsNP` (verifier
form, with the `RunsIn` tie at `instConfig`), `mcspVerifier`, `mcsp_poly_decidable`.

Structures (Section 6, lines 661–753):

```lean
inductive TimeConstructible : (Nat → Nat) → Prop   -- idF, constF, addF, mulF, divF, pow2F, maxF
def sRat (a b n : Nat) : Nat := max n (2 ^ ((a * n + (b - 1)) / b))
structure StreamingAlgorithm (s : Nat → Nat) where
  init : Nat
  step : Nat → Bool → Nat
  finish : Nat → Bool
  updateTime : Nat → Nat
  work : Nat → Nat
  workOk : ∀ n, work n ≤ updateTime n
  workPos : ∀ n, 1 ≤ work n
  stateBits : Nat → Nat
  stateBitsOk : ∀ n, stateBits n ≤ updateTime n
  stateOk : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n → ∀ k ≤ T.size,
    (T.take k).foldl step init < 2 ^ stateBits n
  correct : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n →
    (finish (T.foldl step init) = true ↔ MCSP n (s n) T)
structure OneTapeAlgorithm (s : Nat → Nat) where
  m : OTM
  steps : (N : Nat) → Array Bool → Nat
  halts : ∀ n T, T.size = 2 ^ n → ∃ j ≤ steps (2 ^ n) T, (runK m (startConfig T) j).ctrl ≠ 0
  correct : ∀ n T, T.size = 2 ^ n →
    ((runK m (startConfig T) (steps (2 ^ n) T)).ctrl = 1 ↔ MCSP n (s n) T)
def InOneTape101 (s : Nat → Nat) : Prop :=   -- ∃ M, C, n0, ∀ n N T, (steps)^200 ≤ C^200 * N^202
def OneTapeHard101 (s : Nat → Nat) : Prop := ¬ InOneTape101 s
structure TiedOneTape (s : Nat → Nat) where  -- Section 10, lines 1167–1172
  m : OTM
  steps : (N : Nat) → Array Bool → Nat
  ties : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n →
    ∃ b : Bool, (b = true ↔ MCSP n (s n) T) ∧ OTM.RunsIn m (OTM.startConfig T) (steps (2 ^ n) T) b
def InOneTape101Tied (s : Nat → Nat) : Prop  -- lines 1176–1179
structure TiedDecider (lang : Nat → Array Bool → Prop)  -- lines 1287–1294 (instConfig tie)
```

The three axioms + headline (Section 9–10, lines 1042–1257):

```lean
axiom mcsp_streaming_under_PNP (hPnp : PEqualsNP) :        -- A1
    ∃ c d : Nat, ∀ s : Nat → Nat, TimeConstructible s → (∀ n, n ≤ s n) →
      ∃ M : StreamingAlgorithm s, ∀ n, M.updateTime n ≤ c * (s n + 1) ^ d
axiom streaming_to_one_tape :                              -- A2 (untied)
    ∀ (s : Nat → Nat) (M : StreamingAlgorithm s),
      ∃ A : OneTapeAlgorithm s, ∀ n T, T.size = 2 ^ n → A.steps (2 ^ n) T ≤ 2 ^ n * M.updateTime n
axiom streaming_to_one_tape_tied :                         -- A2-tied
    ∀ (s : Nat → Nat) (M : StreamingAlgorithm s),
      ∃ T : TiedOneTape s, ∀ n Tarr, Tarr.size = 2 ^ n → T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n
theorem oneTape_magnification (hPnp : PEqualsNP) :
    ∃ b : Nat, 4 ≤ b ∧ InOneTape101 (fun n => sRat 1 b n)
theorem oneTape_magnification_tied (hPnp : PEqualsNP) :
    ∃ b : Nat, 4 ≤ b ∧ InOneTape101Tied (fun n => sRat 1 b n)
```

Arithmetic support (Sections 7–8): `mul_sRat_div_ge`, `sRat_div_mul_le`, `b_le_div`,
`sRat_one_eq`, `two_pow_ge_sq` (k*k ≤ 2^k for 4 ≤ k), `sq_le_two_pow_add_one`,
`sRat_pow_regime1 (b d n) (hb : 4 ≤ b) (hdb : 200*d ≤ b) (hn : b*b ≤ n) :
(sRat 1 b n + 1)^(200*d) ≤ 2^(200*d + n + b - 1)`, `sRat_pow_regime2`, `finish_le`,
`finish_le2`, `core_bound (c d b) (hb) (Y) (hY) (n N) (hN) : (N*c*Y n)^200 ≤
(c * 2^(200*d*(b+1)+b) + 1)^200 * N^202`.
## 3. Milestone 1 analysis — three barriers (main agent, derived 2026-12-06)

Goal signature (the constructive replacement for A2-tied):

```lean
theorem streamingToTiedOneTape (s : Nat → Nat) (M : StreamingAlgorithm s) :
    ∃ T : TiedOneTape s, ∀ n Tarr, Tarr.size = 2 ^ n →
      T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n
```

**B1 — state visibility.** `OTM.tick` feeds `delta` ONLY `(ctrl, tape[head])`. `ctrlOk`
pins every control `< states` (one fixed Nat). The streaming state after k bits is
`< 2^(stateBits n)` and `stateBits n ≤ updateTime n ≤ c*(sRat+1)^d` is unbounded in n.
`M.step` is MONOLITHIC (`Nat → Bool → Nat`), so advancing the fold requires calling
`M.step state bit` with the FULL state visible to `delta` — i.e. the state must live in
the control, so `states` must exceed every reachable state value. A single fixed OTM
cannot do that for all n. Escape: hypothesis `hK : ∃ K, ∀ n, M.stateBits n ≤ K`
(bounded state) makes the control carry `(state, phase)` packed, `states := 2^K * P`.

**B2 — stopping / N-knowledge.** The machine must reach its first halt exactly when the
fold over `T.take (2^n)` is done. But `startConfig T` does NOT encode `N = T.size`:
cells ≥ N are blank `false`, and trailing data `false`s are indistinguishable from
blanks. Any fixed lookahead R fails (adversarial T ending in ≥ R false bits); the control
cannot count to N (finite); a tape counter needs a position and the head-shuttle cost is
O(N²) > budget N·updateTime n whenever updateTime n < N (which is the case in the
magnification application: updateTime ~ 2^{n/200} << N). Escape: N-delimited
initialization — Paper 1 already has the pattern: `OTM.instConfig` (used by the DECIDER
tie) encodes `n`, `s` after T with markers; the streaming tie (`startConfig`) lost that
information. Paper 2's fix: a `simConfig`-style init (T + marker + unary n), which is a
STRENGTHENING (new def on top of Paper 1's exact OTM), not a weakening — allowed by the
Hard Interface Rule.

**B3 — false-extension invariance (the killer; A2-tied is REFUTABLE).** For
`T̂ = T ++ false^k` with `T̂.size = 2^m`: `startConfig T = startConfig T̂` pointwise
(`T[i]! = T̂[i]!` for ALL i, since out-of-bounds `get!` = false = the appended bits), so
EVERY run is identical, so ANY `OneTapeAlgorithm`/`TiedOneTape` at threshold `s` forces:

```
MCSP n (s n) T  ↔  MCSP m (s m) T̂      for all valid extension pairs
```

But MCSP at `sRat 1 b` is NOT invariant. Concrete violation, b = 4, n = 16, m = 17:
`sRat 1 4 16 = 16`, `sRat 1 4 17 = 32`. Let `f = OR(x₀..x₁₄)` viewed as a 16-variable
function (x₁₅ unused); `T` = its 2^16-row table; `T̂ = T ++ false^65536` (2^17 rows).

- `minsize(f) = 29` EXACTLY. Upper: 15 var gates + 14-gate or2 chain. Lower (the only
  real lemma needed): for a gate list `gs` computing T's rows, let `B` = number of
  `and2`/`or2` entries. Prove `deps(gate i) ≤ B + 1` variables, where `deps` is the set
  of variable indices reachable through references (induction on position; `and2 a b`:
  deps(a) ∪ deps(b), binary count adds 1). The output must depend on all 15 vars
  (rows r=0 vs r=2^i differ), so `15 ≤ B + 1`, `B ≥ 14`; plus ≥ 15 distinct `.var`
  entries ⇒ `gs.length ≥ 29 > 16` ⇒ `¬ MCSP 16 (16) T`.
- `MCSP 17 (32) T̂` HOLDS: explicit 32-gate witness for `g₁₇ = OR(x₀..x₁₄) ∧ ¬x₁₆`:
  positions 0–14 `.var i`; 15–28 or2 chain (`or2(acc, var)`); 29 `.var 16`;
  30 `.not1 29`; 31 `.and2 28 30`. For r < 2^16: bit16(r)=0 ⇒ output = OR(bits 0..14)
  = T[r] = T̂[r]; for r ≥ 2^16: bit16(r)=1 ⇒ output = false = T̂[r].
- Invariance violated ⇒ NO `TiedOneTape (sRat 1 4)` and NO `OneTapeAlgorithm (sRat 1 4)`
  exists ⇒ **axiom A2-tied (and A2) is false as stated** ⇒ chaining A1 (under
  `PEqualsNP`, at `s := sRat 1 4`, which is TimeConstructible and ≥ n) gives a streaming
  M, then A2-tied gives a TiedOneTape, contradiction:

```lean
theorem A1A2_refute_pnp (hPnp : PEqualsNP) : False   -- i.e. A1 + A2 ⊢ ¬ PEqualsNP
```

Honest reading for the paper: the cited real-world A2 (ToCS 2022 Lemma 10) simulates a
one-tape machine whose input is DELIMITED (it knows the input length). Paper 1's
`startConfig` tie dropped that length information, so formalized A2 over-claims. The bug
is the INITIALIZATION, not the cited mathematics. Paper 2's deliverables: the refutation
(ATTACK1), the diagnosis (B1/B2/B3 analysis), and the fix packaged as a strengthening
(`simConfig`-tied simulation, M1) — WITHOUT touching the vault.

NOTE: for the headline's own threshold `s = sRat 1 (200*max d 1)` (linear regime,
s(n) ≈ n) the invariance is NOT refuted by this pair (the ¬OR factor forces
minsize(g) ≥ 2m-1 > m there) — the attack refutes the UNIVERSAL axiom (∀ s), which is
what the headline consumes. Say this precisely in the report.

**VERIFIED UPDATE (2026-12-07, literature audit + builders):**

- Lemma 10 re-verified verbatim from the STACS 2021 PDF: the simulated machine carries
  "a one-way read-only input tape" and the bound is `O(N·poly(t(N)))` (Thm 59 folds the
  polynomial into p). The read-only input tape is exactly the input-length knowledge
  `startConfig` drops — the literature route and the B2/B3 startConfig route independently
  identify the same gap. (Manuscript corrected; vault patch v1.0.1.)
- **B4 (new barrier, savant/M1):** `OTM.haltAbsorb` absorbs every control ≥ 1, so along
  any run ctrl = 0 until the first halt — `delta` has two active rules and the machine is
  a two-rule scanner while running (`run_determined_by_ctrl0`). The streaming state cannot
  live in the control; the general bounded-state simulation needs a Paper 2 machine with
  halt set {1,2}. `M1.lean` (528 lines) lands `simConfig` (delimited init), `TiedOneTapeSim`,
  the B1 barrier theorem, a bounded-state toy, and `OpenPremise_M1` (a `def`, not an axiom).
- `ATTACK1.lean` (1204 lines) lands the B3 refutation machinery + the UNCONDITIONAL
  `not_mcsp_T16 : ¬ MCSP 16 16 T16`; the refutation `A1A2_refute_pnp_of_upper` is staged
  on the explicit hypothesis `hUp : MCSP 17 32 T17` (witness + chain invariants proved;
  the symbolic row identity stalls in whnf). Closing hUp = deepseek second pass.

## 4. Milestone 2 spec — crossing sequences (for the M2 builder)

Hennie-style crossing sequences for Paper 1's `OTM`, benchmark: Palindromes on `2^n`
bits (or Disjointness). **Citation: Hennie, *Information and Control* 8(6):553–578,
1965** (verified via the STACS 2021 paper's own reference list — not 1967). Deliverables
in order, each a compiled Lean theorem:

1. `def crossData (m : OTM) (c : OTMConfig) (k : Nat) (bnd : Nat) : List (Nat × Nat)` —
   the sequence of `(ctrl, moveDir)` pairs whenever the head crosses the boundary
   `bnd ↔ bnd+1` within k steps. (Dir: 0 = crossing leftward i.e. from bnd+1 to bnd,
   1 = rightward.) Define via recursion on steps with the config from `runK`.
2. Lemma: every tick changes `head` by at most 1, so each tick contributes to at most
   one boundary crossing; total crossing length ≤ k. (Needs: `head` evolution lemma from
   `tick` — move 0: head-1, 1: head+1, 2: head.)
3. Splice/determinacy lemma (the heart): if two runs from configs that agree on
   `(ctrl, head = bnd, tape restricted to cells ≥ bnd+1 ... )` produce the SAME crossing
   sequence at boundary bnd and the same entering ctrl, then their exit configurations
   agree — prove by strong induction on steps (`Nat.strongRecOn`). State it carefully:
   the crossing sequence + entering ctrl + the tape contents on one side determine the
   interaction. (This is where most of the difficulty lives; a restricted version —
   machines whose head never crosses bnd more than L times — is acceptable for v1.)
4. Pigeonhole/counting: if all inputs of length N run in ≤ T steps, some boundary has a
   crossing sequence of length ≤ T/(N-1); two right halves with equal sequences and equal
   entering ctrl are indistinguishable to the machine; Palindromes distinguishes them ⇒
   `2^(N/2) ≤ (2*states)^(L+1)` ⇒ `T ≥ N * (N/2 / log₂(2*states)) - O(N)`.
   For v1, prove the bound for FIXED `states` (constant-state machines): `T ≥ c * N²`
   with c explicit. Unbounded-states version = the `OpenPremise` packaging if needed.
5. Everything unconditional: no axioms beyond the standard three. This is Paper 1's
   proof that its OTM supports real LOWER bounds (Milestone 2's whole point).

Suggested file: `paper2\M2.lean`. If the full pigeonhole is too big, land items 1–3 plus
a restricted-regime bound and record the gap precisely (Build 2 M3 says: pinpoint exactly
where the method stalls).

## 5. Red-team auditor role (each builder must self-audit first)

After your milestone compiles, audit YOUR OWN theorems before reporting:
1. `#print axioms` on every theorem — paste output in your report.
2. Try to prove the premise `False` / find a trivial satisfier (vacuity check): e.g. for
   M2's lower bound, check a constant-time machine cannot satisfy it; for ATTACK1, check
   the invariance lemma is not accidentally proving both sides (it forces an
   EQUIVALENCE — the contradiction comes from the explicit pair, not from the lemma).
3. Log attempts (successful or not) in your report's "Red-team" section; the main agent
   consolidates into `paper2\audit_log.md`.
## 6. Task map (which agent builds what)

| File | Owner | Content |
|---|---|---|
| `paper2\ATTACK1.lean` | deepseek-v4.1 | B3 invariance refutation: `startConfig` extension equality lemma, forced-invariance for `OneTapeAlgorithm`/`TiedOneTape`, the OR₁₅ table T + T̂, `deps ≤ B+1` lower bound (`¬ MCSP 16 16 T`), explicit 32-gate witness (`MCSP 17 32 T̂`), and `A1A2_refute_pnp (hPnp : PEqualsNP) : False`. This is the HIGHEST-VALUE target — it refutes Paper 1's axiom. |
| `paper2\M1.lean` | savant-1.4#high | B1/B2 barrier documentation + the constructive simulation UNDER explicit hypotheses: `hK : ∃ K, ∀ n, M.stateBits n ≤ K` (state in control) and an N-knowledge hypothesis (either `hN : ∀ n, 2^n ≤ M.updateTime n` making a shuttle counter affordable, or a `simConfig`-style delimited init packaged as a Paper 2 strengthening `TiedOneTapeSim`). Prove the tied simulation + step bound under the chosen hypothesis; package anything unreachable as `def OpenPremise` + the honest gap analysis. |
| `paper2\M2.lean` | deepseek-v4.1 (after ATTACK1) or a second pass | Crossing sequences per §4. |
| `paper2\literature_check.md` | hy4-flash | Literature proofread of the Paper 1 IEEE manuscript (see its own task prompt). |
| `paper2\source_legitimacy.md` | kimi-k3.1-pro#high | Per-bibitem source legitimacy check via web (see its own task prompt). |

Order of work for the deepseek agent: ATTACK1 first (highest value), then M2 if budget
allows. The savant agent: M1.

**STATUS (2026-12-07, round 9):** ATTACK1 ✅ (1393 lines; `A1A2_refute_pnp`
unconditional, axioms [A1, A2-tied, std3]). M2 ✅ machinery + linear +
**QUADRATIC** (`M2.lean` 2127 lines, `cb721d1`: `palindrome_quadratic : m² ≤
2d·T`, `palindrome_quadratic_N : N² ≤ 32d·T`; 88 axiom checks std3-or-fewer).
**RED-TEAM ROUND 8 ✅ — VACUITY ATTACK SUCCEEDED**: `hacc ∧ hrej` jointly
unsatisfiable for EVERY Paper-1 `OTM`, m ≥ 1 (`haltAbsorb` FIELD ⇒ ctrl pinned
0; case analysis on delta 0; every splice shares member's prefix + 1-block) ⇒
bounds VACUOUS for Paper 1's OTM — labeled everywhere (`REDTEAM_M2.md` hy4,
audit_log round 8, M2.lean header L49–55, report R4.0). Root cause = B4.
M2B ✅ **OTM2 port + non-vacuity witness** (`M2B.lean` 1535 lines, `b789229`:
`spliceProperty_holds2`, `palindrome_bound_uncond2 : 2^m ≤ 2(2Q+2)^{T+1}`,
`palindrome_time_lower2`; witness `mm1` states2=11, m=1, T=5 kernel-decided;
`m2_premises_nonvacuous : ∃ mm m T, …`; 30 axiom checks std3-or-weaker,
witness chain [propext, Quot.sound]; exit 0 / 1720 ms). M1 ✅ (`M1B.lean`
654 lines, `toy_sim_realized`). M3 spec ✅ (§8 below). Literature/source
audits ✅ (vault v1.0.1).
**M2B red-team ✅ round 9 (hy4, `REDTEAM_M2B.md` 169 lines, main-agent
verified vs tick/palTape/splice/mm1Delta)**: port sound (A1/A4/A5), witness
honest — but significance BREAKS: residual vacuity `states ≤ 3`; bite instance
(m=7,Q=2,T=1) doubly unsat; **every satisfier needs T ≥ 3m** (A3: pair
(2^{m−1}, 0), agree cells < 3m, head ≤ step) ⇒ crossing bound SUBSUMED;
padding attack (A6, declared states inflatable). M4 census probe ✅
(`probes/count_hard_tables.rs`: exact D(n,s) + concrete hard tables, all
cross-checks pass).
M3 round 1 ✅ gate (985 lines, exit 0 / 1504 ms, std3; CHMY =
Cheraghchi–Hirahara–Myrisiotis–Yoshida STACS 2021 LIPIcs 187:23 verified vs
primary source; journal TCS 68(4):868–899 (2024) — builder's "ToC" off).
M2B round 2 ✅ gate (1799 lines, exit 0 / 2946 ms, std3;
`satisfier_time_lower : 3m ≤ T` + `bound_of_premises` + mm2 (Q=35, m=2,
T=8) + `mm*_time_consistent`; round-1 preserved; proof verified vs the A3
argument). M3 red-team ✅ round 11 (hy4: counting fails to break — census
cross-check; BREAKS: `hard_table_sRat` max-inactivity (kernel: sRat 1 8 40 =
40), CHMY citations (Prop. 8 / Def. 13 / Lem. 14–15 / Thm 3/16/21 / Cor. 23
— main-agent pdftotext verified), µ error term false for b > n; n₀
sufficient-not-tight).
M3 round 2 ✅ gate (1362 lines, exit 0 / 1727 ms, std3, non-std3 = 0;
phase A: `hard_table_sRat` + hn2 + `hard_table_sRat_mu` µ-package; phase B:
`OnePass2` + `onePass2_palindrome_bound : 2^m ≤ 1+2Q` (constant in m/T —
honest correction to §10(b)'s linear-in-m suggestion) + `mm1_onePass` /
`mm2_onePass` non-vacuity; phase C: `tableArray` bridge — Paper 1's MCSP
takes **Array Bool** (magnification.lean L161; §10(c)'s "List" was wrong) +
`McspSpliceHard : Prop`; S1–S3 stall analysis in report §R3). M1C ✅ gate
(165 lines, exit 0 / 833 ms, std3, zero forbidden tokens; additive sim
bound under hK alone; hU site pinned + tight via `mul_at_zero_iff`;
`OpenPremise_M1_add` + holds + implies_target). Probe `otm2_sim.rs` 44/44
PASS (A3 invariant = ctrl + head + cells 0..3m−1; probe-self-bug fixed).
CHMY ref [36] = Shannon 1949 (bibliography-verified). Audit round 12.
M3 red-team round 13 ✅ gate (`REDTEAM_M3B.md`, hy4): A1/A2/A4/A5 fail to
break; **BREAK: `McspSpliceHard` quantifier** (`p = 4m−1` collapses to the
member; `p = 4m−2` conditionally — kernel-checked m=1,2); fix `p ≤ 2m` +
new `onePass2_states_lower : 2^(m−1) ≤ Q` (parity) + hn2 semantic label +
header fix + M1C significance label. Re-gate: exit 0 / 1714 ms, 48 axiom
outputs std3, 1402 lines. Audit round 13. M1C caveat logged: no new step
into the ¬PEqualsNP chain (hK genuine; not an A2 replacement).
M4 manuscript ✅ (`paper2/main.tex`: 6 pages, exit 0 / 0 errors, 12
bibitems, watermark verified in the content stream --- rotation matrix
4×/page; round 14).  Compile fixes: 8 DeclareUnicodeCharacter +
name/formula split on 4 texttt lines (text-mode `^` is catcode 7).
Round 15 paper red-team ✅ (`REDTEAM_PAPER2.md`: 7 editorial breaks ---
abstract/conclusion missing `hn2`, OTM2 halt "toggle" false, "can in
two" unsupported, padding verdict flipped, published-counts cross-check
wrong, CHMY header unattributed, `p < 4m` tense; all verified against
primary sources, 11 edits, re-gate exit 0 / 0 errors / 6 pages /
watermark 4×/page).  Deliverables assembled:
`final_solution/magnification2/` (manuscript tex+pdf, statement,
README, lean/ 8 files standalone-rebuilt 8/8 exit 0 with 219 axiom
outputs std3 + ATTACK1's A1/A2 lines only, probes/ sources, audit/
5 reports).
**DONE: M4 close-out --- final commit/push.**

Hints for the hUp closure (the whnf blocker): restate `w17` as
`vGates 15 ++ orChain 14 ++ [.var 16, .not1 29, .and2 28 30]` and split the fold with
append-split lemmas (`List.foldl_append` if Std has it, else prove the split by induction
on the list) instead of let-binding V; peel the last three gates one at a time with
`evalCircuit_concat_singleton` (already in the file); keep `decodeRow`/`xv` fully
symbolic — never reduce the 2^16/2^17 arrays; finish with `orUpTo_congr` + `xv_decodeRow`.

## 7. Report format (every agent)

Write your findings to `paper2\<yourtask>_report.md` (watermarked):
1. **Files written** (paths + line counts).
2. **Theorem inventory**: every `theorem`/`def` you added, one line each, with its
   `#print axioms` output pasted verbatim.
3. **Compile evidence**: the exact lean command + exit code + elapsed ms of the FINAL
   successful run of each file.
4. **Red-team section**: your own vacuity/satisfier attacks (§5) and their outcomes.
5. **Gaps**: what is proved vs. what remains, stated precisely (no overclaiming).
Then reply to the parent with a ≤ 20-line summary. Do NOT run mutating git commands.

## 8. M3 spec (drafted 2026-12-07, main agent; M2B in flight)

Build 2 M3 (L61–65): "Push Crossing Sequences Directly Against MCSP".
1. Unconditional OTM lower bounds for restricted regimes (1-pass / k-pass OTM,
   or state-bounded OTM on MCSP).
2. Formalize the exact reduction step / counting argument used in CHMY
   (`MCSP[2^{µn}]`, µ near 1) vs. the `sRat 1 b n` (`µ = 1/b`, b ≥ 4) regime.
3. Push as far as mathematically valid + pinpoint the exact inequality where
   crossing-sequence / locality methods stall short of `∀ b ≥ 4`.

**Dependency**: M3 builds on **M2B** (OTM2, non-vacuous), NOT on M2 — the
Paper-1-OTM bounds are vacuous for m ≥ 1 (round 8). Items 1/3 need M2B's
`crossData2`/`SpliceProperty2`; item 2 (regime formalization) is
model-independent and proceeds in parallel.

**Design crux (main-agent analysis)**: for palindromes, `hrej` was free
(cross-splices are structurally non-palindromes). Against MCSP, `hrej`
("cross-spliced instances rejected") becomes a COMPLEXITY fact: the spliced
table must not be a small circuit's table. So:
- Family `{T_x : x < 2^m}` with x embedded in the table (e.g. first m cells);
- Members accepted within T (hacc — size-s circuit exists by construction);
- Table-splices at boundary p: `hrej` = spliced table has no size-s circuit —
  package as `def McspSpliceHard (m s p : Nat) : Prop` (NEVER an axiom) +
  prove `McspSpliceHard -> cs-injectivity -> T ≥ m²/(2d)` cleanly;
- cs-injectivity via M2B's `SpliceProperty2` + boundary-independence of the
  splice (as deepseek's `splice_pal_boundary` did for palindromes).

**Item 1 candidates**: (a) 1-pass OTM2 on the family: each boundary crossed ≤
once → cs length ≤ 1 → injectivity gives `2^m ≤ 1 + 2·states` (the M2B witness
is itself 1-pass — non-vacuous); (b) state-bounded OTM2: the linear +
quadratic bounds ported via deepseek's §9.

**Item 2 scope** (M3 round 1, deepseek): (i) sRat arithmetic —
`sRat 1 b n = max n (2^{⌈n/b⌉})` (magnification.lean L681), max-inactive
threshold, kernel checks (sRat 1 4 16 = 16, sRat 1 4 17 = 32 — the B3 pair;
sRat 1 1 n = 2^n); (ii) µ-dictionary: N = 2^n, s = 2^e with e ∈ [n/b,
(n+b−1)/b] → s = N^µ, µ ∈ [1/b, 1/b + 1/n] (exponent-inequality form, Core+
Std); (iii) counting argument: #size-≤s circuits over n variables (Paper 1's
gate model) ≤ B^s; pigeonhole `∃ T, ¬MCSP n s T` when 2^{2^n} > count,
instantiated at s = sRat 1 b n (b ≥ 2) AND at the µ-near-1 slice
s = 2^{⌊µn⌋}, µ < 1; (iv) report: the exact CHMY counting/reduction step at
µ near 1 (fetch source: ITCS 2020 "Beyond Natural Proofs", LIPIcs 152, or
mcsp.work), the "CHMY" attribution flag (Build 2 shorthand — candidate
CHOPRS; verify in M4), where the sRat 1 4 slice (µ = 1/4) sits on the curve.

**Item 3 (the stall)**: target `∀ b ≥ 4`; expected stall = the splice-hard
premise must hold at every boundary for machines with Q states, and the
counting gives injectivity at 2m+1 boundaries; deliverable: `M3_report.md`
pinpoints the exact inequality (a stall lemma with explicit threshold, e.g.
`SpliceHardPremise m s -> bound holds for m ≤ M(s,Q)`, M explicit) +
falsification probes: at small (m, s), kernel-decide whether all cross-splices
are size-s hard (premise holds → bound applies) and exhibit an easy splice
(premise fails → bound honestly inapplicable there).

**Files**: `paper2/M3.lean` (imports paper2.M2B + paper1.magnification),
`paper2/M3_report.md`. Owner: deepseek. Red-team: hy4 (signatures + axioms
only) → `paper2/REDTEAM_M3.md`, audit round 11.

## 9. M2B round 2 spec (drafted 2026-12-07, main agent; hy4 red-team round 9, VERIFIED)

hy4 red-teamed M2B (`REDTEAM_M2B.md`, 169 lines). Main-agent verification
against primary sources (`OTM2.tick` M1B L45–52, `palTape` M2B L1245–1250,
`splice` M2B L325–326, `mm1Delta` L1380–1418): all six attacks checked.

- **A1 residual vacuity (CONFIRMED)**: `states ≤ 3` ⇒ only running ctrl is 0
  ⇒ accept iff `(delta 0 (palTape m 0 0 = false)).1 = 1`. A = ∅ kills hacc
  (x=0); 0 ∈ A kills hrej (splice (0,1), cell 0 = false); 1 ∈ A kills hrej
  (splice (1,0), cell 0 = true). Satisfier needs **states ≥ 4** (m ≥ 1).
- **A2 disjointness (CONFIRMED — headline breaks)**: witness (mm1, m=1, T=5,
  Q=11) slack 2 ≤ 2·24⁶; bite instance (m=7, Q=2, T=1) doubly unsatisfiable
  (Q ≤ 3 by A1; T=1 forces `(delta 0 false).1 = 1`, which also accepts splice
  (0,y) — cell 0 shared). "Non-vacuous bound" → honest decomposition.
- **A3 T ≥ 3m (CONFIRMED — gold)**: pair x\* = 2^{m−1}, y = 0 (palTape is
  LSB-first: cell k = testBit x k). Member vs splice(·,·,2m) agree on cells
  0..3m−1 (cells ≤ 2m copied; cells 2m+1..3m−1 both true — 1-block), first
  differ at cell 3m. `tick`: head ∈ {h−1, h+1, h} (dirCode 0/1/_, Nat
  truncation) ⇒ head at step s ≤ s ⇒ T < 3m ⇒ the accepting member run
  (tf ≤ T) never leaves [0,3m) ⇒ mirror-run induction (tick reads tape[head],
  writes head only) ⇒ splice run has ctrl 1 at tf ⇒ hrej fails. Hence
  **3m ≤ T for every satisfier**. Subsumption: Q ≥ 1 ⇒ 2Q+2 ≥ 4 and m ≤ T+1
  ⇒ 2^m ≤ 4^{T+1} ≤ 2(2Q+2)^{T+1} — the crossing bound never bites where the
  premises hold.
- **A4/A5 (CONFIRMED sound)**: mm1 traces (accept t=5: 3→5→7→9→1 /
  4→6→8→10→1; reject t=4 via ctrl 2), delta total/ctrlOk/haltAbsorb;
  `acceptsAt2_iff` airtight.
- **A6 (CONFIRMED)**: crossing alphabet 2Q vs B = 2Q+2 loose (carry-over);
  NEW padding attack — declared `states` inflatable (same delta, states :=
  10⁶ ⇒ same premises, bound ×10³⁸): quantitative content is machine-specific;
  label (reachable-control refinement = future lane).
- **m=2 sketch (hy4 A3)**: layout confirmed (cells 6/7 = b1,b0; splices differ
  there); controls plausible; unformalized.

**Round 2 scope (savant — extend `paper2/M2B.lean` IN PLACE, keep every
existing theorem + `M2B_report.md` append §R5; rebuild M2B.olean; no git)**:

(a) **Mirror lemma** (new, small): same ctrl + same head + tapes agreeing
    below K + heads staying < K for s ≤ t ⇒ runs agree (ctrl, head, tape
    below K) at step t. Induction on t; tick reads tape[head] (head < K ⇒
    same bit), writes head only (< K, same bit). Plus
    `runK_head_le : (runK m c s).head ≤ c.head + s`. Check existing
    `splice_halts_left` (M2B L343) + `AgreeLe` (L~200s) — reuse if it fits;
    the new lemma needs agreement below 3m with splice boundary 2m, so it is
    strictly stronger. Quirk: no `by_contra` — use `Nat.lt_or_ge` + absurd or
    `omega` with the negated inequality.
(b) **`satisfier_time_lower`** — headline: ∀ mm m T, 1 ≤ m, hacc ∧ hrej (the
    `palindrome_bound_uncond2` hypothesis forms, L1343–1348) → **3 \* m ≤ T**.
    Proof: x\* = 2^{m−1} < 2^m, x\* ≠ 0; agreement cells < 3m by palTape case
    split (only k < 3m needed); if T < 3m: head ≤ s ≤ tf < 3m ∀ s ≤ tf ⇒
    mirror ⇒ splice (x\*,0) has ctrl 1 at tf ⇒ hrej fails. Contradiction.
(c) **Subsumption**: `theorem bound_of_satisfier_time (mm : OTM2) (m T : Nat)
    (h3m : 3*m ≤ T) : 2^m ≤ 2*(2*mm.states+2)^(T+1)` (statesPos ⇒ 2Q+2 ≥ 4;
    chain 2^m ≤ 4^m ≤ 4^{T+1} ≤ (2Q+2)^{T+1} ≤ 2(2Q+2)^{T+1} via
    `Nat.pow_le_pow_of_le_left/right`, m ≤ T+1 by omega) + corollary:
    premises ⇒ bound, with the bound's content = T ≥ 3m.
(d) **m=2 kernel witness** (bridges disjointness): `mm2 : OTM2`, states = 35.
    Encoding: ctrl 1 = accept, 2 = reject, 0 = start, 3 + 8·p + ph with
    p = 2·b0 + b1 ∈ 0..3, ph ∈ 0..7 (read c0, read c1, verify c2..c5 = 1,
    cmp c6 vs b1, cmp c7 vs b0); all moves right (dirCode 1); write = read
    bit. `delta 0 b = (3 + 16·(if b then 1 else 0) + 1, 1, b)`; ph 0→1
    stores b0, ph 1→2 stores b1; ph 2..5: bit true → ph+1 else 2; ph 6:
    bit = b1 → 7 else 2; ph 7: bit = b0 → 1 else 2; catch-all (c,2,b) for
    c ≥ 11... (c ≥ 35 unreachable; outputs ≤ 34 < states ✓). Tape:
    b0 b1 1111 b1 b0 (8 cells, cell 8 false). Splice(x,y) = same shape with
    (b1',b0') ⇒ x ≠ y ⇒ mismatch at cell 6 or 7 ⇒ reject. Accept t=8,
    reject t=7/8. `mm2_hacc`/`mm2_hrej` by decide (mirror mm1's proof shape:
    hrej via ctrl-2-at-t0 + `rejectsAt2`, or bounded decide + absorption);
    `premises_nonvacuous_m2` : the (mm2, m=2, T=8) instance of the premise
    pair. Consistency vs (b): T = 8 ≥ 3·2 = 6 ✓.
(e) **Report §R5**: theorem inventory + verbatim `#print axioms`; R5.0 =
    round-9 verdict table (A1–A6 above); R5.1 = satisfier_time_lower +
    subsumption + honest decomposition: "crossing pigeonhole valid (std3);
    premises satisfiable (m=1: mm1, m=2: mm2, kernel-decided); every
    satisfier needs T ≥ 3m; the crossing bound is SUBSUMED by it — the
    crossing machinery's value is as a stepping stone (M3 splice-hard premise
    + counting, quadratic-sum port)"; update the M2B.lean header vacuity
    label (round 8 → round 9) + padding label (A6). Axiom target: std3;
    decide-heavy checks may be axiom-free.

## 10. M3 items 1/3 spec (drafted 2026-12-07, main agent; round-11 fixes folded in)

Status: item 2 ✅ (M3.lean round 1, 985 lines, gate `e363000`) + round-11
fixes (phase A). M2B round 2 ✅ gated (`satisfier_time_lower : 3m ≤ T`,
`bound_of_satisfier_time`, `bound_of_premises`, mm2 (Q=35, m=2, T=8),
`mm*_time_consistent`; M2B.olean fresh — import `paper2.M2B`).

**Phase A — round-11 fixes (deepseek, small; `REDTEAM_M3.md` A2/A4/A5/A6)**:
- **A2**: strengthen `hard_table_sRat` (M3 L929) hypotheses from `(2 ≤ b,
  40 ≤ n)` to also include `(b*(2*b+4) ≤ n)` (implies 40 ≤ n for b ≥ 4;
  keep both for b ∈ {2,3}) + a µ-slice package corollary: under the
  strengthened hypotheses, `sRat 1 b n = 2^e` (sRat_max_inactive) ∧ `n ≤
  b·e ∧ e·b ≤ n+b−1` (sRat_mu_dictionary) — the conclusion is now really
  the µ = 1/b slice. Kernel fact: `sRat 1 8 40 = 40` (max active without
  hn2 — the break).
- **A4**: report prose: error term `1/b + 1/n − 1/n²` → exact `(b−1)/(bn)`
  (false for b > n: b=100, n=1).
- **A5**: report citations → **Proposition 8** (attributed to CHMY's ref
  [36] — resolve [36]'s identity for M4's bib), **Definition 13**, **Lemmas
  14–15**, **Theorem 3/16**, **Theorem 21 + Corollary 23**; journal **ToCS
  68(4):868–899 (2024)**. (All main-agent pdftotext-verified.)
- **A6**: label n₀(b) = b(2b+4) and 40 "sufficient, not tight"; data: last
  active n: b=2 none, b=4 → 12, b=10 → 50.

**Phase B — item 1 (restricted regimes, unconditional OTM2 bounds)**:
- (a) `OnePass2 : OTM2 → Prop` — head never decreases along runs from
  `initConfig` (mm1/mm2 instantiate: all emitted dirCodes ∈ {1, 2}; verify
  the delta tables). Sharper bound from M2B's counting filtered to crossing
  sequences of length ≤ 1 (each boundary crossed at most once ⇒ cs is one
  symbol): injectivity gives 2^m ≤ 1 + (T+1)·2Q (or your form) + log-form
  T ≥ (m − 1 − log₂(2Q)) / log₂(2Q)-ish. Honest note: still linear in m;
  the 1-pass content = sharpened counting + the kernel witnesses are 1-pass.
- (b) State-bounded instances: instance table at (mm1: m=1, T=5, Q=11),
  (mm2: m=2, T=8, Q=35): `bound_of_premises` + `satisfier_time_lower`
  combined; bound vs slack, kernel-decided bites where they exist.

**Phase C — item 3 (MCSP push + stall pinpoint)**:
Family: T_x = palTape m x as a TABLE (N = 2^n ≥ 4m cells; x < 2^m in cells
0..m−1; 1-block m..3m−1; rev block 3m..4m−1; false beyond). Paper 1's MCSP
takes T : List Bool (L161–165: T.size = 2^n ∧ circuits) — bridge from M2B's
Nat → Bool tapes (List.ofFn / List.range form — your encoding).
- `McspSpliceHard (n s m : Nat) : Prop` (NEVER an axiom): ∀ x y < 2^m, x ≠
  y, ∀ p < 4m: splice table ∉ MCSP n s.
- Theorem: (hacc : ∀ x < 2^m, T_x ∈ MCSP n s — circuit by construction,
  size ≤ c·n·m) ∧ McspSpliceHard → crossing bound + T ≥ 3m (reuse M2B's
  SpliceProperty2 + counting through the bridge).
- **The stall (main-agent analysis — formalize what you can)**:
  - **S1 (splices of the palTape family are EASY)**: splice(x,y) at p =
    [x bits][1^{2m}][y-derived rev] has a circuit of size ≤ c·n·m (hardwire
    x and y: 2m constants + region comparisons ~2n each + minterm/mux glue
    ~2n per region cell) ≤ sRat 1 b n = 2^{⌈n/b⌉} for n ≥ n₁(b), b ≥ 2
    (exponential beats polynomial with huge slack: n=40, b=2, m ≤ 10:
    ~1.9·10³ ≪ 2²⁰). So McspSpliceHard FAILS for this family at every sRat
    regime for large n ⇒ the crossing push against MCSP stalls: an MCSP
    decider rejects only HARD splices; these are easy; a machine rejecting
    them must check structure — and `satisfier_time_lower` (T ≥ 3m) says
    exactly that (it must reach cell 3m). Formalize the size bound
    (construction + inequality; small-n decide instances where feasible;
    ATTACK1's orChain/minterm machinery is precedent).
  - **S2 (window analysis)**: splice-hardness at size s needs member-circuit
    ≤ s < splice-circuit; hardwired families give splice ≤ 2·member + glue
    ⇒ window c·m + g ≤ s < 2c·m + g — thin. State as Prop + lemma (no
    machine).
  - **S3 (state-growth eat)**: per-m witness Q_m = O(2^m·m) (M2B report
    sketch) ⇒ quadratic sum bound m² ≤ 2d·T with d = log₂(2Q_m+2) ≈ m +
    log m ⇒ T ≥ m²/(2(m+log m)) ≈ m/2 — LINEAR. The quadratic bound bites
    only at fixed/poly(m) Q with m growing — the Hennie regime — needing a
    fixed-state machine deciding the family for all m (cross-off palindrome
    algorithm with tape-resident binary counter: O(m²) time, Q = O(1) in
    principle — sketch in the report; ctrl is a Nat, so counters live in
    ctrl/tape, bounded by `states`).
- **Deliverable**: `M3_report.md` §R3: stall pinpoint with explicit
  inequalities (S1–S3) + what remains open: a family with HARD splices at
  the sRat regime — the literature answer to S1 is CHMY's local PRG/HSG
  route (Def. 13, Lemmas 14–15) making splices hard by pseudorandomness
  rather than construction.

<!-- END -->