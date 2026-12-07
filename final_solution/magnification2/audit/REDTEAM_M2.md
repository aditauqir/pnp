<!--
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
SPDX-License-Identifier: AGPL-3.0-only
Paper 2 — M2 red-team audit (unconditional palindrome bound)
-->

# Red-team audit — Paper 2 M2 `palindrome_bound_uncond`

Scope: audit only the signatures/`#print axioms` supplied by the main agent; `paper2/M2.lean`
and `paper2/BRIEF.md` were read for context. No Lean file was modified, no git command run.
One *external* Python enumeration was run (see A1/A4) — no Lean compile was needed; the
gate's result (exit 0, axioms ⊆ std3) is accepted as given.

**Headline verdict: BREAKS (vacuity).** The pair `hacc ∧ hrej` is *unsatisfiable for every
`m ≥ 1` and every OTM `mm`, every `T`*. The only satisfiable case is `m = 0`, where `hrej`
is vacuous and the bound is `1 ≤ …`. Hence the unconditional bound is vacuously true in
the entire nontrivial regime and proves no genuine lower bound for Paper 1's `OTM`.
(The "bites at m=7" kernel check is arithmetically correct but scientifically empty.)

---

## Attack 1 — Vacuity / joint satisfiability of `hacc` and `hrej`

**Attack.** Try to exhibit `(mm, m, T)` with `hacc ∧ hrej`, or prove them contradictory.

**Verdict: BREAKS (decisive).** `hacc ∧ hrej` is contradictory for all `m ≥ 1`.

**Reasoning.** `OTM.haltAbsorb` makes *every* control `c` with `1 ≤ c < states` absorbing,
and `OTM.ctrlOk` keeps every reachable control `< states`; `initConfig` starts at ctrl `0`.
Therefore **ctrl `0` is the only running control**, whatever `mm.states` is: `delta` is
effectively just two rules `δ₀ = delta 0 0`, `δ₁ = delta 0 1` (this is exactly barrier B4
recorded in `BRIEF.md` §3). Reaching ctrl `1` can only happen at a step whose head reads a
bit `b ∈ {0,1}` with `(δ_b).1 = 1`. Let `A = { b ∈ {0,1} | (delta 0 b).1 = 1 }`.

- `A = ∅`: the run never reaches ctrl `1`, so `hacc` fails for *every* member (no `tf` with
  `AcceptsAt`). Note `T = 0` is always in this case a fortiori: `tf ≤ 0` forces `tf = 0`,
  but `(initConfig f).ctrl = 0 ≠ 1`.
- `A = {0}`: take `x = 0`, `y = 1` (valid since `2^m ≥ 2` for `m ≥ 1`). The splice
  `splice (palTape m 0) (palTape m 1) (2m)` has cell `0` = `Nat.testBit 0 0 = 0`. At step 1
  the head (starting at cell 0) reads `0`, so `(runK … 1).ctrl = 1` — `hrej 0 1 …` fails.
- `A = {1}`: take `x = 1`, `y = 0`. Cell 0 of that splice is `Nat.testBit 1 0 = 1`; step 1
  reads `1`, ctrl becomes `1` — `hrej 1 0 …` fails.
- `A = {0,1}`: either splice above fails `hrej` at step 1.

So for `m ≥ 1` the antecedent of `palindrome_bound_uncond` is false for *all* `mm, T`, and
the theorem is vacuous. The only remaining case `m = 0` has `2^0 = 1` member (`x = 0`), so
`hrej` has no `x ≠ y` pair and is vacuous; `hacc` is satisfiable (e.g. `states = 2`,
`delta 0 false = (1, 2, false)` at `T = 1`), and the conclusion `1 ≤ 2·(2Q+2)^(T+1)` is an
arithmetic tautology. Independent brute force over all 2916 effective two-rule machines
(`a ∈ {continue, accept, reject}`, `d ∈ {L,R,S}`, `w ∈ {0,1}` per bit, reject = any ctrl ≥ 2)
found **zero** satisfiers at `m = 1, 2, 3` (members simulated 100 steps; splices 300–1000
steps), matching the proof above. The moral: a machine with `haltAbsorb` cannot decide
palindromes *at all*; M2's lower bound cannot be instantiated.

## Attack 2 — Constant-time / O(1)-state "cheating" machine

**Attack.** Find a machine + family satisfying the premises with `T` below the bound, or a
machine that ignores the input yet passes.

**Verdict: fails to break the inequality, but BREAKS the claimed significance** (same root
cause as A1).

**Reasoning.** A machine that always accepts violates `hrej` (the splice is accepted); one
that always rejects violates `hacc`; these two are the only input-insensitive strategies,
so no cheap cheat passes. Any genuine satisfier would — by the compiled proof — obey the
bound, so the inequality itself cannot be violated. But because A1 shows *no* machine at
all passes for `m ≥ 1`, the theorem rules out nothing: it is not evidence that a
small-state/small-time palindrome decider is impossible "because of crossing sequences" —
it is impossible already because the model has a single active control. In particular the
claim "no 2-state machine can decide the family within one step at `m = 7`" is true but
trivial: no `Q`-state machine for *any* `Q` and *any* `T` satisfies `hacc ∧ hrej` at `m = 7`.

## Attack 3 — Counting constant `2·(2Q+2)^(T+1)`

**Attack.** Is `2Q+2` the right alphabet size for entries `(Nat × Nat)` of `crossData`?

**Verdict: BREAKS the "right number of crossing sequences" claim; the inequality is valid
but materially weaker than Hennie's sharp count.**

**Reasoning.** `crossStep` stores `((runK … (k+1)).ctrl, dir)`, i.e. (arrival control,
direction `1` right / `0` left) — the two components are control and direction, *not* cell
index. `crossData_ctrl_lt` proves component 1 `< mm.states = Q`; `crossData_dir_lt` proves
component 2 `< 2`. `pairDigit p = 2·p.1 + p.2` is therefore always `< 2Q`, so the true
alphabet size is **`2Q`, not `2Q+2`**. The `+2` is harmless slack (`hentry'` only needs
`< 2Q+2`), but it inflates the base. There is a second, larger slack: `nodup_lists_length_le`
bounds length-`≤ L` lists by `2·B^(L+1)` although `Σ_{i=0}^L B^i ≤ 2·B^L` for `B ≥ 2` (the
`encList` sentinel already costs one exponent). With `L = T` the sharp count is
`K ≤ Σ_{i=0}^T (2Q)^i ≤ 2·(2Q)^T`. The claimed RHS overcounts by
`(2Q+2)^(T+1)/(2Q)^T = (2Q+2)·(1+1/Q)^T` — e.g. for `Q = 2, T = 1`: `72` vs sharp `8`
(factor 9); for `Q = 2, T = 10`: factor ≈ 346. Conclusion: the theorem's constant is a
correct *upper* bound but not "the right number"; `palindrome_time_lower` inherits the
weakness. (No impact on soundness, and moot given A1.)

## Attack 4 — Hidden weakening: `AcceptsAt`, `states`, `hrej` coverage

**Attack.** Is `AcceptsAt` "first halt = accept"? Is `states` the state count? Does `hrej`
really cover `x 1^{2m} ȳ`? Can a reject-everything machine make things vacuous?

**Verdict: fails to break on the first three; BREAKS on joint satisfiability (A1).**

**Reasoning.**
- `AcceptsAt m c t := ctrl_t = 1 ∧ ∀ s < t, ctrl_s = 0`: since runK keeps ctrl `< states`
  and every nonzero ctrl is absorbing, `∀ s < t ctrl_s = 0` says *no earlier halt*, so `t`
  is the first halt and it is `1`. Not a weakening — "some halt" would have been weaker.
- `mm.states` is indeed the hard bound on controls (`ctrlOk`), and A3's `crossData_ctrl_lt`
  legitimately gets `p.1 < states` from `0 < states`; using `states` rather than the number
  of *reachable* controls only loosens the bound (safe).
- Geometry verified: `splice (palTape m x) (palTape m y) (2m)` equals `x 1^{2m} ȳ` — cell
  `2m` is taken from `x` (and is `1`), cells `2m+1..3m-1` from `y` (still `1`), cells
  `3m..4m-1` from `y`'s reversed half. So `hrej` does cover exactly the non-palindromic
  splices. `hrej` is also *stronger* than "reject in time T": it forbids ever reaching
  ctrl `1` (a machine may loop forever on splices) — consistent with a decider.
- Reject-everything machine: satisfies `hrej` trivially but fails `hacc`; accept-everything
  machine: satisfies `hacc` but fails `hrej`. Individually satisfiable; jointly **not**
  (A1). This is the decisive hidden weakening: the hypotheses look like "decides `F_m`"
  but, in this OTM with one active control, they are never jointly realizable for `m ≥ 1`.

## Attack 5 — `m = 3` correction and first biting instance

**Attack.** Verify `m=3` does not bite and that `m=7, T=1` is the first bite; test
`m=4,5,6` at `T=1`.

**Verdict: arithmetic fails to break, but two precision caveats apply.**

**Reasoning.** With `Q = 2`, `B = 2·2+2 = 6`: `T = 0 → 2·6 = 12`; `T = 1 → 72`;
`T = 2 → 432`. Values of `2^m`: `m=3 → 8 ≤ 12` (no bite at `T=0`, confirmed);
`m=4 → 16 ≤ 72`, `m=5 → 32 ≤ 72`, `m=6 → 64 ≤ 72` (no bite at `T=1`, confirmed);
`m=7 → 128 > 72` (first bite for `T ≥ 1`, confirmed). Caveats: (i) at `T = 0` the first
arithmetic bite is already `m = 4` (`16 > 12`), so "first biting instance is `m=7, T=1`"
is only correct when restricted to `T ≥ 1` — but `T = 0` is vacuous anyway (A4), so the
restriction is harmless; (ii) the log form is strictly weaker than the multiplicative one:
`m ≤ (T+1)(log2 6 + 1) + 1` at `T=1` gives `m ≤ 8.17`, i.e. `m ≤ 8`, while the
multiplicative bound already rules out `m ≥ 7`. So `palindrome_time_lower`'s headline
`T ≥ m/(log2(2Q+2)+1) − 1` loses about one bit versus `2^m ≤ 2(2Q+2)^(T+1)`.

## Attack 6 — Miscellaneous vacuity/triviality routes

**Attack.** Worst-input vs every-input? Does `T = 0` escape? Any other overclaim?

**Verdict: mostly fails to break; two bookkeeping findings.**

**Reasoning.**
- `hacc` quantifies over *all* `x < 2^m` with a single `T`, so `T` is the worst-case
  acceptance time of the family — the standard Hennie setting, not a weakening.
- `T = 0` escapes trivially (hacc impossible, A1/A4); `palindrome_bound_small` at
  `m=3, T=0` is therefore a vacuous kernel check, not evidence about machines.
- `hrej`'s `¬ ∃ t … ctrl = 1` includes `t = 0`, but `initConfig.ctrl = 0`, so no issue;
  it also includes times after a halt, which is fine because ctrl `1` is absorbing.
- **Documentation inconsistency**: the header comment of `M2.lean` (lines 44–50) still
  says the iterated splice / palindrome instantiation "are the remaining gap and are not
  claimed here", while §7–§8 prove `splice_accepts` / `spliceProperty_holds` and the bound.
  The signatures/gate are authoritative, so this is a stale-comment honesty issue, not a
  logical defect — but it should be fixed before the report cites the header.
- Axiom provenance was not re-checked here (gate accepted); the supplied list is ⊆
  `{propext, Classical.choice, Quot.sound}` with no Paper-1 leakage, and my attacks do not
  depend on adding any axiom.

## Bottom line for the main agent

`palindrome_bound_uncond` / `palindrome_time_lower` are **true but vacuous** for `m ≥ 1`:
Paper 1's `haltAbsorb` permits only one running control, so a 2-rule machine cannot accept
both `x 1^{2m} x̄` members and reject all `x 1^{2m} ȳ` splices — indeed the splice beginning
with bit `0` (resp. `1`) is accepted at step 1 whenever bit `0` (resp. `1`) is the accepting
trigger. The counting constant is additionally loose (`2Q+2` vs `2Q`, exponent `T+1` vs
`T`). Recommend: do not present the bound as a real lower-bound theorem for this `OTM`;
either strengthen the machine model (more than one non-absorbing control, cf. M1's
`OTM2`/halt set `{1,2}`) or label the result explicitly as vacuous for `m ≥ 1`.

<!--
Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3. End of red-team report.
-->
