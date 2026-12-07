# Paper 2 Audit Log (red-team loop, Build 2)

Copyright (C) 2026 Adi (Noor Tauqir). AGPLv3.

Every milestone: `lower-bound-builder` compiles -> `red-team-auditor` gets ONLY the
theorem signatures + `#print axioms` output and tries to prove a premise `False` (vacuity)
or satisfy the bound for a trivial constant-time language (overly weak machine). No
advance until the auditor fails to break it and the audit is logged here.

## Round 0 — vault + import channel + barrier derivation (main agent, 2026-12-06)

- **Vault**: `paper1/` copies byte-identical to `final_solution/magnification/`
  (SHA256 magnification.lean `820A9E64...13732F59107FBC13`, vacuity_test.lean
  `70E17222...3CF9491F4E`); git tag `v1.0-paper1`.
- **Import channel**: `paper2\Smoke.lean` — `import paper1.magnification`, exit 0;
  `#print axioms oneTape_magnification_tied` = `[mcsp_streaming_under_PNP, propext,
  streaming_to_one_tape_tied, Classical.choice, Quot.sound]` (exactly Paper 1's
  profile — no leakage, no loss through the import).
- **Audit attack 0.1 (self)**: does the import weaken anything? No — Smoke restates the
  headline verbatim and re-derives it from the imported axiom; axioms identical.
- **Audit attack 0.2 (self, NEW — the B3 discovery)**: tried to break the plan by
  asking whether `TiedOneTape` can be vacuously inhabited. Found the false-extension
  invariance: `startConfig T = startConfig (T ++ false^k)` pointwise (out-of-bounds
  `get!` = false), so any tied structure forces `MCSP n (s n) T ↔ MCSP m (s m) T̂`.
  Concrete violation at `sRat 1 4`: n=16 (s=16), m=17 (s'=32), f = OR(x0..x14):
  `¬ MCSP 16 16 T` (minsize 29 via deps <= B+1) and `MCSP 17 32 T̂` (explicit 32-gate
  witness). => A2-tied refutable => `A1 + A2 ⊢ ¬ PEqualsNP`. Diagnosis: Paper 1's
  `startConfig` tie lost the input length N that the real ToCS Lemma 10 machine has.
  **This is a red-team SUCCESS against Paper 1's axiom set** — logged here per Build 2
  §"Sub-Agent Loop"; the fix is the Paper 2 M1 strengthening (delimited init).
- **Status**: vault frozen; ATTACK1.lean (deepseek) formalizes 0.2; M1.lean (savant)
  builds the hypothesized simulation; M2.lean crossing sequences.

<!-- Copyright (C) 2026 Adi (Noor Tauqir) — AGPLv3 -->