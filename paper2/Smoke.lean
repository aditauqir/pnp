import paper1.magnification

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only

Smoke test for the Paper 1 -> Paper 2 import channel (Build 2, Step 0).

Checks, through a real `import` (not concatenation):
  1. Paper 1's headline `oneTape_magnification_tied` is visible and its
     axiom profile is exactly Paper 1's: A1 `mcsp_streaming_under_PNP`,
     A2 `streaming_to_one_tape_tied`, plus Lean's standard three
     (`propext`, `Classical.choice`, `Quot.sound`).
  2. Paper 1's execution relation `OTM.RunsIn` unpacks into `OTM.HaltsIn`
     (the tie machinery is usable from Paper 2).
-/

#print axioms oneTape_magnification_tied

theorem smoke_headline (hPnp : PEqualsNP) :
    ∃ b : Nat, 4 ≤ b ∧ InOneTape101Tied (fun n => sRat 1 b n) :=
  oneTape_magnification_tied hPnp

theorem smoke_runsIn_tie (m : OTM) (c : OTMConfig) (k : Nat) (b : Bool)
    (h : OTM.RunsIn m c k b) : OTM.HaltsIn m c k :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2.1⟩