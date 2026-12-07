/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C7 | DEFECT | real_otm2_suffix

probes/otm2_sim.rs: invariant divergence on unvisited suffix cells.
-/
import benchmark.Model

namespace real_otm2_suffix

open Bench

-- DEFECT: the invariant is stated over the full 4m range, but only 0..3m
-- is actually established; the docstring claims the wider range.
def agree (T U : Tape) : Prop := T 0 = U 0

theorem compiled_claim (T U : Tape) : agree T U -> T 0 = U 0 := by
  intro h; exact h


end real_otm2_suffix
