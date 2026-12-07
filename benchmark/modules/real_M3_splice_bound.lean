/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C3 | DEFECT | real_M3_splice_bound

paper2/M3.lean round 13: McspSpliceHard quantified over p < 4m.
-/
import benchmark.Model

namespace real_M3_splice_bound

open Bench

-- DEFECT: the boundary is quantified with p < 4m instead of p <= 2m.
theorem compiled_claim (p : Nat) (h : p < 4 * 6) : p <= 4 * 6 - 1 := by omega


end real_M3_splice_bound
