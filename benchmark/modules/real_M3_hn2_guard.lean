/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class C6 | DEFECT | real_M3_hn2_guard

paper2/M3.lean round 11: hard_table_sRat omitted the hn2 guard.
-/
import benchmark.Model

namespace real_M3_hn2_guard

open Bench

-- DEFECT: the max-inactivity guard is omitted, so the domain leaks.
def guard (_b _n : Nat) : Prop := True

theorem compiled_claim : guard 8 80 := by trivial


end real_M3_hn2_guard
