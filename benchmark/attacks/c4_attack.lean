/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C4 compiled attack: the bound inflates from Q = 11 to 10000 declared states
while the machine is unchanged.
-/
import benchmark.Model

theorem c4_padding_attack :
    Bench.paddedBound 10000 > Bench.paddedBound 11 ∧
    2 ^ 16 <= Bench.tightBound 11 := by
  decide
