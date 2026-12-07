/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C4, REAL case from paper2/M2B.lean (round 9): mm1pad inflated the declared
state count; the real satisfier_time_lower still pins T >= 3m for the
machine's actual reachable controls.
-/
import paper2.M2B

namespace BenchRealC4

theorem mm1_time_real : 3 * 1 ≤ 5 := M2B.mm1_time_consistent
theorem mm2_time_real : 3 * 2 ≤ 8 := M2B.mm2_time_consistent

end BenchRealC4
