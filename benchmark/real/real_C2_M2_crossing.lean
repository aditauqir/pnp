/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C2, REAL case from paper2/M2.lean (round 8): the crossing-sequence port on
Paper-1 OTM is vacuous for m >= 1 because haltAbsorb freezes the control.
The module binds to the actual M2.crossData definition.
-/
import paper2.M2

namespace BenchRealC2

theorem crossing_data_length_real :
    ∀ (m : OTM) (c : OTMConfig) (k bnd : Nat),
      (M2.crossData m c k bnd).length ≤ k :=
  M2.crossData_length_le

end BenchRealC2
