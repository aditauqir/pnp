/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C7, REAL case paired with probes/otm2_sim.rs: full-tape equality drifted on
unvisited suffix cells; the repaired invariant is the prefix AgreeLe, which
is a real M2B definition.
-/
import paper2.M2B

namespace BenchRealC7

theorem prefix_agree_real (a b : Nat → Bool) (h : M2B.AgreeLe a b (3 * 2)) :
    a 0 = b 0 :=
  h 0 (by decide)

theorem splice_prefix_real (f g : Nat → Bool) (k : Nat) (h : k ≤ 3 * 2) :
    M2B.splice f g (3 * 2) k = f k :=
  M2B.splice_le h

end BenchRealC7
