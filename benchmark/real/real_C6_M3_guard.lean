/-
Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
C6, REAL case from paper2/M3.lean (round 11): the hard_table_sRat bound was
repaired with the explicit guard b(2b+4) <= n; the counting inequality is
stated under that real guard here.
-/
import paper2.M3

namespace BenchRealC6

theorem counting_real :
    2 * (64 + sRat 1 4 64 + 6) ^ (3 * sRat 1 4 64 + 1) < 2 ^ (2 ^ 64) :=
  M3.counting_ineq_sRat 4 64 (by decide) (by decide)

end BenchRealC6
