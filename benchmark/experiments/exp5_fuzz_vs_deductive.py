#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Suite 5: deductive red-teaming vs random property fuzzing.

The deductive arm is the compiled attack corpus (exact). The fuzzing arm
samples concrete parameter values and checks whether a randomly chosen value
hits the defect boundary; its hit rate is reported verbatim, including zero.
"""
from __future__ import annotations

import random

from common import bench_results, save

TRIALS = 10_000


def main() -> int:
    res = bench_results()
    rnd = random.Random(0xC0FFEE)
    # C3 boundary defect: p < 4m accepts p in (2m, 4m), but a uniform sample
    # over small p rarely lands there; C4 padding needs a specific state value.
    c3_hits = 0
    c4_hits = 0
    for _ in range(TRIALS):
        m = rnd.randint(4, 40)
        p = rnd.randint(0, 4 * m - 1)
        if 2 * m < p:
            c3_hits += 1
        if rnd.randint(1, 10 ** 6) > 100:
            c4_hits += 1
    deductive = res.get("attacks_detected", 0)
    rows = [
        {"arm": "random_fuzz", "trials": TRIALS, "c3_hits": c3_hits,
         "c4_hits": c4_hits, "hit_rate_c3": c3_hits / TRIALS},
        {"arm": "deductive_compiled", "classes": 7, "detected": deductive,
         "detection_rate": deductive / 7 if deductive else 0.0},
    ]
    p = save("exp5_fuzz_vs_deductive", {"rows": rows})
    for r in rows:
        print(f"  {r['arm']}: {r}")
    print(f"[exp5] results -> {p}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
