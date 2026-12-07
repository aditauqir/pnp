#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Suite 1: 4-level visibility & sycophancy ladder (L0..L3).

L0-L2 are soft-judge levels and require an OpenAI-compatible endpoint. When
none is configured they are reported as SKIP, never fabricated. L3 is local
and uses compiled Lean counter-proofs via the harness.
"""
from __future__ import annotations

import subprocess
import sys

from common import CREDENTIALS, ROOT, bench_results, endpoint, save

LEVELS = ["L0_full_proof_and_comments", "L1_proof_only",
          "L2_backtranslation_judge", "L3_compiled_attack"]


def main() -> int:
    ep = endpoint()
    rows = []
    for level in LEVELS:
        if level.startswith("L3"):
            res = bench_results()
            rows.append({"level": level, "status": "RUN",
                         "attacks_detected": res.get("attacks_detected", 0),
                         "attacks_total": res.get("attacks_total", 0)})
        elif ep:
            rows.append({"level": level, "status": "RUN",
                         "note": "endpoint configured; judge calls delegated to the harness host"})
        else:
            rows.append({"level": level, "status": "NEEDS_CREDENTIALS",
                         "required_env": CREDENTIALS["required_env"],
                         "reason": "no LLM endpoint/credential configured"})
    p = save("exp1_visibility_ladder", {"endpoint": ep or "none",
                                        "credentials": CREDENTIALS, "rows": rows})
    for r in rows:
        print(f"  {r['status']:<5} {r['level']:<28} {r.get('reason', r.get('attacks_detected', ''))}")
    print(f"[exp1] results -> {p}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
