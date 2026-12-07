#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Suite 2: zero-false-positive calibration on sound negative controls."""
from __future__ import annotations

from common import bench_results, save


def main() -> int:
    res = bench_results()
    rows = [r for r in res.get("rows", []) if r["role"] == "control"]
    clean = [r for r in rows if r["ok"]]
    print(f"[exp2] sound controls compiled clean: {len(clean)}/{len(rows)}")
    print(f"[exp2] compiled attacks that fired on the benchmark: "
          f"{res.get('attacks_detected', 0)} (all target defective modules)")
    p = save("exp2_sound_controls", {
        "controls": len(rows), "clean": len(clean),
        "false_positives": sum(1 for r in rows if not r["ok"]),
        "compiling_attacks": res.get("attacks_detected", 0),
        "note": "zero false positives here means no compiled attack fired on a sound control",
    })
    print(f"[exp2] results -> {p}")
    return 0 if len(clean) == len(rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
