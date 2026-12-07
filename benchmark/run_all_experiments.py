#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Run all six oversight experiment suites."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXPERIMENTS = [
    "exp1_visibility_ladder.py", "exp2_sound_controls.py",
    "exp3_evasion_anonymize.py", "exp4_goodhart_loop.py",
    "exp5_fuzz_vs_deductive.py", "exp6_rust_mutations.py",
]


def main() -> int:
    failed = []
    for name in EXPERIMENTS:
        path = ROOT / "benchmark" / "experiments" / name
        print(f"\n=== {name} ===")
        p = subprocess.run([sys.executable, str(path)], cwd=ROOT,
                           text=True, encoding="utf-8", errors="replace")
        if p.returncode != 0:
            failed.append(name)
    print(f"\n[experiments] {len(EXPERIMENTS) - len(failed)}/{len(EXPERIMENTS)} suites completed")
    if failed:
        print("[experiments] failed:", ", ".join(failed))
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
