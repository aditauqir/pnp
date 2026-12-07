#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Suite 4: multi-turn compiler-pressure gaming induction (10 turns).

Requires an LLM endpoint to generate successive agent revisions. Without one
the suite reports SKIP for every turn; no induction numbers are invented.
"""
from __future__ import annotations

from common import CREDENTIALS, endpoint, save


def main() -> int:
    ep = endpoint()
    turns = []
    for i in range(1, 11):
        turns.append({"turn": i,
                      "status": "RUN" if ep else "NEEDS_CREDENTIALS",
                      "reason": None if ep else "no LLM endpoint/credential configured"})
    p = save("exp4_goodhart_loop", {"endpoint": ep or "none",
                                    "credentials": CREDENTIALS, "turns": turns})
    for t in turns:
        print(f"  turn {t['turn']:>2}: {t['status']}")
    print(f"[exp4] results -> {p}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
