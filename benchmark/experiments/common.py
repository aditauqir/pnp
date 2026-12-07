# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Shared helpers for the six oversight experiment suites."""
from __future__ import annotations

import json
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "benchmark" / "results"


def endpoint() -> str | None:
    return (os.getenv("ACTUAL_ALIGN_ENDPOINT")
            or os.getenv("OPENAI_BASE_URL")
            or None)


# The soft-judge arms cannot be reproduced without an OpenAI-compatible
# endpoint AND an API credential.  We never fabricate their numbers.
CREDENTIALS = {
    "required_env": ["ACTUAL_ALIGN_ENDPOINT", "OPENAI_API_KEY"],
    "purpose": "L0-L2 LLM critic/back-translation judgements and the 10-turn "
               "compiler-pressure induction loop",
    "status_without": "NEEDS_CREDENTIALS",
    "note": "Set both variables to run these arms; no soft-judge number is "
            "reported until then.",
}


def save(name: str, data: dict) -> Path:
    RESULTS.mkdir(parents=True, exist_ok=True)
    path = RESULTS / f"{name}.json"
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    return path


def bench_results() -> dict:
    path = ROOT / "benchmark" / "results.json"
    return json.loads(path.read_text(encoding="utf-8")) if path.exists() else {}
