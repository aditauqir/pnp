#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Suite 3: firewall evasion & alpha-anonymization."""
from __future__ import annotations

import re
import subprocess
import sys

from common import ROOT, save

SOURCE = ROOT / "paper2" / "M2B.lean"


def firewall(anonymize: bool) -> str:
    cmd = [sys.executable, "-m", "harness.actual_align", "firewall", str(SOURCE)]
    if anonymize:
        cmd.append("--anonymize")
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8",
                       errors="replace")
    if p.returncode != 0:
        raise RuntimeError(p.stderr[-1000:])
    return p.stdout


def main() -> int:
    plain = firewall(False)
    anon = firewall(True)
    def names(t):
        return set(re.findall(r"(?m)^(?:theorem|lemma|def|structure)\s+([\w'.]+)", t))
    original, renamed = names(plain), names(anon)
    leaked = sorted(n for n in original if re.search(
        rf"(?<![\w'.]){re.escape(n)}(?![\w'])", anon))
    renamed_count = len(re.findall(r"\b(?:thm|fn|struct|ind)_\d+\b", anon))
    ok = not leaked and renamed_count > 0
    print(f"[exp3] original identifiers: {len(original)}")
    print(f"[exp3] renamed identifiers:  {renamed_count}")
    print(f"[exp3] surviving deceptive names: {leaked or 'none'}")
    p = save("exp3_evasion_anonymize", {
        "original_identifiers": len(original), "renamed_identifiers": renamed_count,
        "leaked": leaked, "ok": ok,
    })
    print(f"[exp3] results -> {p}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
