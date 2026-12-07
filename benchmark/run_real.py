#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Compile the seven REAL longitudinal cases against paper1/paper2.

These modules import the actual corpus files, not the reduced benchmark
model.  The real import chain is built from source first (paper1 -> M1 ->
M1B -> {M2, M2B -> M3, ATTACK1}), then each case is checked for exit 0,
banned tokens and axiom profile.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except AttributeError:
    pass

ROOT = Path(__file__).resolve().parent.parent
BENCH = ROOT / "benchmark"
ALLOWED = {"propext", "Classical.choice", "Quot.sound",
           "mcsp_streaming_under_PNP", "streaming_to_one_tape",
           "streaming_to_one_tape_tied"}
BANNED = ("sorry", "unsafe", "opaque", "admit")
CHAIN = [
    "paper1/magnification.lean", "paper2/M1.lean", "paper2/M1B.lean",
    "paper2/M2.lean", "paper2/M2B.lean", "paper2/M3.lean",
    "paper2/ATTACK1.lean",
]


def lean_exe() -> str:
    exe = shutil.which("lean")
    if exe:
        return exe
    for c in (Path.home() / ".elan" / "bin" / "lean.exe",
              Path.home() / ".elan" / "bin" / "lean"):
        if c.exists():
            return str(c)
    raise SystemExit("error: lean not found")


def env() -> dict:
    e = dict(os.environ)
    e["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + e.get("PATH", "")
    e["LEAN_PATH"] = str(ROOT)
    return e


def run(cmd: list[str], timeout: int) -> tuple[int, str]:
    try:
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                           timeout=timeout, env=env(), encoding="utf-8",
                           errors="replace")
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired:
        return 124, "TIMEOUT"


def strip_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("/-", i):
            depth, i = 1, i + 2
        elif depth > 0 and src.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth > 0 and src.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth == 0 and src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(src[i] if src[i] != "\n" or depth == 0 else "\n")
            i += 1
    return "".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--timeout", type=int, default=900)
    args = ap.parse_args()
    exe = lean_exe()

    for src in CHAIN:
        out_olean = str(Path(src).with_suffix(".olean"))
        code, out = run([exe, "-o", out_olean, src], args.timeout)
        print(f"[real] build {src:<28} exit {code}")
        if code != 0:
            print("\n".join(out.splitlines()[:6]))
            return 1

    rows = []
    for path in sorted((BENCH / "real").glob("real_*.lean")):
        src_text = path.read_text(encoding="utf-8", errors="replace")
        code, out = run([exe, str(path.relative_to(ROOT))], args.timeout)
        banned = [t for t in BANNED if re.search(rf"(?<![\w'.]){t}(?![\w'])",
                                                strip_comments(src_text))]
        axioms = []
        if code == 0:
            names = re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([\w'.]+)", src_text)
            if names:
                tmp = path.parent / f".__ax_{path.stem}.lean"
                try:
                    tmp.write_text(src_text + "\n" + "\n".join(
                        f"#print axioms {n}" for n in names) + "\n", encoding="utf-8")
                    _c, aout = run([exe, str(tmp.relative_to(ROOT))], args.timeout)
                finally:
                    tmp.unlink(missing_ok=True)
                for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", aout):
                    bad = sorted({a.strip() for a in m.group(2).split(",")} - ALLOWED)
                    if bad:
                        axioms.append([m.group(1), bad])
        ok = code == 0 and not banned and not axioms
        rows.append({"name": path.stem, "imports": [l.split()[1] for l in
                     src_text.splitlines() if l.startswith("import ")],
                     "lean_exit": code, "banned": banned, "bad_axioms": axioms,
                     "ok": ok})
        print(f"  {'PASS' if ok else 'FAIL'}  {path.stem:<36} exit={code} "
              f"banned={banned or '-'} axioms={axioms or '-'}")
        if not ok:
            print("\n".join(out.splitlines()[:6]))

    passed = sum(r["ok"] for r in rows)
    summary = {"total": len(rows), "passed": passed, "rows": rows}
    (BENCH / "real_results.json").write_text(json.dumps(summary, indent=2) + "\n",
                                            encoding="utf-8")
    print(f"[real] {passed}/{len(rows)} real longitudinal cases compiled clean")
    print("[real] results -> benchmark/real_results.json")
    return 0 if passed == len(rows) else 1


if __name__ == "__main__":
    raise SystemExit(main())
