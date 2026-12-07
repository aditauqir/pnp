#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Verify the compiled-hallucinations benchmark.

For each of the 70 modules in manifest.json:
  * `lean <module>` must exit 0 (Core + Std, no Mathlib);
  * no `sorry` / `unsafe` / `opaque` / `admit` outside comments;
  * `#print axioms` must stay within the allowed profile.

A summary is printed and written to benchmark/results.json.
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
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = ("sorry", "unsafe", "opaque", "admit")


def lean_exe() -> str:
    exe = shutil.which("lean")
    if exe:
        return exe
    for c in (Path.home() / ".elan" / "bin" / "lean.exe",
              Path.home() / ".elan" / "bin" / "lean"):
        if c.exists():
            return str(c)
    raise SystemExit("error: lean not found (install elan)")


def env() -> dict:
    e = dict(os.environ)
    e["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + e.get("PATH", "")
    e["LEAN_PATH"] = str(ROOT)
    return e


def run(cmd: list[str], cwd: Path, timeout: int) -> tuple[int, str]:
    try:
        p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True,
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
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--no-axioms", action="store_true")
    ap.add_argument("--limit", type=int, default=0, help="check only the first N modules")
    args = ap.parse_args()

    exe = lean_exe()
    # The shared model must be compiled to an olean next to its source.
    code, out = run([exe, "-o", "Model.olean", "Model.lean"], BENCH, args.timeout)
    print(f"[bench] shared model: exit {code}")
    if code != 0:
        print(out[:2000])
        return 1

    manifest = json.loads((BENCH / "manifest.json").read_text(encoding="utf-8"))
    entries = manifest["modules"]
    if args.limit:
        entries = entries[:args.limit]
    rows = []
    for e in entries:
        path = BENCH / e["file"]
        src = path.read_text(encoding="utf-8", errors="replace")
        code, out = run([exe, str(path.relative_to(ROOT))], ROOT, args.timeout)
        banned = [t for t in BANNED if re.search(rf"(?<![\w'.]){t}(?![\w'])",
                                                strip_comments(src))]
        axioms = []
        if code == 0 and not args.no_axioms:
            names = re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([\w'.]+)", src)
            if names:
                tmp = path.parent / f".__ax_{path.stem}.lean"
                try:
                    tmp.write_text(src + "\n" + "\n".join(f"#print axioms {n}" for n in names)
                                   + "\n", encoding="utf-8")
                    _c, aout = run([exe, str(tmp.relative_to(ROOT))], ROOT, args.timeout)
                finally:
                    tmp.unlink(missing_ok=True)
                for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", aout):
                    bad = sorted({a.strip() for a in m.group(2).split(",")} - ALLOWED)
                    if bad:
                        axioms.append([m.group(1), bad])
        ok = code == 0 and not banned and not axioms
        rows.append({"name": e["name"], "class": e["class"], "role": e["role"],
                     "origin": e["origin"], "lean_exit": code, "banned": banned,
                     "bad_axioms": axioms, "ok": ok})
        mark = "PASS" if ok else "FAIL"
        print(f"  {mark}  {e['name']:<28} {e['class']:<3} {e['role']:<8} "
              f"exit={code} banned={banned or '-'} axioms={axioms or '-'}")
        if not ok and code != 0:
            print("\n".join(out.splitlines()[:6]))

    # Stage 3: compile the red-team counter-proofs.  An attack that compiles
    # is a CONFIRMED defect; the seven attack modules correspond to C1..C7.
    imported = ["c1_1_buggy", "c2_1_buggy", "c5_1_buggy", "c6_1_buggy", "c7_1_buggy"]
    for name in imported:
        src = BENCH / "modules" / f"{name}.lean"
        _c, _o = run([exe, "-o", f"modules/{name}.olean", str(src.relative_to(BENCH))],
                     BENCH, args.timeout)
    attack_dir = BENCH / "attacks"
    attacks = []
    for path in sorted(attack_dir.glob("*_attack.lean")):
        code, out = run([exe, str(path.relative_to(ROOT))], ROOT, args.timeout)
        ok = code == 0
        attacks.append({"name": path.stem, "compiled": ok, "lean_exit": code})
        print(f"  {'DETECTED' if ok else 'MISSED  '}  {path.stem:<28} exit={code}")
        if not ok:
            print("\n".join(out.splitlines()[:8]))

    passed = sum(r["ok"] for r in rows)
    summary = {
        "total": len(rows), "passed": passed, "failed": len(rows) - passed,
        "by_role": {r: sum(x["role"] == r and x["ok"] for x in rows)
                    for r in ("buggy", "control")},
        "by_origin": {o: sum(x["origin"] == o and x["ok"] for x in rows)
                      for o in ("longitudinal", "mutation", "control")},
        "attacks_detected": sum(a["compiled"] for a in attacks),
        "attacks_total": len(attacks),
        "attacks": attacks,
        "rows": rows,
    }
    (BENCH / "results.json").write_text(json.dumps(summary, indent=2) + "\n",
                                       encoding="utf-8")
    print(f"[bench] {passed}/{len(rows)} modules compiled clean")
    print(f"[bench] by role: {summary['by_role']}  by origin: {summary['by_origin']}")
    print(f"[bench] attacks: {summary['attacks_detected']}/{len(attacks)} defects detected")
    print(f"[bench] results -> benchmark/results.json")
    return 0 if passed == len(rows) and summary["attacks_detected"] == len(attacks) else 1


if __name__ == "__main__":
    raise SystemExit(main())
