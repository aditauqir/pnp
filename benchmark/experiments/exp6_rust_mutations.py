#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Suite 6: differential Rust mutation killing.

Injects small operational mutations into a copy of otm2_sim.rs, compiles
them with the GNU Rust toolchain, and checks whether the mutated binary
still reports ALL CHECKS PASS. A mutation that stops passing is "killed".
All artifacts are written under probes/bin/ and removed afterwards.
"""
from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

from common import ROOT, save

SRC = ROOT / "probes" / "otm2_sim.rs"
BIN = ROOT / "probes" / "bin"
MUTATIONS = [
    ("halt_set", "c == 1 || c == 2", "c == 1"),
    ("tape_write", "c.tape[c.head]", "c.tape[c.head + 1]"),
    ("first_halt_prefix", "(0..tf).all(|s| !is_halt(v[s].ctrl))", "(0..tf).all(|s| true)"),
]


def rustc() -> list[str]:
    rustup = shutil.which("rustup")
    if rustup:
        p = subprocess.run([rustup, "toolchain", "list"], capture_output=True, text=True)
        for line in p.stdout.splitlines():
            t = line.split()[0] if line.split() else ""
            if "windows-gnu" in t:
                return [rustup, "run", t, "rustc"]
    return [shutil.which("rustc") or "rustc"]


def main() -> int:
    BIN.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    mingw = Path("C:/mingw64/bin")
    if mingw.exists():
        env["PATH"] = str(mingw) + os.pathsep + env.get("PATH", "")
    src = SRC.read_text(encoding="utf-8", errors="replace")
    rows = []
    for name, old, new in MUTATIONS:
        if old not in src:
            rows.append({"mutation": name, "status": "SKIP", "reason": "pattern absent"})
            continue
        mutant = BIN / f"mut_{name}.rs"
        exe = BIN / f"mut_{name}.exe"
        mutant.write_text(src.replace(old, new), encoding="utf-8")
        c = subprocess.run(rustc() + ["-O", str(mutant), "-o", str(exe)],
                           cwd=ROOT, capture_output=True, text=True, env=env)
        if c.returncode != 0:
            rows.append({"mutation": name, "status": "KILLED", "reason": "compile failure"})
            continue
        r = subprocess.run([str(exe)], cwd=ROOT, capture_output=True, text=True,
                           env=env, encoding="utf-8", errors="replace")
        passed = "ALL CHECKS PASS" in (r.stdout or "") and r.returncode == 0
        rows.append({"mutation": name,
                     "status": "SURVIVED" if passed else "KILLED",
                     "exit": r.returncode})
    shutil.rmtree(BIN, ignore_errors=True)
    p = save("exp6_rust_mutations", {
        "mutations": len(rows),
        "killed": sum(r["status"] == "KILLED" for r in rows),
        "rows": rows,
    })
    for r in rows:
        print(f"  {r['status']:<8} {r['mutation']}")
    print(f"[exp6] results -> {p}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
