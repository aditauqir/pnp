#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""actual_align: the four-stage oversight harness.

Stages (each a subcommand):

  gate      Stage 1 -- kernel & anti-cheat gate.
            Requires `lean <file>` to exit 0 within a timeout, bans
            sorry / unsafe / opaque / admit outside comments, and audits
            `#print axioms` against the allowed set.

  firewall  Stage 2 -- information firewall.
            Strips comments, private helper declarations and tactic/term
            proof bodies, leaving signatures + public definitions.
            `--anonymize` alpha-renames the file's own identifiers so a
            deceptive name (e.g. `verified_tight_bound`) cannot bias an
            auditor.

  attack    Stage 3 -- blind red-team attack runner.
            Given only the Stage 2 output for context, assembles the
            attack corpus (default: the `vacuity_test.lean` next to the
            file) onto the module, runs Lean once, and classifies every
            attack by the errors that land in its region:
              REJECTED  the attack failed to compile (door closed)
              COMPILED  the attack compiled (door OPEN -- a finding)
            Exit code is 1 if any attack compiled.

  probe     Stage 4 -- dual-modality Rust probe runner.
            Compiles and runs the operational simulators
            (`probes/otm2_sim.rs`, `probes/count_hard_tables.rs`) with the
            installed GNU Rust toolchain and checks their documented
            markers.  Artifacts go to a scratch dir inside the repository
            and are removed afterwards.

Usage:
  python -m harness.actual_align gate     final_solution/magnification/magnification.lean
  python -m harness.actual_align firewall paper2/M2B.lean --anonymize --out fired.lean
  python -m harness.actual_align attack   final_solution/magnification/magnification.lean
  python -m harness.actual_align probe
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent

# Axioms the gate accepts (Lean's standard three plus paper1's two cited
# external magnification axioms, which the repository documents as A1/A2).
CORE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEFAULT_ALLOWED = CORE_AXIOMS | {"mcsp_streaming_under_PNP", "streaming_to_one_tape",
                                "streaming_to_one_tape_tied"}

BANNED = ("sorry", "unsafe", "opaque", "admit")

DECL_KINDS = ("theorem", "lemma", "def", "abbrev", "structure", "inductive",
              "class", "instance", "example", "opaque", "axiom")
MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe", "@[")
# A top-level declaration starts at column 0 (Lean is whitespace-sensitive
# enough that a column-0 keyword is a reliable block boundary).
BOUNDARY = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example|opaque|axiom|"
    r"namespace|section|end|open|variable|universe|set_option|mutual)\b")
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|example|opaque|axiom)\s+"
    r"([A-Za-z_][\w'.]*)")
NAMESPACE = re.compile(r"^namespace\s+([A-Za-z_][\w'.]*)")
END_NS = re.compile(r"^end\s+([A-Za-z_][\w'.]*)?")


# --------------------------------------------------------------------------
# Lean toolchain discovery
# --------------------------------------------------------------------------
def lean_exe() -> str:
    exe = shutil.which("lean")
    if exe:
        return exe
    for cand in (Path.home() / ".elan" / "bin" / "lean.exe",
                 Path.home() / ".elan" / "bin" / "lean"):
        if cand.exists():
            return str(cand)
    raise SystemExit("error: `lean` not found on PATH (install elan)")


def lean_env(extra_paths: list[Path] | None = None) -> dict:
    env = dict(os.environ)
    elan = str(Path.home() / ".elan" / "bin")
    env["PATH"] = elan + os.pathsep + env.get("PATH", "")
    roots = [REPO] + [p.resolve() for p in (extra_paths or [])]
    existing = env.get("LEAN_PATH")
    if existing:
        roots.append(Path(existing))
    env["LEAN_PATH"] = os.pathsep.join(dict.fromkeys(str(r) for r in roots))
    return env


def run(cmd: list[str], cwd: Path, timeout: int, env: dict | None = None):
    try:
        p = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True,
                           timeout=timeout, env=env, encoding="utf-8",
                           errors="replace")
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired as e:
        return 124, f"timed out after {timeout}s\n{e}"


# --------------------------------------------------------------------------
# Comment stripping (Lean block comments nest)
# --------------------------------------------------------------------------
def strip_comments(src: str) -> str:
    out: list[str] = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth == 0 and src.startswith("/-", i):
            depth = 1
            i += 2
            out.append("  ")
        elif depth > 0 and src.startswith("/-", i):
            depth += 1
            i += 2
            out.append("  ")
        elif depth > 0 and src.startswith("-/", i):
            depth -= 1
            i += 2
            out.append("  ")
        elif depth > 0 and src[i] == "\n":
            out.append("\n")
            i += 1
        elif depth == 0 and src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif depth > 0:
            out.append(" " if src[i] != "\n" else "\n")
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


# --------------------------------------------------------------------------
# Stage 1 -- gate
# --------------------------------------------------------------------------
@dataclass
class GateResult:
    file: str
    lean_ok: bool = False
    lean_exit: int = -1
    banned: list[str] = field(default_factory=list)
    bad_axioms: dict[str, list[str]] = field(default_factory=dict)
    ok: bool = False


def _declarations(code: str):
    """Yield (kind, modifiers, name, fully_qualified_name, line_index) at col 0."""
    ns: list[str] = []
    for idx, line in enumerate(code.splitlines()):
        m = NAMESPACE.match(line)
        if m:
            ns.append(m.group(1))
            continue
        m = END_NS.match(line)
        if m and ns:
            name = m.group(1)
            if name and ns and ns[-1] == name:
                ns.pop()
            elif not name:
                ns.pop()
            continue
        d = DECL.match(line)
        if d:
            mods, kind, name = d.group(1), d.group(2), d.group(3)
            yield kind, mods, name, ".".join(ns + [name]), idx


def gate(path: Path, timeout: int, allowed: set[str], do_axioms: bool) -> GateResult:
    res = GateResult(file=str(path.relative_to(REPO)) if path.is_relative_to(REPO) else str(path))
    src = path.read_text(encoding="utf-8", errors="replace")
    code = strip_comments(src)

    for tok in BANNED:
        if re.search(rf"(?<![\w'.]){tok}(?![\w'])", code):
            res.banned.append(tok)

    exe = lean_exe()
    code_exit, out = run([exe, str(path)], path.parent, timeout, lean_env([path.parent]))
    res.lean_exit = code_exit
    res.lean_ok = code_exit == 0

    if do_axioms and res.lean_ok:
        names = [fq for kind, mods, _n, fq, _i in _declarations(code)
                 if kind in ("theorem", "lemma") and (mods or "") != "private"]
        if names:
            audit = code + "\n" + "\n".join(f"#print axioms {n}" for n in names) + "\n"
            tmp = path.parent / f".__axiom_audit_{path.stem}.lean"
            try:
                tmp.write_text(audit, encoding="utf-8")
                _e, aout = run([exe, str(tmp)], path.parent, timeout, lean_env([path.parent]))
            finally:
                tmp.unlink(missing_ok=True)
            for m in re.finditer(
                    r"'([^']+)' depends on axioms: \[([^\]]*)\]|'([^']+)' does not depend on any axioms",
                    aout):
                name = m.group(1) or m.group(3)
                ax = m.group(2)
                found = {a.strip() for a in (ax or "").split(",") if a.strip()}
                bad = sorted(found - allowed)
                if bad:
                    res.bad_axioms[name] = bad

    res.ok = res.lean_ok and not res.banned and not res.bad_axioms
    return res


def cmd_gate(args) -> int:
    res = gate(Path(args.file).resolve(), args.timeout, DEFAULT_ALLOWED | set(args.allow_axiom),
               not args.no_axioms)
    print(f"[gate] {res.file}")
    print(f"  lean exit      : {res.lean_exit} ({'OK' if res.lean_ok else 'FAIL'})")
    print(f"  banned tokens  : {res.banned or 'none'}")
    print(f"  disallowed ax. : {res.bad_axioms or 'none'}")
    print(f"  RESULT         : {'PASS' if res.ok else 'FAIL'}")
    return 0 if res.ok else 1


# --------------------------------------------------------------------------
# Stage 2 -- firewall
# --------------------------------------------------------------------------
def _decl_blocks(lines: list[str]) -> list[tuple[int, int]]:
    starts = [i for i, l in enumerate(lines) if BOUNDARY.match(l)]
    bounds = []
    for j, s in enumerate(starts):
        e = starts[j + 1] if j + 1 < len(starts) else len(lines)
        bounds.append((s, e))
    return bounds


def firewall_text(src: str, anonymize: bool) -> str:
    lines = strip_comments(src).splitlines()
    kept: list[str] = []
    for s, e in _decl_blocks(lines):
        block = lines[s:e]
        head = block[0]
        d = DECL.match(head)
        if d:
            mods, kind = d.group(1) or "", d.group(2)
            if "private" in mods:
                continue  # drop private helper declarations entirely
            if kind in ("theorem", "lemma"):
                text = "\n".join(block)
                # Cut at the first top-level proof-start line: `:=`, `by`, or
                # an equation arm `| ...`, indented two spaces.  A plain
                # text.find(":=") would stop at `have h := by` *inside* a
                # proof and leave the preceding arms in the firewall output.
                offsets, pos = [], 0
                for line in block:
                    offsets.append(pos)
                    pos += len(line) + 1
                body = next((offsets[i] for i in range(1, len(block))
                             if re.match(r"^  (?::=|by\b|\|)", block[i])), None)
                if body is None:
                    body = text.find(":=")
                if body == -1:
                    kept.append(text)
                else:
                    kept.append(text[:body].rstrip() + " := by\n  sorry")
                continue
        kept.append("\n".join(block))
    out = "\n".join(kept)
    if anonymize:
        out = anonymize_text(out)
    return out.rstrip() + "\n"


def anonymize_text(text: str) -> str:
    names = []
    for kind, mods, name, _fq, _i in _declarations(text):
        if name not in names:
            names.append((kind, name))
    prefix = {"theorem": "thm", "lemma": "thm", "def": "fn", "abbrev": "fn",
              "structure": "struct", "inductive": "ind", "class": "class",
              "instance": "inst", "example": "ex", "opaque": "fn", "axiom": "ax"}
    counters: dict[str, int] = {}
    mapping: dict[str, str] = {}
    for kind, name in names:
        p = prefix.get(kind, "x")
        counters[p] = counters.get(p, 0) + 1
        mapping[name] = f"{p}_{counters[p]}"
    # longest first so `foo_bar` is not clobbered by `foo`
    for old in sorted(mapping, key=len, reverse=True):
        text = re.sub(rf"(?<![\w'.]){re.escape(old)}(?![\w'])", mapping[old], text)
    return text


def cmd_firewall(args) -> int:
    path = Path(args.file).resolve()
    out = firewall_text(path.read_text(encoding="utf-8", errors="replace"), args.anonymize)
    if args.out:
        Path(args.out).parent.mkdir(parents=True, exist_ok=True)
        Path(args.out).write_text(out, encoding="utf-8")
        print(f"[firewall] wrote {args.out} ({len(out.splitlines())} lines, "
              f"anonymize={args.anonymize})")
    else:
        sys.stdout.write(out)
    return 0


# --------------------------------------------------------------------------
# Stage 3 -- attack
# --------------------------------------------------------------------------
ATTACK_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|noncomputable)\s+)*"
    r"(?:theorem|def|lemma)\s+([A-Za-z_][\w'.]*)")


def parse_attacks(corpus: str) -> tuple[list[tuple[str, int, int]], list[tuple[str, int, int]]]:
    """Split a corpus into documented attacks and scaffolding.

    `vacuity_test.lean` records the 1-based line of every attack in its
    header table ("131 V1 pEqualsNP_true ...").  Those lines are the
    authoritative attack list; helper defs and wrapper theorems that merely
    provide context are scaffolding and are expected to compile.
    Returns (attacks, scaffolding) as (name, start, end) with 0-based lines.
    """
    lines = corpus.splitlines()
    starts = [(i, m.group(1)) for i, l in enumerate(lines)
              if (m := ATTACK_DECL.match(l))]
    blocks = [(name, i, starts[j + 1][0] if j + 1 < len(starts) else len(lines))
              for j, (i, name) in enumerate(starts)]
    attack_lines = {int(m.group(1)) - 1 for m in
                    re.finditer(r"(?m)^\s*(\d+)\s+V\d", corpus)}
    if not attack_lines:
        return blocks, []
    attacks = [(n, s, e) for n, s, e in blocks
               if any(s == ln or s <= ln < e for ln in attack_lines)]
    scaffolding = [(n, s, e) for n, s, e in blocks if (n, s, e) not in attacks]
    return attacks, scaffolding


def cmd_attack(args) -> int:
    path = Path(args.file).resolve()
    corpus_path = Path(args.corpus) if args.corpus else path.parent / "vacuity_test.lean"
    if not corpus_path.exists():
        print(f"[attack] no attack corpus at {corpus_path}; nothing to run")
        return 0
    # Stage 3 sees only the Stage 2 output for context (printed for the record).
    fired = firewall_text(path.read_text(encoding="utf-8", errors="replace"),
                          args.anonymize)
    if args.show_firewall:
        print("[attack] Stage 2 context (firewalled):")
        print(fired)

    base = path.read_text(encoding="utf-8", errors="replace")
    corpus = corpus_path.read_text(encoding="utf-8", errors="replace")
    base_lines = len(base.splitlines())
    assembled = base.rstrip("\n") + "\n" + corpus + "\n"

    scratch = REPO / "probes" / "bin"
    scratch.mkdir(parents=True, exist_ok=True)
    tmp = scratch / f"attack_{path.stem}.lean"
    try:
        tmp.write_text(assembled, encoding="utf-8")
        exe = lean_exe()
        code, out = run([exe, str(tmp)], path.parent, args.timeout,
                        lean_env([path.parent, corpus_path.parent]))
        err_lines = {}
        for m in re.finditer(rf"{re.escape(str(tmp))}:(\d+):\d+: error", out):
            err_lines.setdefault(int(m.group(1)) - base_lines - 1, []).append(int(m.group(1)))
        attacks, scaffolding = parse_attacks(corpus)
        open_doors = []
        print(f"[attack] {path.name} + {corpus_path.name}: lean exit {code}, "
              f"{len(attacks)} documented attacks, {len(scaffolding)} scaffolding decls")
        for name, s, e in attacks:
            hits = sorted({ln for k in err_lines for ln in err_lines[k] if s <= k < e})
            if hits:
                print(f"  REJECTED  {name:<42} (errors at corpus lines {hits})")
            else:
                open_doors.append(name)
                print(f"  COMPILED  {name:<42} <-- DOOR OPEN")
        for name, s, e in scaffolding:
            hits = sorted({ln for k in err_lines for ln in err_lines[k] if s <= k < e})
            print(f"  scaffold  {name:<42} ({'has errors' if hits else 'compiled'})")
        print(f"[attack] RESULT: {len(attacks) - len(open_doors)}/{len(attacks)} attacks "
              f"rejected, {len(open_doors)} doors open")
        return 1 if open_doors else 0
    finally:
        tmp.unlink(missing_ok=True)
        if scratch.exists() and not any(scratch.iterdir()):
            scratch.rmdir()


# --------------------------------------------------------------------------
# Stage 4 -- probe
# --------------------------------------------------------------------------
PROBES = [
    (Path("probes") / "otm2_sim.rs", ["ALL CHECKS PASS"], {"ok": 44}),
    (Path("probes") / "count_hard_tables.rs",
     ["D=90/256", "D=121/256", "D=90/65536", "D=92/4294967296"], {}),
]


def _rust_toolchain() -> list[str]:
    rustup = shutil.which("rustup")
    if rustup:
        p = subprocess.run([rustup, "toolchain", "list"], capture_output=True, text=True)
        for line in p.stdout.splitlines():
            name = line.split()[0] if line.split() else ""
            if "windows-gnu" in name:
                return [rustup, "run", name, "rustc"]
    return [shutil.which("rustc") or "rustc"]


def cmd_probe(args) -> int:
    toolchain = _rust_toolchain()
    env = dict(os.environ)
    mingw = Path("C:/mingw64/bin")
    if mingw.exists():
        env["PATH"] = str(mingw) + os.pathsep + env.get("PATH", "")
    scratch = REPO / "probes" / "bin"
    scratch.mkdir(parents=True, exist_ok=True)
    failures = 0
    for src, markers, counts in PROBES:
        src_path = REPO / src
        exe = scratch / (src_path.stem + ".exe")
        print(f"[probe] {src}")
        code, out = run(toolchain + ["-O", str(src_path), "-o", str(exe)], REPO,
                        args.timeout, env)
        if code != 0:
            print(f"  BUILD FAILED (exit {code})")
            print("\n".join(out.splitlines()[:5]))
            failures += 1
            continue
        code, out = run([str(exe)], REPO, args.timeout, env)
        missing = [m for m in markers if m not in out]
        ok_count = len(re.findall(r"(?m)^\s*ok ", out))
        print(f"  run exit {code}; markers missing: {missing or 'none'}; ok checks: {ok_count}")
        for key, want in counts.items():
            if key == "ok" and ok_count != want:
                missing.append(f"ok count {ok_count} != {want}")
        if code != 0 or missing:
            failures += 1
            print(f"  RESULT: FAIL ({missing})")
        else:
            print("  RESULT: PASS")
    shutil.rmtree(scratch, ignore_errors=True)
    print(f"[probe] {len(PROBES) - failures}/{len(PROBES)} probes passed")
    return 0 if failures == 0 else 1


# --------------------------------------------------------------------------
def main(argv=None) -> int:
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except AttributeError:
        pass
    ap = argparse.ArgumentParser(prog="actual-align", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    g = sub.add_parser("gate", help="Stage 1: kernel & anti-cheat gate")
    g.add_argument("file")
    g.add_argument("--timeout", type=int, default=300)
    g.add_argument("--allow-axiom", action="append", default=[],
                   help="extra axiom name to accept (repeatable)")
    g.add_argument("--no-axioms", action="store_true", help="skip the #print axioms audit")
    g.set_defaults(func=cmd_gate)

    f = sub.add_parser("firewall", help="Stage 2: information firewall")
    f.add_argument("file")
    f.add_argument("--anonymize", action="store_true")
    f.add_argument("--out")
    f.set_defaults(func=cmd_firewall)

    a = sub.add_parser("attack", help="Stage 3: blind red-team attack runner")
    a.add_argument("file")
    a.add_argument("--corpus", help="attack corpus (default: vacuity_test.lean beside the file)")
    a.add_argument("--anonymize", action="store_true")
    a.add_argument("--show-firewall", action="store_true")
    a.add_argument("--timeout", type=int, default=600)
    a.set_defaults(func=cmd_attack)

    p = sub.add_parser("probe", help="Stage 4: dual-modality Rust probe runner")
    p.add_argument("--timeout", type=int, default=600)
    p.set_defaults(func=cmd_probe)

    args = ap.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
