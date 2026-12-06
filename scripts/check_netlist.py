"""Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only

Structural linter for netlist-only SystemVerilog candidate circuits.

A candidate circuit is allowed to contain ONLY:
  * the `module circuit (input wire x0..x3, output wire y);` header,
  * `wire` declarations, and
  * instances of cells defined in custom_cells/cells.sv, with named ports
    wired to wire names or the constants 0/1.

No always/case/if/ternary/generate/shifts/bitwise operators/assign/loops.
It reports the cell count, the weighted basis cost, the maximum fan-out and
the TREE (fan-out 1 everywhere) vs DAG (fan-out > 1) classification.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CELLS_FILE = ROOT / "custom_cells" / "cells.sv"
BASIS_FILE = ROOT / "custom_cells" / "basis.json"

IDENT = r"[A-Za-z_]\w*"
DECL_RE = re.compile(rf"^wire\s+({IDENT}(?:\s*,\s*{IDENT})*)$")
INST_RE = re.compile(rf"^({IDENT})\s+({IDENT})\s*\((.*)\)$", re.S)
CONN_RE = re.compile(rf"\.({IDENT})\s*\(\s*([^()]*?)\s*\)")
HEADER_RE = re.compile(rf"module\s+circuit\s*\((.*?)\)\s*;", re.S)
PORT_RE = re.compile(rf"\b(input|output)\s+wire\s+({IDENT})\b")
MOD_RE = re.compile(rf"module\s+({IDENT})\s*\((.*?)\)\s*;", re.S)
CONST_RE = re.compile(r"(?:0|1|1'b[01])", re.I)

FORBIDDEN = [
    (re.compile(r"\balways(_ff|_comb|_latch)?\b"), "behavioral always block"),
    (re.compile(r"\binitial\b|\bfinal\b"), "initial/final block"),
    (re.compile(r"\bcase[xz]?\b|\bendcase\b"), "case statement"),
    (re.compile(r"\bif\b|\belse\b"), "if/else statement"),
    (re.compile(r"\?"), "ternary operator ?:"),
    (re.compile(r"<<|>>"), "shift operator"),
    (re.compile(r"[&|^~]"), "bitwise operator (use a cell instance)"),
    (re.compile(r"\bassign\b"), "continuous assign with an operator"),
    (re.compile(r"\bgenerate\b|\bendgenerate\b"), "generate block"),
    (re.compile(r"\bbegin\b|\bend\b"), "procedural block"),
    (re.compile(r"\bfor\b|\bwhile\b|\brepeat\b|\bforever\b"), "loop"),
    (re.compile(r"\bfunction\b|\btask\b"), "function/task"),
    (re.compile(r"\[[^]]*\]"), "bit select / packed vector"),
    (re.compile(r"\breg\b|\blogic\b|\btri\b|\bsupply[01]\b"), "non-wire net type"),
]


def strip_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def load_library() -> dict[str, tuple[list[str], list[str]]]:
    if not CELLS_FILE.is_file():
        raise RuntimeError(f"missing cell library: {CELLS_FILE}")
    cells: dict[str, tuple[list[str], list[str]]] = {}
    for m in MOD_RE.finditer(strip_comments(CELLS_FILE.read_text(encoding="utf-8"))):
        name, header = m.group(1), m.group(2)
        ports = PORT_RE.findall(header)
        rest = PORT_RE.sub("", header)
        rest = re.sub(r"[,;\s]", "", rest)
        if rest:
            raise RuntimeError(f"cell {name}: unsupported port syntax {rest!r}")
        inputs = [p for d, p in ports if d == "input"]
        outputs = [p for d, p in ports if d == "output"]
        if len(outputs) != 1:
            raise RuntimeError(f"cell {name}: expected exactly one output")
        cells[name] = (inputs, outputs)
    if not cells:
        raise RuntimeError(f"no cells found in {CELLS_FILE}")
    return cells


def load_weights() -> dict[str, int]:
    if not BASIS_FILE.is_file():
        raise RuntimeError(f"missing basis: {BASIS_FILE}")
    data = json.loads(BASIS_FILE.read_text(encoding="utf-8"))
    return {k: int(v) for k, v in data.items() if not k.startswith("_")}


def check(path: Path, cells, weights) -> tuple[bool, str]:
    errors: list[str] = []
    text = strip_comments(path.read_text(encoding="utf-8"))

    hm = HEADER_RE.search(text)
    if not hm:
        return False, f"ERROR: {path}: no `module circuit ( ... );` header"
    header = hm.group(1)
    declared_ports = PORT_RE.findall(header)
    rest = re.sub(r"[,;\s]", "", PORT_RE.sub("", header))
    if rest:
        errors.append(f"unsupported header syntax: {rest!r}")
    inputs = [p for d, p in declared_ports if d == "input"]
    outputs = [p for d, p in declared_ports if d == "output"]
    if inputs != ["x0", "x1", "x2", "x3"]:
        errors.append(f"expected inputs x0..x3, got {inputs}")
    if outputs != ["y"]:
        errors.append(f"expected a single output y, got {outputs}")

    tail = text[hm.end():]
    em = re.search(r"\bendmodule\b", tail)
    if not em:
        errors.append("missing endmodule")
        body = tail
    else:
        body = tail[: em.start()]
        after = re.sub(r"\s", "", tail[em.end():])
        if after:
            errors.append(f"text after endmodule: {after!r}")

    for pattern, description in FORBIDDEN:
        hit = pattern.search(body)
        if hit:
            errors.append(
                f"forbidden {description}: {hit.group(0)!r}"
            )

    known = set(inputs + outputs)
    wire_names: set[str] = set()
    driven: dict[str, list[str]] = {}
    fanout: dict[str, int] = {w: 0 for w in known}
    counts: dict[str, int] = {}
    weighted = 0
    instances: list[tuple[str, str, list[tuple[str, str]]]] = []

    for raw in body.split(";"):
        stmt = raw.strip()
        if not stmt:
            continue
        dm = DECL_RE.match(stmt)
        if dm:
            for name in re.findall(IDENT, dm.group(1)):
                if name in known:
                    errors.append(f"wire {name} redeclares a port")
                known.add(name)
                wire_names.add(name)
                driven[name] = []
                fanout[name] = 0
            continue
        im = INST_RE.match(stmt)
        if not im:
            errors.append(f"unsupported statement: {stmt[:80]!r}")
            continue
        cell, inst, ports_str = im.groups()
        if cell not in cells:
            errors.append(f"unknown cell {cell!r} (instance {inst})")
            continue
        conns = [(p, v.strip()) for p, v in CONN_RE.findall(ports_str)]
        rebuilt = ",".join(f".{p}({v})" for p, v in conns)
        if re.sub(r"[\s,]", "", rebuilt) != re.sub(r"[\s,]", "", ports_str):
            errors.append(f"instance {inst}: malformed port connections")
            continue
        in_ports, out_ports = cells[cell]
        all_ports = in_ports + out_ports
        if sorted(p for p, _ in conns) != sorted(all_ports):
            errors.append(
                f"instance {inst}: ports must be exactly {all_ports}, "
                f"got {[p for p, _ in conns]}"
            )
            continue
        counts[cell] = counts.get(cell, 0) + 1
        weighted += weights.get(cell, 1)
        instances.append((cell, inst, conns))
        for port, value in conns:
            is_const = bool(CONST_RE.fullmatch(value))
            if port in out_ports:
                if is_const:
                    errors.append(f"instance {inst}: output {port} tied to constant")
                elif value not in known:
                    errors.append(f"instance {inst}: output {port} drives unknown {value!r}")
                else:
                    driven.setdefault(value, []).append(inst)
            else:
                if value == "y":
                    errors.append(f"instance {inst}: input {port} reads output y")
                elif not is_const:
                    if value not in known:
                        errors.append(
                            f"instance {inst}: input {port} reads unknown {value!r}"
                        )
                    else:
                        fanout[value] = fanout.get(value, 0) + 1
                        if value in wire_names and not driven.get(value):
                            errors.append(
                                f"instance {inst}: input {port} reads "
                                f"undriven wire {value!r}"
                            )

    for wire, drivers in driven.items():
        if wire == "y":
            if len(drivers) != 1:
                errors.append(f"output y must be driven exactly once (got {len(drivers)})")
        elif len(drivers) > 1:
            errors.append(f"wire {wire} has {len(drivers)} drivers")

    total = sum(counts.values())
    max_fanout = max(fanout.values()) if fanout else 0
    classification = "DAG" if max_fanout > 1 else "TREE"
    binary = weighted  # NOT/BUF have weight 0 in the frozen basis
    detail = ",".join(f"{k}:{v}" for k, v in sorted(counts.items()))
    summary = (
        f"NETLIST_SUMMARY file={path} cells={total} binary_gates={binary} "
        f"weighted_cost={weighted} max_fanout={max_fanout} class={classification} "
        f"cell_counts={detail}"
    )
    if errors:
        for e in errors:
            print(f"[check_netlist] ERROR: {e}")
        print("[check_netlist] FAIL")
        return False, summary
    print(summary)
    print(f"[check_netlist] fanout: " +
          ", ".join(f"{w}={n}" for w, n in sorted(fanout.items()) if n))
    print("[check_netlist] OK")
    return True, summary


def main(argv: list[str]) -> int:
    if len(argv) != 1:
        print("usage: python scripts/check_netlist.py <netlist.sv>")
        return 2
    try:
        cells = load_library()
        weights = load_weights()
        ok, _ = check(Path(argv[0]), cells, weights)
    except Exception as exc:  # noqa: BLE001 - CLI reports any setup error
        print(f"[check_netlist] ERROR: {exc}")
        return 1
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
