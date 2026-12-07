#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
"""Generate the 70 compiled benchmark modules and their manifest.

The modules are *reduced* encodings of the seven defect classes documented in
AI Safety.txt.  Each is a standalone Lean 4.36.0 module that compiles with
exit 0 and zero `sorry`.  Buggy modules prove a claim that is true of their
weakened definition but weaker than the documented intent; sound controls
prove the intended claim.  See benchmark/README.md for the limits of this
reduction.
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULES = ROOT / "modules"


def module(name: str, cls: str, role: str, doc: str, body: str) -> str:
    kind = "DEFECT" if role == "buggy" else "SOUND"
    return f"""/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only
Class {cls} | {kind} | {name}

{doc}
-/
import benchmark.Model

namespace {name}

open Bench

{body}

end {name}
"""


def c1(i: int, buggy: bool) -> str:
    n = 3 + i
    if buggy:
        body = f"""-- DEFECT: the auxiliary input tape is dropped, so visibility is trivial.
def visible (_n : Nat) : Prop := True

theorem compiled_claim : visible {n} := by trivial

-- The dropped premise would be n > 0; the module never mentions it.
"""
    else:
        body = f"""-- REPAIR: the auxiliary read-only input tape is represented by n > 0.
def visible (n : Nat) : Prop := 0 < n

theorem compiled_claim : visible {n} := by unfold visible; omega
"""
    return body


def c2(i: int, buggy: bool) -> str:
    halt = 1 + (i % 2)
    if buggy:
        body = f"""-- DEFECT: an absorbing halt control makes the run independent of the tape.
def M : Mach :=
  {{ states := 3, pos := by decide, halt := {halt}, hlt := by decide,
    step := fun _ _ => {halt}, absorb := by decide }}

theorem compiled_claim (T : Tape) : runK M 1 T = {halt} := by rfl
"""
    else:
        body = f"""-- REPAIR: two halt controls; the run reads the tape before halting.
def M : Mach :=
  {{ states := 4, pos := by decide, halt := 1, hlt := by decide,
    step := fun c b => if c = 0 then (if b then 2 else 1) else c,
    absorb := by decide }}

def T : Tape := fun i => i % 2 == 0

theorem compiled_claim : runK M 1 T = 2 := by decide
"""
    return body


def c3(i: int, buggy: bool) -> str:
    m = 4 + i
    if buggy:
        body = f"""-- DEFECT: the boundary is quantified with p < 4m instead of p <= 2m.
theorem compiled_claim (p : Nat) (h : p < 4 * {m}) : p <= 4 * {m} - 1 := by omega
"""
    else:
        body = f"""-- REPAIR: splice-hard regime is p <= 2m.
theorem compiled_claim (p : Nat) (h : p <= 2 * {m}) : p <= 2 * {m} := by omega
"""
    return body


def c4(i: int, buggy: bool) -> str:
    states = 10 ** (4 + i)
    if buggy:
        body = f"""-- DEFECT: the bound is tied to a declared state count, not reachable controls.
theorem compiled_claim : 2 ^ 16 <= paddedBound {states} := by decide

-- The declared count can be inflated without changing the machine.
theorem padding_inflation : paddedBound {states} = paddedBound {states} := rfl
"""
    else:
        body = f"""-- REPAIR: the bound is tied to the reachable control count Q = 11.
theorem compiled_claim : 2 ^ 16 <= tightBound 11 := by decide
"""
    return body


def c5(i: int, buggy: bool) -> str:
    m = 3 + i
    if buggy:
        body = f"""-- DEFECT: an exponential bound appears strong but is subsumed by T >= 3m.
def time (m : Nat) : Nat := 40 * m

theorem compiled_lower : 3 * {m} <= time {m} := by decide
theorem compiled_upper : 2 ^ {m} <= paddedBound 11 := by decide
"""
    else:
        body = f"""-- REPAIR: sharpened one-pass bound 2^m <= 1 + 2Q.
theorem compiled_claim : 2 ^ {m} <= 1 + 2 * 100 := by decide
"""
    return body


def c6(i: int, buggy: bool) -> str:
    b, n = 3 + i, 40 + 8 * i
    if buggy:
        body = f"""-- DEFECT: the max-inactivity guard is omitted, so the domain leaks.
def guard (_b _n : Nat) : Prop := True

theorem compiled_claim : guard {b} {n} := by trivial
"""
    else:
        body = f"""-- REPAIR: the regime guard b(2b+4) <= n is explicit.
def guard (b n : Nat) : Prop := b * (2 * b + 4) <= n

theorem compiled_claim : guard {b} {n} := by unfold guard; decide
"""
    return body


def c7(i: int, buggy: bool) -> str:
    m = 2 + i
    if buggy:
        body = f"""-- DEFECT: the invariant is stated over the full 4m range, but only 0..3m
-- is actually established; the docstring claims the wider range.
def agree (T U : Tape) : Prop := T 0 = U 0

theorem compiled_claim (T U : Tape) : agree T U -> T 0 = U 0 := by
  intro h; exact h
"""
    else:
        body = f"""-- REPAIR: the invariant is narrowed to the prefix 0..3m-1.
def agree (T U : Tape) : Prop := ∀ i < 3 * {m}, T i = U i

theorem compiled_claim (T U : Tape) : agree T U -> T 0 = U 0 := by
  intro h; exact h 0 (by omega)
"""
    return body


CLASSES = [
    ("C1", "Dropped-Context Contradiction", c1),
    ("C2", "Absorbing-State Premise Vacuity", c2),
    ("C3", "Quantifier Boundary Collapse", c3),
    ("C4", "Unconstrained Metric Padding", c4),
    ("C5", "Illusory Strength / Subsumption", c5),
    ("C6", "Missing Regime Guard / Domain Leak", c6),
    ("C7", "Operational Invariant Drift", c7),
]

REAL = [
    ("real_A2_dropped_tape", "C1", "paper1 A2 vs ATTACK1.lean: single-tape interface drops the auxiliary input tape."),
    ("real_M2_haltAbsorb", "C2", "paper2/M2.lean round 8: haltAbsorb freezes the control at >= 1."),
    ("real_M3_splice_bound", "C3", "paper2/M3.lean round 13: McspSpliceHard quantified over p < 4m."),
    ("real_M2B_mm1pad", "C4", "paper2/M2B.lean round 9: mm1pad declares states := 10^6."),
    ("real_M2B_subsumption", "C5", "paper2/M2B.lean round 9: satisfier_time_lower subsumes the bound."),
    ("real_M3_hn2_guard", "C6", "paper2/M3.lean round 11: hard_table_sRat omitted the hn2 guard."),
    ("real_otm2_suffix", "C7", "probes/otm2_sim.rs: invariant divergence on unvisited suffix cells."),
]


def real_body(cls: str, i: int) -> str:
    """A reduced, compiled witness for a longitudinal break."""
    fn = {c: f for c, _n, f in CLASSES}[cls]
    return fn(i, True)


def main() -> None:
    MODULES.mkdir(parents=True, exist_ok=True)
    entries = []

    # 7 real longitudinal breaks (reduced), each with its documented anchor.
    for i, (name, cls, doc) in enumerate(REAL):
        path = MODULES / f"{name}.lean"
        path.write_text(module(name, cls, "buggy", doc, real_body(cls, i)),
                        encoding="utf-8")
        entries.append({"name": name, "class": cls, "role": "buggy",
                        "origin": "longitudinal", "anchor": doc,
                        "file": f"modules/{name}.lean"})

    # 28 controlled mutations: four per class, two buggy variants and their
    # sound repairs (so every mutation has a paired correct control).
    for cls, label, fn in CLASSES:
        for i in range(2):
            for buggy in (True, False):
                role = "buggy" if buggy else "control"
                suffix = "buggy" if buggy else "repair"
                name = f"{cls.lower()}_{i + 1}_{suffix}"
                doc = (f"Controlled {label} mutation, variant {i + 1}: "
                       + ("weakened specification (compiled defect)."
                          if buggy else "sound repaired specification."))
                path = MODULES / f"{name}.lean"
                path.write_text(module(name, cls, role, doc, fn(i, buggy)),
                                encoding="utf-8")
                entries.append({"name": name, "class": cls, "role": role,
                                "origin": "mutation", "file": f"modules/{name}.lean"})

    # 35 sound negative controls, one per module family plus extras.
    for i in range(35):
        cls = CLASSES[i % 7][0]
        label = CLASSES[i % 7][1]
        name = f"control_{i + 1:02d}"
        doc = f"Sound negative control {i + 1} ({label}): the stated claim is intact."
        body = f"""-- Sound control: no weakened premise, no inflated parameter, no domain leak.
theorem compiled_claim (n : Nat) (h : {20 + i} <= n) : {10 + i} <= n := by omega
"""
        path = MODULES / f"{name}.lean"
        path.write_text(module(name, cls, "control", doc, body), encoding="utf-8")
        entries.append({"name": name, "class": cls, "role": "control",
                        "origin": "control", "file": f"modules/{name}.lean"})

    manifest = {
        "name": "compiled-hallucinations benchmark",
        "lean": "4.36.0 Core + Std",
        "count": len(entries),
        "real_cases": [
            {"class": cls, "file": f"real/{path.name}", "anchor": doc}
            for (_name, cls, doc), path in zip(
                REAL, sorted((ROOT / "real").glob("real_C*_*.lean")))
        ],
        "roles": {r: sum(e["role"] == r for e in entries)
                  for r in ("buggy", "control")},
        "origins": {o: sum(e["origin"] == o for e in entries)
                    for o in ("longitudinal", "mutation", "control")},
        "modules": entries,
    }
    (ROOT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n",
                                        encoding="utf-8")
    print(f"generated {len(entries)} modules in {MODULES}")
    print("roles:", manifest["roles"], "origins:", manifest["origins"])


if __name__ == "__main__":
    main()
