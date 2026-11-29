#!/usr/bin/env python3
# Copyright (C) 2026 Adi (Noor Tauqir)
# Licensed under the GNU Affero General Public License, version 3.
"""Exact exhaustive SAT baseline for DIMACS CNF inputs.

This program is intentionally simple. It is exponential in the number of
variables and does not prove P = NP.
"""

from __future__ import annotations

import argparse
import itertools
import sys
from pathlib import Path
from typing import Iterable, Sequence


Clause = tuple[int, ...]
CNF = tuple[Clause, ...]
Assignment = tuple[bool, ...]


def validate_cnf(variable_count: int, clauses: Iterable[Iterable[int]]) -> CNF:
    """Return normalized clauses or raise ValueError for invalid literals."""
    if variable_count < 0:
        raise ValueError("variable count cannot be negative")

    normalized: list[Clause] = []
    for clause_number, clause in enumerate(clauses, start=1):
        literals = tuple(clause)
        for literal in literals:
            if literal == 0 or abs(literal) > variable_count:
                raise ValueError(
                    f"literal {literal} in clause {clause_number} is outside "
                    f"the allowed range [-{variable_count}, -1] union "
                    f"[1, {variable_count}]"
                )
        normalized.append(literals)
    return tuple(normalized)


def assignment_satisfies(
    variable_count: int, clauses: Sequence[Sequence[int]], assignment: Sequence[bool]
) -> bool:
    """Check whether an assignment satisfies every clause."""
    if len(assignment) != variable_count:
        raise ValueError("assignment length must equal the variable count")

    for clause in clauses:
        clause_true = False
        for literal in clause:
            value = assignment[abs(literal) - 1]
            if value == (literal > 0):
                clause_true = True
                break
        if not clause_true:
            return False
    return True


def solve(variable_count: int, clauses: Iterable[Iterable[int]]) -> Assignment | None:
    """Find one satisfying assignment by checking all 2^n assignments."""
    cnf = validate_cnf(variable_count, clauses)
    for candidate in itertools.product((False, True), repeat=variable_count):
        if assignment_satisfies(variable_count, cnf, candidate):
            return candidate
    return None


def parse_dimacs(text: str) -> tuple[int, CNF]:
    """Parse the basic DIMACS CNF format, including clauses across lines."""
    variable_count: int | None = None
    declared_clause_count: int | None = None
    raw_clauses: list[list[int]] = []
    pending_clause: list[int] = []

    for line_number, raw_line in enumerate(text.splitlines(), start=1):
        line = raw_line.strip()
        if not line or line.startswith("c"):
            continue
        fields = line.split()

        if fields[0] == "p":
            if variable_count is not None:
                raise ValueError(f"second problem header at line {line_number}")
            if len(fields) != 4 or fields[1] != "cnf":
                raise ValueError(f"invalid CNF header at line {line_number}")
            try:
                variable_count = int(fields[2])
                declared_clause_count = int(fields[3])
            except ValueError as error:
                raise ValueError(f"invalid counts at line {line_number}") from error
            if variable_count < 0 or declared_clause_count < 0:
                raise ValueError("DIMACS counts cannot be negative")
            continue

        if variable_count is None:
            raise ValueError(f"clause data before problem header at line {line_number}")

        for field in fields:
            try:
                literal = int(field)
            except ValueError as error:
                raise ValueError(f"invalid literal at line {line_number}: {field}") from error
            if literal == 0:
                raw_clauses.append(pending_clause)
                pending_clause = []
            else:
                pending_clause.append(literal)

    if variable_count is None or declared_clause_count is None:
        raise ValueError("missing DIMACS problem header")
    if pending_clause:
        raise ValueError("last clause is missing its terminating zero")
    if len(raw_clauses) != declared_clause_count:
        raise ValueError(
            f"header declares {declared_clause_count} clauses, "
            f"but file contains {len(raw_clauses)}"
        )

    return variable_count, validate_cnf(variable_count, raw_clauses)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="DIMACS CNF file")
    arguments = parser.parse_args(argv)

    try:
        variable_count, clauses = parse_dimacs(arguments.input.read_text())
        model = solve(variable_count, clauses)
    except (OSError, UnicodeError, ValueError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2

    if model is None:
        print("UNSAT")
        return 0

    print("SAT")
    signed_values = [
        str(index if value else -index)
        for index, value in enumerate(model, start=1)
    ]
    print("v " + " ".join(signed_values) + (" " if signed_values else "") + "0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
