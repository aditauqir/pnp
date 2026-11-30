<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Recursive Horn-depth prepass

## Method

The solver takes a fixed branching choice from the first non-Horn clause, tries both values, then splits disconnected residual formulas. It uses unit and pure-literal propagation first. Horn leaves use forward chaining. Components are solved on their own, so the total number of branch variables can be large even when each path is short.

This is a limited implementation of the known recursive-backdoor-depth idea, not a new concept. The branch choice is fixed by the code; it does not find a minimum-depth tree. See [Mählmann, Siebertz, and Vigny (2021)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2021.73) and [Dreier, Ordyniak, and Szeider (2022)](https://arxiv.org/abs/2202.08326).

## Bound and evidence

The depth cap is `floor(log2 M)`, where `M` counts active variables, clauses, literal occurrences, and a constant. There are at most `M` components per branch history and at most `2^(K+1)` nodes in a binary tree of depth `K`. Lean checks the resulting coarse cap of `2M²` component calls. Each call does polynomial formula work, so this bounded prepass is polynomial. The Lean file checks this count, not the Rust recursion.

The external Rust probe matched brute force on 500 random seven-variable formulas. It also solved SAT and UNSAT versions of 32 disconnected positive triples, where the global 2-CNF and strong-Horn backdoor caps both returned `Unsupported`. Pure-literal propagation solved a dense all-positive family. A generated 20-variable, 90-clause formula reached the depth cap and returned `Unsupported`; adding a separate contradictory component still gave `UNSAT`.

Cargo checked the integrated DPLL binary. End-to-end runs on generated 32-component CNFs returned `SAT` and `UNSAT` with the expected models or result. The harness and CNFs were kept in `/tmp`, outside the repository.

## Limit

This route is exact when it returns `SAT` or `UNSAT`, but it returns `Unsupported` when the chosen tree exceeds the logarithmic cap. DPLL handles the fallback and still has exponential worst-case time. The next useful check is whether a better polynomial branch-choice rule expands coverage on connected hard families without weakening this bound.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
