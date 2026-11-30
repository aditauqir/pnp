<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Capped 2-SAT backdoor

The prepass first splits the formula into independent variable components.
For each piece, it searches for a set of variables that touches every
3-literal clause. After assigning this set, every remaining clause has at
most two literals, so the residual is solved exactly by 2-SAT.

For each piece, it picks an untouched 3-clause and tries its three variables.
At depth `k`, the search tree has at most `4^k` nodes. It also tries at most
`2^k` assignments to the set. The cap is `k = floor(log2 M_i)`, where `M_i`
counts that piece's variables, clauses, literal occurrences, and a constant.
Lean proves both counts are at most `M_i^2`. There are at most `M` pieces and
each `M_i ≤ M`, so the total node and assignment counts are at most `M^3`.
Each node and each 2-SAT check does polynomial work in the formula size.

The route returns `UNSAT` if any independent piece is unsatisfiable. It returns
`SAT` only after every piece has a checked model. If a core misses its cap, the
formula is not 3-CNF, or variable IDs are not compact, it returns
`Unsupported` and the main solver keeps searching with DPLL.

An external check compared 500 random six-variable formulas with brute force:
the prepass decided 354, and every answer agreed. It also found a constructed
3-variable contradiction. A second check solved 32 independent positive
triples componentwise, while a connected family with 32 disjoint triples
exceeded its local cap and returned `Unsupported`. An `Unsupported` piece plus
an unsatisfiable piece correctly returned `UNSAT`. These checks cover examples
only. Pieces outside the cap still reach DPLL, whose worst-case time is
exponential. This is not a polynomial-time solver for all SAT and does not
prove P = NP.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
