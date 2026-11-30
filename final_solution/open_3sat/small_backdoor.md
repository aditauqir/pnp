<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Capped 2-SAT backdoor

The prepass searches for a set of variables that touches every 3-literal
clause. After assigning this set, every remaining clause has at most two
literals, so the residual is solved exactly by 2-SAT.

It picks an untouched 3-clause and tries its three variables. At depth `k`,
the search tree has at most `4^k` nodes. It also tries at most `2^k`
assignments to the set. The cap is `k = floor(log2 M)`, where `M` is the
compacted variable count plus the clause and literal counts and a constant.
Lean proves both counts are at most `M^2`. Each node and each 2-SAT check does
polynomial work in the formula size.

The route returns `UNSAT` only after every set assignment fails its 2-SAT
check. It returns `SAT` only with a checked model. If the core misses the cap,
the formula is not 3-CNF, or variable IDs are not compact, it returns
`Unsupported` and the main solver keeps searching with DPLL.

An external check compared 500 random six-variable formulas with brute force:
the prepass decided 354, and every answer agreed. It also found a constructed
3-variable contradiction. These checks cover examples only. Formulas outside
the cap still reach DPLL, whose worst-case time is exponential. This is not a
polynomial-time solver for all SAT and does not prove P = NP.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
