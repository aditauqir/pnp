<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Capped strong Horn backdoor prepass

This is a new restricted 3-SAT route. It searches for a variable set of size at most `floor(log2(m))` whose every assignment leaves a Horn formula. Here `m` is the Rust input measure. For each clause, the search picks enough of its positive variables that at most one positive variable stays outside the set. A 3-clause gives at most three choices at each search step.

After finding the set, the code tries every assignment to it. Each remaining formula is Horn, so forward chaining either finds a model or proves that assignment impossible. The prepass is exact when it returns SAT or UNSAT. It returns `Unsupported` when no capped set is found or the input is outside the supported format; DPLL then continues.

Lean checks that the capped search has at most `4^k` nodes and the assignment loop at most `2^k` cases. For `k = floor(log2(m))`, these are bounded by `m^2` and `m`. A coarse runtime count is polynomial because each search node scans the input and each Horn solve makes at most one successful pass per variable. This is a bound for the restricted prepass, not general 3-SAT.

The external Rust probe passed on 32 disjoint Horn triples with both SAT and UNSAT endings, plus 500 random six-variable cases compared with brute force. Cargo checked the DPLL binary, which now calls this route. One bug found in the first probe run was eager evaluation of `then_some` causing unsigned subtraction underflow; it now uses lazy evaluation.

This does not handle formulas with no small strong Horn backdoor, so it is not a general polynomial-time SAT algorithm and gives no P=NP proof. Next work would need to extend the tractable residual class while keeping a polynomially bounded search over its core.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
