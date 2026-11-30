# Renamable-Horn prepass

**Status: OPEN.** Some 3-CNF formulas become Horn after flipping selected variable signs. The prepass tests this case component by component. It turns the sign choices into 2-SAT, flips the formula, then uses Horn forward chaining. Other inputs return to DPLL.

The Lean file checks that sign flips preserve satisfiability and that each pair constraint rules out two positive literals in a renamed clause. It does not prove the Rust 2-SAT detector or the full solver. SAT models are checked against the original clauses before returning.

An external Rust probe compared the route with exhaustive search on 300 randomly flipped Horn formulas and 500 arbitrary six-variable formulas. No false SAT or UNSAT result appeared; 36 of the arbitrary formulas were decided by this route. A 63-variable mixed-sign example also passed through the integrated solver without DPLL decisions. These are finite checks only. The fallback still has exponential worst-case time.

Run the formal check with `lean final_solution/open_3sat/renamable_horn.lean`.
