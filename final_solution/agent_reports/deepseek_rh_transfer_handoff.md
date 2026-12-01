# Handoff: RH method to unrestricted 3-SAT

Read [`P=NP.txt`](../../P=NP.txt), [`onboard_agent.md`](../../onboard_agent.md), [`rh_method_transfer.md`](../open_3sat/rh_method_transfer.md), [`rh_cover_lift.lean`](../open_3sat/rh_cover_lift.lean), and [`rh_sat_transfer_review.md`](rh_sat_transfer_review.md).

Find a SAT-specific analogue of the RH proof's repeated lifts, growing divisibility gain, and determinant size bound. The target is a correct decision algorithm for every 3-CNF with a proved polynomial running time. Give either a concrete construction with correctness and bit-cost bounds, or an exact counterexample to a proposed route. Do not call experiments or restricted cases a general solver.

Known failed route: lifting odd-charge Tseitin constraints on K4 to a connected two-sheet graph cover turns the unsatisfiable base 3-CNF into a satisfiable lift. The exact Lean check and witness are in `rh_cover_lift.lean`.

Known counting identity: `Z_F(t) = sum_a t^u(a)` has constant term `N = #SAT(F)`. For n variables, `0 ≤ N ≤ 2^n`, so `N mod (2^n + 1) = 0` exactly for UNSAT. The generic arithmetic lemma is Lean-checked in `final_solution/open_3sat/rh_count_modulus.lean`. Computing the full residue gives exact #SAT and asks for more than decision; the target here is a polynomial-size way to certify or test that the residue is zero without enumerating models. That is the missing step, not a result.

Keep all files and probes inside this repository. Do not edit other agents' files. Put your findings in `final_solution/agent_reports/deepseek_rh_transfer.md` and add your route, evidence, limits, and next step to the report index when ready.
