<!-- Copyright (C) 2026 Adi (Noor Tauqir) -->
<!-- Licensed under the GNU Affero General Public License, version 3. -->

# DPLL check

I compared the exact DPLL solver with the exhaustive Rust baseline on 2,000 generated 3-CNF formulas. The fixed-seed generator used 3 through 12 variables, four clauses per variable, and three distinct variables in each clause. The baseline stopped at its first satisfying assignment or after checking every assignment on an unsatisfiable formula.

| Count | Result |
| --- | ---: |
| Formulas | 2,000 |
| Satisfiable formulas | 1,741 |
| DPLL search nodes | 9,631 |
| DPLL branch decisions | 5,756 |
| Largest DPLL search tree | 16 nodes |
| Baseline assignments checked | 653,306 |

All answers matched between solvers. Every model from DPLL passed the baseline assignment verifier. The DPLL node count and baseline assignment count measure different work: each DPLL node scans clauses, while each baseline check evaluates an assignment. This is a small generated check, not a runtime proof or a broad benchmark.

A separate 2,000-formula arbitrary-CNF comparison used 1 to 10 variables and clause widths from zero to five, including repeated and opposite literals. DPLL again matched exhaustive search, including empty clauses and unit clauses.
