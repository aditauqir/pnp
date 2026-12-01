<!-- SPDX-License-Identifier: AGPL-3.0-only | independent follow-up review -->

# Review: k-sheet charge lift probe

## Result

The new files extend the earlier two-sheet example to explicit 3- and 4-sheet covers and a Rust probe for `k = 2..9`. They test the same copied odd-charge Tseitin obstruction on K4. This is useful corroboration that the obstruction alternates with sheet parity instead of growing; it is not evidence for a SAT algorithm or against the RH theta-lift method.

For the tested construction, the general claim is correct: over GF(2), summing all vertex equations cancels each edge bit twice. In a connected graph, that condition is also sufficient: every even-charge vector is a sum of edge-boundary vectors, as seen by routing charge pairs along a spanning tree. Copying one odd base charge to each sheet gives total charge `k mod 2`. Thus even `k` lifts are satisfiable and odd `k` lifts are unsatisfiable. A charge left on one sheet stays odd for every `k`.

## Checks and limits

I compiled the Rust probe in the repository with `rustc --edition=2021 -O -D warnings` and ran it. For `k=2..9`, all reported covers were connected, every edge occurred twice, copied-charge SAT status matched even/odd `k`, single-sheet charge was UNSAT, and the prediction mismatch count was zero. The probe checks XOR systems by Gaussian elimination; it does not build or solve the 3-CNF. Its finite loop supports `k≤9` (`6k≤54` variables fit in the `u64` row), so raising the cap needs a wider bitset or an explicit guard. `connected` and `incidence_ok` are printed but not asserted.

The Lean file checks specific 3- and 4-sheet instances. The 3-sheet equations are UNSAT by exhaustive enumeration, and the file checks CNF/parity equivalence for all assignments. However, those two facts are separate theorems; there is no named `lift3_cnf_is_unsat` theorem combining them. More significantly, Lean 4.36.0 reports `RhLiftCharge.lift3_system_is_unsat._native.native_decide.ax_1_1` among that theorem's axioms. The exhaustive result therefore is not a kernel-only proof. The 4-sheet assignment 20570 satisfies both the parity system and its CNF with `decide`, and the printed axioms for that witness are only `propext`.

## Assessment

The k-sheet construction goes beyond the old k=2 counterexample as an experiment, but its useful conclusion is the simple charge-sum law above. The source comments state the formula for arbitrary `k`; the Lean file itself hard-codes only `k=3,4`, and the Rust file samples only `2..9`. The construction remains a graph cover, which is structurally different from the RH proof's automorphic theta lifts. The next stronger formal check would prove the GF(2) charge law for any finite connected graph, then derive both CNF cases from it without `native_decide`. That would strengthen the rejected analogy, not solve unrestricted 3-SAT.

## Scope correction: larger charge groups

The arbitrary-abelian-group and `Z_(2^s)` claims in the separate DeepSeek report do not follow for the non-oriented vertex equations used here. Over `Z_(2^s)`, each edge is added at both endpoints, so summing gives `2 * sum(edge values) = sum(charges)`, not cancellation. For these connected K4 covers, the signless incidence matrix has image exactly the charge vectors with even total (its integer cokernel is `Z/2`); since every cover retains the triangle on edges `(0,2),(0,3),(2,3)`, a copied unit charge is satisfiable for even `k`, regardless of `s`. For the existing two-sheet cover modulo 4, one satisfying edge-value vector is `(0,1,1,0,0,0,1,0,2,0,2,0)`, so the claimed `4 | k` threshold already fails at `k=2`. The threshold `2^s | k` applies to a different, oriented system where each edge enters its endpoints with opposite signs. That system has a total-charge-zero condition modulo `2^s`, but it is not the Boolean XOR/CNF family in these files.

The Rust probe prints `connected` and `incidence2`; it does not assert them or include them in `failures`. Also, `failures` is only printed: even a nonzero mismatch count does not make the process exit unsuccessfully. A broken cover could pass its exit status despite a false connectivity/incidence flag or a bad parity prediction. The current output has both flags true for every tested `k`, and the construction is manually consistent, but a regression version should assert all flags and return nonzero on any mismatch.
