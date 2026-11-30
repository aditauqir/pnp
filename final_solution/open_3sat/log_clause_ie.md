# SAT inclusion-exclusion check

Status: this proves an exact counting identity for every finite CNF and a polynomial mask bound for a logarithmic-clause subcase. It does not solve unrestricted 3-SAT or P = NP.

## Lean result

[`log_clause_ie.lean`](log_clause_ie.lean) is standalone Lean 4 code. It models literals by `(Fin n, Bool)`, so variables are in range; `true` means positive and `false` means negated. A selected clause is a falsifying event when all its literals are false.

For a fixed assignment, `subsetContribution` gives each clause subset its inclusion-exclusion term: selecting a clause contributes a minus sign and zeroes the term if the assignment does not falsify that clause. `subsetSum` sums over every selector mask. Lean proves that the sum collapses to 1 exactly when no clause is falsified (`subsetSum_eq_iePoint`, `iePoint_eq_indicator`). It also proves the finite summation swap and the full identity:

`# satisfying assignments = sum over clause subsets (-1)^|S| * number of assignments falsifying every clause in S`.

The result applies to all clause widths and any finite list of candidate assignments. `allAssignments_satCount_eq_ieBySubsets` instantiates it with all `2^n` assignments. The helper theorems show this enumerator has no duplicates, contains every length-`n` Boolean vector, and has length `2^n`.

## Restricted polynomial case

Let `m` be the number of clauses, `k` the maximum clause width, and `c` a fixed constant. The Lean theorem `subset_masks_le_poly` proves that if

`n > 0` and `m <= c * (Nat.log2 n + 1)`,

then the number of clause masks is at most `(2*n)^c`. `subset_literal_budget_le_poly` bounds literal inspections across all masks by `k*m*(2*n)^c` when each clause has at most `k` literals. In a standard encoding where all `n` variables appear, the input length is at least `n`, so this bound is polynomial in input length. Lean proves these mask and literal-count bounds; it does not formalize the full machine-level algorithm or bit-cost analysis.

For each mask, compute its intersection count by making every selected literal false. At most `k*m` variable constraints are collected. A conflict gives count zero; otherwise, if `a` distinct variables are fixed, the intersection has `2^(n-a)` assignments. Sorting those constraints takes polynomial time, and the signed accumulator has at most `n+m+O(1)` bits. Thus this direct algorithm takes `2^m * poly(n,m,k)` bit operations, polynomial in input length under the displayed clause bound.

This is not a useful asymptotic subcase of fixed-width 3-SAT: if all `n` variables appear and clauses have width at most 3, then `n <= 3m`. For fixed `c`, also requiring `m <= c log_2 n` leaves only bounded `n`. The nontrivial family is general CNF with a logarithmic number of possibly wide clauses. It gives no polynomial algorithm for unrestricted 3-SAT.

## Attempt to extend it to general 3-SAT

The identity itself extends without restriction. Its cost does not. With `m = Θ(n)` clauses, the direct clause-mask route has `2^m = 2^Θ(n)` terms. Enumerating assignments instead has `2^n` terms. The logarithmic-clause theorem covers neither case.

One possible compression is to group selected clause subsets by their combined falsifying constraints. A consistent subset induces a partial assignment `p` in `{*,0,1}^n`; writing

`c_p = sum of (-1)^|S| over subsets S inducing p`,

the count is `sum_p c_p * 2^(n - number_of_fixed_variables(p))`. The direct state space has as many as `3^n` partial assignments. The unsolved condition is to compute this weighted sum for every 3-CNF in polynomial time without enumerating `2^m` subsets or `3^n` states, with a proof that the compression preserves every coefficient. No such compression is established here, so SAT stays open.

## Check

Run from the repository root:

```sh
lean final_solution/open_3sat/log_clause_ie.lean
```

Lean 4.36 completed with no errors. `#print axioms` reports only `propext` and `Quot.sound` for the general count identity and polynomial mask-budget theorems. The proof uses no `sorry` and imports no Mathlib.

## Source connection

This is an SAT specialization of the subset Möbius inversion in OpenAI's paper, Lemma `boolean-differences` (paper source lines 1933–1962): [paper source](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex#L1933-L1962). The paper's full method uses that identity as one part of a subexponential algorithm; the identity alone does not remove the exponential subset or assignment count.
