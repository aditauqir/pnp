<!-- SPDX-License-Identifier: AGPL-3.0-only -->

# Res(⊕) bit-pigeonhole lower-bound audit

**Scope: proof-size lower bound for one succinctly described formula family. This is not a SAT algorithm or a P = NP result.**

## Primary result and exact formula

The primary source is Kamil Braun, [*An exponential lower bound for the bit pigeonhole principle in resolution over parities*](https://arxiv.org/abs/2609.23015), v2, 3 November 2026. Let `ℓ ≥ 32`, let `n=2^ℓ` be the number of holes, and give `n+1` pigeons `ℓ` Boolean bits each. For every pigeon pair `i<i′` and every hole address `z∈{0,1}^ℓ`, include the clause

```text
∨_(t=1..ℓ) (b[i,t] ≠ z[t])  ∨  ∨_(t=1..ℓ) (b[i′,t] ≠ z[t]).
```

It says that the two pigeons cannot both have address `z`. The formula has `(n+1)ℓ` variables, `n·binom(n+1,2)` clauses, and clause width `2ℓ`. It is unsatisfiable by the pigeonhole principle. Its literal count, which is the paper's formula-size measure, is `Θ(n³ log n)`.

Theorem 1.1 proves that every DAG-like `Res(⊕)` refutation has more than `exp(n/(32768ℓ²))` lines, also stated with base 2, for every `ℓ≥32`. This is `2^{Ω(n/log² n)}` and superpolynomial in the formula length. There is no restriction on proof depth or reuse of earlier lines. `Res(⊕)` lines are disjunctions of affine equations over `F₂`; the paper covers both its displayed complementary-parity resolution/semantic-weakening rules and a convention allowing any sound inference from at most two earlier lines.

## Does this cover ordinary 3-CNF?

No. At the theorem’s threshold, the input clauses have width at least 64, not width at most 3. The main theorem is for this bit-PHP encoding. The paper’s generic criterion (Theorem 9.1) is stated for more general clause systems, but it also requires a sufficiently large low-degree polynomial subspace separated from low-degree consequences. The paper says the bit-PHP separation theorem is the application-specific ingredient and that no other formula with a useful-density separated space is known. It gives no blanket lower bound for ordinary 3-CNF.

Replacing each wide clause by a 3-CNF gadget with auxiliary variables creates a different formula. This theorem supplies no simulation showing that a short `Res(⊕)` refutation of that gadget formula would give a short refutation of the original bit-PHP clauses. Such a transfer would need its own proof; it cannot be inferred from equisatisfiability alone.

## Lean verification map

The paper pins its formal sources to [`kbr-/math-research`](https://github.com/kbr-/math-research) commit [`8904bf09a5376f48a00d1c25d079bf0c6441502a`](https://github.com/kbr-/math-research/tree/8904bf09a5376f48a00d1c25d079bf0c6441502a), using Lean `4.34.0-rc2`. Appendix C maps Theorem 1.1 to `formalization/claims/BitPHPExponential.lean`, declarations `MathResearch.bitPHP_exponential` and `bitPHP_exponential_base_two`. The aggregate is `claims/BitPHPPreprintRevision1.lean`; it imports the exponential theorem, superpolynomial corollary, generic criterion, density bound, and short-proof control. The initial formula is encoded by `usualBitPHPInitials` in `BitPHPClauseTransfer.lean`, built from `usualCNFClause` in `BitPHPInitialBridge.lean`; the Lean clause is a finite set of `2ℓ` affine literals, matching the paper’s width.

The paper’s full verification commands are in Appendix C: fetch the pinned Mathlib cache, run `python3 verify.py --target claims/BitPHPPreprintRevision1.lean`, then run `lake env leanchecker --fresh claims.BitPHPPreprintRevision1`. It reports transitive axioms only `propext`, `Classical.choice`, and `Quot.sound`, and describes a fresh-kernel replay.

I cloned the pinned commit outside this repository at `/Users/aditauqir/Code/pnp-check/bit-php-lean-audit`. Lean `4.34.0-rc2` installed and reported its expected version. The documented verification did not complete locally: Lake commands, including `lake env lean --version` and `lake --wfail build claims.BitPHPPreprintRevision1`, exited with status 133; the verification script reported `FAIL: Command failed`. So the repository’s stated verification map and result are identified, but I did not independently reproduce the Lean build or fresh replay here.

## What this implies for SAT

This is a lower bound on proof length in a specified proof system for an explicit unsatisfiable family. It is not a lower bound on the time needed by every SAT solver. A solver may return `UNSAT` without outputting a `Res(⊕)` proof, and no implication from arbitrary polynomial-time SAT decision to polynomial-size `Res(⊕)` refutations is established here. The theorem neither proves nor disproves `P=NP`.

The paper itself notes that its formalization verifies the statements under the encoded definitions; external review of those definitions and the literature claims is separate. It also does not claim a bound for unary PHP, Frege, or ordinary 3-CNF. The result may guide proof-system-specific experiments, but it does not give a polynomial algorithm for our SAT folder.
