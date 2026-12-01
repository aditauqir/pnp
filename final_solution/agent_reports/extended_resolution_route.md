<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Extended resolution: short proof versus fast search

## Checkable result

I checked the gap between having short refutations and finding them. The external Lean file `/Users/aditauqir/Code/pnp-er-probe/extended_resolution_scope.lean` proves two abstract lemmas:

- If every unsatisfiable formula has a proof below a stated bound, then UNSAT is exactly the set of formulas with a verified short proof.
- If a function finds a verified refutation for every unsatisfiable formula, checking its output decides UNSAT.

The Lean 4.36 check succeeds. Lean reports that neither theorem depends on axioms. The first statement is an NP-style certificate fact. It does not say the proof can be found quickly. If the verifier and a proof finder both run in polynomial time, the second statement gives a polynomial UNSAT decider, and therefore a polynomial SAT decider by negation.

## What extension variables buy

Extended resolution can use new variables as names for formulas and derive short refutations that ordinary resolution cannot. Cook gave polynomial-size extended-resolution refutations for the pigeonhole principle, while resolution needs exponential-size proofs for that family. A later DRAT construction gives an `O(n³)` proof, but it uses RAT steps; its authors leave an `O(n³)` extended-resolution proof as an open question. [Cook and Reckhow (1979)](https://www.cs.utoronto.ca/~sacook/homepage/cook_reckhow.pdf) · [Grosof, Zhang, and Heule (2022)](https://arxiv.org/abs/2207.11284)

This is a useful speedup on one hard family, not a SAT algorithm. Cook–Reckhow show that a polynomially bounded propositional proof system for all tautologies is equivalent to `NP = coNP`. That condition gives polynomial-size certificates, but it does not give a polynomial-time procedure for finding them. `P = NP` would follow from a uniform polynomial-time refutation finder for every unsatisfiable 3-CNF, or from a different polynomial-time decision method.

## Lean reproduction

The file is outside the repository so the check leaves no generated artifacts in the project:

```sh
lean /Users/aditauqir/Code/pnp-er-probe/extended_resolution_scope.lean
```

Output:

```text
'ExtendedResolutionScope.bounded_refutations_are_short_certificates' does not depend on any axioms
'ExtendedResolutionScope.proof_finder_gives_decider' does not depend on any axioms
```

This closes no complexity gap. It keeps the extension-variable route pointed at the real target: an explicit, uniform proof-finding algorithm with a polynomial bound for every UNSAT 3-CNF. The PHP proof alone does not supply that algorithm.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
