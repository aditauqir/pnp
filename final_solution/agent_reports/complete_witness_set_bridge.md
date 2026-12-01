<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Complete candidate sets and SAT

## Status

This checks one precise version of the complete-witness-set idea in Nudge 4.
It proves a conditional statement: a polynomially generated, polynomially
checkable, complete candidate list decides SAT in polynomial time. Cook-Levin
then gives P = NP.

The Lean theorem checks the cost composition in an abstract bit-cost model.
It does not construct such a list for unrestricted 3-SAT. The only example
below is the known 2-SAT fragment, used as a control case.

## The proposed object

For an input formula F with encoded length L, let G(F) be a finite list of
candidate bit strings. Let V(F,w) be a deterministic checker. A candidate
may be a rank list, a compressed object, a proof trace, or an assignment.
The definition does not require it to be an assignment.

The exact correctness requirement is

~~~text
F is satisfiable  iff  there is a w in G(F) with V(F,w)=true.
~~~

This has two parts:

- Soundness: an accepted candidate cannot certify an unsatisfiable formula.
- Completeness: every satisfiable formula has at least one accepted candidate.

The list itself must be generated deterministically. It cannot be an
uncomputed set whose members are promised to exist.

## Required polynomial bounds

Let K(L) be the number of candidates and W(L) their total encoded size,
including separators. Let G(L) bound the time to generate and write the
list. Let V(s) bound one checker call on a combined input of s bits. The
requirements are

~~~text
K(L) = polynomial in L
W(L) = polynomial in L
G(L) = polynomial in L
V(L+W(L)) = polynomial in L
~~~

A deterministic algorithm runs the generator, scans every candidate, and
accepts exactly when one candidate passes. Its work is at most

~~~text
G(L) + W(L) + K(L) * V(L+W(L)).
~~~

Every term is polynomial, so this is a polynomial-time SAT decider. This
does not depend on whether a candidate is the assignment. If SAT is in P,
Cook-Levin reductions transfer the decider to every language in NP, giving
P = NP.

The cost bound must include writing the candidates, reading them back,
checking every candidate, and the binary sizes of formula IDs and counters.
A list of polynomially many objects is not polynomial-size if one object has
exponential bit length.

The separator bit in W is useful for a small technical reason: it makes the
number of entries at most W even when some candidate strings are empty. Each
individual candidate is also at most W bits. If a verifier takes at most
a*(L+|w|+1)^d steps, then one call takes at most
a*(L+W+1)^d steps. Checking K entries costs at most
K*a*(L+W+1)^d. These bounds remain polynomial after substituting polynomial
upper bounds for K and W. The Lean proof uses this same product bound.

The generator's work and its output size are separate obligations. A
program might compute a short list quickly, or emit a large list quickly
under a unit-cost model. The proof counts the bits written and read, so both
claims are required. The verifier must also halt on every generated
candidate; a promise that some candidate is easy to check is not enough.

## Lean statement

The formalization is in
[complexity_transfer.lean](../complexity_transfer.lean), under
CompleteWitnessBridge. The central structure is
PolynomialCompleteWitnessSet. It stores:

- a deterministic candidate generator;
- a checker for one candidate;
- an equivalence between SAT and existence of an accepted list entry;
- a polynomial generator cost;
- a polynomial bound on the total serialized candidate list;
- a polynomial bound on checking each entry.

The serialized-size function includes one delimiter bit per entry. Therefore
the number of entries and every individual candidate length are bounded by
the total size. The Lean proof sums checker costs over the whole list, uses
the polynomial bound on the list size, and composes polynomial bounds for
generation, list writing, and checking.

The resulting definition polynomialCompleteWitnessSet_decider constructs a
PolynomialDecider. The theorem npToP_of_completeWitnessSet then composes it
with the Cook-Levin reduction assumption already used in the file. This
formalizes the implication, not the existence of the candidate generator.

The cost model uses functions from input bitstrings to natural-number work
bounds. It does not model a Turing machine, a concrete parser, or the proof
of Cook-Levin. Lean reports only propext and Quot.sound for the two added
theorems; there is no axiom for SAT or for a candidate generator.

## Attempt on a nontrivial fragment: 2-SAT

A polynomial candidate scheme exists for 2-CNF. This is established
algorithmically, so it is a control case rather than a new SAT method.

Build the implication graph with two literal vertices per variable. A clause
(a OR b) adds the implications not-a -> b and not-b -> a. Compute the
strongly connected components (SCCs). If a variable and its negation lie
in one SCC, return an empty candidate list. Otherwise, topologically order
the SCC graph and return a rank for every literal. Literals in the same SCC
receive the same rank; different SCCs receive different ranks.

The candidate is the rank list, not an assignment. The verifier rebuilds
the implication graph and SCCs, then checks that the supplied ranks agree
with those components and increase along every edge between components. It
also checks that each variable and its negation have different ranks. From
the order, it derives the usual 2-SAT assignment and checks every original
clause.

If a candidate passes, the derived assignment satisfies every clause, so the
checker is sound. If the formula is satisfiable, the SCC theorem says no
variable is paired with its negation; the topological order used by the
standard 2-SAT algorithm produces ranks whose derived assignment satisfies
the formula. The candidate scheme is complete.

For n active variables and m clauses, the graph has 2n vertices and 2m
edges. SCC construction, topological sorting, and clause checking take
O(n+m) graph operations. With binary vertex IDs and ranks, the certificate
uses O(n log n) bits and the full bit cost remains polynomial in the formula
length. There is one candidate on SAT inputs and none on UNSAT inputs.

One concrete encoding stores a rank for each of the 2n literals. Each rank
uses ceil(log2(2n+1)) bits. The checker maps each literal to its SCC using
its own graph computation, then compares the supplied ranks against the
component edges. It derives a truth value from the order of each literal
and its negation and evaluates the clauses. The generated object is an
order certificate; it is not a stored truth vector.

The polynomial bound is in the formula's encoded length, not a numeric value
from the DIMACS header. Compact active variable IDs first. There are at most
2m literal occurrences for 2-CNF, so the graph and certificate size are
polynomial even if the header declares a much larger unused ID range. An
unused variable can be assigned false without changing satisfiability.

This certificate can be decoded into an assignment, so it is not a
compression miracle. The generator itself uses the known SCC decision
algorithm. The construction verifies that the Lean bridge accepts a
non-assignment certificate on a useful fragment; it does not produce a
candidate generator for width-three clauses.

## What remains for unrestricted SAT

For 3-CNF, no generator G(F) is supplied here. Replacing G(F) with all
assignments gives 2^n candidates and misses the polynomial bound. A DPLL
search tree has the same issue in the worst case. Describing a short list
is not enough: the algorithm must compute the list in polynomial time and
make it complete for every satisfiable formula.

The next proof obligation is now exact:

~~~text
construct G(F), V(F,w)
prove SAT(F) iff some generated candidate passes
prove polynomial bit-cost for generation, total size, and checking
~~~

A construction meeting those conditions would be the SAT decider itself.
The theorem makes the obligation precise, but it has not reduced its
difficulty. The unrestricted solver in the repository still has an
exponential fallback, so this report claims no progress to P = NP.

The implication is deterministic and worst-case: the list generator must
always halt within its polynomial bound, and all candidates must be checked
in that same bound. Average-case success, random isolation, or a verifier
that may fail on some satisfying formula does not meet this contract. A
separate randomized bridge would need an explicit derandomization before it
could prove P = NP.

## Files and verification

- Lean changes: [complexity_transfer.lean](../complexity_transfer.lean).
- This report: [complete_witness_set_bridge.md](complete_witness_set_bridge.md).
- The short SAT index links here from [open_3sat/README.md](../open_3sat/README.md).
- Check command: lean -DwarningAsError=true final_solution/complexity_transfer.lean.
- Result: passes; #print axioms reports propext and Quot.sound.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
