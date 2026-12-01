<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# K4 local marginals

## Status

This tests a local LP stronger than the clause LP and the odd-cycle edge LP.
It stores a joint distribution on each three-variable constraint, not only
a number for each variable or pair.

The relaxation still has a feasible point for an unsatisfiable 3-CNF. Lean
checks the formula, its parity encoding, and the local distributions. This
rejects this specified relaxation only.

## Formula

Use six Boolean variables, one for each edge of K4. At each of the four
vertices, require the XOR of its three incident edge variables to equal a
charge. Give one vertex charge 1 and the other three charge 0.

Each edge occurs at exactly two vertices. XOR all four equations. Every
variable cancels, while the charges sum to 1. The result is 0 = 1, so the
system has no assignment.

Encode each three-variable parity equation as four 3-literal clauses, one
for each local pattern with the wrong parity. The CNF has 16 clauses. The
Lean file checks that this CNF agrees with the four parity equations on all
64 assignments and has no model. The same K4 parity instance appears in
rh_cover_lift.lean.

## Local distributions

For each vertex constraint, put probability 1/4 on each of its four
satisfying triples and zero on the four triples with the wrong parity.

These are valid local distributions: every triple in a factor satisfies all
four clauses for that factor. Each incident edge is 0 in two of the four
triples and 1 in the other two, so its marginal is uniform.

For every pair of positions inside a factor, each of the four pair patterns
appears exactly once. Thus each factor has uniform pair marginals too.
Different factors share one edge variable, and they agree on its uniform
one-variable marginal. This gives a feasible point for the local-factor LP.

The relaxation uses only four factors with eight assignment values each.
It is polynomial size. Yet no global assignment satisfies all four factors.

## What the point exposes

The triangle example failed because one-variable marginals hid a cycle
conflict. Here even the full distribution on each clause scope is available,
and every one- and two-variable marginal is uniform and consistent.

The missing fact is global: the four local parity choices cannot all come
from the same six edge values. The Lean proof checks that any global
assignment violates at least one equation. A solver that checks only local
factor distributions accepts this unsatisfiable instance.

The local marginals can be completed to the first- and second-order
marginals of six independent uniform bits. Thus generic consistency
constraints for the Boolean cube at these orders accept the point. A
formula-specific global cut could still reject it; the claim here is only
that pairwise marginal consistency does not expose the contradiction.

## The cut that fixes this example

The parity equations provide a direct global cut: XOR all four right sides
and count every edge twice. The result is the contradiction 0 = 1. Gaussian
elimination finds this cut, and the repository's XOR prepass already handles
this parity-only case.

For arbitrary 3-CNF, most formulas do not arrive as parity systems. The
open target would be a polynomial-size set of global constraints, with a
polynomial-time separator, that extends the local distributions and is
exact for every 3-CNF. This check gives no such separator and no P = NP
proof.

## Lean check

The file is k4_local_marginal.lean. It verifies:

- all six variables occur at two vertices and the total charge is odd;
- the four parity factors produce the stated 3-CNF;
- the CNF has no model;
- each local support contains four satisfying assignments;
- every local variable marginal is one half;
- every pair marginal inside a factor is uniform.

The finite Boolean results use Lean's standard propext axiom. The check runs
outside the repo with:

    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true /tmp/pnp-lp-check/K4Local.lean

The folder stays open. This is a failed contractor test, not a result about
all convex relaxations or all polynomial-time algorithms.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
