<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Local marginal LP on an odd cycle

## Status

This tests a stronger LP contractor than the direct clause LP. It gives each
constraint a probability distribution on its local assignments, then makes
overlapping constraints agree on the shared variables.

The relaxation is feasible on an unsatisfiable formula. Lean checks the
finite example and a global cycle inequality that cuts off its fractional
point. This rejects this local relaxation; it does not prove P = NP or
P != NP.

## The LP model

For each constraint on variables i and j, use four nonnegative values

    mu_ij(0,0), mu_ij(0,1), mu_ij(1,0), mu_ij(1,1).

Their sum is 1. A value is zero if that pair assignment violates the
constraint. For every variable shared by two constraints, its one-variable
marginal must agree in both distributions.

This model is a linear program with a constant number of values per binary
constraint. Every satisfying Boolean assignment gives a feasible LP point by
putting all mass on its local restrictions. The reverse direction need not
hold when the constraint graph has cycles.

For exact arithmetic in Lean, multiply every probability by 2. The allowed
assignments on each edge each get mass 1, so the total edge mass is 2.

## Formula

Take three Boolean variables x0, x1, x2. Require every pair around a triangle
to differ:

    x0 != x1
    x1 != x2
    x2 != x0

Each relation has the 2-CNF encoding

    (x_i OR x_j) AND (NOT x_i OR NOT x_j).

These are valid SAT clauses of width at most three. The formula is
unsatisfiable: following the three required flips returns to x0 with the
opposite value.

## A feasible local point

For each edge, put half the probability on 01 and half on 10:

    mu_e(0,1) = 1/2
    mu_e(1,0) = 1/2
    mu_e(0,0) = mu_e(1,1) = 0.

Both endpoints then have probability 1/2 of being true and 1/2 of being
false. Therefore the three edge distributions agree at every shared
variable. Each local distribution uses only assignments that satisfy its
edge constraint.

This is a feasible point of the local-marginal LP, although the full formula
has no satisfying assignment. A contractor that declares SAT whenever this
LP is feasible gives a false SAT answer on this input.

## The missing global cut

Let d_ij be 1 when the endpoints of an edge differ and 0 otherwise. On any
assignment to the triangle, the number of differing edges is either 0 or 2.
In particular,

    d_01 + d_12 + d_20 <= 2.

This inequality remains true after averaging over any distribution on full
assignments. But the local point puts probability 1 of disagreement on each
edge, so the left side is 3. The inequality cuts it off.

Lean checks the exact integer-scaled version. Each edge distribution has
total mass 2 and disagreement mass 2. The scaled global cut therefore says
that the sum of the three disagreement masses is at most 4, while the local
point gives 6.

## What this tells us

The clause LP failed because it used only one-variable values. This stronger
LP stores a joint distribution for every constraint and keeps all one-variable
marginals consistent. Even that misses a correlation that travels around a
cycle.

A cut for this triangle fixes this one example. For formulas made only of
parity constraints, Gaussian elimination already detects odd cycles and
inconsistent systems; the repo's XOR prepass does that job. No polynomial
family of global cuts is known here for arbitrary mixed 3-CNF, and this check
does not rule one out.

The remaining algorithmic target is a polynomial-size set of constraints
with a polynomial-time separation procedure that forces local distributions
to come from a global satisfying assignment on every 3-CNF. Claiming such a
set without giving the separator would only hide SAT in the LP description.

## Lean check

The file is local_marginal_odd_cycle.lean. It checks that the global formula
has no model; both assignments in every local support satisfy the pair
constraint; every endpoint marginal is one half; and the triangle inequality
holds for every global assignment but fails for the local point.

The finite Boolean results use Lean's standard propext axiom. The edge
support identity itself uses no axioms. The check runs outside the repo with:

    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true /tmp/pnp-lp-check/LocalMarginal.lean

This result only rejects the stated local-marginal contractor. The general
3-SAT goal and the folder both stay open.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
