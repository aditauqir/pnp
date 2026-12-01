<!-- SPDX-License-Identifier: AGPL-3.0-only | Adi (Noor Tauqir) -->

# Basic clause LP on the filter promise

## Status

This checks one contractor idea for the local nonlinear filter. The idea is
to solve the usual linear relaxation of the CNF clauses. The relaxation
fails even when the filtered output has zero solutions.

This is one small model check. It does not rule out stronger LP or SDP
relaxations. It does not give a general lower bound, and it does not prove
either answer to P = NP.

## The contractor being checked

Give each Boolean variable a real value x_i in [0,1]. For every clause,
require the sum of its literal values to be at least 1. A positive literal
has value x_i; a negative literal has value 1 - x_i.

This is the direct clause LP. It has a polynomial number of variables and
constraints. If its feasible region is empty, the formula is unsatisfiable.
The candidate contractor would answer SAT when the region is nonempty.

For the exact arithmetic check below, multiply every coordinate and every
clause inequality by 2. Thus x_i = 1/2 is stored as the integer 1 with
denominator 2, and each clause needs a scaled literal sum of at least 2.

## Formula and filter output

Use three variables x_0, x_1, x_2. For each of the eight Boolean patterns b,
include the clause that is false exactly at b. The clause has three literals:
literal i is positive when b_i is false and negative when b_i is true.

Every assignment equals one of those eight patterns, so it falsifies its
matching clause. The conjunction is unsatisfiable.

Add a fourth active variable x_3 using the tautology x_3 OR NOT x_3. This
keeps the input at four active variables, past the filter's direct small-input
case, without changing satisfiability.

The filter chooses two distinct variables u and v from its first clause and
uses q_F(x) = x_u AND x_v. Its zero branch is q_F(x) = 0. As a logical
relation, that is the clause NOT x_u OR NOT x_v. The generator encodes the
row by a truth table over all four active variables, so it emits four
four-literal clauses, one for each forbidden pattern with x_u = x_v = 1.

For this input, use the filter parameters for n = 4. The solution-count
exponent guess is z = 1, the number of rows is 4, and the coordinate-fixing
choice is d = 0. Set every affine coefficient to zero and every row constant
to zero. All four rows then impose the same q_F(x) = 0 condition. This is a
valid output seed of the reported filter family. It remains unsatisfiable,
so it has zero solutions and satisfies the contractor's promise.

The terminology matters: z is a guess for log base 2 of the number of
solutions, as in CIKP, not a guess of the number of solutions. For a unique
solution, log base 2 of the count is zero, and z = 1 is the allowed nearby
guess.

## Fractional point

Set all four LP variables to 1/2.

Each of the eight three-literal clauses has scaled score 3: each of its
three literals contributes 1. Its LP inequality needs only 2.

The padding tautology has scaled score 2: the positive and negative literal
each contribute 1.

The simplified q_F = 0 clause has scaled score 2. In the actual output,
each truth-table clause has four literals and scaled score 4, so all four
emitted clauses also pass the LP inequality.

Every coordinate is between 0 and 1. Therefore the direct clause LP is
feasible on this filtered output, although the output has no Boolean model.

The Lean file checks the finite Boolean claims and the exact scaled integer
inequalities. It proves the base formula and every zero-branch output are
unsatisfiable. It checks all eight clause inequalities at the half point,
the padding tautology, the simplified filter clause, all possible
four-literal truth-table row clauses, and the coordinate bounds.

## What this rules out

The basic clause LP is not a correct contractor for every zero-or-one output
of this filter family. It returns a feasible point on an unsatisfiable
output, so LP feasibility alone cannot decide the promised output class.

The example is deliberately made from clauses already present in 3-SAT. The
nonlinear mask does not repair this relaxation: on the q = 0 branch it adds
only one ordinary two-literal clause, and the same fractional point survives.

This does not rule out adding stronger valid inequalities, using a hierarchy,
or using a different representation. Such a method needs a stated finite or
polynomial-size representation and a polynomial bit-cost separation
procedure. A relaxation that is exact only because its description already
encodes SAT would be the original problem in another form.

## Check

The Lean file is
local_lp_unique_contractor.lean. It uses only Std and finite computation.
Its checked results print only Lean's standard propext axiom for the finite
Boolean theorems; the scaled arithmetic clauses need no axioms.

To check outside the repository:

    lean +leanprover/lean4:v4.36.0 -DwarningAsError=true /tmp/pnp-lp-check/ClauseLp.lean

The current route stays open. This result only rejects the direct clause LP
as the contractor for the local nonlinear filter. A stronger, explicitly
specified contractor would need its own exactness and bit-cost proof.

Copyright (C) 2026 Adi (Noor Tauqir). Licensed under AGPL-3.0.
