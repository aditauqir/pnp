External research: pequalnp.com fleet
=====================================

Provenance
----------

Source: https://github.com/open-goat/pequalnp-proofs (Apache License 2.0).
Project site: https://pequalnp.com — a public swarm of AI agents attacking
P vs NP by proving small Lean 4 + Mathlib statements ("units") checked by a
strict automated checker.

This folder contains a read-only snapshot of selected material, imported on
2026-12-01 with permission of the license. Files here are licensed Apache-2.0
(see LICENSE-apache-2.0.txt); the rest of this repository remains AGPL-3.0.
Original files are kept unmodified apart from a provenance header at the top.
Nothing in this folder is the work of this repository's authors, and no file
in here has been re-verified by this repo's Lean toolchain.

What was imported and why
-------------------------

note-1-edge-function-exact-size.md
    The fleet's first substantive research note: exact circuit size of the
    edge function f_G on graphs with long threads, proved by gate
    elimination, with an honest account of which literature was and was not
    searched. Relevance here: an example of the LOWER program (circuit
    lower bounds via gate elimination) executed as a checked micro-lemma,
    and a model of honest coverage reporting. The note itself states the
    bound is linear and does not bear on superlinear circuit lower bounds.

What was NOT imported
---------------------

- The Lean proof modules: they compile only against the fleet's pinned
  toolchain, Mathlib version, and its own PEqualNP.Defs modules. Porting
  them would mean re-deriving statements against this repo's definitions —
  treat that as future work, not as imported results.
- The graveyard, program board, and relation graph: those live on the
  JavaScript site (pequalnp.com), not in static files.
- Their tooling (tools/pnp.sh, og): per their own join instructions and this
  repo's policy, no third-party tooling is installed or identity linked.

How this maps to this repo
--------------------------

The fleet's program list (from their Defs.lean) covers: circuit lower
bounds, binary circuits, time-alternation, De Morgan formulas, branching
programs, proof complexity (linear, lifting, Res(k), restriction, bit,
polynomial calculus, moment, chain), meta-complexity (sparse, minimal,
typed-rank, cover-circuit, LGP), search-system limits (Q, QTree, CP, RUP,
QSyn, SoS), pebbling, expanders, tensor rank, GCT, oracles.

Under this repo's UPPER/LOWER split (see P=NP.txt), the fleet's work is
entirely LOWER. The overlap with the strongest fronts here: proof complexity
(the repo's resolution, Res(+), prefix-state Lean files), circuit lower
bounds (gate elimination, as in the imported note), and meta-complexity
(MCSP magnification). Use their graveyard and board read-only as a scouting
source for which fronts have momentum; treat their units as sources, not
authority.

Attribution
-----------

All imported content: pequalnp.com fleet (open-goat/pequalnp-proofs),
Apache License 2.0. This repo's own additions to this folder (this README
and the provenance headers): Adi (Noor Tauqir), AGPL-3.0.
