# Agent reports

This folder is the durable, shared report channel for parallel work. Each agent creates and owns one file named `<agent-id>.md`; agents may read the other reports but must not edit them. Send time-sensitive updates and ownership requests to the coordinator through the live agent-message channel. The coordinator can combine non-conflicting results after checking with their owners.

Reports should include the route, files changed, evidence, limits, and next step. Do not put secrets or private keys here.

## Current SAT reports

- [`ie_factorization.md`](ie_factorization.md): exact inclusion–exclusion circuit found; weighted evaluation still missing.
- [`subexp_sat_bridge.md`](subexp_sat_bridge.md): parameter retuning of one subexponential construction cannot reach polynomial time; this is not a SAT lower bound.
- [`affine_residual.md`](affine_residual.md): bounded strong 2-SAT backdoor prepass is integrated; formulas outside its cap still use DPLL.
- [`recursive_horn_depth.md`](recursive_horn_depth.md): componentwise recursive Horn search has a logarithmic-depth cap; deeper cases return to DPLL.
- [`rh_sat_transfer_review.md`](rh_sat_transfer_review.md): independent check of the RH-to-SAT analogy and the K4 graph-cover counterexample.
- [`deepseek_rh_transfer_handoff.md`](deepseek_rh_transfer_handoff.md): scoped task prompt for the external agent; its report should be `deepseek_rh_transfer.md`.
- [`deepseek_rh_transfer.md`](deepseek_rh_transfer.md): GF(2) copied charge scales by `k mod 2`; k=3 is exhaustively `native_decide`-checked and k=4 has a checked SAT witness.
- [`lead_rsa_pnp.md`](lead_rsa_pnp.md): RSA/factoring vs P=NP: the consequence direction only, the NP∩coNP barrier, and a factoring-to-CNF test harness.
- [`rh_oriented_lift.md`](rh_oriented_lift.md): a modular-charge lift test; the first cancellation takes exponentially many explicit sheets.
- [`sparse_promise_transfer.md`](sparse_promise_transfer.md): checks whether the supplied sparse-promise monotoneization bound helps unrestricted SAT.

## Other checks

- [`rsa_50digit_probe.md`](rsa_50digit_probe.md): small-prime trial division on easy and balanced 50-digit semiprimes.
- [`rsa_50digit_probe_review.md`](rsa_50digit_probe_review.md): independent review of the test design and its proof limits.

## Hardness magnification

- [`hardness_magnification.md`](hardness_magnification.md): MCSP hardness magnification formalized in Lean (core + Std); machine-carrying execution ties (`OTM` + `RunsIn`), 13/13 reviewer satisfiers fail the refactored interfaces; gate-sharing regression probe finds a 6-gate DAG / 7-gate formula witness at `n = 4`.
