# Agent reports

This folder is the durable, shared report channel for parallel work. Each agent creates and owns one file named `<agent-id>.md`; agents may read the other reports but must not edit them. Send time-sensitive updates and ownership requests to the coordinator through the live agent-message channel. The coordinator can combine non-conflicting results after checking with their owners.

Reports should include the route, files changed, evidence, limits, and next step. Do not put secrets or private keys here.

## Current SAT reports

- [`ie_factorization.md`](ie_factorization.md): exact inclusion–exclusion circuit found; weighted evaluation still missing.
- [`subexp_sat_bridge.md`](subexp_sat_bridge.md): parameter retuning of one subexponential construction cannot reach polynomial time; this is not a SAT lower bound.
- [`affine_residual.md`](affine_residual.md): known 2-SAT backdoor method handles a high-treewidth affine residual; solver integration is in progress.
- [`rh_sat_transfer_review.md`](rh_sat_transfer_review.md): independent check of the RH-to-SAT analogy and the K4 graph-cover counterexample.
- [`deepseek_rh_transfer_handoff.md`](deepseek_rh_transfer_handoff.md): scoped task prompt for the external agent; its report should be `deepseek_rh_transfer.md`.
