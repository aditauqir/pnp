# Agent reports

This folder is the durable, shared report channel for parallel work. Each agent creates and owns one file named `<agent-id>.md`; agents may read the other reports but must not edit them. Send time-sensitive updates and ownership requests to the coordinator through the live agent-message channel. The coordinator can combine non-conflicting results after checking with their owners.

Reports should include the route, files changed, evidence, limits, and next step. Do not put secrets or private keys here.
