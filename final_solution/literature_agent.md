# Local literature agent

The local Pi agent searches current pages with the Ternary Bonsai GGUF. Queries from several problem agents can wait in one queue; `run` handles one query per session to stay within the local model's output limit. Search reports keep source links and mark new algorithm results as claims for review. Fetch and proof checks are a separate follow-up after a promising result is found.

## Use

Compile outside this repo:

```sh
rustc --edition=2024 -O final_solution/literature_agent.rs -o /tmp/pnp-literature-agent
```

Queue searches from any solver:

```sh
/tmp/pnp-literature-agent enqueue "recent SAT algorithms with claimed polynomial worst-case time"
/tmp/pnp-literature-agent enqueue "new exact binary knapsack algorithms 2026"
/tmp/pnp-literature-agent pending
/tmp/pnp-literature-agent run
```

The report is saved under `/Users/aditauqir/Code/pnp-check/literature-queue/results/`. Each request moves to `done/` only after Pi returns a report. `run` starts the local model server if it is not already running. One process holds a queue lock at a time.

## Local setup

The Pi configuration is isolated at `/Users/aditauqir/Code/pnp-check/pi-literature-agent`. It uses Pi 1.7.0, `pi-web-access` 0.48.0, the `local-ternary` provider, and only the `web_search` tool. The model file and PrismML llama.cpp binaries stay outside Git. The server binds to `127.0.0.1:8088` with an 8,192-token context.

Set `PNP_LITERATURE_QUEUE`, `PNP_PI_AGENT_DIR`, `PNP_LITERATURE_REPO`, `PNP_LITERATURE_MODEL`, or `PNP_LLAMA_SERVER` to change the local paths. Search results are leads; check a claimed algorithm against its primary paper and proof before using it.

Copyright (C) 2026 Adi (Noor Tauqir). AGPL-3.0.
