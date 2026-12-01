# Local literature agent

The Rust queue runner uses Pi's `pi-web-access` MCP tools for the actual search or page fetch, then asks the Ternary Bonsai GGUF to summarize the returned text. A query with a URL uses `fetch_content`; other queries use one `web_search` result. The raw Pi result is saved beside the model summary, which stays unverified until checked against the source.

## Use

Compile outside this repo:

```sh
rustc --edition=2024 -O final_solution/literature_agent.rs -o probes/legacy/pnp-literature-agent
```

Queue searches from any solver:

```sh
probes/legacy/pnp-literature-agent enqueue "recent SAT algorithms with claimed polynomial worst-case time"
probes/legacy/pnp-literature-agent enqueue "new exact binary knapsack algorithms 2026"
probes/legacy/pnp-literature-agent pending
probes/legacy/pnp-literature-agent run
```

For a persistent queue watcher, run `probes/legacy/pnp-literature-agent watch`; it checks for new work every 15 seconds and retries failed requests after 30 seconds. Stop it with Ctrl-C. PDF URLs use Pi search because direct PDF extraction can fail. Keep the raw Pi result as evidence; the local model summary is still unverified.

The report is saved under `probes/pnp-check/literature-queue/results/`. A request moves to `done/` only after Pi returns linked source text and a nonempty summary. Missing sources or tool errors leave it pending. `run` starts the local model server if it is not already running. One process holds a queue lock at a time.

## Local setup

The Pi configuration is isolated at `probes/pnp-check/pi-literature-agent`. It uses Pi 1.7.0, `pi-web-access` 0.48.0, the `local-ternary` provider, and the `web_search` and `fetch_content` tools through `pi_mcp_call.mjs`. Node.js 22.19 or later is required by the MCP client. The model file and PrismML llama.cpp binaries stay outside Git. The server binds to `127.0.0.1:8088` with an 8,192-token context and reasoning disabled for short summaries.

Set `PNP_LITERATURE_QUEUE`, `PNP_PI_AGENT_DIR`, `PNP_LITERATURE_REPO`, `PNP_LITERATURE_MODEL`, or `PNP_LLAMA_SERVER` to change the local paths. Search results are leads; check a claimed algorithm against its primary paper and proof before using it.

Copyright (C) 2026 Adi (Noor Tauqir). AGPL-3.0.
