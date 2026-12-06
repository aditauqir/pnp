# Adaption platform exploration (subagent report)

## What Adaption is

Adaption (Adaption Labs) is a hosted AI platform with three product surfaces: **Adaptive Data** (analyzes/augments training datasets), **AutoScientist** (automated model-training loop with data + recipe co-optimization), and **Inference Stacks** (hosted model serving via an OpenAI-Responses-compatible API). It also exposes a hosted MCP server and can act as an inference provider inside OpenCode. None of this is a theorem prover; it is data/model tooling around LLMs.

## The env file

`E:\Coding Sam\Research\pnp\.env` (81 bytes, untracked — `git ls-files .env` is empty) contains:

```
ADAPTION_KEY=pt_l…313c
# Adaption credits
```

- Key name: `ADAPTION_KEY` (note: **not** `ADAPTION_API_KEY`, which is what the SDK and the documented OpenCode provider config read).
- Value is `pt_live_…` prefixed; docs show exactly this prefix for live Adaption API keys. Verified live by a successful authenticated call.
- Masked as requested: first 4 / last 4 only. The full value never appears in this report.

## Authentication

- Base URL: `https://api.prod.adaptionlabs.ai/api/v1`
- Header on all REST calls: `Authorization: Bearer <key>` (verified working).
- SDK: `pip install adaption`; `Adaption(api_key=...)` or env var `ADAPTION_API_KEY` (SDK's expected name).
- MCP: `https://api.prod.adaptionlabs.ai/api/v1/mcp`, Streamable HTTP, OAuth 2.1/PKCE or the same Bearer key. Scopes `adaption-mcp:read` / `adaption-mcp:write`.
- Practical gotcha for this repo: the key is stored as `ADAPTION_KEY`, so an OpenCode provider using `env: ["ADAPTION_API_KEY"]` needs a mapping/rename first. No config was changed here.

## API surface found (docs + live reads)

- **Datasets**: `POST /datasets`, `GET /datasets/{id}`, `GET /datasets/{id}/status`, `.../download`, `.../adapt` (with `estimate: true` for a free credit quote), `.../augment`, `.../translate`, `.../localize`, `.../invent`, `.../evaluation`, `.../export-links`, `.../retrieval-index`, delete/publish/combine, upload-initiate/complete.
- **Responses**: `POST /api/v1/responses` (OpenAI-style; `model`, `input`, `instructions`, `max_output_tokens`, `tools`, `store`, `previous_response_id`), plus retrieve/delete/input-items. `usage` includes `input_tokens`, `output_tokens`, `cached_tokens`, `reasoning_tokens`, and **`cost` in USD**.
- **Chat**: `POST /api/v1/chat/completions`.
- **Models**: `GET /api/v1/models` (`?type=hosted` narrows to hosted models).
- **Stacks**: `GET/POST/PATCH/DELETE /api/v1/stacks`; stack calls use `model: "stack:<slug>"` (configured in the app, not by API).
- **Tools**: `GET /api/v1/tools` (hosted MCP connector catalog, incl. Adaption's own server).
- **AutoScientist**: `POST /api/v1/autoscientist`, `.../recommend-hyperparams` (no launch), `GET /{id}`, list, cancel, download, `GET /autoscientist/models`.
- **Inference features**: hosted tools `file_search` over adapted datasets, `web_search`, `code_execution` (network-blocked sandbox), remote MCP tools, connectors, optional stack memory.

## Credit / pricing model

- Published prices are **credits per 1M tokens**; observed `usage.cost` is USD and numerically matches credits 1:1 (e.g. 79 in + 23 out tokens on `gemma-4-26b-a4b-it` → $0.00001191 vs published 0.077/0.26 credits per 1M). So ~1 credit ≈ $1.
- Hosted model prices (input cached / output, credits per 1M): `deepseek-v4-flash` 0.045 (0.0015) / 0.14; `qwen3.8-27b` 0.039 (0.0039) / 1.25; `gemma-4-26b-a4b-it` 0.077 (0.043) / 0.26; `gemma-4-31b-it` 0.09 (0.05) / 0.34; `glm-5.3-flash` 0.15 (0.03) / 0.50; `qwen3.5-397b`/`qwen-SEA-LION-v5` 0.55 (0.23) / 3.50; `glm-5.2` 1.40 (0.26) / 4.40. Reasoning tokens are billed as output tokens.
- Credits don't expire; monthly credits stack on the balance (FAQ).
- No public balance endpoint was found: `GET /account/credits`, `/credits`, `/billing/credits` all return 404. Adaptive Data offers `estimate: true` quotes instead; AutoScientist has **no** estimate mode (`recommend-hyperparams` shows config only) — training can run up to 5 iterations / hours, so it is the expensive surface.

## Calls made and cost

All REST calls used the masked key via Bearer auth.

| # | Call | Cost (USD) | Result |
|---|------|-----------:|--------|
| 1 | `GET /models?type=hosted` | $0 | 200; 9 hosted models available to this key |
| 2 | `GET /tools` | $0 | 200; connector/MCP catalog, Adaption MCP listed |
| 3 | `GET /stacks` | $0 | 200; empty (no stacks exist) |
| 4 | `GET /datasets` | $0 | 200; account has unrelated pre-existing datasets (left untouched) |
| 5 | `GET /autoscientist/models` | $0 | 200; base training models listed |
| 6-8 | `GET /account/credits`, `/credits`, `/billing/credits` | $0 | 404 — no balance endpoint |
| 9 | `POST /responses`, `deepseek-v4-flash`, 180 in / 160 out, cap 160 | $0.0000293304 | `incomplete`: all 160 tokens were reasoning, no text |
| 10 | `POST /responses`, `deepseek-v4-flash`, 171 in / 700 out, cap 700 | $0.00010092324 | `incomplete`: all 700 tokens reasoning, no text |
| 11 | `POST /responses`, `gemma-4-26b-a4b-it`, 79 in / 23 out, cap 300 | $0.0000119085 | `completed`; output: "Success would imply that certain cryptographic primitives or complexity-theoretic hardness assumptions are vulnerable to subexponential-time attacks." |

Docs reads (webfetch) cost $0. **Total spent: $0.00014216214** (≈ $0.00014, ~0.0003% of the $50 cap). No training, dataset adaptation, augmentation, or generation was launched. Actual remaining account balance is not visible via API; remaining allowance under the $50 cap is ≈ $49.99986.

## Verdict for this repo

**Useful only as a cheap secondary model provider; not useful for the math itself.** Weighing the four candidate uses:

- **(a) OpenCode inference provider — mildly useful.** `/tools/opencode` documents Adaption as a Responses-compatible provider (`@opencode/ai/providers/openai-compatible/responses`, base URL above). It could give subagents a second-opinion reviewer for Lean statements/obligations. Caveat: the test answer was plausible but shallow/loose about magnification consequences, and an LLM cannot check Lean validity — Lean remains the only ground truth. Cost for this kind of review is negligible (~$0.001 for 10k in + 2k out on `gemma-4-26b-a4b-it`).
- **(b) MCP tools — not useful here.** Tools are dataset/AutoScientist operations (import, adapt, augment, train). They do not help with Lean proofs, MCSP probes, or the IEEE paper.
- **(c) Adaptive Data — not useful.** It optimizes training datasets; this repo has no training dataset and its value is in Lean code and small Rust probes, which are not a training corpus.
- **(d) AutoScientist — skip.** Training a small model on repo text would not prove a theorem, has no estimate mode, can run for hours over several GPU iterations, and risks consuming the whole budget for no formal result. The repo's honest status explicitly rejects fragment results as P=NP progress.

**Recommendation:** leave the key dormant. If a second opinion is ever wanted, add the documented OpenCode provider manually (map `ADAPTION_KEY` → `ADAPTION_API_KEY`), pick `gemma-4-26b-a4b-it` or `deepseek-v4-flash`, set a low `max_output_tokens`, and treat output strictly as advisory. Do not connect the MCP server or launch AutoScientist/Adaptive Data jobs for this project.

## Leftover state

- No scratch files created; no temp files to clean up.
- No datasets, stacks, MCP connections, or training runs created; existing account datasets were only listed, not modified.
- No OpenCode config, repo source files, or `.gitignore` were changed by this subagent.
- The three `responses` objects were created with `store: false`, so they are not retained server-side; they were billed as listed above.
