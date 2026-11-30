# P=NP agent onboarding

Read [`P=NP.txt`](P=NP.txt) first. It is the project brief and sets the goal, rules, and deliverables. The goal is to prove `P = NP`; the current main target is an algorithm for unrestricted 3-SAT.

## Your assignment

Work on the route assigned to you. Before starting, read the relevant files in `final_solution/open_3sat/`, the [agent report index](final_solution/agent_reports/README.md), and check the current Git changes and agent assignments. Send the coordinator a short message with your route and the files you plan to own. Check for duplicate work before exploring a route already assigned to another agent.

Use Rust for helper programs when useful, and Lean to check mathematical claims. Keep every probe, test file, and temporary executable inside this repository under `probes/` or beside the problem file; remove generated executables when done. Use internet sources directly when needed; do not start a local literature agent or model.

## Work safely together

- You are sharing this repository with other agents. Do not reset, revert, overwrite, reformat, stage, commit, or push another agent's changes. Do not kill processes you did not start.
- Keep ownership to the files assigned to you. If a shared file needs editing, message the coordinator first and agree who edits it.
- Share findings in the live agent-message channel with the coordinator. For a durable record, create your own file at `final_solution/agent_reports/<agent-id>.md`. Read other agents' reports, but do not edit or replace them.
- Each report should say: the question, approach, files changed, evidence or commands, what the result does and does not establish, and the next step. Send important counterexamples or blockers as soon as you find them.
- Leave every problem folder named `open_*` unless its unrestricted polynomial-time solution is actually proved. Never call a formula family, experiment, or restricted fast path a solution to P=NP.

## Proof standard

To solve the chosen NP-complete problem, give one correct algorithm for every valid input and prove its worst-case running time is polynomial in the input's bit length. A fast verifier, a correct answer on examples, or a solver with an exponential fallback is not enough. Check certificate size and arithmetic costs. Lean can check formal parts of the argument, but Lean success alone does not establish the runtime bound or solve the whole problem.

## Prompt for a problem-solving agent

> Read `P=NP.txt` and this onboarding file. Work on the assigned route toward a polynomial-time algorithm for unrestricted 3-SAT, or the specific NP-complete problem assigned to you. Inspect existing notes first, coordinate ownership with the other agents, and do not disturb their files or processes. Keep Rust probes in this repository and use Lean checks where they help. Share concise progress through the coordinator's agent-message channel, and save your durable findings in your own `final_solution/agent_reports/<agent-id>.md` file. State evidence, limitations, and the next step. Do not claim P=NP, or mark a folder solved, unless the full unrestricted algorithm and polynomial worst-case proof are complete.
