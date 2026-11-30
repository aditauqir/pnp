// Copyright (C) 2026 Adi (Noor Tauqir).
// Small bridge to the Pi web-access MCP server. AGPL-3.0.

import path from "node:path";
import { pathToFileURL } from "node:url";

const [toolName, rawArguments] = process.argv.slice(2);
if (!toolName || !rawArguments) {
  throw new Error("usage: pi_mcp_call.mjs <tool> <json-arguments>");
}

const agentDir =
  process.env.PI_CODING_AGENT_DIR ?? "/Users/aditauqir/Code/pnp-check/pi-literature-agent";
const sdkClientDir =
  process.env.PNP_PI_MCP_SDK_DIR ??
  path.join(agentDir, "npm/node_modules/@modelcontextprotocol/sdk/dist/esm/client");
const webAccessCommand =
  process.env.PNP_PI_WEB_ACCESS_BIN ??
  path.join(agentDir, "npm/node_modules/.bin/pi-web-access-mcp");

const [{ Client }, { StdioClientTransport }] = await Promise.all([
  import(pathToFileURL(path.join(sdkClientDir, "index.js")).href),
  import(pathToFileURL(path.join(sdkClientDir, "stdio.js")).href),
]);

const transport = new StdioClientTransport({
  command: webAccessCommand,
  args: [],
  env: {
    PATH: process.env.PATH ?? "",
    HOME: process.env.HOME ?? "/Users/aditauqir",
    PI_CODING_AGENT_DIR: agentDir,
  },
  cwd: process.cwd(),
  stderr: "inherit",
});
const client = new Client({ name: "pnp-literature-agent", version: "1.0.0" }, { capabilities: {} });

try {
  await client.connect(transport);
  const available = await client.listTools();
  if (!available.tools.some((tool) => tool.name === toolName)) {
    throw new Error(`Pi web-access tool is unavailable: ${toolName}`);
  }
  const result = await client.callTool({ name: toolName, arguments: JSON.parse(rawArguments) });
  for (const item of result.content ?? []) {
    if (item.type === "text") process.stdout.write(item.text + "\n");
  }
  if (result.isError) process.exitCode = 1;
} finally {
  await client.close();
}
