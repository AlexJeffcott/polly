import { describe, expect, test } from "bun:test";
import { resolve } from "node:path";

const LIB = resolve(import.meta.dir, "../../src/shared/lib");

describe("resource entry bundle", () => {
  test("carries no storage or sync adapter code", async () => {
    const result = await Bun.build({
      entrypoints: [resolve(LIB, "state.ts"), resolve(LIB, "resource.ts")],
      target: "browser",
      format: "esm",
      splitting: false,
      minify: false,
      external: ["@preact/signals"],
    });
    expect(result.success).toBe(true);
    const resource = result.outputs.find((output) => output.path.endsWith("resource.js"));
    expect(resource).toBeDefined();
    const text = await resource?.text();
    for (const forbidden of ["chrome.storage", "indexedDB", "BroadcastChannel"]) {
      expect(text).not.toContain(forbidden);
    }
  });
});
