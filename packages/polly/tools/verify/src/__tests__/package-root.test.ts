import { afterAll, describe, expect, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

import { findPollyRoot, verifyAssetCandidates } from "../package-root";

const installed = mkdtempSync(join(tmpdir(), "polly-package-root-"));
const packageDir = join(installed, "node_modules", "@fairfox", "polly");
const bundleDir = join(packageDir, "dist", "tools", "verify", "src");
const bundledSpec = join(
  packageDir,
  "dist",
  "tools",
  "verify",
  "specs",
  "tla",
  "MessageRouter.tla"
);
mkdirSync(bundleDir, { recursive: true });
mkdirSync(join(bundledSpec, ".."), { recursive: true });
writeFileSync(join(installed, "package.json"), JSON.stringify({ name: "consumer" }));
writeFileSync(join(packageDir, "package.json"), JSON.stringify({ name: "@fairfox/polly" }));
writeFileSync(bundledSpec, "---- MODULE MessageRouter ----\n====\n");

afterAll(() => rmSync(installed, { recursive: true, force: true }));

describe("polly's package root", () => {
  test("is the package folder above the source files", () => {
    expect(findPollyRoot(import.meta.dir)).toBe(resolve(import.meta.dir, "../../../.."));
  });

  test("is the installed package above a bundle, not the consumer's package", () => {
    expect(findPollyRoot(bundleDir)).toBe(packageDir);
  });

  test("is absent above a folder outside any polly package", () => {
    expect(findPollyRoot(installed)).toBeNull();
    expect(verifyAssetCandidates("Dockerfile", installed)).toEqual([]);
  });
});

describe("verify asset candidates", () => {
  test("a bundle finds the specs copied into dist", () => {
    const [first] = verifyAssetCandidates(join("specs", "tla", "MessageRouter.tla"), bundleDir);
    expect(first).toBe(bundledSpec);
  });

  test("the source finds the specs and Dockerfile in tools/verify", () => {
    for (const relative of [join("specs", "tla", "MessageRouter.tla"), "Dockerfile"]) {
      const [first] = verifyAssetCandidates(relative, import.meta.dir);
      expect(first).toBe(resolve(import.meta.dir, "../..", relative));
      expect(first !== undefined && existsSync(first)).toBe(true);
    }
  });
});
