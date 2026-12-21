import { afterAll, beforeAll, describe, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

import { runFeatures } from "../run.ts";
import type { RunResult, WorldDef } from "../types.ts";

const stepsSource = resolve(import.meta.dir, "../steps.ts");

const busless: WorldDef = { create: () => ({ vars: {} }), reset: () => {} };

const FEATURE = `Feature: A world with no bus
  Scenario: Steps share scratch values
    When a value is kept
    Then the value is there
`;

const STEPS = `
import { defineStep, defineWorld } from ${JSON.stringify(stepsSource)};

defineWorld({ create: () => ({ vars: {} }), reset: () => {} });
defineStep({ pattern: "a value is kept", when: (w) => { w.vars.kept = 1; } });
defineStep({
  pattern: "the value is there",
  then: (w) => {
    if (w.vars.kept !== 1) throw new Error("the value is gone");
  },
});
`;

let dir: string;
let result: RunResult;

beforeAll(async () => {
  dir = mkdtempSync(join(tmpdir(), "polly-bdd-busless-"));
  const featureFile = join(dir, "busless.feature");
  const stepsFile = join(dir, "busless.steps.ts");
  writeFileSync(featureFile, FEATURE);
  writeFileSync(stepsFile, STEPS);
  result = await runFeatures({ featureFiles: [featureFile], stepFiles: [stepsFile] });
});

afterAll(() => {
  rmSync(dir, { recursive: true, force: true });
});

describe("a world with no bus and no signals", () => {
  test("is a valid world definition", () => {
    expect(busless.create()).toEqual({ vars: {} });
  });

  test("runs its scenarios", () => {
    expect(result.passed).toBe(1);
    expect(result.failed).toBe(0);
  });
});
