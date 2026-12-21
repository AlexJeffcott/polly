import { afterAll, beforeAll, describe, expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

import { parseFeatureText } from "../parse.ts";
import { runFeatures } from "../run.ts";
import type { RunResult } from "../types.ts";

const stepsSource = resolve(import.meta.dir, "../steps.ts");

const FEATURE = `Feature: Data tables
  Scenario: A step reads its table
    Given these projects:
      | project  | status |
      | fairdraw | active |
      | wander   | paused |
    Then the next step has no table
`;

const STEPS = `
import { defineStep, defineWorld } from ${JSON.stringify(stepsSource)};

defineWorld({ create: () => ({ vars: {} }), reset: () => {} });
defineStep({
  pattern: "these projects:",
  given: (w) => {
    const expected = [["project", "status"], ["fairdraw", "active"], ["wander", "paused"]];
    if (JSON.stringify(w.dataTable) !== JSON.stringify(expected)) {
      throw new Error("the step received " + JSON.stringify(w.dataTable));
    }
  },
});
defineStep({
  pattern: "the next step has no table",
  then: (w) => {
    if (w.dataTable !== undefined) throw new Error("the step received " + JSON.stringify(w.dataTable));
  },
});
`;

const OUTLINE = `Feature: Outline tables
  Scenario Outline: A table cell takes the example value
    Given these projects:
      | project | status   |
      | polly   | <status> |

    Examples:
      | status |
      | idea   |
`;

let dir: string;
let result: RunResult;

function failures(run: RunResult): string[] {
  return run.scenarios.flatMap((s) =>
    s.steps
      .filter((step) => step.outcome !== "pass")
      .map((step) => `${step.text}: ${step.message ?? step.outcome}`)
  );
}

beforeAll(async () => {
  dir = mkdtempSync(join(tmpdir(), "polly-bdd-data-table-"));
  const featureFile = join(dir, "data-table.feature");
  const stepsFile = join(dir, "data-table.steps.ts");
  writeFileSync(featureFile, FEATURE);
  writeFileSync(stepsFile, STEPS);
  result = await runFeatures({ featureFiles: [featureFile], stepFiles: [stepsFile] });
});

afterAll(() => {
  rmSync(dir, { recursive: true, force: true });
});

describe("a step with a data table", () => {
  test("receives the table's rows, header first, and a later step receives none", () => {
    expect(failures(result)).toEqual([]);
    expect(result.passed).toBe(1);
  });

  test("in a Scenario Outline, takes the example values in its cells", () => {
    const parsed = parseFeatureText(OUTLINE, "outline.feature");
    expect(parsed.scenarios.map((s) => s.steps.map((step) => step.dataTable))).toEqual([
      [
        [
          ["project", "status"],
          ["polly", "idea"],
        ],
      ],
    ]);
  });
});
