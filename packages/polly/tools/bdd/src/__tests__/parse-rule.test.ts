import { describe, expect, test } from "bun:test";

import { parseFeatureText } from "../parse.ts";

const feature = `Feature: Rules

  Background:
    Given the feature context

  Scenario: Outside a rule
    Given a step

  @rule-tag
  Rule: A rule

    Background:
      Given the rule context

    @scenario-tag
    Scenario: Inside a rule
      When a step runs

    Scenario Outline: An outline inside a rule
      Then <value> is seen

      Examples:
        | value |
        | one   |
        | two   |
`;

describe("parseFeatureText with a Rule", () => {
  const parsed = parseFeatureText(feature, "rules.feature");

  test("keeps every scenario under a Rule", () => {
    expect(parsed.scenarios.map((s) => s.name)).toEqual([
      "Outside a rule",
      "Inside a rule",
      "An outline inside a rule [value=one]",
      "An outline inside a rule [value=two]",
    ]);
  });

  test("runs the Rule background before each scenario in that Rule only", () => {
    expect(parsed.scenarios.map((s) => s.steps.map((step) => step.text))).toEqual([
      ["a step"],
      ["the rule context", "a step runs"],
      ["the rule context", "one is seen"],
      ["the rule context", "two is seen"],
    ]);
  });

  test("gives the Rule tags to the scenarios in that Rule only", () => {
    expect(parsed.scenarios.map((s) => s.tags)).toEqual([
      [],
      ["rule-tag", "scenario-tag"],
      ["rule-tag"],
      ["rule-tag"],
    ]);
  });

  test("keeps the feature background separate", () => {
    expect(parsed.background.map((s) => s.text)).toEqual(["the feature context"]);
  });
});
