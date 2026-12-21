/**
 * Runtime constraint checking for message handlers
 *
 * Provides runtime enforcement of $constraints() declarations.
 * Constraints can be checked before handler execution to ensure preconditions are met.
 */

import { readEnv } from "./env";

type ConstraintFunction = (state: unknown) => boolean;

type Constraint = {
  requires?: ConstraintFunction;
  ensures?: ConstraintFunction;
  message?: string;
};

// Registry maps: stateField -> messageType -> constraint
const registry = new Map<string, Map<string, Constraint>>();

/**
 * Register a constraint for runtime checking.
 *
 * @param field - State field this constraint applies to
 * @param messageType - Message type this constraint applies to
 * @param constraint - Constraint definition with requires/ensures predicates
 */
export function registerConstraint(
  field: string,
  messageType: string,
  constraint: Constraint
): void {
  if (!registry.has(field)) {
    registry.set(field, new Map());
  }
  registry.get(field)?.set(messageType, constraint);
}

/**
 * Register multiple constraints for a state field.
 *
 * @param field - State field these constraints apply to
 * @param constraints - Map of messageType to constraint definitions
 */
export function registerConstraints(
  field: string,
  constraints: Record<
    string,
    {
      requires?: ConstraintFunction | string;
      ensures?: ConstraintFunction | string;
      message?: string;
    }
  >
): void {
  for (const [messageType, constraint] of Object.entries(constraints)) {
    // Only register function-based constraints (strings are for TLA+ generation)
    // polly#197: under exactOptionalPropertyTypes an absent message must be omitted, not undefined.
    const runtimeConstraint: Constraint =
      constraint.message === undefined ? {} : { message: constraint.message };

    if (typeof constraint.requires === "function") {
      runtimeConstraint.requires = constraint.requires;
    }

    if (typeof constraint.ensures === "function") {
      runtimeConstraint.ensures = constraint.ensures;
    }

    // Only register if there's at least one function-based constraint
    if (runtimeConstraint.requires || runtimeConstraint.ensures) {
      registerConstraint(field, messageType, runtimeConstraint);
    }
  }
}

/**
 * Execute a constraint predicate and handle errors
 */
function executeConstraint(
  predicate: ConstraintFunction,
  state: unknown,
  messageType: string,
  field: string,
  customMessage?: string,
  constraintType: "Precondition" | "Postcondition" = "Precondition"
): void {
  try {
    const result = predicate(state);
    if (!result) {
      const message =
        customMessage || `${constraintType} failed for ${messageType} on field ${field}`;
      throw new Error(message);
    }
  } catch (error) {
    // Re-throw if it's already our constraint error
    if (error instanceof Error && error.message.includes(`${constraintType} failed`)) {
      throw error;
    }
    // Wrap other errors with context
    const message =
      customMessage || `${constraintType} check error for ${messageType} on field ${field}`;
    throw new Error(`${message}: ${error}`, { cause: error });
  }
}

/**
 * Check preconditions for a message type before handler execution.
 *
 * @param messageType - The message type being handled
 * @param state - Current state object to check against
 * @throws Error if any precondition fails
 */
export function checkPreconditions(messageType: string, state: unknown): void {
  for (const [field, constraints] of registry) {
    const constraint = constraints.get(messageType);
    if (constraint?.requires) {
      executeConstraint(
        constraint.requires,
        state,
        messageType,
        field,
        constraint.message,
        "Precondition"
      );
    }
  }
}

/**
 * Check postconditions for a message type after handler execution.
 *
 * @param messageType - The message type that was handled
 * @param state - Current state object to check against
 * @throws Error if any postcondition fails
 */
export function checkPostconditions(messageType: string, state: unknown): void {
  for (const [field, constraints] of registry) {
    const constraint = constraints.get(messageType);
    if (constraint?.ensures) {
      executeConstraint(
        constraint.ensures,
        state,
        messageType,
        field,
        constraint.message,
        "Postcondition"
      );
    }
  }
}

/**
 * Clear all registered constraints (useful for testing).
 */
export function clearConstraints(): void {
  registry.clear();
}

/**
 * Get all registered constraints (for debugging).
 */
export function getRegisteredConstraints(): Map<string, Map<string, Constraint>> {
  return new Map(registry);
}

/**
 * Check if runtime constraint checking is enabled.
 * Controlled via POLLY_RUNTIME_CONSTRAINTS environment variable.
 */
export function isRuntimeConstraintsEnabled(): boolean {
  // Check environment variable
  if (typeof process !== "undefined" && process.env) {
    return readEnv("POLLY_RUNTIME_CONSTRAINTS") === "true";
  }

  // Check for Bun
  if (typeof Bun !== "undefined" && Bun.env) {
    return Bun.env["POLLY_RUNTIME_CONSTRAINTS"] === "true";
  }

  // Default: disabled
  return false;
}
