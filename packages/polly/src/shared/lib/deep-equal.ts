export function deepEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (a == null || b == null) return false;
  if (typeof a !== "object" || typeof b !== "object") return false;

  const entriesA = Object.entries(a);
  const valuesB = new Map<string, unknown>(Object.entries(b));

  if (entriesA.length !== valuesB.size) return false;

  for (const [key, value] of entriesA) {
    if (!valuesB.has(key)) return false;
    if (!deepEqual(value, valuesB.get(key))) return false;
  }

  return true;
}
