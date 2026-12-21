import { existsSync, readFileSync } from "node:fs";
import { dirname, join, sep } from "node:path";

const PACKAGE_NAME = "@fairfox/polly";

export function findPollyRoot(start: string = import.meta.dir): string | null {
  let dir = start;
  while (true) {
    const manifest = join(dir, "package.json");
    if (existsSync(manifest) && packageName(manifest) === PACKAGE_NAME) return dir;
    const parent = dirname(dir);
    if (parent === dir) return null;
    dir = parent;
  }
}

function packageName(manifest: string): unknown {
  try {
    const parsed: unknown = JSON.parse(readFileSync(manifest, "utf-8"));
    if (typeof parsed === "object" && parsed !== null && "name" in parsed) return parsed.name;
  } catch {
    return undefined;
  }
  return undefined;
}

export function verifyAssetCandidates(relative: string, start: string = import.meta.dir): string[] {
  const root = findPollyRoot(start);
  if (root === null) return [];
  const bundled = join(root, "dist", "tools", "verify", relative);
  const source = join(root, "tools", "verify", relative);
  return start.startsWith(join(root, "dist") + sep) ? [bundled, source] : [source, bundled];
}
