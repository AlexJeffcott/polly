#!/usr/bin/env bun
// biome-ignore lint/suspicious/noConsoleLog: Build script needs console output

/**
 * Build script for npm library publishing
 *
 * This script:
 * 1. Compiles ALL TypeScript (src + cli + tools) to JavaScript ESM in dist/
 * 2. Generates TypeScript declaration files (.d.ts)
 * 3. Bundles tools with all dependencies inline
 */

import { existsSync, rmSync, cpSync, mkdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { $ } from "bun";

const DIST_DIR = "dist";

// Clean dist directory
if (existsSync(DIST_DIR)) {
  rmSync(DIST_DIR, { recursive: true, force: true });
}

console.log("🔨 Building library (browser target)...");

// Build main library (browser target)
const libResult = await Bun.build({
  // Bun 1.5 builds for production by default (1.4 built for development); pin it.
  development: false,
  entrypoints: [
    // Main entry point
    "src/index.ts",

    // Individual module exports
    "src/shared/lib/state.ts",
    "src/shared/lib/resource.ts",
    "src/shared/lib/message-bus.ts",
    "src/shared/lib/errors.ts",
    "src/shared/lib/guards.ts",
    "src/shared/lib/context-helpers.ts",
    "src/shared/lib/test-helpers.ts",
    "src/shared/adapters/index.ts",
    "src/shared/types/messages.ts",
    "src/shared/state/app-state.ts",
    "src/background/index.ts",
    "src/background/message-router.ts",

    // Peer-first and mesh state (isolated subpath exports)
    "src/peer.ts",
    "src/mesh.ts",
    // mesh-node is built separately with target: "node" below — building
    // it under target: "browser" replaces its `node:fs/promises` import
    // with an empty stub (`var {readFile, rename, writeFile} = (() => ({}))`),
    // which turns every call into a runtime TypeError.

    // Elysia integration
    "src/elysia/index.ts",
    "src/client/index.ts",

    // Actions subpath (event delegation, action registry, form primitive)
    "src/actions/index.ts",

    // UI primitives subpath
    "src/polly-ui/index.ts",

    // Optional-peer UI helpers (separate subpath so marked + DOMPurify
    // only ship in the bundles of consumers that import them).
    "src/polly-ui/markdown.tsx",

    // Tool exports
    "tools/verify/src/config.ts",
    "tools/test/src/index.ts",
    "tools/test/src/test-utils.ts",
    "tools/test/src/browser/index.ts",
    // WCAG contrast helpers (polly#141) — browser-target so getComputedStyle
    // and Element type against the DOM lib.
    "tools/test/src/contrast/index.ts",
    "tools/test/src/visual/index.ts",
    "tools/test/src/adapters/index.ts",
    "tools/test/src/e2e-mesh/index.ts",
  ],
  outdir: DIST_DIR,
  target: "browser",
  format: "esm",
  splitting: false,
  minify: false,
  sourcemap: "external",
  naming: {
    entry: "[dir]/[name].[ext]",
  },
  external: [
    "preact",
    "@preact/signals",
    "elysia",
    "@elysiajs/eden",
    "@automerge/automerge",
    "@automerge/automerge/automerge.wasm",
    "@automerge/automerge-repo",
    "@automerge/automerge-repo/slim",
    "@automerge/automerge-repo-network-websocket",
    "@automerge/automerge-repo-storage-indexeddb",
    "@automerge/automerge-repo-storage-nodefs",
    "ws",
    "tweetnacl",
    "bun",
    "puppeteer",
    "werift",
    "@roamhq/wrtc",
    "node:fs/promises",
    "node:readline/promises",
  ],
});

if (!libResult.success) {
  console.error("❌ Library build failed:");
  for (const log of libResult.logs) {
    console.error(log);
  }
  process.exit(1);
}

console.log("✅ Library built");
console.log("🔨 Building mesh-node (node target, keeps node: imports)...");

// mesh-node has to be built under target: "node" because target: "browser"
// strips every `node:fs/promises` / `node:readline/promises` import and
// emits a stub (`var {readFile, rename, writeFile} = (() => ({}))`) that
// turns every call into a runtime TypeError. The same `external` list
// keeps peer and optional deps out of the bundle so consumers supply
// their own WebRTC implementation.
const meshNodeResult = await Bun.build({
  // Bun 1.5 builds for production by default (1.4 built for development); pin it.
  development: false,
  entrypoints: ["src/mesh-node.ts"],
  // Single-entry builds strip the `src/` prefix from the output path
  // otherwise, so write into `dist/src/` directly to match the
  // package.json export `./dist/src/mesh-node.js`.
  outdir: join(DIST_DIR, "src"),
  target: "node",
  format: "esm",
  splitting: false,
  minify: false,
  sourcemap: "external",
  external: [
    "preact",
    "@preact/signals",
    "@automerge/automerge",
    "@automerge/automerge/automerge.wasm",
    "@automerge/automerge-repo",
    "@automerge/automerge-repo/slim",
    "@automerge/automerge-repo-network-websocket",
    "@automerge/automerge-repo-storage-indexeddb",
    "@automerge/automerge-repo-storage-nodefs",
    "ws",
    "tweetnacl",
    "bun",
    "werift",
    "@roamhq/wrtc",
  ],
});

if (!meshNodeResult.success) {
  console.error("❌ mesh-node build failed:");
  for (const log of meshNodeResult.logs) {
    console.error(log);
  }
  process.exit(1);
}

console.log("✅ mesh-node built");
console.log("🔨 Building CLI and tools (node target, fully bundled)...");

// Build CLI and tools (node target) - bundle EVERYTHING
const toolsResult = await Bun.build({
  // Bun 1.5 builds for production by default (1.4 built for development); pin it.
  development: false,
  entrypoints: [
    "cli/polly.ts",
    "tools/init/src/cli.ts",
    "tools/verify/src/cli.ts",
    "tools/verify/src/main.ts",
    "tools/visualize/src/cli.ts",
    "tools/visualize/src/main.ts",
    // The @fairfox/polly/visualize library surface: the declared-model types,
    // checker and DSL writer a `--model` file builds on.
    "tools/visualize/src/model/index.ts",
    "tools/test/src/cli.ts",
    "tools/test/src/browser/run.ts",
    // Consumer-facing tiered test runner (`polly test --tier`). The worker is a
    // separate entrypoint because the engine spawns it as a sibling file.
    "tools/test/src/tiers/cli.ts",
    "tools/test/src/tiers/worker.ts",
    // Relay e2e kit (withRepoServer/waitForRelayConvergence/relayStats). Node
    // target: it imports `ws` + createPeerRepoServer, both external here.
    "tools/test/src/e2e-relay/index.ts",
    // Consumer-facing coverage-policy + mutate-target guards (`polly coverage`).
    "tools/test/src/coverage-policy/cli.ts",
    "tools/test/src/coverage-policy/index.ts",
    // Mutation testing + useless-test detection (`polly mutate`). cli.ts is the
    // command; index.ts is the @fairfox/polly/mutate library surface.
    "tools/mutate/src/cli.ts",
    "tools/mutate/src/main.ts",
    "tools/mutate/src/index.ts",
    // The bun engine's mutant-injection preload. Its own entrypoint because the
    // runner passes it to `bun test --preload` by path, like the tiers worker.
    "tools/mutate/src/engine/preload.ts",
    // Executable Gherkin / BDD (`polly bdd`). cli.ts is the command; index.ts is
    // the @fairfox/polly/bdd library surface (defineStep/defineWorld/driveBus).
    "tools/bdd/src/cli.ts",
    "tools/bdd/src/main.ts",
    "tools/bdd/src/index.ts",
    "tools/quality/src/cli.ts",
    "tools/quality/src/index.ts",
    // Component gallery (`polly gallery`). server.ts is bundled into cli.js; the
    // browser client is pre-built separately into dist/gallery (see below).
    "tools/gallery/src/cli.ts",
    "scripts/build-extension.ts",
  ],
  outdir: DIST_DIR,
  target: "node",
  format: "esm",
  splitting: false,
  minify: false,
  sourcemap: "external",
  naming: {
    entry: "[dir]/[name].[ext]",
  },
  external: [
    "bun",
    "bun:*",
    "node:*",
    "elysia",
    "@elysiajs/*",
    "puppeteer",
    "ws",
    "@automerge/*",
    "werift",
    "@roamhq/wrtc",
    "tweetnacl",
    "pixelmatch",
    "pngjs",
    // Gherkin parser for `polly bdd` — an optional peer, kept external (loaded through tools/tool-deps).
    "@cucumber/*",
    // Parser for the bun mutation engine — a native-binding optional peer, kept external.
    "oxc-parser",
    // Regex mutants for the bun mutation engine — an optional peer, kept external.
    "weapon-regex",
    // TypeScript 7 (npm alias): the analysis API and the mutation engine's type filter — spawns tsgo; an optional peer, kept external.
    "typescript-7",
  ],
});

if (!toolsResult.success) {
  console.error("❌ Tools build failed:");
  for (const log of toolsResult.logs) {
    console.error(log);
  }
  process.exit(1);
}

console.log("✅ Tools built");
console.log("🔨 Copying templates for init tool...");

// Copy templates to dist so init CLI can find them
const templatesSourceDir = join("tools", "init", "templates");
const templatesDestDir = join(DIST_DIR, "tools", "init", "templates");

mkdirSync(templatesDestDir, { recursive: true });
cpSync(templatesSourceDir, templatesDestDir, { recursive: true });

console.log("✅ Templates copied");
console.log("🔨 Copying UI stylesheets...");

// polly ships three CSS entry points so consumers can compose what they need,
// but the default `./ui/styles.css` must deliver a complete, working baseline
// on its own — structure + components — so that a fresh consumer who imports
// only the two documented files (styles + theme) gets a correctly rendered
// UI. The separate `./ui/components.css` (= Bun-built index.css) stays as an
// escape hatch for anyone who wants to replace polly-structure wholesale.
const pollyUiSrc = join("src", "polly-ui");
const pollyUiDest = join(DIST_DIR, "src", "polly-ui");
mkdirSync(pollyUiDest, { recursive: true });

const structureCss = await Bun.file(join(pollyUiSrc, "styles.css")).text();
const componentsCss = await Bun.file(join(pollyUiDest, "index.css")).text();
await Bun.write(
  join(pollyUiDest, "styles.css"),
  `${structureCss}\n${componentsCss}`
);
await Bun.write(
  join(pollyUiDest, "theme.css"),
  await Bun.file(join(pollyUiSrc, "theme.css")).text()
);

console.log("✅ UI stylesheets copied");
console.log("🔨 Building static component gallery...");

// Pre-build the polly-ui gallery into dist/gallery. Polly ships only `dist`, so
// the published `polly gallery` can't bundle from source at request time — it
// serves these self-contained files. One Bun.build of the client emits the JS +
// a CSS artifact (the components' module CSS plus the global stylesheets).
const { buildGalleryToDir } = await import("./tools/gallery/src/server.ts");
const galleryFiles = await buildGalleryToDir(join(DIST_DIR, "gallery"));
console.log(`✅ Gallery built (${galleryFiles.length} files in dist/gallery)`);

console.log("🔨 Copying specs for verification tool...");

// Copy MessageRouter.tla specs to dist so verify CLI can find them
const specsSourceDir = join("tools", "verify", "specs");
const specsDestDir = join(DIST_DIR, "tools", "verify", "specs");

mkdirSync(specsDestDir, { recursive: true });
cpSync(specsSourceDir, specsDestDir, { recursive: true });

console.log("✅ Specs copied");
console.log("🔨 Copying Dockerfile for verification tool...");

// Copy Dockerfile to dist so verify CLI can build Docker image
const dockerfileSourcePath = join("tools", "verify", "Dockerfile");
const dockerfileDestPath = join(DIST_DIR, "tools", "verify", "Dockerfile");

await Bun.write(dockerfileDestPath, await Bun.file(dockerfileSourcePath).text());

console.log("✅ Dockerfile copied");
console.log("🔨 Generating TypeScript declarations...");

try {
  // Use a custom tsconfig for declaration generation
  const tsconfigPath = "tsconfig.lib.json";
  const tsconfigContent = {
    extends: "./tsconfig.json",
    compilerOptions: {
      declaration: true,
      emitDeclarationOnly: true,
      outDir: "dist",
      rootDir: ".",
      skipLibCheck: true,
      noEmit: false,
    },
    include: [
      "src/**/*",
      "bun-env.d.ts",
      "tools/verify/src/config.ts",
      "tools/test/src/**/*",
      "tools/mutate/src/**/*",
      "tools/bdd/src/**/*",
      "tools/quality/src/index.ts",
      "tools/visualize/src/model/**/*",
      "tools/quality/src/no-as-casting.ts",
      "tools/quality/src/logger.ts",
      "tools/quality/src/css/**/*",
    ],
    exclude: [
      "src/content/**/*",
      "src/devtools/**/*",
      "src/options/**/*",
      "src/popup/**/*",
      "src/offscreen/**/*",
      "src/page/**/*",
      "src/ui/**/*",
      "**/*.test.ts",
      "**/*.spec.ts",
      // Test helpers live beside the tests and are not part of the shipped surface.
      "**/__tests__/**",
    ],
  };

  await Bun.write(tsconfigPath, JSON.stringify(tsconfigContent, null, 2));
  await $`bunx tsc --project ${tsconfigPath}`;
  rmSync(tsconfigPath);
  console.log("✅ Declarations generated");
} catch (error) {
  console.error("❌ Failed to generate TypeScript declarations");
  console.error(error);
  process.exit(1);
}

// The npm page renders the README.md in the tarball, and the only README is at
// the repo root, outside this package — 0.90.0 to 0.98.0 shipped none. Copy it
// in (gitignored), with repo-relative links made absolute: npmjs.com resolves
// relative links against nothing, and docs/ and examples/ do not ship.
const REPO_URL = "https://github.com/AlexJeffcott/polly";
const rootReadme = await Bun.file(join("..", "..", "README.md")).text();
const packageReadme = rootReadme.replace(
  /\]\((?!https?:|#|mailto:)([^)\s]+)\)/g,
  (_, path: string) => `](${REPO_URL}/${/\.[a-z]+(#.*)?$/i.test(path) ? "blob" : "tree"}/main/${path})`
);
await Bun.write("README.md", packageReadme);
console.log("✅ README.md copied from the repo root");

// Written last: the build deletes dist/ first, so a missing stamp means the
// build failed part-way. `check typecheck-examples` compares it with the source.
const checkoutRoot = resolve(import.meta.dir, "..", "..");
const leaks = Array.from(new Bun.Glob("**/*.{js,mjs,cjs,ts}").scanSync(DIST_DIR)).filter((file) =>
  readFileSync(join(DIST_DIR, file), "utf-8").includes(checkoutRoot)
);
if (leaks.length > 0) {
  console.error(`❌ ${leaks.length} files in dist name the build checkout ${checkoutRoot}:`);
  for (const file of leaks) console.error(`   ${file}`);
  process.exit(1);
}
console.log("✅ No absolute build path in dist");

const devJsx = Array.from(new Bun.Glob("**/*.js").scanSync(DIST_DIR)).filter((file) =>
  readFileSync(join(DIST_DIR, file), "utf-8").includes('"preact/jsx-dev-runtime"')
);
if (devJsx.length > 0) {
  console.error(
    `❌ ${devJsx.length} files in dist import preact/jsx-dev-runtime; the library ships the production runtime (development: false):`
  );
  for (const file of devJsx) console.error(`   ${file}`);
  process.exit(1);
}
console.log("✅ dist imports preact/jsx-runtime only");

await Bun.write(join(DIST_DIR, ".build-stamp"), `${new Date().toISOString()}\n`);

console.log("\n✨ Build complete!");
