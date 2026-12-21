# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Changed

- **`build:lib` sets `development: false` on every `Bun.build` call.**
  This reverses 0.101.2, which built in development mode. `dist` imports
  `jsx` from `preact/jsx-runtime`, as 0.101.1 did, where 0.101.0 and
  0.101.2 import `jsxDEV` from `preact/jsx-dev-runtime`. The mode no longer
  depends on the Bun default (production from 1.5, development before).
  `build:lib` fails if a file in `dist` imports `preact/jsx-dev-runtime`.
  A consumer that serves polly's modules through a hand-written import map
  must name `preact/jsx-runtime`; naming `preact/jsx-dev-runtime` as well
  keeps it working with polly 0.101.0 and earlier and with 0.101.2. `@types/bun` is 1.5.0,
  which types the `development` option.

## [0.101.2] - 2026-12-21

### Fixed

- **0.101.1 imported `preact/jsx-runtime` instead of
  `preact/jsx-dev-runtime`.** It was built with Bun 1.5, which builds for
  production by default, so a consumer whose import map names
  `preact/jsx-dev-runtime` loaded no UI and rendered nothing. The library
  is built in development mode again, and `build:lib` fails if a file in
  `dist` imports `preact/jsx-runtime`.

## [0.101.1] - 2026-12-21

### Fixed

- **The published tools named a folder on the build machine.** Bun's
  bundler replaced `__dirname` with the absolute source folder, so
  `dist/tools/verify/src/main.js`, `dist/tools/visualize/src/main.js` and
  `dist/tools/test/src/e2e-mesh/index.js` held a path that exists only where
  polly was built. `polly verify` in a consumer could not find
  `MessageRouter.tla`, and the Docker runner looked there for its
  Dockerfile. The tools now find polly's package root from
  `import.meta.dir` when they run, and `build:lib` fails if a file in
  `dist` names the build checkout.

## [0.101.0] - 2026-12-19

### Added

- **`polly bdd` passes a step's data table to the step.** `world.dataTable`
  holds the rows of cells, header row first. It is undefined for a step with
  no table. A Scenario Outline fills its placeholders in table cells. Before,
  the parser dropped each table with no error.

### Changed

- **A BDD `World` needs no `bus` and no `signals`.** Both are optional, so a
  CLI or a server passes no placeholders. A step that reads `world.bus` or
  `world.signals` in TypeScript must now handle `undefined`.

### Fixed

- **`polly bdd` runs the scenarios under a `Rule`.** It dropped them with no
  error. They run with the background and the tags of the rule.

## [0.100.1] - 2026-11-23

### Fixed

- **`@fairfox/polly/resource` no longer carries the storage and sync
  adapters.** `resource.ts` imported `deepEqual` from `state.ts`, so the
  built `resource.js` held the Chrome storage, IndexedDB, Chrome runtime
  and BroadcastChannel adapters: 21,565 bytes, now 1,832. `deepEqual` is in
  its own module, `deep-equal.ts`; `state.ts` exports it as before. A test
  builds `resource.js` and fails if it names `chrome.storage`, `indexedDB`
  or `BroadcastChannel`.

## [0.100.0] - 2026-11-04

### Added

- **`polly visualize generate --model <file.ts> --fragment <dir>`** also
  writes `<dir>/model.dsl` and `<dir>/views.dsl`: the declared model as a
  fragment of another workspace that uses hierarchical identifiers. A
  person, system or container may carry a `ref`, its identifier in that
  workspace (`ss-next`, `c-webui`). The fragment refers to every element by
  path (`ss-next.c-webui`, `parts.shell.bus`) and leaves out each element
  with a ref, each relationship between two of them and each view of one;
  the run lists what it leaves out. The full workspace declares an element
  with a ref like any other. A system with a ref needs a ref on each
  container, a container with a ref holds no components, and a dynamic step
  between two elements with a ref is refused. `declaredModelFragment` is
  exported from `@fairfox/polly/visualize`.

- **Element, relationship and deployment-node `properties` in a declared
  model.** Each is a `Record<string, string>` written as a DSL `properties`
  block, which the Structurizr viewer shows only in the tooltip. A box or an
  arrow can hold a short label and keep its detail one hover away. An empty
  key or value is an error.
- **The exported site opens every tooltip in a fixed details column.**
  `polly visualize export` adds one style to `docs/site/index.html`: a 400 px
  column at the right holds the tooltip, and the diagram fits to the left of
  it. Before, the tooltip opened at the pointer and covered the boxes beside
  it. An exported `index.html` with no `</head>` stops the export.

### Changed

- **The viewer keeps views in the order a declared model lists them.** The
  DSL sets `structurizr.sort` to `created`, so the first declared view is the
  page that opens. Before, Structurizr sorted views by type and opened on the
  system context view. The DSL also sets `structurizr.tooltips` to `true`, so
  tooltips are on when the page loads.

## [0.99.0] - 2026-11-03

### Added

- **`polly visualize generate --model <file.ts>`** writes the Structurizr
  DSL of a declared C4 model: people, systems, containers, components,
  relationships, deployments, views and styles. Use it for an architecture
  that spans several packages or external services, which inference from one
  TypeScript project cannot see. The file default-exports a function that
  returns the model. `readDeclaredModel` reports every problem in one
  `DeclaredModelError`. `--model` with `--snapshot` is an error.
- **`@fairfox/polly/visualize` export:** the `DeclaredModel` types,
  `readDeclaredModel` and `declaredModelDSL`, for a `--model` file to import.

### Changed

- **Project detection no longer falls back to `generic` (breaking).** A
  project with no type marker now throws `ProjectDetectionError`, which
  lists the 5 checks. Before, `polly visualize generate` wrote an empty
  model with no error. Declare a generic project with
  `"polly": { "type": "generic" }` in package.json. Generic mode throws on
  an unparseable tsconfig.json, no entry point, or no package name (was
  "Unknown Project"). Without a server dependency, a websocket-app needs a
  WebSocket or HTTP server in the file; a `src/index.ts` file name or a
  default export alone no longer qualifies.
- An unknown `polly visualize generate` option is an error (was ignored).
- **`polly visualize generate` fails instead of writing an empty or partial
  model (breaking).** Before, it exited 0 in these cases. Now it fails when
  the working directory has no tsconfig.json (it no longer reads
  `../tsconfig.json`; the error names `--model`), when a context fails
  analysis (`ArchitectureAnalysisError` lists each failure; the context was
  dropped), when there are no entry points, and when there is no project
  name (was "Unknown Project"). A missing version stays absent (was
  "0.0.0").
- `weapon-regex` peer `^2.0.6` (was `^1.3.6`, pinned for Stryker parity);
  `oxc-parser` peer `^0.157.0` (was `^0.137.0`).
- Dependencies updated across the workspace; `glob` 14.0.3 and `minimatch`
  11.0.4 overrides close GHSA-3g3m-2fjr-6pw4 and GHSA-g3hv-75wg-m249.

### Removed

- **Stryker compatibility in `polly mutate` (breaking).** `polly mutate
  migrate` is gone; a `stryker.conf.json` is no longer read as a fallback
  config; `// Stryker disable` / `restore` comments are no longer directives
  (use `// polly-mutate disable`); `findStrykerConfigs` is no longer exported
  from `@fairfox/polly/test/coverage`. A project without `polly.mutate.ts`
  now fails with the `polly mutate init` hint.
- The Stryker parity sandbox and `scripts/mutate-parity.ts`.

## [0.98.2] - 2026-10-29

### Fixed

- **A top-level capability failed every subsystem that lacked its fields.**
  `generateSubsystemTLA` copied `capabilities` into each subsystem spec
  unfiltered, so a capability reading `offlineQueueState.value.syncState`
  failed 9 of 10 subsystems with "Attempted to select nonexistent field".
  A capability is now checked only in the subsystems that own every state
  key it reads; one that reads no recognisable key is kept everywhere, so a
  typo still fails (#196).
- **polly source failed a consumer's type-check** under
  `exactOptionalPropertyTypes` or a `NodeJS.ProcessEnv` with no index
  signature: 5 errors in `constraints.ts`, `handler-execution-tracker.ts`
  and the contracts primitives, with the same pattern in the Elysia plugin
  and client wrapper. Environment reads go through `readEnv()`
  (`src/shared/lib/env.ts`), and an absent constraint `message` is omitted
  (#197).

## [0.98.1] - 2026-10-29

### Fixed

- **`polly mutate` reused results after the type filter changed.** The
  result cache keyed on the `typecheck` setting, not on whether
  `typescript-7` loaded, and it hashed `bun.lock` beside the config, which a
  workspace package does not have. In fairfox (`packages/server`), a run
  before `typescript-7` was installed was served again after it: 174 killed,
  where a fresh run gives 98 killed and 76 invalid. The key now carries
  whether the filter ran and the nearest `bun.lock` at or above the config.

- **The npm package ships a README.** `files` listed `README.md`, but the
  only README is at the repo root, so 0.90.0 to 0.98.0 published none and
  the npm page read "No README data found". `build-lib.ts` now copies the
  root README into the package (gitignored) with repo-relative links made
  absolute, because `docs/` and `examples/` do not ship.
- **Doc links.** The root README linked `docs/*.md`, which is at
  `packages/polly/docs/`. `polly mutate --help` and the `polly bdd`
  no-world error named `tools/*/README.md` paths that are not in the
  tarball; they now give GitHub URLs.

### Changed

- **Docs for mutate, the Bun checker, liveness and visualize.** The README
  CLI block matches `polly --help`; `docs/TESTING.md` covers `polly coverage`
  and `polly mutate`; `docs/README.md` indexes verify, bdd and mutate; the
  Claude skill covers `engine`, `liveness`, `memory`, `polly mutate` and the
  visualize flags.

### Removed

- **`packages/polly/verification/`.** Its script imported
  `@fairfox/web-ext-verify`, which does not exist, and nothing referenced
  the directory. `polly verify` replaces it.

## [0.98.0] - 2026-10-29

### Added

- **`!` exclusions in `polly.mutate.ts` `tests.include`**, as `targets`
  already allowed.

- **`polly verify --engine bun`: the safety pass without Docker.** polly's
  own explicit-state checker (`tools/verify/src/checker/`) compiles the
  generated `.tla` to JavaScript and checks the cfg's INVARIANTS under its
  CONSTRAINT, and deadlock, in process. On the six example spec sets it
  gives TLC's generated / distinct / depth counts exactly, at 2.5–9× TLC
  `-workers auto`, in 1/5 to 1/2 of its memory. The parity gate
  `scripts/e2e-verify-bun-parity.ts` (tier case `verify.bun-parity`,
  Docker) checks those counts on cold copies of the examples; TLC runs
  only for a spec set whose hash is not in its committed count file. It
  does not check PROPERTIES
  (the `ensures` temporal formulas): they are listed as not checked, and
  `--strict` fails on them. A violation prints a shortest trace in TLC's
  format. Handler coverage comes from the checker's own counter at the
  conjunct TLC's `-coverage` reading uses. A spec it cannot read falls
  back to TLC (`--strict`: fails). `verification.engine: "bun"` sets it
  per project; TLC stays the default. Proof:
  `scripts/e2e-verify-bun-engine.ts` (tier case `verify.bun-engine`, no
  Docker). States are stored packed, 2 words each on the example specs
  against 8: on webrtc-p2p-chat/client (123,836,552 states) the run peaks
  at 4.65 GB, against 13.0–14.1 GB before, and ends in 180 s, against
  222–236 s.
- **`polly verify` names the handlers TLC never took.** A handler whose
  `requires` guards never all hold at a reachable state is never taken, and
  every `ensures` on it passes unchecked. examples/minimal,
  examples/full-featured and examples/mesh-recovery-pair all passed this
  way. TLC now runs with `-coverage`; a handler whose effect conjunct was
  evaluated 0 times is listed after the result. Handlers that
  `messages.include` / `exclude` leave out are not listed. Under `--strict`
  a handler never taken fails the run (subsystem runs: fails that
  subsystem). No reading is taken when the model was not exhausted.
  Coverage costs run time: full-featured 31 s → 58 s, minimal 18 s →
  23 s. `verification: { handlerCoverage: false }` turns it off.
  mesh-recovery-pair now reports `HandleOpenDataChannel`,
  `HandleWriteSentinel` and `HandleReceiveSentinel` until its model fix
  below. Proof: `scripts/e2e-verify-handler-coverage.ts`.
- **`polly verify` names config message names that match no message
  type.** A name in `messages.include` / `exclude` / `symmetry` /
  `perMessageBounds`, `subsystems.*.handlers` /
  `bounds.perMessageBounds`, or `tier2` that matches no type filters,
  bounds or orders nothing, and the run said nothing about it.
  full-featured listed `SETTINGS_GET` under `include` for the
  `GET_SETTINGS` handler, so that handler was out of the model. The
  names are listed before TLC runs; under `--strict` the run fails
  there. Proof: `scripts/e2e-verify-unknown-message-names.ts`.
- **`messages.maxTabs: 0` is accepted: one tab.** `Tabs` is
  `0..maxTabs`, so the old floor of 1 was two tabs. No generated
  expression reads a message's tab; each extra tab multiplies every send.
- **`PayloadType` narrows to one record when nothing reads `payload`.**
  The router picks a payload on every delivery; with no guard,
  assignment, ensures or invariant reading `payload.<field>`, the values
  differ only where nothing checks. mesh-recovery-pair: 18,579,064 →
  2,322,340 distinct states; examples/minimal: 16,040,512 → 2,005,064,
  TLC 158 s → 18 s.
- **TLC's single-initial-state line is read.** TLC writes `1 distinct
  state generated` (singular); the parse matched only the plural, so
  `initialStates` was missing and a one-initial-state model in which
  nothing fired was not flagged.

### Changed

- **`verification.workers` defaults to `"auto"`, one TLC worker per core.**
  The default was 1. `examples/full-featured` (1,875,184 distinct states,
  12 cores, load average 6–12): TLC 186.0 s → 31.6 s, same state count.
  The key now
  takes a count or `"auto"`; a fraction or a value below 1 is an error. To
  keep the old behaviour, set `verification: { workers: 1 }`.

### Fixed

- **Adapter detection counts the project's code only.** `detectAdapter`
  and `selectAdapter("generic")` matched regexes over the file text of
  every program file, so `.on("`, `.emit("`, `.postMessage(`,
  `new Worker(`, `chrome.runtime` / `chrome.tabs` and `MessageBus` in
  comments, strings and declaration files counted as project code. They now
  match syntax-tree nodes, and `.d.ts` files are skipped.
  mesh-recovery-pair: web-extension 65 → unknown 30. Its 5 `chrome.*` files
  were comments in polly's own `dist/*.d.ts`, and its 5 `MessageBus` files
  were polly's declarations. `generic` now gives it `EventBusAdapter`.
  `polly verify` does not use the detector.

- **`examples/mesh-recovery-pair` checks the whole chain.** At
  `maxInFlight: 2` only two messages were ever sent, so
  `OPEN_DATA_CHANNEL`, `WRITE_SENTINEL` and `RECEIVE_SENTINEL` were never
  delivered and their ensures held vacuously. Now: one context, the five
  chain messages, `maxInFlight: 5`, `maxTabs: 0`, no depth bound. TLC
  exhausts 2,322,383 distinct states (depth 22) in about 20 s and takes
  every handler; `--strict` passes. Breaking `RECEIVE_SENTINEL` now
  fails `EnsuresAfter_HandleReceiveSentinel`.
- **`examples/minimal` delivers a PING in its model.** No handler set
  `user.active` to true, so `HandlePing` was never enabled. Every PING took
  the routing `failed` branch and `EnsuresAfter_HandlePing` held vacuously.
  `polly verify` warned (polly#160: `user.active` written by no modelled
  handler) and passed. A new `ACTIVATE` handler (requires inactive, sets
  active, ensures active) makes the PING path reachable. The model grows
  from 1,801,024 to 16,040,512 distinct states (8,805,896 → 101,415,368
  generated, depth 12 → 14).
- **`NoRoutingLoops` no longer fails every model with `maxInFlight` ≥ 3.**
  The invariant was `routingDepth < 3`, and `routingDepth` counts
  `RouteMessage` steps since the last `CompleteRouting`. Three sends and
  then three routes of three different messages broke it, with no loop
  anywhere. It is now `routingDepth <= Len(messages)`: a run of routing
  steps longer than the message log means a message was routed twice.
  Checked with TLC at `MaxMessages = 4`: the old invariant fails, the new
  one holds (7,146,992 distinct states), and a spec that lets a message
  route twice fails the new one.
- **A numeric update of a primitive signal reaches the model.**
  `count.value++`, `--count.value` and `count.value += n` were dropped: the
  extractor mapped `state.f` and `s.value.f` but not `s.value`, which a
  literal write to the same signal already maps to field `s`. The handler's
  action became `UNCHANGED contextStates`, and an `ensures` on the counter
  failed in the model alone.
- **`examples/full-featured` checks its login-guarded handlers.**
  `$constraints("loggedIn", …)` guarded USER_LOGOUT, BOOKMARK_ADD and
  SETTINGS_UPDATE on a field `loggedIn` that no handler writes (handlers
  write `loginState_loggedIn`), so the three never ran in the model. With
  the guard on `loginState.value.loggedIn`, BOOKMARK_ADD's `ensures`
  failed, because its count write was derived from an unverified array's
  length and dropped; it now uses `bookmarkCount.value++`. The
  `messages.include` entry `SETTINGS_GET` named no message type and is now
  `GET_SETTINGS`. Model: 1,875,184 distinct states, `polly verify` 29.2 s.
- **`polly visualize --export` pins `structurizr/structurizr:2026.10.26`.**
  It used `:latest` but pulled only when the image was missing, so each
  machine kept the version it first pulled. The export, the Structurizr
  DSL tests and the visualize e2e scripts share one constant,
  `STRUCTURIZR_IMAGE`. The first export after upgrading pulls the pinned
  image.
- **`@fairfox/polly/elysia` imports without `@automerge/automerge-repo`.**
  `bun build` inlined `sweep-sealed.ts` (reached through a dynamic
  `import()` in `peer-repo-server.ts`) into the entry and hoisted its
  static `import { Automerge }` to the top of `dist/src/elysia/index.js`.
  `sweepSealed` now loads Automerge itself, on its first call.
- **`polly verify` needs `@cucumber/gherkin` and `@cucumber/messages` only
  with `--witness`.** Without the flag it needs `typescript-7` alone.
- **Each tool's own `cli.js` names its missing packages.** Only the `polly`
  wrapper checked; `bun dist/tools/<tool>/src/cli.js` stopped on
  `Cannot find module 'typescript-7/ast'` (visualize, verify) or a raw
  stack (mutate, bdd). The check now runs in each tool's `cli.js` before
  the tool loads (the tool's code moved to `main.js`), so the wrapper and
  a direct run print the same message.
- **`polly visualize` draws a container for a root `main.ts` server and a
  `src/index.tsx` / `src/main.tsx` / `src/app.tsx` entry.** showcase and
  both mesh-large-initial-sync examples had a software system with no
  containers. A root `main.ts` is used only when no other server entry
  scores, so mesh-recovery-pair keeps `src/index.ts`.
- **`node:*`, bare Node built-ins, `bun` and `bun:*` are not npm
  packages.** Their integrations report `Node.js built-in module` or
  `Bun built-in module`. `ws` and `undici`, which Bun's `isBuiltin` also
  accepts, stay npm packages.
- **Container descriptions skip `/// <reference … />` directives and a
  title line that is only a scoped package name.** A first line such as
  `@lingua/sync — …` is text, not a JSDoc tag, and is kept.
- **`polly visualize` honours `NO_COLOR`.**
- **`scripts/vendor-polly.sh --check` passes and fails correctly.** The
  slice kept `tools/mutate` and two mesh files (`branded.ts`,
  `wire-message.ts`): 8 type errors, with exit 0. It now removes them,
  drops three stale import redirects, and exits 1 when the check fails.
  `scripts/e2e-vendor-polly.ts` (`cli.vendor-polly`) runs it.
- **`polly visualize` emits DSL Structurizr accepts** in cases it rejected:
  automatic flow views named components without their container path;
  `Ping`/`PING` and `foo-bar`/`foo_bar` declared one component twice;
  a `"` in a message type, environment name or style tag was not
  escaped; every deployment view lacked its environment argument;
  `environment: X` kept the space; ADRs emitted an invalid
  `documentation` block (the `!adrs` line imports them).

## [0.97.1] - 2026-10-26

### Fixed

- **`polly visualize` needs only `typescript-7`, as the 0.97.0 install
  table says.** In 0.97.0 the visualize bundle statically imported
  `tweetnacl` and `@automerge/automerge-repo/slim` (both optional peers)
  for `deriveDocumentId`, which only the `--snapshot` mesh overlay uses.
  A cold install of 0.97.0 with only `typescript-7` added exited 1 on
  `polly visualize --generate` with `Cannot find package 'tweetnacl'`
  (`Cannot find module '@automerge/automerge-repo/slim'` in a project
  without automerge-repo).
  The two are now loaded with a dynamic import only when a non-empty
  `--snapshot` is given; the bundle's only static package imports are
  `typescript-7/*`. A project with mesh documents (`$meshState`) and no
  `--snapshot` also needs nothing else. With `--snapshot` and either
  package missing, visualize exits 1 naming the missing packages and the
  `bun add -d tweetnacl@1.0.3 @automerge/automerge-repo@2.5.6` command.
  The generated DSL is byte-identical for all 16 cases of
  `scripts/e2e-visualize.ts`. `scripts/e2e-tool-deps-cold-install.ts`
  now checks a project holding only the tarball and `typescript-7`, and
  `scripts/e2e-analysis-cold-install.ts` no longer installs the two peers
  that hid the gap.

## [0.97.0] - 2026-10-26

### Changed

- **The tool packages are optional peer dependencies, not dependencies.**
  `typescript-7` (`npm:typescript@7.1.0-beta`), `oxc-parser`,
  `weapon-regex`, `@cucumber/gherkin` and `@cucumber/messages` are loaded
  only by `polly verify`, `polly visualize`, `polly mutate`, `polly bdd`
  and the `@fairfox/polly/mutate` and `@fairfox/polly/bdd` entry points,
  but every install carried them. A server app installing polly beside
  elysia and `@automerge/automerge-repo` went from 115.1 MB of
  node_modules to 75.0 MB; beside elysia alone, the published 0.96.0
  installs 61.0 MB and this version 21.0 MB (bun, macOS arm64). The main
  entry and the runtime entries (`./elysia`, `./state`, `./client`,
  `./mesh`, `./ui`, …) never imported them and are unchanged.
- **Breaking for CLI users: add the packages your commands need as dev
  dependencies.** Neither bun nor npm installs an optional peer:

  | Command / entry point | Add |
  |---|---|
  | `polly verify` | `typescript-7@npm:typescript@7.1.0-beta @cucumber/gherkin@42.0.1 @cucumber/messages@34.2.1` |
  | `polly visualize` | `typescript-7@npm:typescript@7.1.0-beta` |
  | `polly mutate`, `@fairfox/polly/mutate` | `oxc-parser@0.137.0 weapon-regex@1.3.6`, and `typescript-7` for the type filter (without it the filter switches off, as before) |
  | `polly bdd`, `@fairfox/polly/bdd` | `@cucumber/gherkin@42.0.1 @cucumber/messages@34.2.1` |

  For example `bun add -d typescript-7@npm:typescript@7.1.0-beta
  @cucumber/gherkin@42.0.1 @cucumber/messages@34.2.1`. Keep the
  `typescript-7` alias name; polly imports `typescript-7/async`. Under
  bun's isolated linker and under npm the alias satisfies the optional peer
  and is linked into polly's own node_modules.
- **A missing tool package names itself.** `polly verify`, `visualize`,
  `mutate` and `bdd` check for their packages before starting and exit 1
  with the packages and the `bun add -d` / `npm install -D` command;
  importing `@fairfox/polly/mutate` or `@fairfox/polly/bdd` without them
  throws a `MissingToolPackageError` with the same message. Before, the
  tool died on a bare "Cannot find package" resolve error.
  `scripts/e2e-tool-deps-cold-install.ts` checks all of this from a cold
  install of the packed tarball.

### Fixed

- **`polly visualize` works from a workspace root.** At a root with
  `client/` and `server/` packages but no `tsconfig.json` (4 of the 11
  examples), generate exited 1 and printed nothing. It now analyses every
  workspace package, through a temporary `tsconfig.polly-visualize.json`
  that it removes on exit and on SIGINT, SIGTERM and SIGHUP. A stale copy
  from a crashed run is recognised by a marker field and replaced; a file
  of that name that polly did not write is left alone.
- **Every failing `polly visualize` exit says why.** Caught errors, a
  missing DSL, a missing site, no project found and a failed export each
  print a message on stderr. Before, these paths exited 1 silently.
- **Killing `polly` stops the subcommand it started.** The wrapper relays
  SIGINT, SIGTERM and SIGHUP to its child and exits with the child's
  status (128 + signal number when a signal killed it). Before, SIGTERM to
  the wrapper left `polly visualize serve` running and holding its port.
- **Structurizr accepts the generated DSL for every example.** It rejected
  5 of 15 generate runs: a component declared twice (`GET_SETTINGS`
  matched both the query and the command group), edges from
  `extension.unknown` (sends in test and BDD step files were counted as
  flows), repeated relationships, and view keys with spaces. Test, spec,
  `features/` and e2e files no longer contribute flows; identical
  relationships merge; view keys are reduced to `a-zA-Z0-9_-` and kept
  unique, with the readable name as the view title.
- **Diagram content.** A popup declared in `manifest.json` with its HTML
  under `src/` gets its container. Container descriptions no longer read
  `/**` or keep `//`. A project's own workspace packages are no longer
  listed as external integrations. Type guards that narrow to an object
  literal type are no longer counted as handlers.

## [0.96.0] - 2026-10-24

### Changed

- **Code analysis runs on the TypeScript 7 API, and `ts-morph` is gone.**
  `polly verify`, `polly verify --setup`, `polly visualize` and the routing
  adapters extract handlers, types, contexts, flows, relationships and
  integrations through `typescript-7/async`. One `tsgo` process serves a
  CLI run, and each project is loaded once for every extractor; under
  ts-morph, each of nine extractor and adapter classes built its own
  Project. The output is unchanged: the parity
  harness (`scripts/analysis-parity.ts`) compares every extractor's full
  output byte for byte with goldens recorded from the ts-morph code, and all
  30 projects match (26 in this repository, plus fairfox, lingua twice and
  eal). The harness run fell from 185.5 s to 19.1 s across those 30
  projects; lingua's architecture analysis from about 80 s to about 6.5 s.
- **No public export changed; the extractors' source signatures did.** The
  extractors are not in the exports map (`@fairfox/polly/verify` exports
  the config helpers only), but code that imports them from source, such as
  a vendored tree, sees them change: `extractHandlers`,
  `HandlerExtractor.extractHandlers`, the adapters' `extractModel`,
  `AdapterDetector.detect`, `detectAdapter`, `selectAdapter`,
  `ContextAnalyzer.analyzeContext`, `FlowAnalyzer.analyzeFlows` and
  `IntegrationAnalyzer.analyzeIntegrations` return promises and take an
  optional `AnalysisSource` (an `AnalysisSession` or one of its programs)
  to share a loaded project. `HandlerExtractor.findStateMutatingFunctions`
  is async and takes a typescript-7 `SourceFile`. `RelationshipExtractor`
  takes an `AnalysisProgram`.

### Removed

- **The `ts-morph` dependency.** Consumers no longer install a second
  TypeScript: ts-morph 28 (1.5 MB) pulled in `@ts-morph/common` (12.8 MB),
  which bundles TypeScript 6. Analysis uses the `typescript-7` alias polly
  already depended on.

## [0.95.0] - 2026-10-24

### Changed

- **`@fairfox/polly/verify` types `state` and `mesh`.** `defineVerification`
  declared both as `Record<string, unknown>`, a copy separate from the
  types the CLI reads, so a config the CLI cannot use still type-checked.
  They are now `StateConfig` and `MeshConfig`, exported with `FieldConfig`
  and `BooleanPair`. A state value that is not a field config, a
  `[boolean, boolean]` pair or an object of those is now a type error.
- **Structural types replace DOM and adapter classes in public options.**
  `MeshWebRTCAdapter` takes `MeshPeerConnectionConstructor` and a
  `MeshSignalingTransport`; `MeshSignalingClientOptions.WebSocket` takes
  `MeshSignalingSocketConstructor`; `createBlobStore` takes a
  `BlobTransport`; `adapterFactory` returns a `PeerRelayNetworkAdapter`;
  `openIDB` takes an `IDBOpenFn` that returns `IDBOpenRequestLike`. The
  DOM classes, the `ws` WebSocket and the existing adapters satisfy them.
  The new types are exported from `@fairfox/polly/mesh` and
  `@fairfox/polly/peer`.
- **`createPollyClient<T>` requires `T extends AnyElysia`**, the constraint
  Eden's `treaty<T>` needs. Before, any `T` was accepted and gave a broken
  `Treaty.Create<T>`.
- **`engines.bun` is `>=1.4.4`.**

### Added

- **`onSyncProgress(listener)` on `MeshWebRTCAdapter`**, which returns an
  unsubscribe function. The untyped `"sync-progress"` event still fires.
- **`drop:malformed-sync-message` mesh diagnostic.** `MeshNetworkAdapter`
  now validates the inner message of a verified, decrypted Sync payload.
  A body shorter than its length prefix, a header that is not JSON, or a
  header without string `type`, `senderId` and `targetId` (or with a
  non-string `documentId`) is dropped and emits
  `{ kind: "drop:malformed-sync-message", senderId, reason }`, where
  `senderId` is the signer. Before, a header that parsed was cast to a
  `Message` unchecked and handed to the Repo.

### Fixed

- **A malformed Sync payload threw out of a timer.** The same bodies made
  `MeshNetworkAdapter` throw from its incoming-message listener. With
  sync-yield on (the default) `MeshWebRTCAdapter` emits from a
  `setTimeout`, so the throw was an uncaught exception; with it off the
  base adapter swallowed it silently. Both now take the drop above.
- **Mesh wire input is validated, not cast.** A signalling offer, answer or
  ICE candidate with ill-typed fields, a `peers-present` frame with a
  non-string peer id, and a blob or sync-fragment header with wrong field
  types are dropped. Before, they reached `setRemoteDescription`,
  `addIceCandidate` and the handlers as cast. A blob request with
  `missing: null` now means every chunk.
- **A malformed stored keyring throws.** `deserialiseKeyring` names the bad
  field instead of coercing it; `revokedPeers: "abc"` used to become
  `Set {"a", "b", "c"}`. Absent or `null` collections still read as empty.

## [0.94.0] - 2026-10-22

### Added

- **`polly mutate` reads disable comments.** `// Stryker disable next-line
  <Mutator|all>: <reason>`, `// Stryker disable …` / `// Stryker restore …`
  ranges, and the same directives spelled `// polly-mutate …`. A covered
  mutant is reported `Ignored` with the reason as `statusReason`, as
  verify callsites are. A Stryker project that relied on these comments
  under `thresholds.break` can now move without the covered mutants
  surviving. A comment that covers no mutant, covers only `CompileError`
  mutants, or names no mutator prints a warning
  (`EngineResult.unusedDisableComments`).
- **`pollyMutatePlugin()` from `@fairfox/polly/mutate`.** A `Bun.build`
  plugin that serves the mutated target. The command runner's preload
  reaches Bun processes only, so a command that bundles a page and tests it
  in a browser saw no mutant and every mutant survived. With the variables
  unset the plugin does nothing. `POLLY_MUTATE_FILE` and `POLLY_MUTATE_SPAN`
  are now the documented contract for the command runner.

### Fixed

- **Importing `@fairfox/polly` kept a Bun or Node process alive for ever.**
  The main entry exports `settings`, and `app-state.ts` creates `settings`
  and `currentTab` at module load. Each one opened a
  `BroadcastChannel("polly-sync")`, and an open channel keeps the event loop
  running, so any script, CLI or server that imported the entry never exited
  on its own. This was present in 0.92.1 and 0.93.0. `BroadcastChannelSyncAdapter`
  now calls `unref()` on its channel where the runtime has it. Messages still
  arrive while the process runs. Browsers have no `unref` and do not change.
  A module-level `$sharedState` in consumer code no longer holds the process
  open either. Verified from a cold install of the packed tarball: Bun and
  Node both exit at once, where 0.93.0 was still running at 15 s.

## [0.93.0] - 2026-10-21

### Changed

#### Breaking: preact 11 is required

The `preact` peer range moves from `^10.28.1` to `^11.0.1`; preact 10 is no
longer supported. Upgrade `preact` to 11 in the same change as polly, and pin
it inside polly's range, or polly-ui components resolve to a second preact and
cannot be used as JSX.

- polly-ui imports `HTMLAttributes`, `TargetedEvent`,
  `TargetedKeyboardEvent`, `MouseEventHandler`, `KeyboardEventHandler`,
  `AriaRole` and `CSSProperties` from `preact`, where preact 11 moved them
  out of the `JSX` namespace. `JSX.Element` and `JSX.IntrinsicElements` are
  unchanged.
- `Modal` and `Toast` import `createPortal` from `preact`, not
  `preact/compat`. Loading polly-ui no longer rebinds `onBlur` to `focusout`
  for the whole process.

#### `typescript-7` is TypeScript 7.1.0-beta

- `typescript-7` is a runtime `dependency` of `@fairfox/polly`, so every
  consumer installs `npm:typescript@7.1.0-beta`. The consumer's own
  `typescript` is not affected.
- The `polly mutate` type filter runs on TypeScript 7.1 (`typescript-7` is now
  `npm:typescript@7.1.0-beta`) through the stable `typescript/async` and
  `typescript/fs` entry points, which replace 7.0's `typescript/unstable/*`.
  Verdicts are unchanged: 1,848 of 4,894 mutants on polly's 44 targets, same
  mutant ids (`scripts/mutate-typecheck-parity.ts`). The filter takes 43.7 s
  on those targets against 35.1 s on 7.0.2. The sync API still cannot run
  under Bun.
- The monorepo root `typescript` devDependency moves from 6.0.3 to
  7.1.0-beta. Declaration output is byte-identical (257 files), Elysia stays
  one copy.

#### `polly visualize` omits the remote Structurizr theme by default

Generated DSL no longer ends its styles block with
`theme https://static.structurizr.com/themes/default/theme.json`. That host
no longer resolves, and `structurizr validate` fetches the theme, so every
generated workspace failed validation. Polly's element and relationship
styles are inline. `styles.theme` still emits a theme when set. The removed
line is the only change to generated output.

### Fixed

- **`broadcastFilter` received `{}` for every client.** Elysia parses a JSON
  text frame before the `polly()` ws `message` hook runs; the hook called
  `JSON.parse` on the parsed object, threw, and never stored client state, so
  every filtered client got no effects. `state-update` frames are now stored
  per connection and dropped on close.
- **`broadcastFilter` state type.** The parameter was
  `Record<string, Signal<unknown>>`, but the plugin stores the parsed JSON
  the client sent. A filter that read `state.role.value` type-checked and saw
  `undefined`. The parameter is now `Record<string, unknown>`, and the hook
  stores `state` only when it is a record.
- **`polly()` hooks added `Response` to every consumer route.** The scoped
  hooks returned a bare `Response`, so each route gained `200: Response` and
  every Eden `data` was `T | Response`. `onBeforeHandle` now denies with
  `status(403, "Unauthorized")`, which Eden reports as `error`.
  `onAfterHandle` sets `X-Polly-Metadata` through `set.headers` and returns
  nothing. `@ts-nocheck` is removed from the plugin.
- **`polly visualize` drew test files as external integrations.** A test that
  fetched the project's own server at `localhost` appeared as an external
  system. `IntegrationAnalyzer` now skips test, spec, e2e and story files,
  matched on the path inside the project, so a fixture project under
  `__tests__/fixtures/` still counts.

## [0.92.1] - 2026-10-21

### Changed

#### `polly mutate` against Stryker, re-measured with dynamic coverage and the type filter

`scripts/mutate-parity.ts` on 2026-10-21, both tools in fast mode at
concurrency 6, one after the other, on the four reference targets
(`validation.ts`, `mesh-network-adapter.ts`, `crdt-state.ts`,
`ActionInput.tsx`):

| | Bun engine | Stryker 9.6.1 |
|---|---|---|
| Mutants | 541 | 541 (537 matched, 99.3 %) |
| Wall time | 23.4 s | 1883.5 s (80.3× slower) |
| Score, the 334 matched mutants both tools ran | 76.6 % | 76.6 % |
| Score, every mutant the tool has | 76.7 % | 79.7 % |
| Kills the engine lost | 0 | — |

The two raw scores differ because the engine's type filter rejects 203 of
the matched mutants as `CompileError` and does not run them; Stryker runs
them and scores 84.2 % on that subset, so a mutant that is not a valid
program is counted there as a kill. The gate compares only what both ran.
Criterion 3 of the harness now reads that way; the raw scores stay in the
results file. Engine alone over every `polly.mutate.ts` target: 44 targets,
4,894 mutants, 372.6 s, 78.7 % (fast mode, no cache; 540.5 s before dynamic
coverage). At Stryker's measured 3.5 s per mutant that run projects to
about 4.7 h.

### Fixed

#### The `polly()` Elysia plugin's hooks now run for the consumer's routes

The plugin registered `onBeforeHandle` and `onAfterHandle` on its own
Elysia instance with no scope widening, and Elysia keeps a plugin's hooks
local. `authorization` never denied a route of the app that called
`.use(polly())`; the `X-Polly-Metadata` header, the clock tick and
`effects.broadcast` ran only for the plugin's own `/polly/ws` route. The
plugin now ends in `.as("scoped")`. The after-handle hook also keeps a
`Response` a handler built (status, headers, body) and only adds the
header; before, it serialised the object, including the authorization 403,
to `{}` with status 200. `tests/unit/elysia-plugin.test.ts` drives a
consumer app, with a live listener and a WebSocket client for the
broadcast.

#### `polly verify` no longer models a register helper as a handler

An exported function that writes a `{ verify: true }` signal becomes a
handler named after the function. A `registerHandlers(bus)` helper whose
only writes sit inside the `bus.on` callbacks it registers became a
`RegisterHandlers` action that replayed every nested write with no guard.
A write inside a `.on(...)` or `.addEventListener(...)` callback is now
that handler's write alone.

#### `polly mutate init` output passes `polly lint`

The scaffold wrote every array one element per line, and biome reflows a
short array of primitives onto one line, so the first `polly lint` after
`init` failed. The renderer now inlines an array of primitives that fits in
100 columns. The root biome config excludes `.polly/`, where the mutate
cache lives.

## [0.92.0] - 2026-10-21

### Changed

#### Breaking: Stryker is removed; `polly mutate` runs its own Bun-native engine

`@fairfox/polly/stryker` and `--engine stryker` are gone. `polly mutate run`
mutates with its own engine: `oxc-parser` spans, Stryker's 16 operators with
Stryker's names and rules, one `bun test` process per mutant with the mutant
served by a `Bun.plugin` `onLoad` (no sandbox copy), a scratch cwd per test
process, a result cache, and the same mutation-testing-report-schema output,
so `report`, `decisions` and `verify` read it unchanged. A
`stryker.conf.json` is read for migration only and prints a deprecation
notice; `polly mutate migrate --write` writes the equivalent
`polly.mutate.ts`. Measured against Stryker on polly's targets: 99.3 % of
mutants matched, 0 lost kills, 39.5× faster (`scripts/mutate-parity.ts`).

### Added

#### `polly.mutate.ts`, dynamic coverage, and a type filter for `polly mutate`

- `defineMutation()` from `@fairfox/polly/mutate` types the config
  (`polly mutate init` writes one); `runner: { kind: "command", argv }` runs
  any command per mutant, reaching its Bun processes through `BUN_OPTIONS`.
- Dynamic coverage: one probed pass over every test file decides, per mutant,
  which tests run it; a mutant no test runs is `NoCoverage` without a run.
- Type filter: a mutant the project's TypeScript config rejects is
  `CompileError`, never run (TypeScript 7 through `typescript-7`); 38 % of
  polly's mutants.

#### Contracts as a kill oracle: `requires`/`ensures` under `POLLY_CONTRACTS`

`requires(cond, msg)` and `ensures(cond, msg)` from `@fairfox/polly/verify`
stay runtime no-ops in production. Under `POLLY_CONTRACTS=all` (or `ensures`)
a false condition throws a `ContractViolation` that names the primitive, the
author's message and the call's `file:line`, and records itself on
`globalThis` (`drainContractViolations()`) so a harness can fail the test
even where the message bus swallowed the throw. `polly mutate` sets the
variable on every test process (config `contracts`, flag `--contracts`,
default `all`); the engine preload fails a test that left a violation behind
and `polly bdd run` fails the step. In matrix mode each kill carries
`killedByContract` and `contractOnly`; the report gains a `CONTRACTS` section
(contract-only kills, kills per contract, contracts without teeth); a baseline
that violates a contract stops the run with `TEST VIOLATES CONTRACT` and exit
1. The report's `contracts` block lists every site and violation. Proof:
`scripts/e2e-mutate.ts` (built package) and `scripts/e2e-mutate-contracts.ts`
(examples/todo-list through the BDD runner).

## [0.91.0] - 2026-09-09

### Changed

#### preact, @preact/signals and @preact/signals-core are peers, not hard pins

They were declared twice, in two fields that mean opposite things.
`peerDependencies` said the app supplies them; `dependencies` pinned exact
versions — `preact@10.29.1`, `@preact/signals@2.9.0`,
`@preact/signals-core@1.14.2` — and a package manager honours both. Every
consumer got polly's copy nested under polly and kept its own at the root.

Two copies of preact means two sets of the per-module symbols that carry
component state. A consuming app saw it as
`Cannot read properties of undefined (reading '__H')` at runtime — one repo
recorded a browser suite falling to 2 passed / 64 failed — or, at build time,
as `Two different types with this name exist, but they are unrelated` on
`typeof BRAND_SYMBOL`. The fault stayed hidden for as long as the app pinned
the identical versions polly pinned, because the two copies then deduplicated
to one. Raising either package in the app broke that accidental match.

The three now appear in `devDependencies` for polly's own build and tests, and
in `peerDependencies` for consumers. `@preact/signals-core` joins the peer list
at `^1.14.0`: three shipped files import it directly, `dist/src/client/index.js`
among them, so it has to be declared somewhere, and a peer is what makes it one
copy. `build-lib.ts` already marked `preact` and `@preact/signals` external, so
the built output never carried them — only the manifest claimed otherwise.

Measured in a consuming app with its own `overrides` workaround removed: the
lockfile resolves one version of each, every symlink in the app and under polly
points at the same store entry, and the app's browser tier reads 103 passed / 0
failed with no `__H` error.

**Consumers who relied on polly to install these must now declare them.** Any
app already rendering polly components declared `preact` and `@preact/signals`
already; `@preact/signals-core` arrives transitively with `@preact/signals`.

### Added

#### A `contexts` config key, so a project pays for the contexts it has

The generated model's `Contexts` set was three literal names —
`{background, content, popup}` — chosen when polly modelled a browser
extension. A server, an Electron app or a library paid `fieldProduct^3` for
state replicated across two contexts it did not have. Measured on a two-handler
model: `{background, content, popup}` 38,464 distinct states, `{background,
content}` 4,896, `{background}` 368 — 105x. Absent, the extension default
stands and the generated `.cfg` and `.tla` are byte-identical to before.

### Fixed

#### A debounced write no longer adopts another write's clock

`doUpdate` closed over the local `value` but read `entry.clock` when the timer
fired. The incoming-message handler raises `entry.clock` on every message —
the Lamport `max` runs before the strictly-greater test — so a deferred write
paired this context's value with somebody else's clock, persisted the pair and
broadcast it. Measured in real Chrome: after a reload, a tab read its own local
value back out of IndexedDB under a peer's clock, and a cold third tab settled
on the stale value and stayed there. `clockAtWrite` is now captured beside the
value, at the one moment the two agree.

#### The browser suite and `biome check .` are green again

`Surface > bubble variant` asserted the defect it was written before: `fd871c2`
gave the variant `--polly-surface-bubble` and left the assertion demanding an
empty background. `event-delegation.browser.ts` used an assignment expression
as an `onClose` handler, which `noAssignInExpressions` refuses. Two test files
had been formatted against the repo-root biome config rather than the package's.
Browser suite 46 passed / 1 failed → 47 passed / 0 failed.

## [0.90.0] - 2026-09-08

### Fixed

#### A TLC run had no memory ceiling polly set

`docker run` was passed no `--memory` and the JVM no `-Xmx`, so TLC sized its
heap from `MaxRAMPercentage` — 25% of whatever Docker Desktop was allocated.
The same spec on the same polly version chose 1984MB on one machine and
6000MB on another, and a long run then died mid-check with no TLC error, no
invariant violation and no exit message: the host's low-memory handling killed
it.

`runTLC` now passes `--memory` and, through `JAVA_TOOL_OPTIONS`,
`-Xmx` at 75% of that limit plus `-XX:+UseParallelGC` — the collector TLC
asked for by name in a warning on every previous run. An environment variable
rather than a Dockerfile change, so the setting moves without rebuilding the
`polly-tla` image. The remaining 25% is the JVM's non-heap use, which sits
outside `-Xmx` and inside the cgroup limit, so the JVM throws
`OutOfMemoryError` — which TLC prints — instead of the kernel killing the
container silently. Both that and an exit code of 137 are now reported as
memory failures rather than "Unknown error occurred during model checking".

Measured: `docker inspect` on a running container reports
`HostConfig.Memory=4294967296`, and the heap follows the setting — 683MB at
`1g`, 2048MB at `3g`.

#### The reported state count was the initial-state count

`parseTLCOutput` read `output.match(/(\d+) distinct states/)`. TLC prints two
lines carrying that substring, and the initial-states line comes first, so a
non-global match returned it every time. Three subsystems that exhaustively
explored 116,032, 29,248 and 97,600 states all reported `8 states  ✓ passed` —
`8` being `|PayloadType|`, identical for every generated spec.

The state count is the only figure in polly's output that separates a real
exhaustive proof from a model whose actions are all disabled. A misgenerated
spec in which no handler could ever fire would have printed the same line.

The parse now anchors on TLC's end-of-run summary line, and anchors it to the
start of a line: TLC's first progress report has empty rate suffixes and is
otherwise word-for-word a summary line, so an unanchored pattern would read a
killed run's last progress line as a completed one. Absence of that line is
itself a reading — TLC never reached its own summary, so the statistics are
absent and the column reports `?` rather than `0`.

`states left on queue`, the initial-state count and the search depth are now
carried separately. A run that ends with a non-zero queue is named as not
exhausted, and a run whose distinct states equal its initial states is named
as one in which no action was ever enabled. Neither changes the exit code:
`tier2.boundedExploration.maxDepth` leaves a queue by design.

#### `--estimate` modelled neither the contexts nor the sends the generator emits

The estimator computed `maxTabs + 1` contexts. The `.cfg` writer emits a fixed
`Contexts = {background, content, popup}`, which no config key changes, so the
per-context term was `fieldProduct^2` against a generated `fieldProduct^3`.

The send branching was absent altogether. `UserNext` quantifies over source
context, non-empty target set, tab and message type on every send, so one
in-flight message branches `|Contexts| * (2^|Contexts| - 1) * |Tabs| *
handlers` ways, raised to `maxInFlight`. The estimator used
`permutations(handlers, maxInFlight)` instead.

On a consumer subsystem at 9 handlers and `maxInFlight` 2 it reported ~5,800
states. That model reached 9.6M distinct states in three minutes, was still at
depth 6 with 8M queued, and never terminated. Resizing the subsystem to the
shape that finishes in one second did not move the estimate, because neither
lever entered it.

The estimate is now
`fieldProduct^|Contexts| * (|Contexts| * (2^|Contexts| - 1) * |Tabs| *
handlers)^maxInFlight` — 1.04e8 and 214,326 for those two shapes, against a
measured 97,600 for the second. It remains a lower bound: `ports`, `status`,
`deliveredTo`, `time` and `payload` are not modelled, and the output now says
so. The suggestions name the term that dominates the particular estimate
rather than listing the same three knobs.

### Added

#### `verification.memory`

A docker-style container memory ceiling for the TLC run, beside `timeout` and
`workers`:

```ts
defineVerification({
  // ...
  verification: { workers: 4, memory: "8g" },
});
```

Default `4g` — a fixed value rather than a fraction of the host, so a run is
reproducible across machines. Below `512m` is rejected at config validation
with the minimum named, rather than started. Unset uses the default; there is
no path back to unbounded.

#### `--estimate` reports per subsystem

A config declaring `subsystems` never runs the monolithic model, so
`polly verify --estimate` now prints one block per subsystem plus a summary
table, sized with that subsystem's own state fields, handler list and
`bounds.maxInFlight`.

### Changed

`tools/verify/src/codegen/model-constants.ts` holds the context set, the tab
set and the send-branching factor. The `.cfg` writer and the state-space
estimator both read it, so the two cannot drift apart again — a private copy
in each is exactly what the estimator defect was.

`scripts/e2e-verify-run-accounting.ts` proves all three against one real TLC
run in one real container: the heap moves with `verification.memory`, the
reported count matches TLC's summary line, and the estimate is checked against
the `.cfg` and `.tla` the generator wrote. Each part carries a falsification
gate that recomputes the pre-fix behaviour over the same output, so a
regression shows as the gate going quiet rather than as a green suite. Tier
case `verify.run-accounting` (needs Docker).

## [0.89.1] - 2026-09-07

### Fixed

#### `ActionSelect`'s trigger had no layout container

`.trigger` is one rule with two consumers. 0.89.0 changed it for one of
them: `display: inline-flex` came out, `Select` gained a `<Layout>` to
replace it, and `ActionSelect` — which applies the same class through
Dropdown's `triggerClassName` — kept two bare sibling spans. Its label and
caret became two inline boxes and the caret wrapped onto a second line.
Measured in a consumer at 350px: 42px tall, 134.83px wide, caret 18px below
the label. Every other control in that row measured 40px.

Both components now render the row from one module, so the rule's contract
and the components that must satisfy it live in one file. `Select`'s DOM is
unchanged. `ActionSelect`'s trigger gains a `[data-polly-layout]` element
around its label and caret, and its label carries `data-polly-select-label`
in both the enabled and the disabled branch — prefer that named hook to a
structural selector.

#### A disabled `ActionSelect` was 42px, not 40px

`.trigger` declared no `box-sizing` and inherited `border-box` from the UA's
`button` rule. A disabled `ActionSelect` renders its box as a `<span>`, which
gets no such rule, so its 1px borders sat outside `--polly-control-height-md`.
It also declared no `display`, and a plain inline box ignores `min-block-size`
altogether. The rule now states both. This pre-dates 0.89.0.

### Changed

`e2e-ui-control-metrics` measures five triggers at 1280, 900 and 350px:
height on the size token, the row is a flex or grid container, the label and
caret gap is `--polly-space-sm`, the caret's vertical centre sits within 2px
of the label's, a long label ellipsis-truncates, and a `Select` and an
`ActionSelect` carrying one label agree on both dimensions. Centres and not
tops: a correctly centred caret glyph box sits 2px above the text line box,
while a wrap moves the centre by a whole line.

Five gallery specimens back it — long-label `Select`, long-label
`ActionSelect` enabled, disabled and empty, and a `wide` one. A short label
cannot show the defect: the trigger sizes to its content, stays under
`--polly-control-max-width`, and measures 40px with or without a row. Every
catalogued Select used a short label, which is why this shipped.

## [0.89.0] - 2026-09-07

### Changed

#### The rendered DOM of nine components moved

Arrangement that lived in each component's stylesheet as `display: flex` now
lives in the `<Layout>` those components render. A test or a style that
selects on a component's internal structure may no longer match. The case
that caught it here: two of polly's own showcase tests read the Select
trigger's label as `button > span`, which broke the moment the trigger's
content became a container. That label carries `data-polly-select-label` now
— prefer a named hook to a structural selector.

Affected: `Button` (icon + label), `Checkbox`, `Toggle`, `FileInput`,
`Select`, `Dropdown`, `ConfirmDialog`, `Modal`, `Toast`, `TextInput`'s error
field, and `Collapsible`, whose disclosure arrow is a real `<span>` rather
than a `::before` — no layout container can arrange a pseudo-element.

`Checkbox`, `Toggle` and `FileInput` render `<Layout as="label">`, so no
element is added; the label itself became the container.

#### `variant="bubble"` has a background

It had none, which made it identical to `variant="sunken"` on a sunken
backdrop and to `variant="callout"` everywhere except four pixels of corner.
It takes the new `--polly-surface-bubble`, a 10% accent tint over the surface.

That token is declared in all four palette blocks rather than once on `:root`.
A custom property resolves its own `var()` references on the element that
declares it, so a single `:root` declaration froze the light accent and a
`[data-polly-theme="dark"]` subtree inherited the pale light mix — measured at
1.02:1 against body text. Per palette it reads 15.83:1 light, 13.66:1 dark.

### Added

#### `Button` gains `flush`

A button aligns its box to the grid, so its label sits an inline-padding
further in — measured in a gallery card: caption text at 13px from the card
edge, button box also at 13px, button label at 30px. That is right where a
border draws the box and wrong for a tertiary button beside body copy, where
the padding is invisible and reads as an indent. `flush` pulls the box out by
its own inline padding so the label lands on the text edge. The padding stays,
so the hit target does not change. Inline axis only.

#### `Layout` gains `elementRef`, `onMouseEnter`, `onMouseLeave` and `onKeyUp`

A layout container that cannot take a ref or a handler forces the component
back to writing its own CSS, which is the loophole the css-layout rule exists
to close. The ref is `elementRef` and not `ref`: Preact lifts a `ref` prop off
a function component into the vnode and never passes it through props, so a
plain `ref` was silently dropped.

#### `--polly-surface-bubble`

The chat-bubble fill, listed above.

### Fixed

#### A Collapsible summary put its content on a second row

`.summary` was the UA's `display: list-item`, and a `TextInput` is
`inline-size: 100%`, so it took the whole line and pushed the caret above it.
Measured: 80px against 40px for a plain-text summary. It is a two-track
`<Layout>` now and measures 56px with the field beside the caret.

#### `display: inline-flex` was invisible to the css-layout check

The rule matched `display: flex` and `display: grid` literally. Under that
blind spot polly-ui went from 4 raw flex declarations to 16 in one session
without the reported count moving. The rule matches `inline-flex` now, its
default exempt list is both layout primitives rather than only `Layout`, and
`bun scripts/check.ts css-layout` gates it — it had never run in any gate.
`inline-grid` is deliberately absent: the only occurrence in the repo is
`Layout`'s own `inline` prop.

polly-ui and the extension's own pages are both at zero.

#### The extension build discarded component CSS, then overwrote a page stylesheet

Two defects in `build.ts`, neither visible in its exit code. The TS build
emits a CSS asset for every `.module.css` a component imports and the build
dropped it, so a page rendering a polly-ui primitive got the markup and none
of the rules. And Bun names that asset after one of the entries, which landed
on `dist/devtools/panel.css`; because the CSS step ran before the TS step, the
panel's own stylesheet was overwritten and the page lost its styling. The
component CSS is written to `dist/assets/components.css` and linked from each
page, and the two build steps are swapped.

#### Two gallery ladders could not show what they demonstrate

The radius specimens were sized by their own labels — 46/35/36/28/35px wide by
42 tall — so `full` rendered as a stadium rather than a circle. The shadow
specimens sat on the sunken card, where a soft shadow lands grey on grey. Both
use equal 56px squares now, and the shadows are cast on a plain surface.

## [0.88.1] - 2026-09-07

### Fixed

#### The component registry omitted `Tabs` and `OverlayRoot`

`parseComponentNames` in `scripts/build-polly-ui-registry.ts` matched
`/export\s+\{\s*(\w+)/` and kept the capture only when it began with a capital
letter. It therefore read the first member of each export brace and dropped the
whole block whenever that member was not the component. Biome sorts named
exports alphabetically, which led two of them with something else:

| Export in `index.ts` | First member matched | Result |
| --- | --- | --- |
| `export { type Tab, Tabs, type TabsProps }` | `type` | `Tabs` lost |
| `export { getOverlayRootNode, OverlayRoot }` | `getOverlayRootNode` | `OverlayRoot` lost |

Both components have been exported and absent from `pollyUiComponents` since
the registry was first generated. Regenerating never helped, because the parser
produced the same result every time.

The parser reads every member of each block now, keeps the value exports whose
name begins with a capital, and resolves an `X as Y` re-export to `Y`.
`pollyUiComponents` goes from 26 entries to 27 and matches the export list
exactly.

Anything reading the registry was affected. The gallery's coverage gap-check is
the case in the repo: it asks the registry which components need a specimen, so
it could not have reported a missing specimen for either component.

Two tests read `index.ts` and compare it against the generated registry in both
directions, so a component the parser loses fails the suite, and so does a
component added to the barrel without regenerating.

## [0.88.0] - 2026-09-06

### Fixed

#### Controls read the control-height ladder, so a row of them lines up

`--polly-control-height-sm|md|lg` shipped from the first release and nothing
read it. Height was derived from font size plus padding instead, so controls
that belong side by side did not match. Measured in Chrome at a 16px root:

| Control | Before | After |
| --- | --- | --- |
| `Button` (normal) | 37.19px | 40px |
| `Button` (small / large) | 26.8 / 47.59px | 32 / 48px |
| `Button` (circle) | 36px | 40px |
| `TextInput` | 42px | 40px |
| `Select` trigger | 40px | 40px |
| `Dropdown` trigger | 42px | 40px |
| `FileInput` | 54px | 40px |
| `Tabs` tab | 35px | 40px |
| `Checkbox` / `Toggle` row | 25.78px | 40px |

Every control now sets `min-block-size` from the ladder, re-based to
32/40/48px, and takes its corner from one new `--polly-control-radius`
(buttons cornered at 4px against the fields' 8px before). Vertical padding is
zero on single-line controls — the flex box or the native input centres the
text — so moving a height token moves every control together and never
re-cuts the text position.

`ConfirmDialog`'s buttons, `Modal`'s close button and `Toast`'s close button
were hand-rolled with their own metrics; they join the same contract.

A consumer who overrode the old derived heights in app CSS should delete
those rules and set the tokens instead.

#### `Button` centres its own content

`.btn` was `display: inline-block`, which cannot centre on the block axis and
cannot space an icon from its label. It is `inline-flex` with a `gap` now. The
nested `<Layout>` grid that icon buttons used to need is gone: the icon and
the label are the button's own flex children, in `.icon` and `.label` spans.

Anyone selecting `[data-polly-layout]` inside a Button will no longer find it.

#### `Tabs` no longer spreads across its container

The internal `<Layout>` is 100% wide, so its `repeat(N, auto)` tracks
stretched and four tabs sat evenly spaced across the whole width. The tracks
pack to the inline start; the nav still scrolls on overflow.

#### The native checkbox box is 18px, not the UA's 13px

`--polly-checkbox-size` sizes both `Checkbox` and the `Select` option check.
`Checkbox` and `Toggle` also arrange with `inline-flex` and a `gap` rather
than two `vertical-align: middle` siblings, so the box and its label stay
centred on each other at any font size.

#### `color-scheme` is declared, so native controls follow the palette (polly#179)

`polly-ui` shipped a complete dark palette but never declared the CSS
`color-scheme` property, so the UA kept rendering its own controls light: a
date picker was a white box with black digits on the `#14171c` surface, and a
checkbox was a white square. Computed `color-scheme` on the root read
`normal`.

`theme.css` now declares `color-scheme: light dark` on `:root`, and `light` /
`dark` under the matching `[data-polly-theme]` selectors, all inside
`@layer polly-defaults` so a consumer still overrides them. A forced-light
subtree on a dark page renders its native controls light, and the reverse.

#### The showcase example's visual baselines captured an unstyled page

`examples/showcase/tests/visual/run.ts` bundled `src/index.tsx` alone. That
file imports no CSS, so the build emitted no CSS output, the `<link>` rewrite
fell back to a path the test server 404s, and the page rendered with no polly
stylesheet at all — buttons 21px tall with square corners. All 64 committed
baselines were screenshots of that page, and had been passing against it.

`showcase.css` is a second build entrypoint now and the runner exits non-zero
when the build emits no CSS. `showcase.css` also imports
`@fairfox/polly/ui/components.css`, which it never did: it pulled in the
tokens and the structural sheet but none of the component rules that read
them. Baselines regenerated against a styled page.

### Added

#### New theme tokens

| Token | Default | For |
| --- | --- | --- |
| `--polly-control-radius` | `var(--polly-radius-md)` | one corner for every control |
| `--polly-control-padding-sm\|md\|lg` | `var(--polly-space-md\|lg\|xl)` | button inline padding, tracking the height ladder |
| `--polly-field-padding` | `var(--polly-space-md)` | field inline padding |
| `--polly-checkbox-size` | `1.125rem` | the native checkbox box |

`--polly-control-height-sm|md|lg` change value: `1.75/2.25/2.75rem` becomes
`2/2.5/3rem`.

#### `ui.control-metrics` — control geometry measured in a real engine

`scripts/e2e-ui-control-metrics.ts` boots the gallery through
`serveGallery()`, the path `polly gallery` runs, and asserts each control's
measured height against its rung, that the default-size controls share one
height, that they share one corner, and the three `color-scheme` values.

The defect above was invisible to 1913 unit tests, which cannot do layout,
and to 65 visual baselines, which were passing on an unstyled page. The
harness is falsified: moving `--polly-control-height-md` or removing
`Button`'s `min-block-size` each fail with the control name and the pixel
value.

## [0.87.0] - 2026-09-01

### Fixed

#### `Modal.Root`'s overlay effect no longer re-runs on every render (polly#177)

`onClose` sat in the effect's dependency array. Consumers pass an inline
closure, so the prop had a new identity on every render and the effect tore
down and re-installed each time: `popOverlay` + `pushOverlay` wrote the
module-level overlay signal twice per render, and the focus trap moved focus
twice. The signal write re-rendered its subscribers, each render produced the
next closure, and the cycle fed itself — an unbounded render loop that pinned
the browser's main thread at 100% CPU and stopped every timer in the page.

The effect now reads the latest callback through a ref, so its dependencies
are only the values that genuinely re-open the overlay. The registered entry
still calls the newest `onClose`, not the one captured at mount.

Any app whose `<Modal.Root onClose={() => ...}>` takes an inline closure — the
normal way to write it — was affected. Measured on the reported repro, 20 runs
per arm: 13 hangs before, 0 after.

`Modal`'s compound parts and the focus trap had no tests; they now have 22.

### Added

#### The browser runner diagnoses a page that stops reporting (polly#177)

A stalled file said only "the in-page suite never reported" and counted as a
single failure, so the tests it held vanished from the run's totals. A 9-test
file that stalled on its 4th test reported `1 failed`, and the tier's count
silently lost 9 tests.

`polly test:browser` now:

- probes whether the page's main thread still answers, so a runaway loop in
  the code under test reads differently from a suite that never finished;
- takes per-test progress from the page, names the test it stalled in, and
  counts the tests that never ran, so the tier's total equals the number of
  tests in the files;
- holds navigation to the same per-file deadline, so a file whose module scope
  loops is diagnosed rather than failing with a 30s navigation timeout;
- gives each file its own browser context, bounds teardown at 5s, and
  relaunches a browser whose connection has died, so one stall cannot fail
  every later file.

```
timed out after 8000ms - the page never yielded its main thread, so JavaScript
is still running. That is a runaway loop in the code under test, not a stalled runner.
  stalled in: runaway > never yields the main thread
  2 of 3 tests never finished (1 passed, 0 failed before the stall)
```

Set `POLLY_BROWSER_STACK=1` to also print the stack a wedged page is
executing, mapped through the bundle's inline source map to the author's own
file and line. It is opt-in because the debugger domain must be enabled before
the page starts work — it is dispatched to the main thread, so it cannot be
sent once that thread is spinning — and that costs V8 some optimisation on
every run.

## [0.86.0] - 2026-08-31

### Added

#### Ephemeral listen ports for tests (`@fairfox/polly/test`)

`resolveListenPort(app)` and `resolveWebSocketPort(wss)` read back the port the
kernel assigned after a `.listen(0)` or `{ port: 0 }` bind, on the two server
shapes polly binds — Bun/Elysia and `ws`. `retryOnPortInUse(start)` covers the
one case port 0 cannot: a port that must be known before the server starts,
such as a restart on the same port. It fails with the bind error rather than a
downstream timeout.

#### The tier runner reports how much of its budget a case used

A case that finishes at or above 70% of its timeout reports the margin on its
result line, and `test-results/tiers.json` now carries `timeoutMs` beside
`durationMs` for every case:

```
✓ coverage › coverage.enforce  154235ms — 86% of its 180000ms timeout budget
```

`BUDGET_WARN_FRACTION`, `budgetUse` and `formatBudgetUse` are exported from the
tiers index.

#### `check typecheck-examples`

Runs `tsc --noEmit` in every example workspace holding a tsconfig and reports
every failure, not just the first (2.5s for 15 workspaces). Part of
`bun run check all` and the `static` tier. A new example is picked up from its
tsconfig with nothing to register.

### Fixed

#### A timed-out docker run no longer leaks its container (polly#173)

`--rm` is a *run*-time contract: the daemon removes the container when it exits.
A container that stalls during creation never starts, so it never exits, so
`--rm` never fires — and the runner's only cleanup lever was `proc.kill()` on
the local `docker` client, which does not touch the container on the daemon.
With no `--name` there was no handle left to remove it by, because the client
that knew the id had been killed.

Each orphan degrades subsequent container creation, so one stall produced more
stalls and more orphans. Measured on the SANY suite, same code and same machine:
with a single orphaned `Created` container present, **4 fail / 4148s**, with
individual tests reporting elapsed times over 1,000,000ms against a 5,000ms
bound and a different subset failing each run; after `docker rm -f` of that one
container and nothing else changed, **40 pass / 21.8s**. A 190x wall-clock
difference. The shape is the worst kind — it reads as flake, so the natural
response is a retry, and a retry adds another orphan.

Every `docker run` this repo starts is now named (`polly-tla-<kind>-<pid>-<n>-<uuid>`;
a `Date.now()` name is millisecond-granular and two minted in the same tick
would make the timeout path remove the *wrong* container). The timeout arm
removes by that name, best effort, and uses SIGKILL for the client — `docker
run` attached to a container does not reliably stop on SIGTERM, and a live
client holds the pipes open. A sweep for orphaned `Created` containers runs once
per process, recovering from a hard kill where no timeout handler runs at all.
The same fix is applied to the Structurizr export runner in `polly visualize`.

#### A refused message no longer wedges the router (polly#171)

`requires()` was compiled into the DELIVERY action rather than into a guard the
router could route around. With the port connected and the precondition false,
the THEN arm of the delivery condition was false and the ELSE arm was
unreachable — its condition had already succeeded — so `\E target` had no
witness and `UserRouteMessage` was DISABLED. The message stayed `"pending"` for
ever and no action in the model could move it.

Nothing observed that. Every generated property is a SAFETY property, and a
safety property is true of a system that does nothing at all, so a spec in which
routing has stopped verified identically to one in which it works.

The delivery condition now carries `ENABLED StateTransition(target, msg.msgType)`,
so a refused message takes the ELSE arm and is marked `"failed"`. This ships
on by default: it costs nothing, because the refused successor was already
reachable by the disconnected path.

It reproduces in this repo, not only downstream. `examples/minimal` has the
shape exactly — `requires(user.value.active === true)` on `PING` — and adding
the guard moved its model from 120 to 52 states as the wedged-pending branch
collapsed.

`README.md` claimed "If a `requires()` can be violated … TLC finds the exact
sequence of steps that triggers it." That was false and now says what actually
happens.

#### Opt-in liveness: `liveness: true` (polly#171)

A new config key, per config or per subsystem, adds the property
`NoMessageStaysPending` — every message that reaches the router is eventually
delivered, failed or timed out — and the routing fairness it needs:

```tla
/\ \A i \in 1..MaxMessages : WF_allVars(UserRouteMessage(i))
```

`WF_allVars(UserNext)` alone asks only that SOME step happen, which a port
connecting and disconnecting for ever satisfies while a message sits pending.
The quantifier ranges over the CONSTANT `1..MaxMessages`; TLC refuses a temporal
formula whose quantifier ranges over a variable. Both sides are guarded with
`Len(messages) >= i`, because TLC evaluates the property in states reached
before message `i` exists. Weak fairness is enough, and only because the
delivery condition above is now total.

`scripts/e2e-verify-liveness.ts` runs the falsification matrix. Both halves are
load-bearing:

| mutation | TLC |
|---|---|
| none | passes |
| drop `ENABLED StateTransition` | violated — the wedge |
| drop the routing-fairness conjunct | violated — port-flap cycle |

**Off by default, because it is expensive.** Measured on `examples/minimal`
(`maxInFlight: 2`), same build: **35.7s off, 285.0s on — 8.0x.** At
`maxInFlight: 1` the same model costs 1.6s against 3.4s with an identical
29,248 distinct states, which is the expected shape: fairness restricts infinite
behaviours only and leaves the reachable graph alone. Cost grows steeply with
`maxInFlight`.

**Limitation.** Generated specs also declare a CONSTRAINT to bound the state
space, and TLC warns that state constraints during liveness checking are
dangerous (Specifying Systems 14.3.5). A violation reachable only beyond the
bound is not found. Read a green liveness run as "no wedge within the bounds",
not as a proof of progress.

#### Three of the four checked-in TLA+ models could not be run (polly#172)

`specs/README.md` documents `tlc MessageRouter.tla -config MessageRouter.cfg`.
Nothing in the repo ran it, and it did not work: the `CONSTRAINT` clause held an
inline expression where TLC requires a defined operator, so TLC stopped before
exploring anything. `MeshState.cfg` and `PeerState.cfg` carried the identical
defect — the issue named only `MessageRouter`; a new harness found the other
two.

Both `MessageRouter` properties also quantified over `1..Len(messages)`, a
VARIABLE, which TLC refuses outright. They are now bounded by the constant
`1..MaxMessages` and guarded with `Len(messages) >= i`, and `Spec` carries
per-message routing fairness.

Made runnable, `ConnectedEventuallyDelivers` turned out to be **false**: TLC
produces a two-step counter-example in which a target that is connected when the
message is sent disconnects before routing, so the message fails rather than
delivers. The property had been written as documentation of intent and never
executed. It now states what is true — delivered, or a target stopped being
connected — and still forbids a message sitting pending while its ports stay up.

`scripts/e2e-verify-checked-in-specs.ts` keeps every checked-in `.tla`/`.cfg`
pair runnable. It caps each run on the wall clock rather than checking the model
exhaustively: the defect class is TLC rejecting the configuration, which is
reported in the first seconds, and the real `MessageRouter.cfg` runs past 1.7M
distinct states. `specs/README.md` now documents small constants that check both
properties in under a second.

#### The dead `@invariant` JSDoc path is gone (polly#168)

`TLAGenerator` extracted `@invariant` JSDoc tags only when constructed with
`enableInvariants: true`, a flag no production call site ever set, so the path
had never run outside its own unit tests. It carried three defects that would
have surfaced the moment it did:

- a multi-line description emitted only its first line with a `\*` marker, so
  every line after it landed in the module as bare prose and SANY rejected it;
- generic invariant names used `Math.random()`, so the artefact written to
  `specs/tla/generated/` differed from itself run to run with no source change;
- `@requires` and `@ensures` JSDoc tags became GLOBAL invariants. A precondition
  is not an invariant, so a consumer using that common tag would have got false
  violations.

`capabilities` (polly#160) already delivers config-declared invariants through a
live, validated path that supplies its own name, so the extractor is removed
rather than repaired — about 200 lines, plus the `AdapterVerificationConfig.invariants`
field that was unreachable even at the type level, since `defineVerification`
accepts a different declaration that never had it.

The multi-line description defect was **live**, not dormant: it reaches
production through a capability's `message`. That is fixed, and covered.

`enableTemporalProperties` remains an unwired opt-in of the same shape. It is
kept because the liveness work above renders through `TemporalTLAGenerator`, and
is now documented as unreached rather than left to look load-bearing.

#### Aliased signal reads in object-literal updates (polly#169)

Since polly#147 a translatable object-literal initializer is captured verbatim
and translated at codegen time. The capture took source text out of the function
that gave its identifiers meaning and handed it to a translator that resolves
signal references by shape, not by binding — so a handler reading through a
local alias produced a name that did not exist:

```ts
const state = offlineQueue.value;
offlineQueue.value = { ...state, unsyncedChanges: state.unsyncedChanges + 1 };
```

`state.unsyncedChanges` matched the translator's framework-conventional `state.`
rule and became `contextStates[ctx].unsyncedChanges`, while the record carries
`offlineQueue_unsyncedChanges`. TLC aborted mid-run with `unexpected exception`,
a message that points at nothing. Under any other alias name (`const q = ...`)
the identifier reached SANY unbound. Either way the field held its initial value
in every reachable state, so a counter looked like a passing model of something
no action moved.

Aliases are now resolved at capture time, in the extractor, where the binding is
still visible — keyed on the assignment's own enclosing function, because an
object literal is reached by two walks and only one maintains extractor instance
state. The rewrite is driven by AST node positions rather than a regex over the
text. Only `const <name> = <signal>.value` is recognised: destructuring, a
reassigned `let`, and an alias of an alias are left untranslated and warned
about, because a wrong entry rewrites into a field that *does* exist, which is
worse than one that fails loudly.

#### A single ternary is translated instead of dropped (polly#170)

polly#147 excluded conditional expressions on the grounds that they translate
unreliably. The exclusion was both too strict and too loose.

Too strict: `translateTernary` does handle a single comment-free ternary
correctly, so `syncState: state.syncState === 'synced' ? 'pending' : state.syncState`
generated an action that left the field `UNCHANGED` — the same silent-stub shape
polly#147 fixed for arithmetic. A queue subsystem's whole `synced -> pending`
transition was absent from the model while the run stayed green.

Too loose: the kind checks admitted `ParenthesizedExpression` and
`BinaryExpression`, so a ternary nested inside either — and a call nested
anywhere — was captured. `{ x: (a ? 1 : 0) }` reached the regex and produced
`IF (a THEN 1 ELSE 0)`, unbalanced parentheses that SANY rejects.

A ternary is now admitted when it is the whole expression, one level deep, and
carries no comment; parentheses are unwrapped before the depth check, since a
nested ternary is normally written `a ? (b ? c : d) : e`. A call or a nested
ternary anywhere in the subtree is rejected. A guard runs the generated spec
through SANY, because asserting on the text cannot catch unbalanced parentheses.

#### A dropped object-literal property now warns unconditionally

The `[WARN] dropped object-literal property` line was `POLLY_DEBUG`-gated, so
in normal use an assignment vanished in silence and every property written over
the field held vacuously. polly#144 already set the precedent that silent
dropping is the core failure mode and its warning should be unconditional. The
message now also carries the offending expression, not just its node kind.

#### 994 tooling tests ran in no tier at all

The `unit` and `integration` tiers execute with `cwd: packages/polly/tests`, so
everything under `tools/*/src/**/__tests__` was invisible to `bun run test`,
`test:all` and the pre-commit hook — 994 tests across 58 files, including the
codegen, translation and extraction suites that are the only guard on
`polly verify`'s correctness. A new `tools` tier runs them (18.9s; it is in
`--all`, and kept out of the default inner loop so that stays at ~23s).

`sany-integration.test.ts` was worse than orphaned. It drives real containers
with no docker gate, and `validateSpec` swallows a spawn failure into
`{ valid: false }` — so with docker absent its ~20 "expect invalid" tests passed
for the wrong reason while the "expect valid" ones failed. It now skips. The
real-container suites run in the `verify` tier, which already requires docker;
`SKIP_DOCKER=1` keeps them out of the fast path.

#### Random listen ports made the integration tier fail unreproducibly (polly#174)

Eight files drew a listen port as `30000 + Math.floor(Math.random() * 10000)`
with no retry and no port-0 bind. 27 of those draws run in one `bun test`
process: a **3.45% self-collision probability per integration run** (birthday
bound, `1 - exp(-n(n-1)/2N)`), and a lower bound at that — it counts only the
suite colliding with itself, not with Docker, dev servers, or anything else
holding a port in 30000-39999.

A collision fails `listen()`. Observed across three `--all` runs on one machine,
one day: pass 4633ms, **fail 10776ms**, pass 5807ms; the failing tier then
passed 5/5 standalone and 3/3 through the runner. The shape reads as flake, so
the natural response is a retry, which narrows the window instead of removing
it.

Port 0 asks the kernel for a free port and the server owns it from the moment it
is assigned, so there is no window for another process to win. All 27 call sites
in `tests/integration` use it, as do `withRelay`, the browser runner's
39000-window, `peer-state-demo`'s 34000-window, and three mesh examples'
40000-window. Only the reconnect test retries, because its restart must reclaim
the same port for the client that is reconnecting to it.

Two copies of the integration suite now run at once, 66/66 each. The previous
code failed that by construction.

#### `coverage.enforce` ran at 83-86% of its timeout budget (polly#175)

The case re-runs the whole unit suite under `--coverage`, so its cost tracks
that suite's size (1863 tests) against a fixed 180s cap. Measured on one
machine, same commit range: 150.0s, 154.8s, **179991ms — timed out**, then
154.2s in isolation immediately afterwards with no code change. It failed an
`--all` run that had no coverage regression in it.

The budget is now 360s — 2.3x the slowest clean run, leaving it at 43% duty —
with the measurements recorded beside the value. Raising the number alone would
only move the next silence, so any case above 70% of its budget now says so.

#### Two `@fairfox/polly/client` types contradicted their own documentation

`src/client/wrapper.ts` opens with `// @ts-nocheck` for its optional peers
(elysia, `@elysiajs/eden`), so neither its bodies nor its exported signatures
were checked. Two were wrong, and both had reached the published `.d.ts`:

`createPollyClient<T extends Record<string, unknown>>` forwards `T` to eden's
`treaty<T>`, which constrains it to an Elysia app type. No Elysia app satisfies
`Record<string, unknown>`, so the doc comment's own
`createPollyClient<typeof app>` could not compile. The constraint is dropped.

`ClientEffectConfig.client` was required, so a broadcast-only route had to
declare a handler nothing calls — the server plugin reads `broadcast` alone and
the handler runs in the client wrapper from its own `clientEffects` map. It is
now optional, with a named `ClientEffectHandler` type exported from
`@fairfox/polly/elysia`.

Both are widenings, so no existing caller breaks.

#### Twelve example workspaces typechecked nowhere, and four had rotted

`bun run test:examples` covers three examples and the static gate covers
`packages/polly`; everything else under `examples/` was checked by nothing.
Three workspaces failed on one boring error that hid everything behind it — a
tsconfig naming `bun-types`, a package installed nowhere in the repo, so `tsc`
exited on TS2688 and nobody read past it.

Fixed by class: `"types": ["bun"]` in six tsconfigs; a tsconfig for the
workspace that had none; undeclared imports declared
(`@automerge/automerge-repo`, `@preact/signals-core`, `@elysiajs/eden`); preact
raised into polly's `^10.28.1` peer range, below which polly-ui components
resolve to a second preact and cannot be used as JSX; `@elysiajs/eden` 1.4.9,
below which every route degrades to the string `"Please install Elysia before
using Eden"`.

The largest was one Elysia copy per typescript resolution: Elysia declares
`typescript` as a peer dependency, `packages/polly` is on 6.0.3 and the examples
were on 5.9.3, so every `.use(signalingServer(...))` failed with `TS2769`
naming two `node_modules/.bun/elysia@1.4.28+<hash>` paths. The five workspaces
importing `@fairfox/polly/elysia` now pin polly's typescript, and
`blob-share/server` drops the `as any` that was hiding it.

Two example test files used `describe.skipIf(() => flag)` with the flag set in
`beforeAll`. Bun evaluates `skipIf` when it collects the file, so the flag was
still false and both suites skipped unconditionally. Probing at module scope
made six tests run for the first time.

## [0.85.0] - 2026-06-21

### Added

#### Model coverage: off-surface state mutators

`polly verify` now reports model coverage against the declared `state` schema —
the writer set of every field, and the writes a green TLC run cannot see. The
new gap class is the **off-surface mutator**: a verified-state write outside
every modelled handler body — a class or object method, a non-exported
function, or a closure that sets `signal.value` directly. It is the literal
`register()` shape — a capability granted off the message bus, for which the
model has no transition, mutation testing has no modelled line to mutate, and
(when a real handler also writes the field) the unwritten-field signal stays
silent. Coverage folds the off-surface writer into that field's writer set, and
`polly verify --strict` fails closed on it before the TLC pass, so an unmodelled
write cannot pass with a green check.

The verifier reports rather than auto-models the write: synthesizing a TLA+
action for an unguarded mutator with no dispatch entry point would be unsound.
The decision is recorded in `tools/verify/OFF-SURFACE-MUTATORS.md`. Test and
feature files are excluded; undeclared signals are not reported.

#### Witnesses for hand-written TLA+ specs (`customTLAPaths`)

A subsystem may bind its BDD scenarios to its own `.tla`/`.cfg` under
`customTLAPaths` instead of the spec polly generates from handlers. Its
reachability and `@forbidden` witnesses extend that module — reading its
top-level variables, BDD field names mapped through `fields`, under a bare
invariant with no `Contexts` quantifier — and skip generated-spec verification.
With no binding set, the generated path is untouched.

## [0.82.0] - 2026-06-16

### Added

#### `polly gallery`: a one-page catalogue of every polly-ui primitive

`polly gallery` serves a single scrollable page that renders every polly-ui
component in its configurations — tones, sizes, states, the form controls, and
the portalled overlays — so a consumer can see the whole library at once, and a
reviewer can sweep it for accessibility or visual regressions in one place.
`polly gallery --build <dir>` writes the same page as static files; `--port`
and `--open` control the dev server.

The catalogue is registry-enforced: a check fails if any component in the
generated registry lacks a section, so a new primitive cannot ship without its
specimen. The page also doubles as the render surface for the project's first
visual-regression baseline, captured end to end through the real CLI by
`scripts/e2e-gallery.ts`.

### Fixed

#### Collapsible no longer collapses when you type in an editable summary

A text field placed inside a `Collapsible` summary used to toggle the
disclosure on every Space — and Enter — because Chromium activates a
`<summary>` on the key-up even when a nested input holds focus. `Collapsible`
now cancels that default for text-entry targets only: typing is untouched, and
buttons, checkboxes, and the bare summary keep their own keyboard behaviour.

## [0.79.0] - 2026-06-13

### Added

#### polly-ui: clearable selects, typed and validated inputs, hover tooltips

`Select` gains an opt-in `clearable` prop (single-select): it prepends an
option labelled with the placeholder that returns the selection to empty — the
"Any …" affordance an optional filter needs, since otherwise a single-select is
a trap with no path back to unset. Option rows now carry `role="option"` and
`aria-selected`, and the listbox is marked `aria-multiselectable` in multi mode.

`TextInput` gains `inputType` (`email`, `number`, `date`, and friends) plus
`min`/`max`/`step` on the single-line variant, so a filter or form field gets
the right keyboard and native validation instead of being unvalidated free
text. A new `error` slot renders a message beneath the field, links it via
`aria-describedby`, and marks the field invalid — but only when supplied;
without it the primitive stays a bare native element, unchanged for consumers
that own their surrounding structure.

Every interactive control now surfaces a native hover tooltip from the shared
level. `Button` derives its `title` from the visible text label, then the
`aria-label`; `Select` and `ActionSelect` show the current selection on the
trigger, so a truncated trigger still reveals its full value on hover. `Badge`
and `TextInput` gain an opt-in `title` for explaining an abbreviated chip or a
field hint.

### Changed

#### polly-ui: an icon-only `Button` requires an accessible name

`ButtonProps` is now a discriminated union on content. A button with a text
`label` is unchanged. An icon-only button — `icon` with no text label — requires
`aria-label` at the type level, so an unnamed icon button no longer compiles and
its tooltip is derived from that same name. No existing call site is affected;
every button today carries a label.

## [0.78.0] - 2026-06-03

### Added

#### Capability and coupled-field checks for the verifier (polly#160)

`defineVerification()` gains two opt-in, backward-compatible keys that catch "a
capability granted without its precondition" — an omission spread across
handlers that mutation testing, by construction, cannot find: it mutates code
that exists, and this class of bug is a statement that was never written.

`capabilities: [{ name, enabledBy, requires }]` desugars to a TLA+ safety
invariant `enabledBy ⟹ requires`, checked at every reachable state. When some
path enables the capability without establishing its precondition, TLC reports
the violation with a counterexample trace. The implication reuses the existing
expression translator, and capability expressions are validated up front — a
bare identifier that would silently produce a vacuous invariant is rejected, as
is a reference to a field absent from the modelled state.

`coupledFields: [[fieldA, fieldB]]` is the fast, static companion: a warning when
a single handler writes a strict subset of a field group (one half of a pair
without the other). It never fails verification — a legitimately staged
transition trips it — so it is a hint, while the capability invariant is the
sound, whole-state proof.

## [0.77.3] - 2026-06-01

### Fixed

#### Persisted state merges with defaults on hydration (polly#158)

`$persistedState`/`$sharedState` hydration replaced the signal value with the
stored blob outright. A state shape that gained a field over time rehydrated
that field as `undefined` for any user whose persisted value predated it,
crashing consumers that indexed or iterated it — a `Cannot read properties of
undefined` that only reproduced on a cold load. Hydration now reconciles the
stored value against the current defaults: plain objects shallow-merge so keys
added since the value was persisted inherit their defaults, while primitives and
arrays are still replaced wholesale. The merge runs before validation, so a
single missing optional key no longer makes the `validator` discard the user's
entire persisted state.

#### Text assets served with `charset=utf-8` (polly#157)

A text asset served without an explicit charset is decoded by the browser as
Latin-1, turning a UTF-8 glyph into mojibake — and an HTML `<meta charset>` does
not govern externally-linked assets. Polly's serving surfaces now declare
`charset=utf-8` on text content types: the PWA template dev server (scaffolded
into consumer apps), the `visualize` viewer (HTML page, DSL source, SVG
diagrams), and the e2e-mesh consumer server.

#### Browser test runner no longer deadlocks on CWD or hangs (polly#159)

Spawning the browser runner with a working directory above the package
containing the tests deadlocked: a file printed `running …` and never reported.
Three causes are fixed. `exposeFunction` is now awaited before `goto`, so a page
that calls `__pollyReport` before the binding finishes wiring no longer loses
its result silently. The Automerge base64 redirect path is resolved from polly's
own install (via `import.meta.dir`) rather than `process.cwd()`, so a dependency
hoisted elsewhere in a consumer monorepo no longer yields a broken bundle. And a
per-file timeout (default 60s, override with `POLLY_BROWSER_TIMEOUT_MS`) fails
the file instead of hanging the whole suite forever.

## [0.77.2] - 2026-05-28

### Added

#### `assertNever` exhaustiveness helper (polly#142)

`@fairfox/polly/guards` gains `assertNever(value: never): never`. Placed in a
`switch` `default` arm over a discriminated union, it turns a forgotten variant
into a compile-time error — `value` is only assignable to `never` once every
case is handled — and throws at runtime as a backstop for values that reach the
arm from outside the type system.

#### WCAG contrast helpers for theme tests (polly#141)

A new `@fairfox/polly/test/contrast` export ships the WCAG-defined answer to
"does this pass contrast", so theme tests stop re-deriving it (and stop falling
into the channel-average and transparent-background traps). It provides
`relativeLuminance`, `contrastRatio`, `parseColor` (hex, `rgb()/rgba()`,
`hsl()/hsla()`, `transparent`, named colors), `compositeOver`,
`effectiveBackground` (walks the ancestor chain past transparent layers), and
`assertContrast(element, { min, against })` with a readable failure message. The
pure functions are transport-agnostic (Node and `page.evaluate` alike); the DOM
helpers read `getComputedStyle`.

### Fixed

#### Regression test for the dropdown reopen fix (polly#140)

The close-then-reopen bug on the last `[data-overlay-id]` popover was fixed in
0.75.3 but had no regression test. One now guards both halves of that fix —
`closeTopOverlay()` only acting on open overlays, and the `mousedown` handler
ignoring `button[popovertarget]` invokers — so the fix can't silently regress.

## [0.77.1] - 2026-05-28

### Fixed

#### Verifier translates arithmetic RHS in object-literal signal updates (polly#147)

A signal update written as an object literal —
`signal.value = { foo: <expr> }` — ran its property initializers
through a literal-only extractor, so any non-literal right-hand side
(arithmetic, a field reference, an index access) was silently dropped
and the generated action became an `UNCHANGED` stub. The canonical
mint/revoke counter, `signal.value = { outstanding: signal.value.outstanding + 1 }`,
left `outstanding` pinned at its initial value, so a `>= 1` ensures
could never be satisfied and TLC reported a real-looking property
violation that was really an extractor gap. Translatable initializers —
arithmetic, member/index access, parenthesized and unary forms — are now
captured and translated to TLA+ at codegen time, mirroring how
`state.foo += 1` keeps its right-hand side, so a bounded counter
produces a real `EXCEPT` update and its `EnsuresAfter_*` step-property
is checkable again. Call and conditional expressions remain unsupported
and are surfaced as a `POLLY_DEBUG` warning rather than silently dropped.

## [0.77.0] - 2026-05-28

### Added

#### Stryker ignorer for verify primitives (polly#143)

A new `@fairfox/polly/stryker` export ships a Stryker `Ignore` plugin
that excludes mutations inside `requires`, `ensures`, `invariant`,
`stateConstraint`, `forAllPeers`, and `somePeer` callsites. These
primitives are runtime no-ops — compiled away in production,
translated to TLA+ assertions in verification — so a mutation inside
one cannot be observed or killed by any test and always survives. On a
downstream project mutating six state-machine specs that noise alone
dragged the mutation score to 21%. Consumers add the plugin and ignorer
to their config:

```json
{
  "plugins": ["@fairfox/polly/stryker"],
  "ignorers": ["polly-verify"]
}
```

or spread the exported `pollyStrykerPreset` into a `stryker.conf.mjs`.
Set `"polly": { "excludeVerifyCallsites": false }` to keep the plugin
listed but disabled. `scripts/e2e-stryker-verify.ts` drives a real
Stryker run through the plugin loader and instrumenter, with a
falsification gate that confirms the survivors return when the flag is
off.

### Fixed

#### Verifier no longer drops non-identifier message handlers (polly#144)

The TLA+ generator silently discarded every handler whose `messageType`
was not a bare TLA+ identifier — HTTP routes like `POST /register/options`,
colon-namespaced messages like `chat:send`. With the handlers gone it
emitted a "No message handlers found" stub, so TLC explored an empty
state machine, reported a pass, and registered zero ensures while the
run looked successful. The generator now keeps any representable message
type: it is emitted as a quoted TLA+ string literal and its action name
is sanitized (`POST /register/options` → `HandlePostRegisterOptions`).
Only genuinely unrepresentable strings (no letter) and TS
type-expression artifacts are dropped, and dropped handlers are now
logged unconditionally rather than only under `POLLY_DEBUG`. A subsystem
of HTTP routes now produces real `EnsuresAfter_*` step-properties, so its
per-subsystem ensures count is a meaningful signal again.

## [0.76.0] - 2026-05-25

### Added

#### Width tokens for controls and dropdown menus

Five new semantic tokens in `theme.css` give consumers a single
override point for the minimum and maximum width of polly controls
and the dropdown menu surface: `--polly-control-min-width-sm`,
`--polly-control-min-width-md`, `--polly-control-min-width-lg`,
`--polly-control-max-width`, `--polly-menu-min-width`, and
`--polly-menu-max-width`. Internal CSS replaces the previous
hard-coded pixel values, so a toolbar with tight horizontal space
can now retheme the same tokens that the rest of the application
sees without forking component CSS.

#### `bounded` prop on Button

Buttons with user-supplied labels could grow past their container
and break surrounding layouts. The new opt-in `bounded` prop caps
the button at `--polly-control-max-width` and ellipsis-truncates
the label, preserving the surrounding row. Existing buttons are
unaffected: the default remains unbounded so static labels like
"OK" or "Save" continue to size to content.

#### Select multi-select collapses to "N selected"

A multi-select trigger that previously rendered every chosen
option's label as a comma-joined string now collapses to
"N selected" once more than two options are picked. The
truncation point matches the most common reading of a populated
multi-select while still showing one or two selections in full.
The full label list remains available through the menu itself.

### Changed

#### Smooth RTL across polly UI primitives

Checkbox, Toggle, Collapsible, and Select now use logical CSS
properties (`margin-inline-start`, `text-align: start`) so RTL
layouts mirror correctly without per-component overrides. Where a
logical property would otherwise be downleveled by the CSS bundler
into language-keyed fallbacks (`inset-inline-start` on the Toggle
thumb), the source uses an explicit `[dir="rtl"]` override and
documents the constraint inline. Collapsible's disclosure caret
mirrors under RTL so the closed/open glyphs resolve to the
expected direction.

Dropdown's menu now detects the document direction at position time
and treats the default `align="left"` as inline-start alignment.
Under RTL a default-aligned dropdown anchors to the trigger's right
edge and grows toward the inline-end, matching the behaviour of
native popovers. Existing explicit `align="left"` / `align="right"`
remain physical.

### Fixed

#### Dropdown menu width no longer stretches with long option labels

The menu's `min-width: 160px` is gone in favour of
`var(--polly-menu-min-width)`, and a matching `max-width:
var(--polly-menu-max-width)` was added. Long options that
previously stretched the menu past readability now ellipsis-
truncate inside a bounded panel.

## [0.75.3] - 2026-05-25

### Fixed

#### Trigger of the last dropdown in the document no longer reopens after close (polly#140)

A dropdown rendered last in the DOM would close and immediately
reopen when the user clicked its trigger a second time. Clicking
outside still closed it cleanly, and earlier dropdowns on the page
behaved correctly; only the bottom-most one flipped back open. The
trace through the affected click read `mousedown, beforetoggle:closed,
click, beforetoggle:open`, with the native `popovertarget` invocation
arriving after a redundant close had already fired.

The document-level `mousedown` handler in `event-delegation.ts` was
the cause on two counts. First, it ran on every mousedown whose
target lay outside any `[data-overlay-id]` element — and a dropdown
trigger button is a sibling of its popover, never inside it, so the
handler fired on every trigger click and raced the native popover
toggle. Second, `closeTopOverlay()` resolved "the top overlay" by DOM
order alone, dispatching `overlay:close` at the last
`[data-overlay-id]` in the document whether or not it was actually
open. For non-last dropdowns the spurious close hit a closed popover
and went unnoticed; for the last dropdown it closed the very menu
the user was about to toggle, and the click's native open then
landed on a closed popover and reopened it.

The handler now ignores mousedowns originating on a
`button[popovertarget]`, leaving native `popover=auto` light-dismiss
to do its job, and `closeTopOverlay()` scopes its lookup to
overlays in an open state (`:popover-open`, or `dialog[open]`) so it
cannot dispatch a close at an unrelated, already-closed popover.

## [0.75.2] - 2026-05-24

### Fixed

#### Restore the Collapsible's left-side caret (polly#137 follow-up)

The previous fix unified the disclosure caret across `<Collapsible>`
and the Select-family triggers by moving the Collapsible to a right-
side ▾. That flattened a distinction worth keeping: a Collapsible
discloses a panel of content; a dropdown trigger opens a menu. The
two affordances should look different.

The Collapsible's marker returns to a left-side ▶ that rotates to ▼
on open. The dropdown triggers (`<Select>`, `<ActionSelect>`) keep
the right-side ▾ they have settled on, now sized at `--polly-text-xl`
so it is legible from across a form. The shared `--polly-caret-*`
tokens still drive the dropdown-style controls; `<Collapsible>` no
longer references them.

#### Browser test runner no longer flakes on a transient CDP timeout (polly#138)

The browser test runner drove each page by polling `window.__done`
with `page.evaluate` every 100ms until the in-page suite finished.
Every call was a `Runtime.callFunctionOn` round-trip, and a briefly
busy renderer (GC, paint, sync work) could stall any one of them past
Puppeteer's protocol timeout. The thrown `ProtocolError` looked like
a runner bug, the previous workaround tried to absorb it with a
single retry, and the flake still escaped roughly once in three to
five runs.

Results now arrive by push rather than poll. The runner exposes a
`__pollyReport` function on `window` before navigating; the in-page
harness's `done()` calls it once with the final tally. The runner
awaits a single Promise that resolves on that callback or rejects on
a page-level uncaught error. There is no periodic
`Runtime.callFunctionOn`, no `protocolTimeout` override, and no
retry branch — the failure mode they were patching no longer exists.

Per-file isolation, the property polly#120 guarded, is unchanged: a
thrown error from one file still fails only that file and the rest
of the suite continues.

## [0.74.1] - 2026-05-22

### Fixed

#### Survivor re-discovers a peer that rejoins after a topology change (polly#133)

When a mesh peer dies and another peer later joins under a peerId an
earlier session had already used, a surviving peer could fail to
reconnect to the newcomer. The survivor still held a `PeerSlot` from
the peerId's previous incarnation: `handlePeerJoined` saw
`slot-already-exists` and declined to re-dial, and the glare rule in
`handleOffer` made the lexicographically-higher survivor ignore the
newcomer's offer as well. The pair stayed apart until the idle-slot
watchdog reaped the dead slot two minutes later — long after the
request that prompted the rejoin had given up. A CLI command re-run
from the same keyring, which derives the same peerId every time, is
the canonical trigger.

A `peer-joined` or `peers-present` frame is now treated as proof that
the remote peer's signalling presence is fresh: a slot held for that
peerId is torn down before the dial path runs, so the survivor
rebuilds the connection immediately. The one slot shape that survives
the check is a data channel still `open` on a `connected` connection —
the peer kept its direct WebRTC session across a signalling reconnect,
and signalling churn is irrelevant to it. A young, still-negotiating
handshake is also left untouched, so a duplicate discovery frame
cannot restart a connection that simply is not done yet.

## [0.74.0] - 2026-05-22

### Fixed

#### `<ActionSelect>` and `<Select>` triggers render as proper dropdowns (polly#131)

`<Dropdown>` wraps whatever trigger it is given in its own `<button>`.
`<ActionSelect>` passed it a styled `<span>`, so the visible bordered
box and the focusable, clickable element were two different DOM nodes
that could drift apart; `<Select>` passed a styled `<button>`, nesting
one button inside another. Neither trigger carried a caret, so the
control was indistinguishable from a plain text input, and a
hardcoded `min-width: 140px` made every select wider than its
contents needed.

`<Dropdown>` now accepts `triggerClassName` and `triggerDisabled`
props and styles its own button directly, so the border, background,
and a `▾` caret all land on the single interactive element. The
trigger sizes to its content by default; a new `wide` prop on
`<Select>` and `<ActionSelect>` opts back into a comfortable minimum
width where it is wanted. A disabled `<ActionSelect>` still renders as
static text, now without a caret.

## [0.73.1] - 2026-05-21

### Fixed

#### `<Dropdown>` menu renders anchored to its trigger (polly#128)

A shown popover is promoted to the browser's top layer, where CSS
positioning resolves against the viewport rather than the element's
DOM ancestor. `<Dropdown>` placed its menu with `position: absolute;
top: 100%; left: 0` — an assumption that holds only outside the top
layer — so the menu, and with it every `<Select>` and
`<ActionSelect>`, opened in the viewport's bottom-left corner,
off-screen. The menu is now pinned with `position: fixed` and
coordinates measured from the trigger inside the popover's
`beforetoggle` event, which runs before the first paint. It sits
directly below the trigger, clamps horizontally to stay within the
viewport, flips above the trigger when there is more room there, and
re-pins on scroll and resize.

## [0.73.0] - 2026-05-21

### Added

#### `Repo.sweepSealed()` — storage-adapter GC of sealed mesh-doc bytes (polly#121)

A compacted `$meshState` document leaves its predecessor's bytes in
storage indefinitely. `sweepSealed` is the missing collection step: it
walks the storage adapter, identifies sealed documents via a
consumer-supplied `isSealed` predicate, and removes those with no open
handle that were sealed longer ago than `olderThan` — with a `dryRun`
mode that reports candidates (id, sealed-at, byte size) without
deleting. Shipped as a standalone `sweepSealed` and a
`PeerRepoServer.sweepSealed` convenience method, both exported from
`@fairfox/polly/peer`.

#### `MeshSeed.tla` — formal guard for the concurrent-seed race (polly#114)

`polly verify` now model-checks the `$meshState` concurrent first-time
seed. When a project declares `mesh:` documents the CLI runs
`MeshSeed.tla` alongside the project spec; a regression in the
polly#113 seed path — restored by the `POLLY_113_DISABLE_FIX`
environment variable — fails verification with a `SeedConvergence`
violation instead of landing green. A new `mesh-seed-guard` verify
fixture exercises the mesh codegen end-to-end, and
`scripts/e2e-verify-mesh-seed.ts` runs the guard both directions
through TLC.

#### `$meshState` documents are first-class in the visualiser (polly#114)

`polly visualize` now renders each `$meshState` / `$peerState` document
as a first-class node — a distributed data store drawn as a cylinder,
labelled with its key and `deriveDocumentId` symbol, with an edge from
the context that declares it. A codebase that uses mesh state no longer
looks, in the architecture diagram, exactly like one that does not.

#### UI primitive `data-*` / `aria-*` passthrough (polly#125)

`Text`, `Cluster`, `Code`, `ActionInput` and `ActionSelect` now forward
arbitrary `data-*` and `aria-*` attributes onto their rendered root
element, so a primitive that also needs a test hook or an a11y
attribute stays a single element. Consumer attributes never override
the primitive's own `data-polly-*` hooks.

#### UI primitive gaps from the fairfox migration (polly#126)

`Text` gains semantic status tones (`danger`, `warning`, `success`),
an `italic` option, and a token-backed `leading` control. `Surface`
gains `position: absolute`, `maxHeight`, an `overflow` prop, a
`borderStyle` (`dashed`), and a `transform` escape for centring a fixed
banner. A `data-polly-wrap` utility wraps long unbreakable strings in
full; `data-polly-interactive` now also sets `cursor: pointer`; and
`Button` forwards `download` when rendering as a link.

### Changed

#### Browser test runner resilience is now regression-tested (polly#120)

The runner's per-file suite loop is extracted into a pure `runSuite`
function with unit coverage proving a transient `ProtocolError` is
contained to one file and never aborts the whole run.

### Fixed

- Corrected the publishing flow so the release script runs cleanly.

## [0.72.0] - 2026-05-21

### Added

#### UI primitive gaps closed (polly#123)

Four new primitives in `@fairfox/polly/ui`: `Text` (muted and
secondary text via `tone`/`size`/`weight`), `Cluster` (flex-wrap
layout for reflowing rows), `Code` (inline and block code), and
`ActionSelect` (an action-dispatching single select). `ActionInput`
gains an `inputType` option (`date`, `datetime-local`, `time`, and
more) and a live, per-keystroke `saveOn: "input"` mode.

#### Mesh-signal warnings in `polly verify`

The verifier now surfaces `$meshState` and `$peerState` signal
references whose cross-peer semantics it does not check, with a fix
suggestion to declare the document under `mesh:`.

#### Stryker mutation-testing configuration

A `stryker.conf.json` lays the groundwork for mutation-testing Polly's
primitives (polly#124).

### Fixed

#### Browser test runner no longer aborts on a transient CDP timeout (polly#120)

A renderer stall in one test file previously failed every file. The
runner now passes an explicit `protocolTimeout` to Puppeteer and
retries a file once on a `ProtocolError` before recording it as
failed, so a momentary stall is contained.

## [0.71.0] - 2026-05-19

### Added

#### RFC-043 revocation propagation

Peer revocation records now propagate across the mesh: a peer that
learns of a revocation relays it onward, so an offline peer catches up
on reconnect. Adds `revocation-summary.ts`, revocation handling in
`mesh-network-adapter.ts` and `mesh-client.ts`, the
`RFC-043-revocation-propagation.md` design note, and end-to-end
scripts for revocation propagation, offline catch-up, and
corrupted-state recovery.

#### Verifier model for the mesh-recovery-pair harness (polly#116)

A verifier model lands alongside the mesh-recovery-pair wire-level
test harness.

## [0.70.0] - 2026-05-19

### Added

#### `$meshState` verifier support

`$meshState` documents are namespaced into their own verifier state
slot with a propagation action, and the predicate language gains the
`forAllPeers` and `somePeer` cross-peer quantifiers for genuine
cross-peer claims. `polly verify` warns when a predicate references a
`$meshState` or `$peerState` signal whose cross-peer semantics it does
not yet model. This is the groundwork the mesh codegen built on in
0.72.0.

#### Observable mesh diagnostics and a Puppeteer e2e kit

Mesh diagnostics are exposed for observation, and a Puppeteer-based
end-to-end kit is added for driving real two-peer mesh scenarios.

### Changed

#### Monorepo restructure

`polly` and the examples move into `packages/`, and every example
becomes a workspace member (`"@fairfox/polly": "workspace:*"`). This
replaces the previous `link:`-protocol setup — which produced broken
`~/.bun/install` symlinks — so `polly verify` works on a fresh
`bun install`.

## [0.69.0] - 2026-05-18

### Added

- Asymmetric-join regression test for the polly#112 sync-view
  diagnostic.

## [0.68.0] - 2026-05-18

### Added

#### `CrdtPrimitive.changeCount` and `SpecialisedPrimitive.changeCount` (polly#115)

The `$crdtState`, `$crdtText`, `$crdtCounter`, `$crdtList` and every
mesh wrapper built on top of them now expose a
`readonly changeCount: number | undefined` getter. Before `loaded`
resolves the value is `undefined`; afterwards it returns
`Automerge.getAllChanges(handle.doc()).length` — the same number the
storage adapter approximates one-for-one as incremental chunks on
disk. Consumers building heartbeat-doc auto-compaction (lease
renewals, health pings, presence) previously reached past the
wrapper for `Automerge.getAllChanges`; that escape hatch is no
longer required for the diagnostic read. The compaction itself
still lives in the consumer, threaded through
`registerDocIdResolver` and `registerRedirectDetector` (ADR 0008).

### Changed

#### RFC-041 §History growth clarifies compaction policy is consumer-owned (polly#115)

The original RFC promised a built-in "compact older than N days or
when history exceeds M operations" policy. The implementation has
not landed and is unlikely to land before a second consumer of the
pattern surfaces. The section now states the current shape of the
seam — `registerDocIdResolver`, `registerRedirectDetector`,
`changeCount` — and points at polly#115 for the open design
questions around heartbeat-style auto-compaction, sealed-doc
storage GC, and per-wrapper policy hints. Consumers do not need to
read code to learn that the framework hands them the parts and
leaves the loop to them.

## [0.67.0] - 2026-05-17

### Fixed

#### `$meshState` first-time seed race orphaned per-key writes (polly#113)

`loadOrSeed` in `src/shared/lib/mesh-state.ts` previously called
`Automerge.save(Automerge.from(initialDoc))` whenever a peer
materialised a `$mesh*` wrapper against empty local storage. Each
peer that hit this path produced a brand-new top-level field
assignment under a freshly-randomised actorId. When two peers seeded
the same derived `documentId` concurrently — the standard shape for a
pair of devices booting against a paired-but-never-synced doc — the
two seeds landed on the wire as concurrent assignments of the same
top-level field. Automerge resolves that conflict by
last-writer-wins-per-field at the actor-hash boundary, so the losing
seed's map and every per-key write that lived on it became orphaned
in the change graph. The user-visible failure was both peers'
on-disk replicas converging on `{users: {}}` despite each side having
written distinct rows to `mesh:users` — the same shape `mesh:devices`
hit on fairfox's `e2e-revoke-then-write.ts` and the cause of #112's
post-deferred-revocation `users list` being empty after sync.

The fix builds the seed bytes deterministically. A docId-derived
actor (16-byte hex digest of `polly/meshState/seedActor/v1:` + docId,
in a separate domain from `deriveDocumentId`) plus a fixed `time: 0`
on the seed change produces byte-identical change bytes across every
peer that takes the seed path for the same docId. Automerge dedupes
the seed change on merge, so the top-level fields anchor under a
single map and every per-key write made before or after sync survives.
The per-key write path is unchanged; consumers that route writes
through `handle.change(doc => doc.users[id] = entry)` (as fairfox
already does for `mesh:users` and `mesh:devices`) keep their
post-seed behaviour. Consumers that haven't moved off whole-doc
structural writes are unaffected by the seed fix but still benefit
from the empty-storage path no longer racing.

Setting `POLLY_113_DISABLE_FIX=1` in the environment falsifies the
fix and restores the pre-fix `Automerge.from(initialDoc)` behaviour.
The new `tests/unit/mesh-state.test.ts` "concurrent first-time seed
race (#113)" test runs against this gate to prove the failing-shape
repro catches the regression: with the fix it converges to both
peers seeing both rows in ~150 ms; with the gate set it fails with
`polly#113 seed race: peer-A users=[…] peer-B users=[…]; expected
both peers to see [id-a,id-b]. The losing seed's top-level \`users\`
assignment was orphaned by Automerge's per-field LWW.`

A subtle determinism detail worth keeping near the fix:
`Automerge.from(initial, { actor })` is NOT enough for identical
change hashes across peers. The `_change` helper internally defaults
`options.time = Math.floor(Date.now() / 1e3)` (cf.
`node_modules/@automerge/automerge/dist/cjs/slim.cjs:3209-3211`), so
two peers a second apart produce different change hashes for
otherwise-identical seed ops. `seedDocumentBytes` therefore uses
`Automerge.init({ actor }) + Automerge.change(doc, { time: 0 }, …)`
rather than `from`, which is what actually makes the seed bytes
identical and the dedupe land.

## [0.65.0] - 2026-05-17

### Added

#### Per-(docId, peerId) sync-state diagnostic on `getPeerStateSnapshot()` (polly#112)

`mesh-client.ts` now lifts three more fields off Automerge's hidden
`CollectionSynchronizer` onto every per-handle entry in
`getPeerStateSnapshot().peers[…].slot.handles[docId]`:

- `docSynchronizerExists` — `true` iff Automerge has wired a
  `docSynchronizer` for this document. A handle that lives in
  `repo.handles` but reports `false` here is the
  `addDocument`-never-ran fingerprint: `NetworkSubsystem` has no
  synchronizer to call `send` against, so no sync message will ever
  leave for this doc no matter how many peers connect.
- `docSynchronizerKnowsPeer` — `true` iff the docSynchronizer has
  this peer in its internal peer list. `false` with
  `docSynchronizerExists: true` is the symmetric polly#107 gap: the
  synchronizer exists but `addPeer` was never invoked for this peer
  on this doc, typically because the handle materialised after
  `peer-candidate` fired and Automerge's
  `addDocument`-iterates-known-peers path missed it. `undefined`
  when no docSynchronizer exists.
- `peerDocumentStatus` — the literal value from
  `DocSynchronizer.peerStates[peerId]`: one of `"unknown"`,
  `"has"`, `"wants"`, `"unavailable"`. `"unknown"` together with a
  set `lastSyncMessageOutAt` is the wedged-pair fingerprint #112
  was opened to characterise — the opening handshake left the wire
  but the synchronizer never advanced past it because no inbound
  response made it back through the local replica's filters.

The reader is structural and try/caught at every field, so a future
Automerge bump that renames an `@hidden` property degrades to
`docSynchronizerExists: false` instead of crashing the snapshot.

#### What the diagnostic surfaced in the polly#112 repro

Running the new fields against fairfox's `e2e-user-revocation`
falsified the polly#107-symmetric hypothesis on the first attempt:
the revoked side's snapshot shows `peerDocumentStatus: "has"` and
`docSynchronizerKnowsPeer: true` for every doc including
`mesh:users`, which is impossible under a synchronizer-side stall.
The actual cause is upstream of polly's synchronizer — the
revoking peer's `keyring.revokedPeers` already contains the
revoked peer's id (added by `revokePeerLocally(...)` at the
moment of the `users revoke` command), so polly's
`MeshNetworkAdapter.tryUnwrap` drops every inbound message from
the revoked peer, and the revocation row itself never has a
chance to replicate. That's a fairfox-side ordering bug, not a
polly handshake bug; the diagnostic earned its keep by ruling
the wrong hypothesis out cheaply.

## [0.64.0] - 2026-05-16

### Fixed

#### Wedged-slot recovery in `MeshWebRTCAdapter` (polly#109, polly#110)

Two related shapes left peer slots permanently wedged from the
adapter's own perspective, recoverable only by the signalling WS
dropping (which forces a wholesale teardown) or by the consumer
reloading the tab:

- polly#109: `createInitiatingSlot` registered the slot before
  calling `initiateOffer` as a fire-and-forget promise. A
  rejection inside `createOffer` or `setLocalDescription` was
  dropped on the floor; no SDP was set locally, ICE never started
  gathering, and `connectionState` stayed `new` indefinitely. The
  recovery sweep hit `slot-already-exists` on every tick and
  refused to retry.

- polly#110: a remote process killed without an OS-layer FIN
  (SIGKILL, crash, network partition followed by daemon restart)
  left the slot at `connectionState === "connected"` while the
  data channel sent sync traffic into the void. The
  `onconnectionstatechange` handler only tears the slot down on
  `disconnected | failed | closed`; the ICE keepalive timer can
  take many minutes to transition into one of those, and during
  that window the slot is unrecoverable from the browser's side.

Both are fixed by tearing the wedged slot down so the recovery
sweep can re-attempt:

- `initiateOffer` is now awaited via `.catch` that records the
  failure on the per-peer `slotInitiationDecisions` map as
  `fatal-error` and removes the slot. The `lastSlotInitiationDecisions`
  surface that `getPeerStateSnapshot()` already exposes shows the
  named cause; the next sweep re-evaluates and creates a fresh
  slot.
- A periodic slot watchdog walks every active slot every
  `SLOT_WATCHDOG_INTERVAL_MS` (5s default) and tears down two
  named wedge shapes:
  - `connectionState` in `new`/`connecting` for longer than
    `SLOT_NEVER_CONNECTED_TIMEOUT_MS` (30s default) — catches the
    polly#109 family broadly, including any network condition
    under which ICE never gathers.
  - `connectionState === "connected"` AND data channel `open` AND
    no inbound bytes for longer than `SLOT_IDLE_TIMEOUT_MS`
    (120s default) — catches the polly#110 application-layer
    silence shape orders of magnitude before the ICE keepalive
    timer notices.

New `MeshWebRTCAdapterOptions` knobs (`slotNeverConnectedTimeoutMs`,
`slotIdleTimeoutMs`, `slotWatchdogIntervalMs`) override the
defaults. Each setting accepts `0` to disable that specific gate
or the watchdog entirely.

`getPeerStateSnapshot().peers[…].slot` gains two fields:
`createdAt` (slot construction `performance.now()`) and
`lastInboundAt` (most-recent inbound `message` event), so a
consumer harness can see the watchdog's view of slot liveness
directly.

The same change also fixes a small bookkeeping issue in
`onconnectionstatechange`: the `closed` transition that
`tearDownWedgedSlot` triggers no longer causes a duplicate
`peer-disconnected` emit.

## [0.63.0] - 2026-05-14

### Added

#### `$meshState` docId resolver hook (fairfox ADR 0008)

`$mesh*` wrappers can now route their key→DocumentId resolution
through a consumer-installed function instead of (or in addition
to) the deterministic `deriveDocumentId(key)` hash. The hook is
designed for document compaction: the consumer maintains a
runtime index that maps logical keys to the docId of the
currently-live (post-compaction) document, and `$meshState('mesh:devices')`
transparently lands on the cleaned doc rather than the bloated
historical one.

- `registerDocIdResolver(resolver: DocIdResolver | undefined)` —
  installs (or clears) a synchronous resolver consulted at every
  `buildHandleFactory` setup. Returning `undefined` from the
  resolver falls through to the legacy derived id.
- `resolveDocumentId(key)` — exported convenience that runs the
  resolver-then-derive chain. Used inside `buildHandleFactory`;
  also useful to consumers that want to compute the live id of a
  key without constructing a wrapper.
- `deriveDocumentId(key)` is now exported so consumers can compute
  the same hash polly does for any logical key — for seeding a
  newly-compacted document at a deterministic versioned id like
  `deriveDocumentId(key + ':v' + timestamp)`.
- `DocIdResolver` type re-exported alongside the runtime helpers.
- `resetMeshState()` clears the resolver, restoring legacy
  derive-only behaviour for tests.

The resolver runs synchronously and is consulted on every wrapper
construction; consumer code that needs to look up an async index
typically registers the resolver only after the index has
hydrated. The resolver must short-circuit on its own index-doc
key (return `undefined`) to avoid infinite recursion — fairfox's
index lives at `mesh:document-index` and the resolver returns
`undefined` for that key, letting it resolve via the derived id.

Backwards-compatible: no resolver installed means the old
deterministic-id behaviour, identical to v0.62.0.

## [0.62.0] - 2026-05-14

### Changed

#### Internal IndexedDB facade and atomic storage writes

`IndexedDBAdapter` and `IndexedDBBlobCache` shared a hundred lines of
duplicated raw IDB plumbing: timed `indexedDB.open()`, cached `dbPromise`,
request-to-promise wrappers, manual cursor walks, and two copies of the
polly#107 five-second open timeout. The duplication now lives behind a
small internal module, `src/shared/lib/idb-helpers.ts`, which exports
`openIDB`, `cachedOpen`, `runRequest`, `runTx`, and `iterateCursor`. Both
adapters delegate to it, lose a hundred and thirty-nine net lines of
boilerplate, and inherit one canonical copy of the polly#107 timeout.

The refactor uncovered an atomicity bug in `IndexedDBAdapter`. The old
`set` and `remove` created one IndexedDB transaction per key and awaited
them in parallel, so a single failing key would resolve some writes and
reject others — the adapter could land a partial write. The new
implementation runs every key inside a single `readwrite` transaction
that commits or aborts as a unit.

### Fixed

#### `team-task-manager` example: `CERTS_DIR` env var and SSL test stderr

The `team-task-manager` server hardcoded `${import.meta.dir}/../certs`
and ignored the `CERTS_DIR` environment variable the SSL test was
setting. The server now reads `process.env.CERTS_DIR` first and falls
back to the legacy path, which matches what the test was already trying
to do.

The matching SSL test only read stdout, so it never saw the SSL-missing
error that the server prints to stderr. It now reads both streams and
asserts the negative its own comment already described — the
SSL-missing branch must not fire when `CERTS_DIR` points at a directory
with cert files. The full suite goes from `1 fail / 1875 pass` to
`0 fail / 1876 pass`.

## [0.61.0] - 2026-05-14

### Added

#### `$meshState` storage-operation timeout and `storageOpenError` field (#107 post-v0.60)

The polly#107 v0.60.0 fingerprint from `fairfox.fly.dev` (web-v0.1.38)
showed `lazyInvocations === lazyReachedRepo === 17`, `lastLoadedRejection`
absent, and the new ring-buffer log empty. The factories had entered
`buildHandleFactory` and reached `repo.handles[documentId]`, but none
reached the `finally` that writes the structured log — they were hung
mid-`await`, not throwing. The IndexedDB layer below polly (in
fairfox's case Automerge's `IndexedDBStorageAdapter('fairfox-mesh')`)
had wedged hard enough that no event fired against the open requests,
including no `blocked`, no `error`, no `success`. Restarting Chrome
cleared the zombie connection and a re-capture showed every wrapper
healthy.

This release bounds the two `await`s inside `buildHandleFactory` with
a 5s timeout, so a hung storage layer surfaces as a populated
diagnostic field within seconds instead of as an unbounded factory
hang:

- A new `meshStateModule.storageOpenError` field on every
  `MeshClient.getPeerStateSnapshot()` carries
  `{ operation, documentId, timeoutMs, elapsedMs, message, at }`
  whenever `cached.whenReady(...)` or
  `repo.storageSubsystem.loadDoc(...)` exceeds the timeout. The
  pre-formatted `message` (`"Polly $meshState: storage operation
  'loadDoc' on document '<id>' timed out after 5000ms"`) is ready
  to paste into a ticket.
- The timeout rejection also flows into the existing
  `lastLoadedRejection` channel so the rejection counter stays
  consistent with the new field. The `lazyWrappers` row captures
  `exitReason: "threw"` and the timeout message in `errorMessage`.
- A module-level `getStorageOpenError()` helper mirrors the
  snapshot field and is exported from `@fairfox/polly/mesh` for
  diagnostic dumps that bypass the mesh client; the new type
  `MeshStateStorageOpenError` is exported from the same subpath.

The JSDoc on `lazyWrappers` now documents the post-v0.60 reading
guide: empty ring buffer beside non-zero `lazyInvocations` means
"factories hung mid-await, not throwing" — a state that, in this
release, is also accompanied by a populated `storageOpenError`
within `STORAGE_OP_TIMEOUT_MS` of the hang.

#### `$meshState` wrapper-vs-handle off-by-one detection (#107 post-v0.60)

The same v0.60.0 fingerprint, after the IndexedDB recovery, showed
seventeen healthy `seeded-and-imported` wrapper records against a
`repoHandleCount` of sixteen — a one-off shape consistent with two
distinct factory invocations resolving to the same `DocumentId`
during pre-warm.

- A new `meshStateModule.lazyWrapperDuplicateDocIds` field surfaces
  one entry per `DocumentId` that appears in more than one wrapper
  record: `{ docId, keys, recordCount }`. An empty array means the
  wrapper-to-handle accounting is one-to-one; a populated array
  names the colliding key(s) and how many records resolved to the
  shared id.
- The new `MeshStateLazyWrapperDocIdDuplicate` type is exported
  from `@fairfox/polly/mesh`.

#### `indexedDB.open()` timeout in polly's own adapters (#107 post-v0.60)

`IndexedDBAdapter` (the `polly-state` database) and
`IndexedDBBlobCache` (the `polly-blobs` database) now bound their
own `indexedDB.open()` requests with a matching 5s timeout. A
failed open also drops the cached `dbPromise` so a subsequent call
can retry instead of poisoning the adapter for the lifetime of the
process. The reproduction in fairfox was against a different
database (`fairfox-mesh`), but the cross-tab zombie-connection
shape is generic; this gives polly's own storage paths the same
named-failure-vs-silent-hang contract.

## [0.60.0] - 2026-05-14

### Added

#### `$meshState` per-wrapper structured invocation log (#107 post-v0.59)

The polly#107 v0.59.0 fingerprint from `fairfox.fly.dev` (web-v0.1.37)
disambiguated nothing the three anticipated v0.59 branches predicted:
`lazyInvocations === lazyReachedRepo === 17`, `lastLoadedRejection`
absent, and `repoHandleCount` still 1. Every factory reached the
first `repo.handles[docId]` access, none of them threw, none of
their `loaded` promises rejected — and yet sixteen of seventeen
handles never landed in `repo.handles`. The work between the first
Repo touch and the local-side registration is the suspect span,
and a third counter alone would only distinguish two of the three
surviving hypotheses.

This release replaces the would-be `lazyHandleRegistered` counter
with a per-invocation structured log so one snapshot read names,
for each factory call, exactly which exit path was taken and
whether the Repo registered the handle in spite of the absent
throw:

- A new `meshStateModule.lazyWrappers` field surfaces an array of
  `{ key, docId, at, exitReason, handleRegistered, handleState,
  errorMessage }` records — one per `$mesh*` lazy factory
  invocation, ring-buffered at 64 entries.
- `exitReason` names one of four paths through
  `buildHandleFactory`: `"returned-cached"` (a previously
  registered ready handle was found), `"loaded-from-storage"`
  (`repo.storageSubsystem.loadDoc` returned bytes and `repo.find`
  was used to hydrate), `"seeded-and-imported"` (a fresh document
  was seeded via `Automerge.from` / `Automerge.save` and committed
  with `repo.import` + `doneLoading`), and `"threw"` (the catch
  arm captured the rejection and rethrew). Each value corresponds
  to a single source line in `mesh-state.ts`.
- `handleRegistered` is the synchronous peek at
  `repo.handles[docId] !== undefined` taken in the factory's
  `finally`, i.e. at the moment the factory would return.
  `handleState` is the lifecycle state (`"ready"`, `"loading"`,
  `"unavailable"`) at that same peek.
- A new module-level helper `getLazyWrappers()` mirrors the
  snapshot field and is exported from `@fairfox/polly/mesh` for
  diagnostic dumps that bypass the mesh client; the new types
  `LazyWrapperExitReason` and `MeshStateLazyWrapperRecord` are
  exported from the same subpath.

The polly#107 post-v0.59 fingerprints the consumer can read from
one snapshot dump:

- All seventeen records show `exitReason: "seeded-and-imported"`
  and `handleRegistered: false` → H-Q1 is confirmed: `repo.import`
  returns without registering the handle. The next instrumentation
  point is Automerge's `Repo.import` path itself, not polly's
  bridge.
- Sixteen records show `exitReason: "returned-cached"` with
  `handleRegistered: true` against distinct `docId`s →
  `repo.handles` was already populated before the wrappers fired
  (an earlier path is registering and immediately evicting), and
  `repoHandleCount: 1` at snapshot time is a later eviction story.
- One record shows `exitReason: "seeded-and-imported"` and
  `handleRegistered: true`, the other sixteen show
  `exitReason: "returned-cached"` with the same `docId` →
  `deriveDocumentId` is producing collisions for the consumer's
  key set (the keys all hash into the same 16-byte prefix), and
  the H5-post symptom is a key-derivation bug, not a Repo bug.
- All seventeen records show `exitReason: "seeded-and-imported"`
  and `handleRegistered: true` → handles registered and then
  vanished; instrumentation moves into Automerge's `handles`
  getter / cache eviction.

## [0.59.0] - 2026-05-14

### Added

#### `$meshState` factory-vs-Repo lazy-load instrumentation (#107 post-H5)

The polly#107 v0.58.0 fingerprint from `fairfox.fly.dev` ruled out
H5: the consumer's `$meshState` wrappers and `createMeshClient`
both resolved to the same `mesh-state` module instance. But the
symptom persisted — `repo.handles` reported a single handle of the
fourteen the consumer pre-warmed, and that single handle had the
shape of a placeholder minted by `CollectionSynchronizer` from an
inbound daemon message rather than from any wrapper's `import()`.
Two surviving hypotheses: the consumer's wrappers catch a different
silent throw, or the `loaded` promise rejects and the wrapper does
not await it.

This release surfaces the boundary between factory entry and Repo
touch directly on the snapshot, and captures rejections that would
otherwise vanish:

- New `meshStateModule.lazyInvocations` counter ticks every time a
  `$mesh*` wrapper's lazy handle factory is invoked (i.e. once per
  primitive constructed via `$meshState`/`$meshText`/`$meshCounter`/
  `$meshList`).
- New `meshStateModule.lazyReachedRepo` counter ticks once a factory
  invocation actually reaches the Repo subsystem (`repo.handles`,
  `repo.find`, `repo.import`). If `lazyInvocations` is fourteen and
  `lazyReachedRepo` is one, the throw lives between factory entry
  and the first Repo touch — and the gap localises the next
  instrumentation point.
- New `meshStateModule.lastLoadedRejection` records the most recent
  rejection (or synchronous throw) escaping a wrapper's `loaded`
  promise, as a JSON-safe `{ name, message, stack, at }` breadcrumb.
  A `.catch` sink is attached at wrapper construction, so a
  consumer that never awaits `loaded` still leaves a trace the
  snapshot can surface.
- New module-level helpers `getLazyInvocations`,
  `getLazyReachedRepo`, and `getLastLoadedRejection` mirror the
  snapshot fields and can be read directly from
  `@fairfox/polly/mesh` for diagnostic dumps that bypass the mesh
  client.

The post-H5 fingerprint pairs that the consumer can read from one
snapshot dump:

- `lazyInvocations` matches the consumer's pre-warm count and
  `lazyReachedRepo` does not → factory throws before any Repo work;
  inspect `lastLoadedRejection` for the cause.
- Both counters match the pre-warm count, `lastLoadedRejection` is
  set, and `repoHandleCount` is still low → the throw is downstream
  of the first Repo touch (migration step, `whenReady`, sync state
  hydration) and `lastLoadedRejection.message` names the call site.
- Both counters match the pre-warm count, `lastLoadedRejection` is
  undefined, and `repoHandleCount` matches the count → handles
  registered; the H5-post symptom moves to the Automerge
  synchroniser layer and out of `mesh-state`'s scope.

## [0.58.0] - 2026-05-14

### Added

#### `mesh-state` module-instance identity diagnostics (#107 H5)

The polly#107 fingerprint returned from `fairfox.fly.dev` against
v0.57.0's instrumented snapshot showed exactly one handle in
`client.repo.handles` despite the consumer's `boot.tsx` pre-warming
fourteen `$meshState` wrappers, with that single handle in
`state: "loading"` and the wire-level `firstInboundMessageAt` set —
the canonical fingerprint of `mesh-state.ts`'s `defaultRepo` module
global being duplicated by the consumer's bundler at build time:
`createMeshClient` configures one module instance, the wrappers
resolve a different one, the consumer's handles land in a Repo the
mesh client never saw.

This release stamps `mesh-state` with a per-import-time module
identity so a single snapshot read confirms or rules out the
duplication:

- A new `MESH_STATE_MODULE_ID` constant is exported from
  `@fairfox/polly/mesh`. The id is freshly generated each time the
  module is loaded; two distinct module instances produce two
  distinct ids.
- New helpers `getMeshStateModuleId()`,
  `getLastConfiguredRepoPeerId()`, `isMeshStateConfigured()`, and
  `wasMeshStateResolved()` expose the module-instance bookkeeping
  for direct inspection.
- `MeshClient.getPeerStateSnapshot()` now returns a
  `meshStateModule: { moduleId, configured, lastConfiguredRepoPeerId,
  wasResolved }` block plus `repoHandleCount` and `repoHandleIds`
  fields so the consumer can answer "are my wrappers reaching the
  same module instance the mesh client configured" without leaving
  the snapshot.
- The thrown error in `resolveRepo` now names the module instance id
  in its message; a console.warn is emitted on the same path so the
  H5 fingerprint leaves a breadcrumb even if the consumer's wrapper
  layer catches the throw silently.

The H5 fingerprint pair that confirms duplication: on the
mesh-client side, `configured: true, wasResolved: false`; on the
consumer's `$meshState` call site, reading `MESH_STATE_MODULE_ID`
from THEIR import returns a different id from the one the snapshot
shows.

## [0.57.0] - 2026-05-14

### Fixed

#### `firstOutboundSendAt` stayed undefined for pre-warmed `$meshState` handles after `peer-candidate` fired (#107)

polly#106 closed with a precise diagnostic ladder for what each
combination of `lastSyncHandshakeAttempt` timestamps means. The ladder
pointed at a specific consumer-side fix for the rung where
`peerCandidateEmittedAt` is set and `firstOutboundSendAt` is still
undefined — typically "no document handle exists locally". The
polly#107 failing-shape evidence (real Chrome 148 tab paired against a
Fly-hosted daemon, fourteen `$meshState` handles pre-warmed via the
documented factory entry point before the WebRTC slot opens, every
handle observable as `ready` in `repo.handles` from the moment the
boot script returns control to the event loop) showed that the ladder
implicated the consumer for a case the consumer cannot fix.

This release closes the polly⇄Automerge integration gap and revises
the ladder so it points at the correct layer:

- The mesh client now hooks `peer-candidate` to invoke the
  synchronizer's `reevaluateDocumentShare` so any `addPeer`/
  `addDocument` ordering race that leaves a handle un-announced for
  a freshly-connected peer is closed by an idempotent re-evaluation
  on the very same tick the peer-candidate fires. `addPeer`
  iterates existing docSynchronizers and `addDocument`'s
  `#documentGenerousPeers` reads the current `#peers` set, so the
  bookkeeping cross-paths cover most local cases; the
  `reevaluateDocumentShare` hook covers the realistic-keyring shape
  where multiple handles' lazy `getHandle()` factory chains and the
  peer-candidate trigger interleave across many microtask hops.
- A new `MeshClient.reevaluateAllSync()` method exposes the same
  re-evaluation for explicit invocation by harnesses that need to
  assert the fix is engaged or that want a deterministic checkpoint
  after post-construction handle additions.
- A new `POLLY_107_DISABLE_FIX=1` environment variable reverts the
  `peer-candidate` hook to the pre-fix shape so the
  `examples/mesh-handles-exist-no-sync` harness can compare runs.

### Added

#### Per-peer per-handle wire-level observability (#107 item 7)

`MeshClient.getPeerStateSnapshot()` now returns a `slot.handles`
record keyed by `documentId`, with one entry per handle the local
replica knows about, populated from the merge of:

- The Repo's `handles[docId].state` (the canonical
  `ready`/`loading`/`unavailable` lifecycle).
- The adapter's wire-level bookkeeping:
  `lastSyncMessageOutAt`, `lastSyncMessageOutSize`,
  `lastSyncMessageOutType`, `lastSyncMessageInAt`.

A derived `announcedToPeer` boolean — equivalent to
`lastSyncMessageOutAt !== undefined` — closes the diagnostic gap
between "handle exists in repo" (observable today via `repo.handles`)
and "Automerge's NetworkSubsystem has actually told this peer about
this handle". The polly#107 failing-shape is precisely the case where
every entry has `state: "ready"` and `announcedToPeer: false`. The
new `MeshClientHandleSnapshot` and `MeshClientPeerStateSnapshot`
types are exported from `@fairfox/polly/mesh`; the underlying
adapter-level `HandleSyncSnapshot` is also exported for advanced
consumers that wire `MeshWebRTCAdapter` directly.

`MeshNetworkAdapter.wrap` now preserves `documentId` in the outer
wire envelope so the WebRTC adapter can stamp per-handle bookkeeping
without parsing the encrypted payload. The inner serialised message
inside the signed envelope still carries the same `documentId` —
the outer copy is purely observability; a peer that mismatched the
two would surface as a divergent receive shape, not a routing
exploit.

#### Falsification harness `examples/mesh-handles-exist-no-sync` (#107 items 1, 2, 3, 5, 8)

Two-peer werift harness that exercises the documented `$meshState`
factory entry point with fourteen pre-warmed handles. Asserts that
post-peer-candidate the receiver's signal values mutate from
initial-empty to the sender's content (the third-assertion-is-load-bearing
form the polly#107 ticket specifies). Writes a `transcript.json`
listing per-handle wire state for post-run inspection. Refusal gates
forbid running below 5 handles, with no peers present, or with any
pre-warmed handle in a non-`ready` state. `POLLY_107_DISABLE_FIX=1`
flips the code path and writes a labelled transcript so the operator
can compare post-fix and pre-fix-emulated runs.

werift on local loopback in a single bun process does NOT reproduce
the production Chrome+Fly timing — the standard Automerge flow's
cross-paths handle the local case fine, with or without the polly#107
fix engaged. The harness is the load-bearing regression guard for the
documented entry path and the observability layer; production
validation of the fix lives in fairfox's Sync diagnostics surface
against the deployed Fly stack.

### Changed

The diagnostic ladder embedded in the `SyncHandshakeAttemptSnapshot`
JSDoc has been revised. The polly#106 entry for
"`peerCandidateEmittedAt` set, `firstOutboundSendAt` undefined" no
longer pins blame on the consumer's handle-construction path. The
revised three-rung ladder distinguishes
"`repo.handles[docId]` non-ready" (consumer fix), "ready but
`announcedToPeer: false`" (polly#107 polly⇄Automerge gate), and
"`announcedToPeer: true` everywhere but no send" (polly send-path
bug).

## [0.56.0] - 2026-05-14

### Fixed

#### `MeshWebRTCAdapter` lost dial opportunities and silenced the snapshot when one peer's slot construction threw (#106)

After polly#103 closed the long-lived-daemon sweep gap, polly#104 closed
the werift fragment cap, and polly#105 closed the relay-only enforcement
leak, a real Chrome 148 tab paired into a daemon holding a realistic
keyring (78 known peers, 3 simultaneously on signalling) still left a
substantial fraction of `peer-joined` notifications without an RTC slot
— and the slots that did form never started an Automerge sync exchange.
The user-visible failure was identical to polly#103 and polly#104 —
paired devices that look paired and never share data — but the
mechanism inside polly was new, and the snapshot surface from polly#103
named "(no slot)" without saying which gate had stopped construction.

This release closes two contract gaps the previous three did not reach:

- Every dial entry point — `handlePeerJoined`, `handlePeersPresent`,
  `addKnownPeer`, and the periodic `refreshKnownPeers` sweep — now
  routes through a single `tryCreateInitiatingSlot` helper that wraps
  the per-peer construction in a try/catch. Pre-fix code let any
  synchronous throw (a real risk under Chrome's per-page peer-connection
  cap, hostile config, or sustained load) escape into the signalling
  client's frame dispatch or the `setInterval` callback, taking the
  whole batch down with it: every peer iterated after the failing one
  in the same `peers-present` batch lost its dial opportunity, and the
  next sweep tick re-aborted at the same point. The post-fix per-peer
  catch records the throw onto the snapshot's
  `slotInitiationRejectionReason` as `fatal-error`, so the failing peer
  is named instead of disguised as "(no slot)", and every other peer in
  the batch keeps its turn.
- The `peer-candidate` event is now emitted from whichever of two
  signals fires first — the connection's `connectionstatechange =
  connected` event (the pre-fix path) or the data channel's `onopen`
  event (the new path) — deduplicated via a per-slot
  `peerCandidateEmittedAt` stamp so Automerge's NetworkSubsystem still
  sees exactly one add per slot lifetime. The reporter's snapshot
  showed slots reaching `dc=open` without `inFlightSync` ever being
  populated; one named mechanism for that shape is a werift quirk
  where `connectionstatechange` doesn't reliably fire `connected` even
  after DTLS completes. Post-fix, `dc=open` is a sufficient trigger.

The snapshot returned by `MeshClient.getPeerStateSnapshot()` now
exposes per-peer initiation forensics and a sweep liveness counter so
the next debugging round can answer "which gate stopped this dial?"
without instrumenting polly internals:

- `slotInitiationRejectionReason: SlotInitiationRejectionReason | undefined`
  on each peer — names the gate that rejected this dial right now:
  `not-in-keyring`, `not-present`, `tie-break-other-side`,
  `slot-already-exists`, `self`, or `fatal-error`. Computed at snapshot
  time so it always reflects the current state, except `fatal-error`
  which sticks to the throw that produced it until the next successful
  construction.
- `slotInitiationDecision: SlotInitiationDecision` — the full record
  including the decision (`accepted` / `rejected`), the reason, the
  error message (when `fatal-error`), and the timestamp.
- `lastSyncHandshakeAttempt: SyncHandshakeAttemptSnapshot` on each slot
  — the four load-bearing timestamps for the handshake timeline:
  `dataChannelOpenedAt`, `peerCandidateEmittedAt`,
  `firstOutboundSendAt`, `firstInboundMessageAt`. A connected slot
  with `peerCandidateEmittedAt` set but `firstOutboundSendAt` undefined
  is the polly#106 Failure B shape made observable; the consumer can
  now tell whether the adapter signalled "ready" upward, whether
  Automerge dispatched a send through the adapter, and whether bytes
  actually arrived from the peer.
- `sweep: SweepSnapshot` — the periodic re-evaluation's tick count,
  last-fired timestamp, configured interval, and enabled flag. Lets a
  consumer rule out "sweep is dead" before chasing the
  `shouldInitiateTo` gates.

Verification: `examples/mesh-slot-initiation-realistic-keyring/`
constructs the failing-shape diff inside polly's own CI — daemon
keyring of 66 known peers (60 filler + 6 real), six real peers
straddling the daemon's lex-tie-break with three arriving via
`peers-present` and three via `peer-joined`, synthetic-throw
injection on one real peer's slot construction — and asserts five
independent corroborating signals: every non-failing real peer is
slotted, the sweep ran at least twice, every connected slot reaches
all four `lastSyncHandshakeAttempt` timestamps, the failing peer is
named with `slotInitiationRejectionReason: "fatal-error"`, and zero
uncaught errors escape polly's dial path. The companion
`POLLY_106_DISABLE_FIX=1` switch monkey-patches the dial entry points
back to the pre-fix shape and asserts the converse: at least one
uncaught error escapes, and the failing peer's rejection reason is
NOT `fatal-error` (because only the per-peer try/catch records that
reason). Both modes write a `transcript.json` with the per-peer
outcome and the full snapshot, so the post-fix-vs-pre-fix bisect is
visible by diffing two transcripts.

### Added

- `MeshWebRTCAdapter.tryCreateInitiatingSlot` (private — exposed
  through every public dial entry point) — single point of per-peer
  try/catch protection. A throw inside `new RTCPeerConnection()` or
  `connection.createDataChannel()` for one peer no longer kills the
  batch.
- `SlotInitiationRejectionReason`, `SlotInitiationDecision`,
  `SyncHandshakeAttemptSnapshot`, `SweepSnapshot` — public types
  exported from `@fairfox/polly/mesh`. Snapshot consumers can now
  type-check their reads against the named reasons.
- `slotInitiationRejectionReason`, `slotInitiationDecision`, and
  `slot.lastSyncHandshakeAttempt` fields on
  `getPeerStateSnapshot().peers[]`. Top-level `sweep` block on the
  same snapshot.
- `examples/mesh-slot-initiation-realistic-keyring/` — runnable
  falsification harness with `POLLY_106_DISABLE_FIX=1` env switch.

## [0.53.0] - 2026-05-13

### Fixed

#### `MeshWebRTCAdapter` ignored `knownPeers` mutations made after construction (#103)

The mesh client documented `applyPairingToken(token, keyring)` as a
post-construction operation whose effects were visible to the next
send and receive. That was true at the crypto-envelope layer
(`MeshNetworkAdapter` already re-read the keyring on every message)
but not at the WebRTC layer: `MeshWebRTCAdapter` snapshotted
`keyring.knownPeers.keys()` into a private Set at construction and
never refreshed it. A long-lived daemon — the
`fairfox daemon start --foreground` shape — that paired a new
device after its mesh client was up therefore never dialled the new
peer. Combined with the lex-tie-break rule in `shouldInitiateTo`,
the failure was a hard deadlock whenever the would-be initiator was
the side missing the new entry: both sides waited for the other to
offer, peer counts stayed at zero, no Automerge sync ever flowed.

The fix makes the WebRTC adapter use the same live keyring source
the crypto layer uses (`createMeshClient` threads the source
through; direct `MeshWebRTCAdapter` consumers can opt in via the
new `keyringSource` option), and adds a periodic re-sweep — every
2000ms by default, configurable via
`rtc.knownPeersRefreshIntervalMs` on `createMeshClient` and the
matching option on `MeshWebRTCAdapter` — that retries
`shouldInitiateTo` against the live keyring for every peer
currently in the signalling roster. New entries arriving via
`applyPairingToken` are picked up on the next sweep, with no
consumer code change required. Two new methods on the `MeshClient`
handle — `refreshKnownPeers()` (skip the wait between sweeps after
a known pair event) and `getPeerStateSnapshot()` (plain-data
snapshot of per-peer keyring/signalling/slot state for consumer
diagnostics) — close the observability gap noted in item 7 of the
ticket.

Captured-set behaviour is preserved as a fallback for direct
`MeshWebRTCAdapter` consumers that do not pass a `keyringSource`.

Verification: `tests/integration/mesh-recovery-pair-stale-known-peers.test.ts`
constructs the failing-shape diff (≥ 5 unrelated `knownPeers` on
peer A, peer A's mesh client constructed before B is folded into
its keyring, lex-greater peer-id as the would-be initiator,
per-run sentinel propagated through the mesh) and asserts five
independent corroborating signals: both repos see a peer, the
per-run sentinel lands on peer B, peer A's snapshot reports peer
B as known-in-keyring and present-in-signalling, peer A's slot
for peer B reaches `connectionState=connected`, and the data
channel reaches `readyState=open`. The test takes ~500ms on the
post-fix path and times out at 16s on the pre-fix path with a
clean diff. The companion `examples/mesh-recovery-pair/`
runnable example exposes the same shape through the public API,
with a `POLLY_103_DISABLE_FIX=1` env switch that turns off the
sweep so the same example produces both outcomes against
post-fix polly — exit 0 on success, exit 1 on contract violation,
exit 2 on refusal under a false-positive surface.

### Added

- `MeshClient.refreshKnownPeers()` — re-evaluate every peer in the
  signalling roster against the live keyring and dial newly
  authorised ones. The periodic sweep calls this internally; the
  method is exposed for consumers that want to skip the wait
  after applying a pair token.
- `MeshClient.getPeerStateSnapshot()` — plain-data snapshot of
  per-peer state (keyring membership, signalling presence, slot
  signalingState / iceConnectionState / connectionState /
  dataChannelState, pending-send and pending-ICE queue depths).
  Diagnostic surface requested in #103 item 7.
- `MeshWebRTCAdapterOptions.keyringSource` — opt-in live-keyring
  source for direct adapter consumers. `createMeshClient` wires
  this automatically.
- `MeshWebRTCAdapterOptions.knownPeersRefreshIntervalMs` and the
  matching `rtc.knownPeersRefreshIntervalMs` on
  `createMeshClient` — sweep interval, default 2000ms. Set to 0
  to disable.
- `examples/mesh-recovery-pair/` — runnable demonstration of the
  fix shape.

## [0.48.0] - 2026-05-11

### Added

#### LLM-cliché checks in `pollyCorePlugin`

Five new checks ship under the `polly:` namespace and bundle into
`pollyCorePlugin` alongside the existing core checks:

- `polly:no-banners` — bans decorative comment dividers
  (`// ─────`, `// =====`, `// ----------`) that LLM-generated code
  scatters between sections. Matches `[=]{5,}`, `[-]{10,}`, or
  `[─━═]{3,}` in any `//` comment.
- `polly:no-decorative-emoji` — bans 🚀 ✨ 🎯 🎉 ⚡ 📦 🧩 used as visual
  flair in source.
- `polly:no-marketing` — flags overused booster words
  (`comprehensive`, `robust`, `elegantly`, `seamless(ly)`, `leverages`,
  `utili[sz]es`) and the `ensures that` filler phrase in both source
  and markdown.
- `polly:no-note-prefix` — bans `// Note:` / `// Important:` /
  `// Warning:` / `// TIP:` / `// NB:` openers.
- `polly:no-commented-code` — bans single-line commented-out source
  (`// import`, `// const`, `// function`, etc.).

Each check is parameterised with `zones`, `skipDirs`, `allowFiles`, and
`extensions`, defaulting to polly's own layout
(`src/`, `tools/`, `cli/`, `scripts/`, `recipes/`, `examples/`, plus
`docs/` for the marketing check). Per-line suppression is available
via a trailing `// audit-allow: <kind>` marker, where `<kind>` is one
of `banner`, `emoji`, `marketing`, `note-prefix`, `commented-code`.

`POLLY_CORE_VERSION` bumped to `0.48.0`. The plugin path lives at
`tools/quality/src/plugins/cliche-checks.ts`; the matching test suite
covers each rule's positive and negative cases plus the audit-allow
suppression path (`tests/unit/quality/plugins/cliche-checks.test.ts`).

### Cleaned

The polly source tree was scrubbed against the same rules in
preparation for this release: 410 banner-divider lines removed across
54 files, 4 decorative emoji stripped from CLI/server startup banners,
29 marketing-word hits rewritten in source comments and docs prose, 32
`// Note:` prefixes dropped, and 12 commented-code lines either
implemented, converted to TODOs, or restructured into JSDoc-style
examples. The tree is at zero violations across all five rules at
release time.

### Documentation

The reference docs in `docs/` were audited end-to-end for accuracy
and rewritten where they had drifted from source. The biggest fixes:

- The peer/mesh import paths in `README.md` and `docs/STATE.md` now
  point at the actual subpath exports (`@fairfox/polly/peer`,
  `@fairfox/polly/mesh`) rather than the package root.
- `docs/ERRORS.md` previously listed a fabricated ten-class hierarchy
  and an `ErrorCode` enum that did not exist; the rewrite documents
  the seven real classes in `src/shared/lib/errors.ts`
  (`ExtensionError`, `TimeoutError`, `ConnectionError`,
  `MessageRouterError`, `HandlerError`, `APIError`, `OffscreenError`)
  and the `ErrorHandler` helper.
- `docs/MESSAGING.md` corrected the `RoutedMessage` envelope shape
  (`targets: Context[]`, not `target: Context | 'broadcast'`), the
  `MessageHandler` mapping (`STATE_SYNC: Context[]` instead of the
  fictional `'broadcast'` literal), the `MessageBus` generic
  signature, and the `STATE_SYNC` payload shape. The 343-line
  inline source dump was replaced with a description that points at
  the real implementation.
- `docs/ADAPTERS.md` was rewritten to point at `src/shared/adapters/`
  rather than inline a 1,000-line snapshot of source that had
  drifted from the real `RuntimeAdapter` interface and pointed at a
  non-existent `fetch.chrome.ts` file.
- `docs/LOGGING.md` was rewritten to remove duplicated source dumps
  and the `// ✅ Good` / `// ❌ Bad` template patterns; it now points
  at the real `MessageLoggerAdapter` and `LogStore` implementations.
- `docs/TESTING.md` had one stale `SIGNAL_UPDATE` example corrected
  to `STATE_SYNC` and lost an unfalsifiable "Coverage: ✅ ..."
  checklist.
- `CONTRIBUTING.md` lost references to scripts that do not exist
  (`bun run setup`, `bun run test:framework*`, `bun run tla:*`), had
  its formatter section corrected against `biome.json` (double
  quotes, always semicolons, ES5 trailing commas — previously
  inverted), and replaced the Conventional-Commits framing with the
  project's actual plain-English commit policy.
- `examples/README.md` lost the pitch-deck framing
  (`**NEW!** 🎉`, "Production-ready (minimal overhead)") and the
  `team-task-manager` description was reconciled with what the
  example actually demonstrates (role-based access and verified
  counts, not end-to-end encryption).
- `docs/DX-IMPROVEMENTS.md` and `docs/MIGRATION-DX-ENHANCEMENTS.md`
  were deleted — both were v0.13-era pitch-deck-shaped docs whose
  example paths no longer existed and whose "30-40% less
  boilerplate" framing was many versions out of date.

`LogStore` is now re-exported through `@fairfox/polly/background` so
the LOGGING doc's import example resolves. Net diff across all docs
work: −4,283 lines, +1,059 lines across 15 files (plus 2 deleted).

## [0.47.0] - 2026-05-06

### Added

#### Attest workflow with GitHub commit-status posting (#97)

Closes the last open child of #80. `polly quality attest` runs every
registered check, signs the result on success, and posts a GitHub
commit status that branch protection can require as a merge gate.

`tools/quality/src/attest.ts` carries the workflow. A run refuses to
attest a dirty working tree (`git status --porcelain` non-empty);
once the tree is clean it resolves the current commit sha, the gh
user, and the repo slug, then runs every registered check through
the cache. A red result aborts with no status posted and a summary
message naming the failed checks. A green result computes a SHA-256
digest over the commit sha plus the sorted check ids, ok flags, and
violation messages — `durationMs` and the `cached` flag are
deliberately excluded so a cache-warmed re-attest produces the same
digest as the original. The status posts under
`polly/attested/<gh-username>` (or `polly/deploy-attested/<…>` when
`polly quality attest deploy` is invoked) and is signed against the
sha so branch protection can pin a required check by name.

Authentication piggybacks on the local `gh` CLI rather than reading
a `GITHUB_TOKEN` env var. Every contributor running `polly quality
attest` already authenticated `gh` for issue and PR work; shelling
out keeps the dependency surface zero and the auth surface single.
The post itself is a `gh api -X POST repos/<slug>/statuses/<sha>`
call so the failure surface is the same one the user already debugs
when `gh` misbehaves.

The signed entry persists at `.cache/polly-quality/attest/<sha>.json`
so a re-invocation on the same commit short-circuits to a status
refresh; the report on disk records the digest, the context, and the
attestation timestamp.

The CLI gains `polly quality attest` and `polly quality attest
deploy` subcommands. The deploy variant currently reuses the same
flow with a renamed status context; the consumer-defined preflight
hook (e.g. lingua's TLA+ verify) is the natural follow-up and lands
when a consumer needs it without changing the public command shape.

Tests in `tests/unit/quality/attest.test.ts` cover digest determinism
across reordering and cache-warmed re-runs, the result-changes-the-
digest invariant, the sha-changes-the-digest invariant, and the
`summariseRunReport` shape. The behavioural path that posts to
GitHub runs against a real `gh` binary on real authentication and is
exercised by attesting an actual commit.

The umbrella issue #80 is now fully landed across 0.42.0 → 0.47.0.

## [0.46.0] - 2026-05-06

### Added

#### polly-ui registry exports and the polly-ui plugin (#89, #90, #91, #92, #93, #94)

This release lands the polly-ui side of the umbrella. A new
`@fairfox/polly/ui/registry` subpath exposes the canonical token and
component lists as importable data, and a new `pollyUiPlugin` re-homes
the existing CSS family and shared-components ban under a dedicated
`polly-ui` namespace, alongside a new `polly-ui:no-inline-handlers`
check.

`scripts/build-polly-ui-registry.ts` parses
`src/polly-ui/theme.css` for every `--polly-*: <value>;` declaration
inside the `:root` block, infers a category for each token from its
name prefix (color, spacing, radius, typography, motion, sizing,
shadow, z-index), and emits `src/polly-ui/registry.generated.ts`
with `pollyUiTokens: readonly PollyUiToken[]`. The same generator
walks `src/polly-ui/index.ts` for exported components and
`tools/quality/src/check-shared-components.ts` for native-element
replacements, producing `pollyUiComponents: readonly
PollyUiComponent[]` keyed by component name. The `build:lib` script
runs the generator before the bundler so a new token in `theme.css`
is in the published registry without a hand-edit. A second script
entry, `build:registry`, runs the generator alone for fast
iteration. `src/polly-ui/registry.ts` is the hand-written re-export
that pins the public API path; the generated module is what the
re-export reads from.

`tools/quality/src/plugins/polly-ui.ts` exports `pollyUiPlugin`
with six checks. `polly-ui:css-layout`, `polly-ui:css-quality`,
`polly-ui:css-vars`, and `polly-ui:css-unused` each wrap the existing
`checkCss*` function under the `polly-ui` namespace; the underlying
behaviour is identical to the pre-host invocation, only the
integration surface changes. `polly-ui:shared-components` wraps
`checkSharedComponents` and surfaces the
element → primitive mapping in violation messages so a contributor
can fix without consulting the documentation. The CSS family
currently parses polly-ui's CSS at scan time rather than reading the
new registry; swapping the inner discovery for a registry lookup is
a follow-up that will not change the public check ids.

`polly-ui:no-inline-handlers` is a new check. It bans inline JSX
event handlers (`onClick={fn}` and the rest of the React-style
`on*` family) in `.tsx` files. The intent is to push consumers
toward declarative event delegation via `data-action` attributes, the
pattern lingua's ADR 0019 selected. The runtime dispatcher that makes
the alternative work — a Provider mounted near `<OverlayRoot>`
that registers a delegated event listener and routes by
`data-action` — is a follow-up: it belongs in
`src/polly-ui/actions.tsx`, not under the quality plugin host, and
it needs a real Preact implementation rather than a wrapper. The
check on its own is useful immediately because it forces the
consumer to pick an alternative; the runtime can land in a
subsequent release without changing the check's id or shape.

`pollyUiPlugin` is exported from `@fairfox/polly/quality` so a
consumer's `polly.config.ts` can compose
`{ plugins: [pollyCorePlugin, pollyUiPlugin, localPlugin] }`.
Tests in `tests/unit/quality/plugins/polly-ui.test.ts` cover the
six-check registration, the no-collision invariant when registered
alongside `pollyCorePlugin`, and clean / dirty / allowlisted /
test-file-excluded paths for `polly-ui:no-inline-handlers`.
Tests in `tests/unit/polly-ui-registry.test.ts` cover the registry
shape: token categories, non-empty defaults, the canonical accent /
surface / text tokens, the Button → button and Modal → dialog
component replacements, and the `polly-` prefix invariant.

The next outstanding child of #80 is #97 (attest workflow + GitHub
commit-status posting). That ticket touches the GitHub API on real
PRs and is not safe to ship blind; it deserves its own release with a
human in the loop for the first staging post.

## [0.45.0] - 2026-05-06

### Added

#### Final core-check batch: import-graph and types orchestrator (#84, #85, #86)

This release closes out the core-check track of #80. Four checks ship
together in `tools/quality/src/plugins/import-checks.ts`, all
parameterised, all silent or zero-impact unless a consumer opts in
via `polly.config.ts`. Polly's own pre-commit pipeline does not
currently run them; they exist for downstream consumers (lingua,
fairfox, warehouse-experiments) and ship under the core plugin
namespace so adoption is a one-line config change.

`polly:relative-imports` (#84) bans `../` imports beyond a
configurable depth threshold (default 1). Imports starting with
`#src/` or any other subpath prefix pass unconditionally because they
are package-level subpath imports rather than relative paths. This
encodes the convention that single-level relatives are local and
multi-level relatives signal a missing subpath import.

`polly:tsconfig-paths` (#84) walks every `tsconfig.json` and
`tsconfig.base.json` it finds and flags any
`compilerOptions.paths` entry. The rule's intent is to push consumers
toward `package.json` subpath imports rather than tsconfig-level
aliasing, since the former survives every bundler's resolver and the
latter does not. Specific aliases can be allowlisted by name through
`allowedAliases` for incremental migrations.

`polly:no-raw-http` (#86) forces HTTP calls through a configured
canonical client. The check is opt-in: without `canonicalClient` set
the rule no-ops. With it set, any file that calls `fetch`,
`XMLHttpRequest`, or `axios` outside a configured allowlist fails,
unless the file itself is the canonical-client implementation
(detected by an `export … from "<canonicalClient>"` re-export line).
Lingua's existing `TypeSafeRESTClient` enforcement maps directly to
this check via `{ canonicalClient: "#src/api/typed-rest-client" }`.

`polly:types` (#85) runs `tsc --noEmit -p <package>` against each
workspace package found by glob (default `packages/*` plus the root)
in parallel, aggregates per-package failures into the run report,
and reports each one with a 30-line tail of tsc output. It does not
declare `filesRead` because the TypeScript dependency graph reaches
far beyond any glob the wrapper could write; tsc's own incremental
cache is the right place for that complexity to live, and bypassing
the polly cache means each invocation re-runs at the cost tsc itself
sets.

Tests in `tests/unit/quality/plugins/import-checks.test.ts` cover
relative-import depth thresholds (default and custom), the
subpath-imports pass path, tsconfig-paths flagging plus
allowedAliases override, no-raw-http silent default and
canonical-client-configured paths, and the polly:types
no-workspace-found graceful exit.

## [0.44.0] - 2026-05-06

### Added

#### Three more parameterised core checks (#87, #88, #99)

This release adds the next batch of checks to `pollyCorePlugin`. All
three are parameterised — defaults match polly's own pre-commit
surface; consumers override via the `checks` block of
`polly.config.ts`. Implementations live in
`tools/quality/src/plugins/extra-checks.ts`.

`polly:forbidden-deps` (#87) bans imports from a configured list of
packages. The default list mirrors polly's existing
`scripts/check-no-forbidden-deps.ts`: alternative test runners
(vitest, jest, mocha, ava, tap, uvu), alternative linters (eslint,
prettier, tslint), deprecated HTTP libraries, and the moment family.
The `banned` config is a map of category description → package
prefixes, so violations come back tagged with the category as
context. Test files are excluded — mocks legitimately reference
banned packages — and the issue's workspace-package-json mode is
deferred behind the import-graph mode that polly itself runs.

`polly:no-state-hooks` (#99) bans `useState`, `useReducer`, and
`useSignal`. Polly is signals-first; the rule encodes that stance
across the codebase. The check is regex-based rather than AST-based
because the rule shape is simple (match a hook name word boundary)
and the cost of an AST walker is not earned by what it would catch
that the regex misses. `allowedFiles` accepts glob patterns
(matched via `bun`'s `Glob`) so a migration path can carve out
specific files without disabling the rule globally.

`polly:typographic-quotes` (#88) is opt-in. The default config is
silent — the rule only fires when a consumer points a glob at a
zone. Files inside `typographicZone` fail on straight quotes
(`'`, `"`); files inside `straightZone` fail on typographic quotes
(`'`, `'`, `"`, `"`). Both zones can coexist when a project uses
straight quotes in code and typographic quotes in user-facing
strings.

Tests in `tests/unit/quality/plugins/extra-checks.test.ts` cover
each check's clean and dirty paths, the test-file exclusion for
forbidden-deps, the `allowedFiles` exemption for no-state-hooks,
the silent default for typographic-quotes, and the two-zone
configurability for the quotes check.

## [0.43.0] - 2026-05-06

### Added

#### Three additional core checks (#81, #82, #83)

The 0.42.0 plugin host shipped four wrapped checks in `pollyCorePlugin`.
This release adds three more that already existed as
`scripts/check-*.ts` scripts in the polly repo and wraps each into the
plugin contract so downstream consumers (lingua, fairfox,
warehouse-experiments) can pick them up by adding `pollyCorePlugin` to
their `polly.config.ts` rather than copying the script.

`polly:security` (#81) wraps `semgrep scan`. The check accepts a
`config`, `severities`, and `exclude` block; defaults match polly's
own pre-commit invocation (`--config auto`, severities ERROR and
WARNING, excluding Dockerfile and docker-compose). When semgrep is
absent from PATH, the check returns `ok: false` with the install
instructions surfaced as a message rather than throwing — so a
contributor on a fresh machine sees the actionable hint instead of a
crash. `cacheKeyExtras` captures the ruleset name plus the severity
and exclude lists, so a config flip re-scans even on identical
files.

`polly:boundaries` (#82) wraps directional zone-ban enforcement.
Polly's existing `scripts/check-package-boundaries.ts` enforces that
`src/` cannot import `tools/`, `cli/`, or `scripts/`, and that
`tools/` cannot import `cli/` or `scripts/` — keeping the published
library surface free of dev tooling. The plugin port keeps the same
default rules and exposes them as configuration so consumers with
different zone layouts can override `bans`, `zones`, and `skipDirs`
directly. The issue text describes a workspace-dependency model
(each package may only import packages it lists in its
`dependencies`); polly is a single-package repo and uses directional
bans, so that is what ships here. The workspace-dep model can be
layered on as an additional configuration mode in a future release
when a consumer needs it.

`polly:server-imports` (#83) wraps the browser-context import
enforcement. Files inside browser-targeting directories (`src/popup`,
`src/content`, `src/devtools`, `src/options`, `src/offscreen`,
`src/page`, `src/ui`, `src/polly-ui`, `tools/test/src/browser`)
cannot import `node:fs`, `bun:sqlite`, `better-sqlite3`, or any of
the other server-only specifiers polly already bans. The check
exposes `browserPaths`, `bannedSpecifiers`, `allowFiles`, and
`skipDirs` so a consumer with different browser surfaces can
configure the rule without reimplementing it.

The implementations live in `tools/quality/src/plugins/core-checks.ts`
and are appended to `pollyCorePlugin.checks` so every check still
ships under one plugin namespace. Tests in
`tests/unit/quality/plugins/core-checks.test.ts` cover the boundary
clean and dirty paths, the server-imports clean and dirty paths
plus a non-browser-package skip path and a custom-config override
path, and the `polly:security` registration plus description shape.
The semgrep behavioural path is exercised by the existing pre-commit
pipeline that runs the underlying tool in CI; mocking PATH to test
the missing-tool branch is not portable across platforms and is left
to inspection of the wrap source.

## [0.42.0] - 2026-05-06

### Added

#### Quality plugin host with content-hash cache (#80, #95, #96, #98)

Issue #80 calls for `@fairfox/polly/quality` to become a plugin host
that consumers compose from a polly-provided core, a polly-ui-provided
plugin, and project-local plugins. This release lands the foundation:
the contract, the runner, the cache, and a `pollyCorePlugin` that
wraps the four checks polly already shipped. The remaining children
of #80 (attest workflow, the new core checks, the polly-ui plugin)
build on the contract this release defines.

A `Check` declares `id`, `description`, optional `validate(config)`,
optional `filesRead(config, root)`, optional `cacheKeyExtras(config)`,
and `run(ctx)`. A `QualityPlugin` bundles checks under a namespace
that prefixes every check id (e.g. `polly:no-as-casting`). The host
in `tools/quality/src/host.ts` registers plugins, refuses duplicate
plugin names and check ids, validates config at load time, and runs
the requested set in parallel. A check that throws is caught and
reported as a failure with the error attached, so one broken plugin
does not abort the run.

The cache in `tools/quality/src/cache.ts` is a standalone module:
`computeInputsHash` returns a SHA-256 over the sorted file contents,
sorted env extras, and tool versions a check has declared as inputs;
`getCachedOutcome` and `setCachedOutcome` read and write JSON entries
under `.cache/polly-quality/<id>.json` via atomic temp + rename. A
hit returns the prior outcome instantly; a miss runs the body and
persists the result. Failing outcomes are not cached so a fix is
visible on the next run rather than after the next input change.
Corrupt cache files are treated as misses with a warning so a
half-written entry from a crashed prior run does not block a CI
build.

`pollyCorePlugin` in `tools/quality/src/plugins/core.ts` wraps four
existing checks: `polly:no-as-casting`, `polly:no-require`,
`polly:secrets`, `polly:gitignore-cross-check`. Each wrap declares
`filesRead` honestly so the cache can short-circuit a re-run on
unchanged inputs. The underlying functions (`checkNoAsCasting`,
`checkNoRequire`, `checkSecrets`, `checkGitignoreCoversAllowlist`)
keep their existing exports and signatures unchanged; the plugin
path is the new way; the function path stays the same. The CSS
family and shared-components live in a separate polly-ui plugin
(#92–#94) because they belong to the styled-component contract
polly-ui owns and depend on a registry-export step (#89) that is not
in this release.

The `polly quality` CLI gains two new subcommands:

```
polly quality list                       # list registered checks
polly quality run                        # run every registered check
polly quality run polly:no-as-casting    # run a specific id (or several)
polly quality run all                    # alias for `run`
polly quality run --no-cache             # bypass the cache
```

Existing positional subcommands (`no-as-casting`, `no-require`, the
`css*` family) remain unchanged for back-compat. A
`tools/quality/src/config.ts` loader reads `polly.config.ts` and
pulls a `quality` block in the form `{ plugins: [...], checks: {} }`;
absent or empty configs default to `pollyCorePlugin` so the new
subcommands work out of the box.

Tests in `tests/unit/quality/cache.test.ts`,
`tests/unit/quality/host.test.ts`, and
`tests/unit/quality/plugins/core.test.ts` cover hash determinism,
cache hit/miss/corrupt-recovery, registration collisions, validation,
parallel execution, error containment, and per-wrap parity with the
underlying functions.

## [0.41.0] - 2026-05-06

### Added

#### Precondition-locality analysis closes the read-side soundness gap

Issue #79. Compositional verification has been sound on writes since
`checkNonInterference` shipped — a handler that writes to a field
owned by another subsystem is rejected, so the per-subsystem passes
never disagree about who set what. The read side has been silently
unsound. A handler in subsystem A whose `requires()` reads state
owned by subsystem B never has its postcondition evaluated under the
compositional verification of A alone: none of B's handlers run
during A's pass, so the pre-state A's handler waits for is never
produced, and from inside A's verification this looks identical to a
handler that is unreachable. TLC reports A as PASS, the
`EnsuresAfter_*` property appears in the spec, and there is no signal
that the postcondition the user wrote was never fired.

The new `tools/verify/src/analysis/precondition-locality.ts`
mirrors `non-interference.ts` on the read side. For each handler it
walks every `requires()` expression, extracts the state field
references using the same patterns the TLA+ generator uses
(`state.x.y`, `signal.value.field`, bare `signal.value`), normalises
each ref against the dot-form and underscore-form variants of every
subsystem's declared state, and flags any read whose owning subsystem
is not the handler's own. Reads of unowned fields and payload-only
preconditions are ignored — they cannot cross a subsystem boundary
and so cannot threaten the soundness of the decomposition.

The `polly verify` CLI now runs the analyzer right after
non-interference and emits a green check or a yellow warning block in
the same shape. Each violation reports the handler, the field it
reads, the owning subsystem, and the source expression, with a
trailing reminder that the handler's `ensures()` postcondition will
not be evaluated under the current decomposition. Restructuring
subsystem boundaries to keep preconditions local closes the gap; the
warning makes the gap visible so the choice is no longer silent.

`scripts/verify-issue-79.ts` is the verification artefact. It builds
two fixtures that share a structure — three handlers across two
subsystems — and differ only in whether one handler's `requires()`
crosses a subsystem boundary. The clean fixture asserts the analyzer
returns `valid: true`; the violating fixture asserts exactly one
violation surfaces, with the expected handler/field/owner. The script
exits 0 only when both assertions hold. No Docker or TLC is
required: the analyzer is static, and the artefact runs in
milliseconds against the same module the CLI invokes.

## [0.39.0] - 2026-05-04

### Changed

#### Dependency refresh, TypeScript 6 compatibility, and Java 21 in the verifier

This release refreshes every dependency in the published surface and
widens the TypeScript peer constraint so consumers on the 6.0 line
stop receiving peer warnings. The only constraint that loosened is
`peerDependencies.typescript`, which moved from `^5.9.3` to
`>= 5.9.3`. Consumers staying on 5.9.x see no change. Consumers on
6.0 — the version Polly itself now compiles against — install
without a warning for the first time.

Several transitive deps moved by a major. `ts-morph` (used by
`tools/analysis` for handler, context, type, and integration
extraction) went from 21 to 28; the AST surface Polly relies on is
unchanged, but the version is far enough ahead that subtle
behavioural differences in TypeScript node walking are theoretically
possible. `serialize-javascript` (used by the function-serialization
round-trip that carries `$constraints` predicates between code and
TLA+ codegen) went from 6 to 7. The full unit suite passes against
both bumps and the end-to-end TLC verification on the minimal example
explores the same state space as before.

The verifier's Docker image (`tools/verify/Dockerfile`) moved from
`eclipse-temurin:11-jre` to `eclipse-temurin:21-jre`. TLA+ tools
v1.7.4 / TLC 2.19 — the bundled jar — runs unchanged on Java 21,
and the LTS bump means the image continues to receive security
updates from the upstream Temurin distribution. Existing
`polly verify` invocations rebuild on first run; behaviour is
identical.

Every direct and transitive dependency in the root and tests
workspaces is now pinned to an exact version (no `^` or `~`), with
a `bunfig.toml` defaulting future `bun add` invocations to exact
pins. A new `overrides` block in `package.json` carries minimum
versions for transitive dependencies whose previously-resolved
versions had open CVEs (`brace-expansion`, `file-type`, `minimatch`,
`uuid`); after the override `bun audit` and `osv-scanner` both
report a clean tree across the published surface.

### Added

#### Layered security and quality checks

A new `bun run check <name>` orchestrator wires up gitleaks (secret
scanning), semgrep (SAST), `osv-scanner` + `bun audit` (dependency
vulnerability), a forbidden-deps gate that bans superseded test
runners and linters, the existing no-as-casting check, a module
boundary check that enforces direction between `src/`, `tools/`,
`cli/`, and `scripts/`, and a server-imports check that bans
`node:` and `bun:` modules from browser-targeted files. The
aggregate `bun run check all` runs every check and aborts on the
first failure. A `.githooks/pre-commit` invokes the aggregate so
the gate fires before each commit; activate once with
`git config core.hooksPath .githooks`.

The check surface is dev-only — none of the new files
(`Brewfile`, `.gitleaks.toml`, `deps-notes.json`, `osv-scanner`
config, `scripts/check*.ts`, `.githooks/`) ship in the published
package. Required external tools (`gitleaks`, `semgrep`,
`osv-scanner`) are pinned in the new `Brewfile`; install with
`brew bundle`.

## [0.38.1] - 2026-04-30

### Added

#### Validation, ensures-count surfacing, and end-to-end coverage proof for #78

The 0.38.0 change wired `bounds` through `generateSubsystemTLA` and
proved structurally that the override reaches the generated `.cfg`.
A Lamport-style audit raised the right complaint: a string-in-cfg
test cannot show that TLC's exploration actually reaches the
multi-step-reachable handler whose `ensures()` postcondition the
fix was meant to cover. This release closes that gap on three
fronts.

The config validator (`tools/verify/src/config/parser.ts`) now
checks `subsystems.<name>.bounds`. It rejects `maxInFlight < 1` and
flags `maxInFlight > 20` as unrealistic. It rejects
`perMessageBounds[m] < 1`, rejects `perMessageBounds[m]` greater
than the effective `maxInFlight` (the bound is unreachable and the
message will not be explored), and warns when a `perMessageBounds`
key names a handler that is not in the subsystem's `handlers`
list. The last check turns a silent drop into a visible
configuration error: a typo in a handler name no longer hides
behind successful verification.

The `polly verify` CLI now reports the count of `EnsuresAfter_*`
step properties registered per subsystem, and a total across all
subsystems with a one-line reminder that a property only fires at
states where its handler is enabled. The count is the upper bound
on coverage, not the genuinely-fired count, and the report makes
that distinction explicit so the number cannot be read as a clean
"all postconditions verified" signal.

`scripts/verify-issue-78.ts` is the end-to-end mutation test the
audit asked for. It builds a two-handler connection state machine
in which `Disconnect` requires `phase = "connected"` and so is
two-step-reachable from any initial state. The script generates
four specs — correct/mutated × low-bounds/high-bounds — and runs
TLC against each. The interesting rows are the two middle ones:
under `bounds.maxInFlight: 1` even the mutated spec reports PASS,
because `Disconnect` is never enabled and its `EnsuresAfter_*`
property is vacuously true. Under `bounds.maxInFlight: 2` the same
mutation falls out as a temporal-property violation in roughly
three seconds. The script returns 0 only when all four cases match
their expected outcome, so the verification artefact lives next
to the feature and answers the question directly: yes, the
override changes which postconditions TLC actually evaluates, on
this fixture, today.

A separate ticket (#79) tracks the deeper soundness concern the
audit named: a handler in subsystem A whose `requires()` reads
state owned by subsystem B will silently never have its
postcondition evaluated under the compositional verification of A
alone. That is a static-analysis pass to add next to
`checkNonInterference`, and it is genuinely separate work from the
bounds primitive itself.

## [0.38.0] - 2026-04-30

### Added

#### Per-subsystem message bounds for multi-step ensures

Issue #78. The `ensures()` postconditions wired into step properties
by #74/#75 only fire if TLC reaches a state where the handler is
enabled. A handler that requires another handler to have fired first
— `handleDisconnected` only runs once `StartConnecting` has put the
connection into a connected phase, `becomeLeader` only after a chain
of three or four messages, `submitSuccess` only after a `ShowModal`
and a `StartSubmitting` — was a postcondition TLC never evaluated.
The global `maxInFlight` controls how many distinct messages may sit
in flight at once, and raising it from one to two carries the entire
message-router infrastructure along: ports, the message queue,
`deliveredTo`, `routingDepth`, payload non-determinism. On a
representative codebase, `maxInFlight: 2` against the auth subsystem
with unbounded payloads excluded produced 2.2 GB of TLC state files
in twenty minutes; the payload-free app subsystem of three handlers
produced 287 MB in fifteen.

The fix adds an optional `bounds` field to `SubsystemConfig`:

```ts
subsystems: {
  connection: {
    state: ["connectionState.phase"],
    handlers: ["StartConnecting", "Connected", "Disconnected", "BecomeLeader"],
    bounds: {
      maxInFlight: 2,
      perMessageBounds: { Connected: 1 },
    },
  },
}
```

`generateSubsystemTLA` already builds a filtered config per subsystem
before handing it to the standard generator. The new helper
`applySubsystemBounds` layers the override on top of that filtered
config: `bounds.maxInFlight` replaces the inherited global, and
`bounds.perMessageBounds` merges over the filtered per-message map
after the parent map has been narrowed to the subsystem's handlers.
Subsystems without `bounds` keep the parent's values exactly as
before.

The trade-off becomes local. A subsystem of payload-free handlers
can run at a higher `maxInFlight` and exercise its multi-step
ensures, while subsystems that carry unbounded payload domains stay
at the cheaper global setting. The mutation-test guarantee from
#74/#75 reaches the postconditions on multi-step-reachable handlers
(`handleDisconnected`, `becomeLeader`, `resolveConflict`,
`submitSuccess`) one subsystem at a time, without paying the global
exploration cost of doing so for every subsystem at once.

## [0.37.0] - 2026-04-30

### Fixed

#### Renamed-property assignments now contribute to the payload model

Issue #77. The handler walker recognised the shorthand assignment
`{ theme }` as a payload contribution but silently dropped its
renamed-property equivalent `{ currentView: view }`. The two forms
differ only in syntax, so the inconsistency split codebases stylistically:
field names that read as locations (`currentView`, `activeHubTab`) had
to match parameter names that read as intent (`view`, `tab`), or
verification would simply not see the assignment.

The action body lost the renamed assignment entirely, leaving the
modeled handler with a phantom no-op for that field. Worse, an
`ensures()` clause referring to the parameter still produced
`payload.<param>` in the generated property, even though the action
body had never added the parameter to `PayloadType`. TLC reported
`Evaluating action property EnsuresAfter_* failed` on a name it could
not resolve, and the source of the mismatch — two extractors disagreeing
about whether the parameter belonged to the payload — was invisible
from the surface of the spec.

The fix lives in `extractRegularPropertyAssignment`. The extractor
already had two branches: one for literal initializers
(`extractValue`) and one for property-access tracing
(`extractPayloadPropertyParam`, e.g. `role: payload.role`). A bare
parameter Identifier fell between them. A third branch closes the
gap: when the initializer is an Identifier whose text matches a
function parameter, the extractor records
`{ field, value: "param:<paramName>" }` — the same marker the shorthand
path already emits. Action body and ensures extractors now agree on
the payload model, and the codegen wires the parameter into
`PayloadType` and the `EXCEPT` clause as expected.

The codepath the fix joins is well covered downstream. Issue #72's
payload-domain wiring and issue #73's per-action ensures Asserts both
consume the `param:` marker; the renamed-property form now flows
through both without further changes.

## [0.36.0] - 2026-04-30

### Fixed

#### Multi-target sends no longer false-positive `EnsuresAfter_*` properties

Issue #75. The 0.35.0 step-temporal property emitted by the codegen
quantified over the whole target set:

```tla
=> \A target \in messages[m].targets :
     (target \in Contexts /\ ports[target] = "connected")
     => contextStates'[target].phase = "connected"
```

Routing only mutates one target at a time — `RouteMessage` selects via
`\E target \in msg.targets` and runs `StateTransition(target, ...)` on
that one — so any other connected target in the message's target set
keeps its pre-step state. When the predicate's expected value differs
from a sibling's pre-state (the common case, since `ensures()` typically
asserts a non-init value), the property false-positives. In a project
with `Contexts = {background, content, popup}` and a `CONNECT` handler
asserting `phase === 'connected'`, every multi-target send tripped the
property even though the handler did exactly the right thing on the
routed target.

The fix records the routed target on the message itself. `MessageRouter`
gains a `deliveredTo: ContextType \cup {NoTarget}` field on the message
record, set by `RouteMessage` / `UserRouteMessage` to the chosen target
on successful delivery. The property template binds `target` via `LET`
to that field instead of universally quantifying over the target set:

```tla
=> LET target == messages'[m].deliveredTo IN
     (target \in Contexts /\ ports[target] = "connected")
     => contextStates'[target].phase = "connected"
```

The wrong-target catch from #74 still trips, because the predicate now
reads the post-state of the actually-routed context — exactly the
target whose `contextStates` entry the EXCEPT touched.

Recording `deliveredTo` makes routing nondeterminism observable in the
state, which multiplies distinct states by a factor proportional to
`|targets|` per delivered message. Examples that exercise multi-target
sends at depth 8 may need a slightly tighter depth bound; the
full-featured example dropped from `maxDepth: 8` to `6`.

`scripts/verify-issue-75.ts` is the end-to-end artefact: it generates a
multi-context, multi-target spec where the handler writes the asserted
value, runs TLC, and confirms no false positive. It also generates a
companion wrong-target spec and confirms TLC still flags the violation.

Closes #75.

## [0.35.0] - 2026-04-29

### Changed

#### `ensures()` postconditions are step-temporal properties, not action-body conjuncts

0.33.0 wrapped each postcondition in TLC's `Assert(P, "msg")` and added
it as a conjunct in the handler's action body, on the assumption that a
failed Assert would halt TLC. Issue #74 confirmed empirically that this
still acts as a guard: when the EXCEPT primes a value that fails the
predicate, TLC's action evaluator catches the resulting `EvalException`
and treats the binding as not-a-successor — the buggy transition simply
doesn't fire, no invariant is reported as violated, and the model still
verifies green. The Assert-as-conjunct fix never actually closed the
bug class issue #73 named.

The codegen now lifts each handler's postconditions into a per-handler
step-temporal property emitted into the `PROPERTIES` section:

```tla
EnsuresAfter_HandleDisconnect ==
  [][
    \A m \in 1..Len(messages) :
      (messages[m].status = "pending"
       /\ messages'[m].status = "delivered"
       /\ messages[m].msgType = "DISCONNECT")
      => \A target \in messages[m].targets :
           (target \in Contexts /\ ports[target] = "connected")
           => contextStates'[target].phase = "disconnected"
  ]_allVars
```

The predicate fires only on `(s, s')` pairs that just delivered a
message of the matching type, and reads the post-state via
`contextStates'[target]`. TLC handles `[][P]_allVars` as a safety
property — no liveness machinery, no fairness needed — and a violation
is reported as `Action property EnsuresAfter_<HandlerName> is
violated`, with a counterexample trace.

The previous syntax-only test (`ensures-as-assert.test.ts`) was
replaced with `ensures-as-property.test.ts`, and an end-to-end
verification artefact lives at `scripts/verify-issue-74.ts`. The
artefact runs TLC against two synthesised specs — one where the
handler writes the value its `ensures()` asserts, and one where it
writes a different value — and confirms TLC catches the mutation.
This is the shape `CLAUDE.md` calls for: a one-command reproduction
that prints success or a specific failure rather than relying on
green unit tests that exercise the integration surface only on paper.

`requires()` is unchanged. Preconditions stay as enabling conjuncts
in the action body, which is the correct TLA+ idiom for "this handler
doesn't fire here." Only `ensures()` moves to the property layer.

The module-end `=====` line moved out of `addInvariants()` and into a
dedicated final emission step so temporal properties always land
inside the module rather than after its closing line.

Closes #74.

## [0.34.0] - 2026-04-29

### Added

#### Payload-property tracing for longhand object literals

The shorthand `{ field }` and direct `signal.value = paramName.X` paths
already let the verifier see a parameter being written into a modeled
state field. The longhand `{ field: paramName.X }` form did not — the
extractor returned undefined for any non-literal initializer, dropping
the assignment on the floor. Real handlers built the same way the
todo-list `USER_LOGIN` does — `{ id: payload.userId, role: payload.role }`
— surfaced no `role` write to the spec, so an `ensures()` over
`user.role` became a postcondition the verifier could not honour.

Polly now traces the longhand form the same way it traces the
shorthand. Combined with the payload-domain wiring from 0.32.0 and the
ensures-as-Assert change from 0.33.0, longhand assignments participate
fully in verification: the payload field carries the modeled state
field's domain, and the ensures over that field is a checked
postcondition rather than documentation that doubled as a guard.

### Fixed

#### EXCEPT clauses no longer emitted for unmodeled fields

Surfacing the new writes also revealed a quieter codegen issue. EXCEPT
clauses were being emitted for every assignment the extractor
recorded, modeled or not, which after the extractor improvement meant
unmodeled fields like `user.id` and `user.name` appeared in
`contextStates` with values the schema never declared. The codegen now
drops assignments whose target is not part of the (subsystem-filtered)
state config. Without the filter the auth subsystem's state space
ballooned sixfold for no checking benefit.

## [0.33.0] - 2026-04-29

### Changed

#### `ensures()` postconditions emit `Assert(...)` for caught wrong-target transitions

Before this change, an `ensures()` call became a plain conjunct on the
primed state inside the action body. When the EXCEPT wrote one value
and the postcondition expected another, TLC saw the conjunction as
false, marked the action **disabled**, and reported a green model —
even when the handler was visibly broken under mutation testing. The
postcondition was, in effect, documentation that doubled as a silent
guard.

The codegen now wraps every postcondition in TLC's `Assert(P, "msg")`.
Available transitively because `MessageRouter` already extends TLC,
the operator returns true when the predicate holds and raises a
runtime exception naming the failed message otherwise. A wrong-target
EXCEPT now causes TLC to halt with the user-supplied label, instead
of silently disabling the action — closing the bug class issue #73
named.

Surfacing this caught a latent `ensures()` in the `todo-list`
`USER_LOGIN` handler that asserted `user.role !== "guest"`. The
extractor only records literal assignments at that point, so
`role: payload.role` was invisible to the spec; TLC correctly
reported the postcondition as unprovable. The handler's `ensures` was
narrowed to the part the verifier could honour — `loggedIn === true`
— with a comment explaining the limitation. (0.34.0 then closes the
extractor gap.)

## [0.32.0] - 2026-04-29

### Added

#### Payload-domain wiring for parameterised handlers

A handler that writes a parameter into a modeled state field — the
common `setX(enum)` shape — used to leave the verifier guessing. The
parameter became a payload field typed `Value`, `BOOLEAN`, or `0..2`
by a name-pattern heuristic; the state field's declared domain was
ignored. TLC then explored a payload value that the field's `TypeOK`
refused, and either rejected the trace or, worse, never reached the
bug at all.

The fix joins the two pieces of information that already exist. The
extractor already records `param:X` markers on every handler
assignment. The verification config already declares each state
field's domain through `FieldConfig`. A new derivation pass walks the
handlers, links each marker to its target field, and emits the
field's domain — enum literal, bounded number, BOOLEAN — into
`PayloadType`. **Conflicting domains across handlers are a hard error**
rather than a silent fallback that would re-introduce the gap.

Subsystem-scoped verification continues to work without changes; each
subsystem reuses the same generator over its filtered config and
analysis. The `todo-list` example grows a `SET_THEME` handler in a
new `preferences` subsystem to exercise the path end to end.

## [0.31.0] - 2026-04-28

### Added

#### `iceCredentialResolver` hook on `createMeshClient`

WebRTC traversal between two peers behind symmetric NATs (cellular
CGNAT, some corporate firewalls) requires a TURN relay; STUN alone
is not enough. The runtime already accepts `iceServers` on the
WebRTC adapter, but the realistic deployment shape is short-lived
rotating credentials fetched from a consumer-owned backend, not a
static list hardcoded into the application bundle.

The new `iceCredentialResolver` option on `createMeshClient` is the
single integration point a consumer needs. It runs once at connect
time and the resolved servers reach the adapter through the existing
`iceServers` path; when both options are set the resolver wins on
purpose, so a stale `iceServers` value left in client code cannot
mask a broken credential flow. Common provider patterns are
documented inline (self-hosted coturn, Cloudflare Calls, Twilio NTS,
metered.ca-style services). ICE restart with refreshed credentials
is a separate concern not covered by this hook; deployments that
need it tear down and rebuild the mesh client when the credential
window closes. Closes #58.

## [0.30.0] - 2026-04-27

### Added

#### `Surface` primitive owns visual-surface concerns

Where `Layout` owns spatial concerns — grid, flex, gap, alignment —
`Surface` now owns the chrome that sits on top: padding, background,
border, radius, shadow, and the narrow positioning idioms (sticky
strips, fixed floating panes) that consumers had been reaching for
inline styles to express. Eight named variants — `plain`, `raised`,
`sunken`, `bubble`, `chip`, `callout`, `floating`, `sticky-bar` —
resolve to bundles of the underlying props, all routed through
`--polly-*` tokens via local `--s-*` custom properties so a
per-instance retint works through `style={{ "--polly-surface-raised":
"..." }}` without touching theme tokens. Polymorphic via an `as` prop;
`borderSides` modifiers use logical CSS properties so RTL is
browser-handled. The `team-task-manager` example's `InstallPrompt`
floating panel and `NetworkStatus` sync indicator both now consume
Surface as the reference compose-sites. Closes #66.

#### `Card` composite primitive

`Card.Root`, `Card.Header`, `Card.Body`, and `Card.Footer` each render
a `Surface` with sensible defaults — Root raised with medium radius,
Header and Footer with a logical-side border so the separator falls
in the right place under both LTR and RTL, Body as plain padding.
Every slot accepts the full `SurfaceProps`, so consumers retint,
override padding, or reach for a different variant without leaving
the primitive. Card is the first compound that is purely a re-skin
of Surface — no behavioural layer like Modal's focus trap or Toast's
severity tinting. Closes #70.

### Changed

#### `Modal`, `Toast`, and `ConfirmDialog` compose `Surface` internally

The visual chrome that each of these primitives previously hand-rolled
in its own CSS module — background, border, radius, shadow, the raised
or callout look — now lives in `<Surface>`. The behavioural shell
around each one is unchanged: Modal still installs the focus trap,
Escape still pops the top overlay, the backdrop still closes on
click, Toast still tints by severity (now via `--polly-border` retint
instead of direct `border-color`), and ConfirmDialog still resolves
its `Promise<boolean>` on confirm or cancel. The token vocabulary now
flows through one consistent path, so a per-instance retint works the
same way on every compound that composes Surface. Closes #67, #68,
#69.

## [0.29.3] - 2026-04-20

### Fixed

#### `$crdtState` no longer cycles preact signals on value-equal writes

`applyTopLevel` used to copy every top-level field onto the
Automerge doc unconditionally. A value-equal reassignment
(`doc.users = sameObject`) still generated real ops, fired a
`change` event through the DocHandle's state machine, and pushed
the signal binding to set `inner.value` again — which the preact
effect then wrote back through `applyTopLevel`, restarting the
chain. Browsers spaced these interactions across their event loop
and the cycle exhausted itself below preact's 100-deep counter;
bun runs xstate tight enough that every write re-entered and
tripped `Cycle detected` within a few iterations.

`applyTopLevel` now JSON-compares each incoming field against
what's already on the doc and only writes when it actually
differs. Value-equal writes are no-ops at the Automerge layer, so
`docChanged` in `#checkForChanges` comes up false, no change
event is emitted, and the signal binding stops echoing.
Regression test covers ten structurally-equal writes in a row.

Caught while shipping a CLI that boots under bun and writes to
`mesh:users` + `mesh:devices` on init; every invocation previously
crashed with `Cycle detected`.

### Added

#### `@fairfox/polly/quality` — no-require conformance check

Bans `require(...)` calls in TypeScript source. Inline CommonJS
defeats bundler static analysis, hides cross-module dependencies,
and quietly opts a module out of ESM semantics. Exports
`checkNoRequire`, `isLineRequireClean`, `NoRequireCheckOptions`,
`NoRequireCheckResult`, and `NoRequireViolation` from
`@fairfox/polly/quality`. The CLI gains a `polly quality
no-require` subcommand, and `polly quality all` runs it alongside
`no-as-casting` and the CSS family.

Allowed escapes: static ES imports, `await import(...)` dynamic
imports (they're ESM), `require.resolve(...)` (sometimes
load-bearing for runtime path resolution), and occurrences inside
strings or comments.

## [0.29.2] - 2026-04-20

### Added

#### `@fairfox/polly/guards` — type guards for walking `unknown` safely

Polly touches a lot of shapes it doesn't own — signalling frames
parsed from JSON, IndexedDB records, storage adapter returns. The
ergonomic-but-unsafe fix is a bare `as` cast; every cast hides a
shape mismatch until runtime. This release publishes the two
smallest possible helpers so every consumer can narrow `unknown`
at the point it lands in a tight predicate instead:

- `hasKeyInObject(input, key)` — narrows `input` to
  `Record<K, unknown>` when the input is a non-null object with an
  own property under the given key. Uses `Object.hasOwn` so it
  never walks the prototype chain; a `hasKeyInObject(x, "toString")`
  against any object would pass via prototype otherwise, which is
  never what a caller looking for a specific data key intends.
- `isRecord(input)` — narrows `input` to
  `Record<string, unknown>` when it's a non-null object (not an
  array). Useful as a prelude to reads off a record whose shape is
  known at the call site but typed as `unknown`.

Both guards leave the inner value as `unknown` so the caller still
narrows further. No runtime coupling to the rest of polly; published
from the new `./guards` subpath so consumers can import without
pulling in the mesh stack.

## [0.29.1] - 2026-04-20

### Added

#### `createMeshClient` forwards `onCustomFrame` to its signalling client

The 0.29.0 release wired an `onCustomFrame` hook onto
`MeshSignalingClient` so consumers could receive frames outside the
built-in vocabulary, but `createMeshClient`'s `signaling` option set
didn't forward it. An application that used `createMeshClient` (as
fairfox and the CLI bootstrap do) therefore couldn't subscribe to
custom frames without bypassing the factory and wiring the signalling
client by hand. `createMeshClient`'s `signaling.onCustomFrame` now
forwards straight through, matching the existing pattern for `onError`
and `WebSocket`. No behavioural change for consumers that don't pass
the option.

## [0.29.0] - 2026-04-20

### Added

#### Custom-frame extensibility on the signalling socket

The signalling transport now tolerates frames whose `type` falls
outside polly's built-in vocabulary. Consumers who want to layer their
own protocol on the existing connection — pairing return tokens,
presence pings, anything else that benefits from sharing the
signalling socket and its reconnect state — wire up a matched pair of
hooks. On the client, `MeshSignalingClient` gains an optional
`onCustomFrame` option and a `sendCustom(type, payload)` method; on
the server, `signalingServer` gains an optional `onCustomFrame`
handler that receives the parsed frame along with the sender's
authenticated peer id.

The built-in types — `join`, `signal`, `peers-present`, `peer-joined`,
`peer-left`, `error` — keep their existing fast path unchanged. An
unknown type with no configured hook still falls through silently on
the client and still returns a `malformed` error on the server, so
this is additive: an older consumer sees no behavioural change, a
newer consumer opts in.

Both sides treat frame bodies as opaque. Polly does not interpret or
route custom frames beyond the hook call; routing, authentication
beyond the join handshake, and back-pressure are the consumer's
responsibility.

## [0.28.0] - 2026-04-19

### Fixed

#### `styles.css` now delivers the working visual baseline

The `@fairfox/polly/ui/styles.css` entry previously shipped only the
structural and a11y rules; the component CSS modules built into
`index.css` were not part of it. A consumer who imported the two
documented entries (`styles.css` and `theme.css`) therefore got a
page in which every polly primitive rendered without its own styles
— tabs looked like native buttons, badges had no shape, the
underlying layout grid was invisible. Matching the expectation that
the default import deliver a complete working UI, `styles.css` now
concatenates the structural rules with the component rules. The
separate `components.css` alias remains for consumers who want to
supply their own structure.

### Added

#### Document baseline

A neutral document baseline lands in the polly-structure layer and
gives bare HTML a consistent starting point: `font-family`, `color`,
and `background` inherit from the polly tokens; `<body>` loses its
margin; headings, paragraphs, lists, and figures lose their
browser-default margins so they compose cleanly with `Layout`'s
`gap`. Every selector uses `:where()` and carries zero specificity,
so any consumer class overrides without a fight.

#### Heading scale

Headings `h1`..`h6` receive sizes drawn from the typography tokens
and a dedicated `--polly-line-height-heading`. Two new tokens,
`--polly-text-2xl` and `--polly-text-3xl`, extend the existing scale
upward so `h1` and `h2` have defined values rather than inheriting
the browser's approximate multipliers.

#### Measure tokens

Two semantic widths enter the theme. `--polly-measure-prose` caps
body text at sixty-eight characters, the WCAG 1.4.8 comfortable
reading line; `--polly-measure-page` caps an application shell at
1040 pixels. Consumers pass either token — or any CSS length —
through the new `maxInlineSize` prop on `Layout`; the layout clamps
its inline size and centres within the parent via
`margin-inline: auto`. `box-sizing: border-box` now applies to every
`Layout` so padding no longer breaks the clamp.

#### Text overflow utilities

Two zero-specificity attribute selectors offer opt-in truncation
without breaking the grid-only layout contract. `data-polly-truncate`
produces a single-line ellipsis and sets `min-inline-size: 0` so a
`1fr` grid track can shrink below the text's intrinsic content size.
`data-polly-clamp` produces a multi-line ellipsis; the consumer sets
`--polly-clamp` to the line count and the element takes on
`-webkit-box` display without affecting its parent. Both replace the
ad hoc pattern of JavaScript string slicing for "description" fields,
which tended to cut mid-word and fight the actual available width.

## [0.27.5] - 2026-04-18

### Fixed

#### `fileKeyringStorage` mkdirs its parent directory before the first write

First-run on a fresh machine typically points `fileKeyringStorage`
at a path whose parent hasn't been created yet — `~/.fairfox/keyring.json`
is the canonical shape. The previous implementation went straight to
`writeFile` on a `${path}.tmp-*` sibling, which failed at `open()` with
`ENOENT` when the parent was missing and aborted the pairing bootstrap.

`save` now calls `mkdir(dirname(path), { recursive: true })` before the
write-to-tmp-then-rename dance. The `load` path is unchanged — a
missing file still returns `null`.

A new unit test (`save creates the parent directory when it does not exist`)
pins this to a nested path under a fresh `tmpdir` and asserts the
keyring round-trips.

## [0.27.4] - 2026-04-18

### Added

#### `checkSharedComponents` quality check

`@fairfox/polly/quality` now exports a programmatic check that scans
a directory for raw native HTML elements that have a polly primitive
equivalent — `<button>` → `<Button>`, `<input>` → `<ActionInput>` /
`<TextInput>`, `<textarea>` → `<ActionInput variant="multi">`,
`<select>` → `<Select>`, `<form>` → `<ActionForm>`, `<dialog>` →
`<Modal>`. Consumers wire it into their own `bun check` script and
pass `exemptPackages` / `additionalRules` for legacy code or
application-specific extensions.

The check was lifted from fairfox's `scripts/check-shared-components.ts`
and generalised — it takes a `root` + optional `scanRoot`, and
returns a `{ violations, print() }` result. The printing path is
injectable so consumers can route output through their own logger.
Default rules add `<dialog>` on top of the fairfox originals now
that `<Modal>` is the published replacement; `<input type="hidden">`
gets a `skip` predicate because hidden inputs have no primitive
analogue.

`tests/unit/quality/check-shared-components.test.ts` covers every
default rule, the hidden-input skip, the exempt-package escape
hatch, a consumer-supplied `additionalRules` entry, commented-out
elements being ignored, the default skip-dirs traversal, and the
`print()` log-sink injection.

## [0.27.3] - 2026-04-18

### Added

#### `MeshSignalingClient` reconnects on unexpected close

Real deployments hand the signalling server restarts, load-balancer
rolls, and network blips. Pre-0.27.3 the client noticed the close,
flipped `joined = false`, called its `onClose` callback, and went
quiet. Every existing WebRTC data channel survived the drop (they
are peer-to-peer once open) but no new peer could reach the stranded
client, and any dropped channel stayed dropped. Users saw "stale
and disconnected until refresh."

The client now schedules a reconnect on every close that was not
triggered by an explicit `close()` call. Backoff starts at 250ms and
doubles up to a 30-second ceiling. Each reconnect reopens the
WebSocket, re-sends the `join` frame under the same `peerId`, and
lets the existing `peers-present` / `peer-joined` dispatch replay
discovery — no caller-side reset, no lost peer ids.

`close()` now sets a `stopping` flag and clears any pending reconnect
timer, so a consumer that deliberately tears the client down stays
torn down.

`tests/integration/signaling-client-reconnect.test.ts` is the guard.
The "re-joins after server restart" test stops the signalling server,
waits briefly, restarts on the same port, and asserts `onOpen` fires
a second time with `isConnected` returning true again. The
"explicit close does not reconnect" test asserts `close()` is
respected. Verified red against the pre-0.27.3 client (first test
times out at 10s) and green at HEAD.

## [0.27.2] - 2026-04-18

### Fixed

#### `Button` silently dropped `data-action-*` extras

Consumers that attached additional action payload attributes to
`<Button>` — `data-action-tid`, `data-action-item-id`,
`data-action-person`, any `data-action-*` — had those attributes
dropped during render. `Button` destructured `data-action` explicitly
and forwarded only that one; the rest were accepted as props by
TypeScript (the type now declares an index signature for
``data-action-${string}``) but never reached the underlying element.
The click bubbled up to the event delegator, the handler fired, and
`ctx.data` was empty. Every handler that guarded on `if (!ctx.data.tid)
return;` silently no-ed — the user clicked a delete button and
nothing happened.

The fix collects every `data-action-*` key from `props` and spreads
them onto both the anchor and button render branches. The type
surface gains an index signature so `<Button data-action-tid="…" />`
type-checks without a per-attribute enumeration.

`tests/browser/ui/primitives.browser.tsx` grows a Button regression
that plants a `<Button>` with three `data-action-*` extras, installs
the event delegator, clicks the button, and asserts every extra
arrived in `ctx.data`. Verified red against the 0.27.1 Button, green
against the 0.27.2 fix.

#### `mesh-node.js` stripped its `node:fs/promises` imports

The library build compiled every entrypoint under `target: "browser"`,
which replaced every `import … from "node:fs/promises"` statement in
`mesh-node.ts` with an empty destructure —
`var {readFile, rename, writeFile} = (() => ({}))` — turning every
call on the file-backed keyring storage into a runtime
`readFile is not a function`. Consumers that reached for
`@fairfox/polly/mesh/node` — CLI peers, always-on bridges, any
Node/Bun-side mesh participant — could not load or save a keyring.

`build-lib.ts` now routes `src/mesh-node.ts` through a second
`Bun.build` pass with `target: "node"`, so the `node:fs/promises`
and `node:readline/promises` imports survive the bundler. The
`target: "browser"` pass drops `mesh-node` from its entrypoint list;
the file was never appropriate for a browser target anyway.

## [0.27.1] - 2026-04-18

### Fixed

`createMeshClient` constructed the Automerge `Repo` without passing a
`peerId`, so Automerge auto-generated a random `peer-xxxxxxx`
identifier for the local side. `MeshNetworkAdapter` then signed every
outgoing envelope with that auto-id as its `senderId`, and the remote
receiver — whose `keyring.knownPeers` was keyed by the mesh peer id
the application had paired against — dropped the envelope on the
`knownPeers.get(senderId)` lookup. Mutual trust, WebRTC connection,
data-channel open — all correct; only the last step, signature
verification, silently rejected every message. No `$meshState`
document ever synced through consumers that used the factory.

The fix threads `options.signaling.peerId` into the `Repo` constructor
so the Automerge local peer id and the mesh peer id are the same
string. Existing consumers that wired the stack manually and passed
an explicit `peerId` to `new Repo(...)` were unaffected; the bug
only ever surfaced for the recommended `createMeshClient` entry point.

A new browser test, `tests/browser/mesh-client-roundtrip.browser.ts`,
constructs two clients through `createMeshClient` with paired
keyrings and verifies that a document written on one converges on
the other. This is the regression guard the existing hand-wired
`mesh-webrtc.browser.ts` could never have caught, because that test
passed its own explicit `peerId` to `new Repo()` and so silently
compensated for the gap.

## [0.27.0] - 2026-04-18

### Added

#### Reactive peer discovery on the signalling protocol

Two paired devices used to find each other only if both happened to be
joined to the signalling server at the same moment `connect()` fired on
the WebRTC adapter. Whichever device joined second reached the first
(which was still joined); the first device's offer landed on an empty
slot and the adapter did not retry. 0.27.0 adds three new server-to-
client frames that replace the one-shot startup sweep with a fully
reactive flow.

- `peers-present: [peerId…]` — sent once to a newcomer immediately
  after it joins, listing every peer already joined.
- `peer-joined: peerId` — broadcast to every incumbent when a new peer
  joins.
- `peer-left: peerId` — broadcast to every remaining incumbent when a
  joined peer's socket closes.

`MeshSignalingClient` parses the three new types into three optional
callbacks (`onPeersPresent`, `onPeerJoined`, `onPeerLeft`).
`MeshWebRTCAdapter` gains `handlePeerJoined`, `handlePeersPresent`, and
`handlePeerLeft`. The two initiator entry points apply a shared filter:
the peer must be in `knownPeerIds`, no slot may already exist, and the
local peer id must compare lexicographically greater than the remote's
— matching the existing glare-resolution rule in `handleOffer` so the
pre-offer filter eliminates the glare pathway entirely. `handlePeerLeft`
tears down any slot for the departed peer, so a subsequent rejoin
builds a clean connection instead of racing WebRTC's ICE-timeout
eviction. `createMeshClient` wires the three callbacks automatically.

The unconditional startup sweep in `MeshWebRTCAdapter.connect()` is
gone. Discovery flows exclusively through the notification frames; the
signalling server is the single source of truth for presence, which
removes the race that made the old sweep unreliable. A narrow
`peerSlotCount()` accessor exposes the adapter's slot count for tests
that assert "exactly one data channel per ordered pair".

The wire protocol is additive. Older servers that do not emit the new
frames leave the new client callbacks unused and behaviour degrades to
the pre-0.27 sweep; older clients ignore unknown `type` values and
continue to function against the new server. Consumers that build the
stack manually (rather than through `createMeshClient`) need to wire
`onPeersPresent`, `onPeerJoined`, and `onPeerLeft` on their
`MeshSignalingClient` — see the browser tests under `tests/browser/` for
the pattern.

### Fixed

The signalling server's close handler used pointer equality on the
Elysia `ws` wrapper when deciding whether a socket's eviction should
actually clear its peer id from the routing map. Elysia does not
guarantee the same `ws` reference across `message` and `close`
callbacks, so stale closes after a rejoin could silently evict the
fresh socket and strand the peer. The check now compares on the
`ws.data` bag Elysia does preserve per connection.

## [0.26.1] - 2026-04-17

### Fixed

Ship the compiled JavaScript for the `@fairfox/polly/ui/markdown`
subpath. The 0.26.0 release declared the export in `package.json` and
emitted `markdown.d.ts` through `tsc`, but `build-lib.ts` never listed
`src/polly-ui/markdown.tsx` as a Bun.build entrypoint, so the
corresponding `markdown.js` was absent from the published tarball.
Consumers that imported `renderMarkdown` — notably The Struggle and
Library in fairfox — compiled fine against the declaration file and
then failed to bundle against the runtime module. The fix adds
`src/polly-ui/markdown.tsx` to the library build's entrypoints list;
the emitted `markdown.js` now rides alongside its declaration.

## [0.26.0] - 2026-04-17

### Added

#### Nine UI primitives absorbed from `@fairfox/ui`

`@fairfox/polly/ui` gains `Badge`, `Button`, `Checkbox`, `Collapsible`,
`Dropdown`, `Select`, `Skeleton`, `Tabs`, and `Toggle` — the components
that Fairfox had built and Polly had not. Each follows the existing
conventions: `@layer polly-components` for the CSS, `data-polly-ui`
plus `data-polly-<name>` hooks on the root, token-driven colours and
spacing, and no reliance on `clsx` or other runtime styling helpers.

`Button` carries the full tier × colour × size matrix (three tiers,
five colours, three sizes, plus `circle`, `fullWidth`, `icon`, `label`,
and an anchor-or-button variant via `href`). `Dropdown` uses the
native Popover API and integrates with Polly's existing
`closeTopOverlay()` via the shared `data-overlay-id` + `overlay:close`
mechanism. `Select` composes `Dropdown` and a native checkbox per row;
state is a `Signal<Set<T>>` with Select All / Clear affordances in
multi-select mode. `Checkbox` accepts either a plain boolean or a
`Signal<boolean>` and binds its own change listener when given a
signal.

#### `Layout` gains an `inline` prop

`display: inline-grid` mode so `Button` can arrange an icon beside its
label without violating the no-flex-or-grid-outside-Layout rule
enforced by `polly quality css-layout`.

#### New subpath: `@fairfox/polly/ui/markdown`

Ships a `renderMarkdown(value): JSX.Element` helper that parses with
`marked`, sanitises with `DOMPurify`, and renders via
`dangerouslySetInnerHTML`. The helper plugs straight into
`ActionInput`'s existing `renderView` prop:

```tsx
import { ActionInput } from "@fairfox/polly/ui";
import { renderMarkdown } from "@fairfox/polly/ui/markdown";

<ActionInput value={note.body} variant="multi" action="note:update" renderView={renderMarkdown} />
```

`marked` and `dompurify` are declared as optional peer dependencies so
the core `@fairfox/polly/ui` bundle gains no runtime dependencies.
Apps that opt into the markdown subpath install them themselves.

#### Theme tokens for the lifted primitives

`theme.css` grows a small set of first-class tokens the ported
components genuinely need, added to all four theme blocks (default
`:root`, `prefers-color-scheme: dark`, and both explicit
`[data-polly-theme]` overrides):

- `--polly-text-xs` — smaller chip/badge type.
- `--polly-radius-full` — pill and circle shapes.
- `--polly-control-height-sm`, `-md`, `-lg` — form-control sizing.
- `--polly-accent-hover` — hover state for primary tier buttons.
- `--polly-success-contrast`, `--polly-warning-contrast` — text on
  saturated success and warning backgrounds.
- `--polly-status-{info,success,warning,danger}-{bg,text}` — tinted
  chip palette consumed by Badge variants.

## [0.25.2] - 2026-04-17

### Changed

- Reshaped `recipes/` from folder-per-recipe to file-per-recipe. Each
  recipe is now a single Markdown code-along that answers a goal in
  the user's voice — prose with focused snippets, not a full
  implementation you copy. The previous `recipes/actions-driven-app/`
  directory is replaced by `recipes/actions-driven-app.md`; two new
  recipes, `recipes/mesh-only-cloudflare.md` and
  `recipes/mesh-pi-peer.md`, cover deployment shapes on free Cloudflare
  and an always-on Raspberry Pi peer respectively. `recipes/README.md`
  now documents what a recipe is, what it is not, and how to propose
  one.

## [0.25.1] - 2026-04-17

### Fixed

- `@fairfox/polly/elysia` no longer forces a static import of
  `@automerge/automerge-repo`, `@automerge/automerge-repo-network-websocket`,
  `@automerge/automerge-repo-storage-nodefs`, and `ws` through its barrel.
  The `createPeerRepoServer` factory now pulls those peer-state dependencies
  dynamically inside the function body, so Elysia apps that use only the
  non-peer surface (the `polly()` plugin) evaluate the module without the
  peer packages installed. Apps that actually build a peer-relay server
  still need the packages — they're loaded when `createPeerRepoServer` runs
  — and the public type surface is unchanged.

## [0.25.0] - 2026-04-17

### Added

#### `@fairfox/polly/actions` — action-registry runtime

A new subpath ships the plumbing that Lingua and Fairfox have both
converged on independently: one document listener, one typed action
registry, components that read signals and emit markup.

```ts
import {
  installEventDelegation, createStore, createForm,
  type ActionRegistry,
} from "@fairfox/polly/actions";

const teamForm = createForm({
  name: "team",
  initialValues: { name: "", description: "" },
  onSubmit: async ({ values, stores }) => stores.data.createTeam(values),
});

const ACTION_REGISTRY: ActionRegistry<RootStore> = {
  ...teamForm.actions,
  "theme:toggle": ({ stores }) => stores.ui.toggleTheme(),
};

installEventDelegation((dispatch) => {
  ACTION_REGISTRY[dispatch.action]?.(ctxFor(dispatch));
});
```

Ships event delegation with a form-click guard and keyboard
activation for non-interactive elements; typed `ActionRegistry` and
`ActionContext`; a signal-backed overlay registry with
`pushOverlay` / `popOverlay` / `closeTopOverlay`; a `createStore`
base and `StoreProvider` / `useStores` context wiring; a `createForm`
primitive that extends the store base with per-field signals, an
aggregated values signal, open/close/submit methods, an entity
`guard` effect (autonomous close when the subject disappears), and
three auto-registered action handlers; an optional `createFormSet`
for many-form apps; a global `errorState` signal with `setError` /
`clearError` / `submitError` that routes handler failures to the
UI; and `runAction` / `createMockStores` / `createMockElement` /
`createMockSubmitEvent` testing helpers for DOM-less unit tests.

#### `@fairfox/polly/ui` — compound UI primitives

Eight primitives sit on top of the action runtime. Every element
carries `data-polly-*` hooks for stable selectors, focus rings are
visible on WCAG 2.4.11 terms, hit targets meet WCAG 2.5.8, focus is
trapped inside modals and restored on close, aria attributes are
wired automatically, `prefers-reduced-motion` zeroes every motion
token, and overlays portal through a single `<OverlayRoot />`.

```tsx
import {
  Layout, Modal, ActionForm, TextInput, ActionInput,
  ConfirmDialog, Toast, OverlayRoot,
} from "@fairfox/polly/ui";
import "@fairfox/polly/ui/styles.css";
import "@fairfox/polly/ui/theme.css";
import "@fairfox/polly/ui/components.css";
```

`<Layout>` is the one primitive that owns layouting concerns (CSS
grid via custom properties). `<Modal>` is compound (Root / Backdrop
/ Content / Header / Title / Body / Footer / Close). `<ActionForm>`
wraps `<form>` and wires `data-action="{form.name}:submit"` plus
`aria-busy`. `<TextInput>` is passive and signal-friendly — pass a
plain string for uncontrolled mode (FormData picks up the value on
submit) or a `Signal<string>` for controlled. `<ActionInput>` is
Fairfox's dual-mode view/edit with action dispatch on commit,
`saveOn` picks the trigger, `renderView` opts into rich view
rendering without adding deps. `<ConfirmDialog.Host />` exposes a
Promise-returning `confirm()`. `<Toast.Viewport />` consumes
`errorState` automatically.

Theming splits across two stylesheets. `theme.css` carries semantic
tokens consumers override (`--polly-surface`, `--polly-text`,
`--polly-accent`, space / radius / motion scales, light + dark
palettes, explicit `data-polly-theme` override, WCAG AA contrast
in both modes). `styles.css` carries the structural and a11y rules
that should not be overridden.

#### CSS conformance checks in `@fairfox/polly/quality`

Four new subcommands enforce the styling contract:

```
polly quality css          # all four
polly quality css-quality  # hardcoded values
polly quality css-layout   # Layout-component enforcement
polly quality css-vars     # undefined var references
polly quality css-unused   # dead selectors (advisory)
```

Each check exposes a library function (`checkCssQuality`,
`checkCssLayout`, `checkCssVars`, `checkCssUnused`) for programmatic
use. Rule disabling, token-prefix configuration, layout exempt
paths, and dynamic-variable lists are all configurable per check.

A `polly-ignore-all` marker in a file's first-line CSS comment opts
out of `css-quality`. A `layout-ignore` CSS comment on the line or
the preceding line opts out of `css-layout`.

#### `@fairfox/polly/test/visual` — visual regression harness

A new testing subpath pairs with the existing `@fairfox/polly/test/browser`
harness and adds pixel-diff assertions via pixelmatch.

```ts
import { matchBaseline, resolveVisualPaths } from "@fairfox/polly/test/visual";

const { baselinesDir, diffsDir } = resolveVisualPaths(projectRoot);
const result = await matchBaseline(page, "modal-dark", baselinesDir, diffsDir, {
  theme: "dark",
  motion: "reduced",
  selector: "[data-polly-modal-content]",
});
```

Emulates `prefers-color-scheme` and `prefers-reduced-motion`, masks
time-varying selectors, commits baselines under
`tests/visual/__baselines__/`, writes diff PNGs on mismatch under
`tests/visual/__diffs__/`. `POLLY_VISUAL_UPDATE=1` overwrites
baselines locally; the harness refuses that env var when `CI=true`
to prevent silently-drifted baselines from landing.

#### Browser test runner shipped as `polly test:browser`

The Puppeteer-based browser test runner that Polly uses internally
now ships in `dist/`. Consumers wire up `*.browser.{ts,tsx}` files
and run them with `polly test:browser <dir>` — no need to copy or
reimplement the orchestrator. The underlying harness
(`describe`/`test`/`expect`/`flush`/`cleanup`/`done`) already
shipped via `@fairfox/polly/test/browser`; this closes the gap by
exposing the runner too.

#### Centralised quality logger

Every `console` call in the quality tool now routes through a
mutable `logger` singleton exported from `@fairfox/polly/quality`.
Tests swap its methods at runtime and restore with `resetLogger()`.

#### Recipe

`recipes/actions-driven-app/` demonstrates the complete loop
end-to-end: stores, forms, registry, components, $persistedState,
and five unit tests.

### Documentation

- `docs/ACTIONS.md` — the action-registry pattern, three-layer
  split, form lifecycle, error surface, migration guide.
- `docs/UI.md` — compound components, theming contract, a11y
  guarantees, styling hooks, per-primitive worked examples.
- `docs/CSS.md` — the four CSS conformance checks, configuration,
  escape hatches, programmatic use.
- `docs/TESTING.md` — new sections on action-handler testing with
  `runAction`, visual regression with `matchBaseline`, and the
  quality logger mock pattern.

## [0.24.0] - 2026-04-17

### Added

#### Mesh client factory

`createMeshClient()` assembles signalling, WebRTC, encryption, and the
Automerge `Repo` from one call and configures `$meshState` against the
resulting repo. `MeshSignalingClient` and `MeshWebRTCAdapter` accept
optional `WebSocket` and `RTCPeerConnection` constructors; defaults
read from `globalThis` so browser code is unchanged. A clear error
now replaces the "undefined is not a constructor" failure when
neither a global nor an injected impl is available.

#### `@fairfox/polly/mesh/node`

A new subpath export ships the Node-specific wiring.
`fileKeyringStorage(path)` reads and writes the serialised keyring
atomically (tmp-then-rename, 0600 perms). `bootstrapCliKeyring` runs
the first-run pairing UX: generate an identity, print the public-key
fingerprint to stderr, read a pairing token from stdin, apply it,
save. **Token issuance stays browser-side**; the CLI path is
receive-only because the listed consumers (archival cron, LLM
proxies, admin tools, headless bridges) onboard from a trusted
device rather than introducing new peers. Neither `werift` nor
`@roamhq/wrtc` is bundled — both are declared as optional peer
dependencies and the consumer passes the `RTCPeerConnection` class
into the factory, keeping Polly out of the native-binary install-risk
story.

#### Blob store primitive

A small content-addressed blob store rounds out the mesh
participants' storage shape, so non-CRDT payloads (uploaded files,
images, anything binary) can ride alongside `$meshState` without
forcing every byte through Automerge.

## [0.23.0] - 2026-04-16

### Added

#### `checkNoAsCasting` exclusion flags

The `no-as-casting` conformance check now accepts `--exclude-packages`
and `--exclude-files` flags, letting monorepos adopt the check
incrementally without waiting for every legacy package to be cleaned
up first. The same options are available on the programmatic
`checkNoAsCasting` API as `excludePackages` / `excludeFiles`.

### Fixed

#### `as` line scanner stops flagging prose

The line scanner no longer flags prose that happens to contain the
word `as` — CLI help text in template literals, JSX paragraph copy,
and SQL column aliases all pass cleanly now. The string-literal
detector checks every occurrence on a line rather than just the
first, and two new heuristics (`isJsxText`, `isPlainText`) catch the
remaining patterns.

#### Test infrastructure: `Cycle detected` no longer kills parallel suites

`automerge-repo`'s xstate `DocHandle` machine throws a `Cycle
detected` error via `setTimeout` when multiple `Repo` instances
coexist across parallel test files. A preload script intercepts the
throw so the 19 tests that were previously killed by the leaked
error now run to completion. `Repo` instances in the affected test
files are shut down properly in `afterEach`.

Closes #44, closes #45.

## [0.22.0] - 2026-04-16

### Changed

#### Peer/mesh exports isolated behind subpath imports

The main bundle no longer pulls in `@automerge/*` or `tweetnacl` —
consumers who only use `$sharedState`, `$syncedState`, or `$resource`
can now bundle without stubbing those dependencies. Peer-first and
mesh primitives live at `@fairfox/polly/peer` and
`@fairfox/polly/mesh` respectively.

#### Quality conformance check moved to CLI

The quality conformance check, which relied on `node:fs` and broke in
the browser-targeted build, is now a proper CLI subcommand
(`polly quality`) built with the node target alongside the other
tools.

## [0.21.0] - 2026-04-16

### Added

#### Peer-first state primitives (RFC-041)

Polly now offers three resilience tiers for synced state, ordered by how resilient the data is to server loss. Applications pick per piece of data; all three coexist in one codebase.

**`$peerState` — server as a full peer on the data path.** Every device holds a full Automerge CRDT replica, the server included. Server-side cron, HTTP handlers, and scheduled jobs can open document handles and mutate contents. Any device loss — including the server — is recoverable from any reconnecting client's local history.

```typescript
import {
  createPeerStateClient,
  configurePeerState,
  $peerState,
  $peerText,
  $peerCounter,
  $peerList,
} from "@fairfox/polly";

const client = createPeerStateClient({ url: "wss://yourapp.com/polly/peer" });
configurePeerState(client.repo);

const settings = $peerState("settings", { theme: "dark" });
const draft = $peerText("draft", "");
const visits = $peerCounter("visits", 0);
const todos = $peerList("todos", []);

await settings.loaded;
settings.value = { theme: "light" }; // syncs to server and all peers
```

Server side:

```typescript
import { createPeerRepoServer } from "@fairfox/polly";

const server = await createPeerRepoServer({
  port: 3030,
  storagePath: "./data/polly-peer",
});

// Cron jobs mutate documents the same way clients do.
const handle = await server.repo.find(someDocumentId);
handle.change(doc => { doc.count += 1 });
```

Or hosted alongside Elysia:

```typescript
import { Elysia } from "elysia";
import { peerRepo } from "@fairfox/polly/elysia";

const app = new Elysia()
  .use(peerRepo({ port: 3030, storagePath: "./data/polly-peer" }))
  .get("/stats", ({ pollyPeerRepo }) => ({
    peers: pollyPeerRepo.peers.length,
  }))
  .listen(8080);
```

**`$meshState` — server off the data path entirely.** Peers hold full replicas and exchange operations through signed, end-to-end encrypted WebRTC data channels. The application functions with zero server uptime. A small stateless signalling server helps peers find each other; removing it does not affect running connections.

```typescript
import {
  configureMeshState,
  $meshState,
  MeshNetworkAdapter,
  MeshWebRTCAdapter,
  MeshSignalingClient,
} from "@fairfox/polly";

const signalingClient = new MeshSignalingClient({
  url: "wss://yourapp.com/polly/signaling",
  peerId: "device-A",
  onSignal: (from, payload) => webrtcAdapter.handleSignal(from, payload),
});

const webrtcAdapter = new MeshWebRTCAdapter({
  signaling: signalingClient,
  peerId: "device-A",
  knownPeerIds: ["device-B"],
});

const meshAdapter = new MeshNetworkAdapter({
  base: webrtcAdapter,
  keyring,
});

const repo = new Repo({ network: [meshAdapter] });
configureMeshState(repo);

const notes = $meshState("notes", { entries: [] });
// Operations flow peer-to-peer, signed and encrypted
```

#### Cryptographic layer

Ed25519 signing and XSalsa20-Poly1305 authenticated encryption via tweetnacl. Every `$meshState` operation is signed by the originating peer and encrypted under a per-document symmetric key before it leaves the device.

**Pairing.** First-time key exchange between devices uses a one-way pairing token: the issuer generates a token containing their signing public key, the shared document encryption key, a TTL, and a nonce. The token is base64-encoded for QR-code or copy-paste display.

```typescript
import {
  createPairingTokenWithFreshIdentity,
  encodePairingToken,
  decodePairingToken,
  applyPairingToken,
} from "@fairfox/polly";

// Issuer side
const { identity, token } = createPairingTokenWithFreshIdentity({
  issuerPeerId: "device-A",
  documentKeyId: DEFAULT_MESH_KEY_ID,
});
const qrString = encodePairingToken(token);

// Receiver side
const decoded = decodePairingToken(scannedQrString);
applyPairingToken(decoded, receiverKeyring);
```

**Revocation.** A compromised peer can be kicked out via a signed revocation record that propagates to every device. The `MeshNetworkAdapter` drops all further messages from revoked peers. An optional `revocationAuthority` set on the keyring restricts who is allowed to issue revocations.

```typescript
import { createRevocation, encodeRevocation, revokePeerLocally } from "@fairfox/polly";

// Local-only revocation
revokePeerLocally("compromised-peer", keyring);

// Transportable revocation (signed, broadcast to all peers)
const record = createRevocation({
  issuer: keypair,
  issuerPeerId: "admin",
  revokedPeerId: "compromised-peer",
  reason: "lost at conference",
});
const bytes = encodeRevocation(record, keypair);
```

**Signing on `$peerState`.** The `sign: true` option adds per-operation Ed25519 signatures to the relay transport without preventing the server from reading document contents. This gives Byzantine defence (a compromised client cannot push unsigned writes) while keeping server-side compute functional.

```typescript
const client = createPeerStateClient({
  url: "wss://yourapp.com/polly/peer",
  sign: true,
  keyring: { identity, knownPeers, documentKeys: new Map(), revokedPeers: new Set() },
});
configurePeerState(client.repo, { signEnabled: true });
```

#### Signalling server

An Elysia plugin that relays SDP/ICE messages between `$meshState` peers for WebRTC connection setup. Stateless — it holds no document data, no encryption keys, and no replicas.

```typescript
import { Elysia } from "elysia";
import { signalingServer } from "@fairfox/polly/elysia";

const app = new Elysia()
  .use(signalingServer({ path: "/polly/signaling" }))
  .listen(8080);
```

The server replaces the sender's claimed peer id with the authenticated join id on every relayed signal, preventing impersonation. Peers whose sockets have closed are evicted from the routing table on the next send attempt.

#### Browser test harness

A Puppeteer-based harness shipped as `@fairfox/polly/test/browser` for testing browser-only modules (WebRTC adapters, Preact components, anything that needs real DOM or native WebSocket). The runner bundles each `.browser.ts` file with Bun.build, serves it on an ephemeral port, and collects results via `window.__testResults`.

```typescript
import { describe, test, expect, done, flush, cleanup, waitFor } from "@fairfox/polly/test/browser";

const app = document.getElementById("app")!;

describe("my feature", () => {
  test("renders correctly", async () => {
    render(<MyComponent />, app);
    await flush();
    expect(app.querySelector("h1")).toHaveTextContent("Hello");
    expect(app.querySelector("input")).toHaveValue("default");
    expect(app.querySelector("button")).not.toBeDisabled();
    cleanup(app);
  });
});

done();
```

Run with:

```bash
bun tools/test/src/browser/run.ts tests/browser
HEADLESS=false bun tools/test/src/browser/run.ts tests/browser  # visible
```

Matchers: `toBe`, `toEqual`, `toContain`, `toBeTruthy`, `toBeFalsy`, `toBeNull`, `toBeDefined`, `toBeUndefined`, `toBeGreaterThan`, `toHaveLength`, `toExist`, `toHaveTextContent`, `toBeChecked`, `toBeDisabled`, `toHaveValue`, `toHaveAttribute`, plus `.not` variants. Helpers: `flush(ms?)`, `cleanup(container)`, `waitFor(predicate, timeout, interval)`.

The runner includes an internal Bun bundler plugin that redirects Automerge to its base64 WASM variant, solving the `.wasm` import issue under `Bun.build({ target: "browser" })`.

#### Quality tooling

**No-as-casting conformance check.** Bans all TypeScript type assertions (`as Type`) except `as const` and the explicit escape hatch `as unknown as`. Includes pattern-specific fix advice:

```
src/foo.ts:42
  const el = e.target as HTMLInputElement;
  💡 Use instanceof: if (el instanceof HTMLInputElement) { el.value ... }
```

Run with `bun scripts/check-no-as-casting.ts`. A companion codemod (`bun scripts/fix-as-casting.ts`) converts all violations to `as unknown as` for one-time migration.

The check is exported as `@fairfox/polly/quality` so consuming applications can adopt the same rule without copying files:

```typescript
import { checkNoAsCasting } from "@fairfox/polly/quality";

const result = await checkNoAsCasting({
  rootDir: process.cwd(),
  exclude: ["node_modules", "dist"],
});

if (result.violations.length > 0) {
  result.print(); // prints violations with pattern-specific fix advice
  process.exit(1);
}
```

The export includes `isLineClean` (per-line check), `suggestFix` (pattern-specific advice), and `checkNoAsCasting` (full directory scan with results). Applications wire it into CI, pre-commit hooks, or their own conformance scripts.

The browser test harness (`@fairfox/polly/test/browser`) and the quality checks (`@fairfox/polly/quality`) together give consuming applications the same quality tooling that Polly itself uses.

#### TLA+ formal specifications

Two new TLA+ specs alongside the existing `MessageRouter.tla`:

- **PeerState.tla** — models the relay protocol with N replicas, a server replica with persistent storage, op exchange, and server data loss recovery. Verifies strong eventual convergence, recovery convergence, and no-fabrication.
- **MeshState.tla** — extends PeerState with signed operations, per-peer access sets, and revocation. Verifies signature soundness, revocation convergence, and no-forged-delivery.

Run with `docker-compose exec tla tlc PeerState.tla` or `tlc MeshState.tla`.

#### Foundation modules

- **BlobRef** — content-addressed reference type for future blob-storage RFC. SHA-256 hash, type guard, async factory.
- **PrimitiveRegistry** — runtime namespace collision detection across primitive families. Throws `PrimitiveCollisionError` naming both call sites.
- **Access** — declarative read/write authorisation types with predicate factories (`anyone`, `nobody`, `onlyPeer`, `anyOfPeers`) and compositors (`and`, `or`, `not`).
- **SchemaVersion** — reserved `__schemaVersion` field on documents, migration runner with contiguity checks, op-version compatibility check for sync-time rejection.
- **MigratePrimitive** — one-way cross-family data migration with a `migrationRegistry` that prevents re-hydration of moved sources.

### Deployment guidance

#### `$peerState` relay server on Railway

The relay server is a single Elysia process that hosts an Automerge-Repo `Repo` with `WebSocketServerAdapter` and `NodeFSStorageAdapter`. Deploy it on Railway (or any platform that supports persistent volumes and WebSocket connections):

1. **Process.** One Bun process running `createPeerRepoServer({ port, storagePath })` or the `peerRepo` Elysia plugin.
2. **Storage.** Persistent volume mounted at `storagePath`. Automerge documents are stored as files by `NodeFSStorageAdapter`. Stream the volume to S3 via [Litestream](https://litestream.io/) for disaster recovery.
3. **Port.** A single WebSocket endpoint (default `/polly/peer`). TLS termination is handled by the platform.
4. **Recovery.** If the server loses its volume, deploy a fresh instance. The first client to reconnect pushes its full Automerge history; subsequent clients converge. No manual restore step needed.
5. **Cron.** Server-side code opens document handles on the `Repo` and mutates them the same way clients do. Changes propagate to connected clients through the same sync protocol.

#### `$meshState` signalling server

The signalling server is a stateless Elysia WebSocket route. It holds no data and no keys.

1. **Process.** One Bun process running the `signalingServer` Elysia plugin. Can share a process with the relay server or any other Elysia routes.
2. **Storage.** None. The server is stateless.
3. **Port.** A single WebSocket endpoint (default `/polly/signaling`). Can be deployed on Railway, Cloudflare Workers, Fly.io, a Pi, or anywhere that terminates WebSocket.
4. **Replacement.** Losing the signalling server does not affect existing peer-to-peer connections. New connections are blocked until a replacement is deployed, but data is safe on every peer's local storage.

#### `$meshState` optional cron peer

A dedicated always-on peer that participates in the mesh as an ordinary client and happens never to sleep:

1. **Process.** A separate Bun/Node process running the same Polly client code as browsers. Has its own device keypair provisioned via the pairing flow.
2. **Storage.** Local Automerge replica (IndexedDB via `IndexedDBStorageAdapter` or NodeFS).
3. **Deployment.** Railway, VPS, Pi, Tailnet, laptop — anywhere. It is not on the critical path for client-to-client sync.
4. **Keys.** Provisioned via `applyPairingToken` the same way any other device is. Only holds keys for documents it is authorised to access.

#### Client-side persistence

Browsers use `IndexedDBStorageAdapter` from `@automerge/automerge-repo-storage-indexeddb` for local Automerge document persistence. Documents survive page reloads, browser restarts, and offline periods. Storage is per-origin.

### Changed

- `PeerStateOptions` no longer has an `encrypt` field. Encryption prevents the server from parsing Automerge sync messages, which degrades the relay to a dumb byte forwarder — the same role `$meshState` already fills. Applications that want encrypted state use `$meshState`.
- `MeshKeyring` now requires a `revokedPeers: Set<string>` field.
- `MeshKeyring` accepts an optional `revocationAuthority?: Set<string>` for restricting who can issue revocations.
- `configurePeerState` accepts an optional second argument `{ signEnabled?: boolean }` for tracking signing-enabled Repos.
- All `as Type` assertions across the codebase have been replaced with `as unknown as Type` (the conformance-check escape hatch) or eliminated. New code must not use `as Type`.

### Dependencies

New optional peer dependencies (applications that use only `$sharedState` do not install them):

- `@automerge/automerge-repo` >= 2.5.0
- `@automerge/automerge-repo-network-websocket` >= 2.5.0
- `@automerge/automerge-repo-storage-indexeddb` >= 2.5.0
- `@automerge/automerge-repo-storage-nodefs` >= 2.5.0
- `tweetnacl` >= 1.0.0
- `ws` >= 8.0.0

New dev dependency: `puppeteer` (for the browser test harness).

All Automerge and crypto packages are externalised in the Polly build. The Polly bundle itself ships zero WASM or crypto bytes; applications bring them via their own bundler.

## [0.9.0] - 2025-12-30

### Added

#### Expose Tier 1 & 2 Optimization Features to Users (Issue #13)

Exposed all verification optimization features through the public TypeScript API:

1. **Updated Type Definitions** (`tools/verify/src/config.ts`)
   - Expanded `LegacyVerificationConfig` interface with all optimization fields
   - Full TypeScript autocomplete support

2. **Validation Logic** (`tools/verify/src/config/parser.ts`)
   - Validates include/exclude mutual exclusivity
   - Checks symmetry group sizes
   - Validates perMessageBounds ranges (1-20)
   - Validates temporal constraint ordering
   - Validates bounded exploration depth limits

3. **Config Generation** (`tools/verify/src/codegen/config.ts`)
   - Generated configs now include commented examples for all optimizations

Fixes #13

## [0.8.0] - 2025-12-30

### Added

#### Verification Optimization Features (Issue #12)

Added TLA+ codegen support for all verification optimizations:

- **Tier 1 (Zero Precision Loss):** Message type filtering (`include`/`exclude`), symmetry reduction, per-message bounds
- **Tier 2 (Controlled Approximations):** Temporal constraints, bounded exploration

Implements #12

## [0.6.1] - 2025-12-23

### Fixed

#### Verification: Filter Invalid TLA+ Identifiers from Message Types (Issue #11)
Fixes critical bug where the code analyzer was extracting TypeScript utility type definitions as message types, generating invalid TLA+ syntax.

**Problem:**
The `polly verify` command's code analyzer was treating TypeScript type definition syntax like `{ ok: true; value: T }` as message types. This generated invalid TLA+ identifiers containing braces, colons, and semicolons, causing TLA+ parsing to fail with lexical errors.

**Example Error:**
```
Lexical error at line 110, column 17. Encountered: ";" (59), after : ""
Fatal errors while parsing TLA+ spec in file UserApp
```

**Solution:**
- Added `isValidTLAIdentifier()` validation function to both `TypeExtractor` and `HandlerExtractor`
- Validates identifiers match TLA+ rules: `/^[a-zA-Z][a-zA-Z0-9_]*$/`
- Filters message types during analysis to only include valid TLA+ identifiers
- Added debug logging to track filtered types (use `POLLY_DEBUG=1`)

**What's Filtered:**
- ❌ `{ ok: true; value: t }` (contains braces, colons, semicolons)
- ❌ `{ ok: false; error: e }` (contains braces, colons, semicolons)
- ❌ `event-type` (contains hyphen)
- ❌ `123event` (starts with digit)
- ✅ `authenticate`, `user_login`, `API_REQUEST`, `event123` (valid)

**Impact:**
The generated `UserApp.tla` now only contains valid message types, preventing TLA+ parsing errors. Projects with TypeScript utility types can now use `polly verify` successfully.

**Testing:**
- Added comprehensive unit tests (`vendor/analysis/src/extract/__tests__/tla-validation.test.ts`)
- Tests cover valid identifiers, invalid identifiers, and edge cases
- All 3 tests passing with 18 assertions

**Debug Mode:**
Run with `POLLY_DEBUG=1` to see filtered types:
```bash
POLLY_DEBUG=1 bunx polly verify
```

Output:
```
[WARN] Filtered out 2 invalid message type(s):
[WARN]   - "{ ok: true; value: t }" (not a valid TLA+ identifier)
[WARN]   - "{ ok: false; error: e }" (not a valid TLA+ identifier)
```

Fixes #11

## [0.6.0] - 2025-12-23

### Changed
- **Major refactoring**: Eliminated all default exports across the codebase
- Fixed all linting issues for consistent code style
- Applied Biome formatter for unified formatting
- Resolved all TypeScript compilation errors (340+ → 0)

## [0.5.4] - 2025-12-16

### Fixed

#### Critical: Verify Feature Now Works (Issue #10)
Fixes the verify command which was completely broken in v0.5.3 due to missing package export.

**Bug 1: Missing ./verify export**
- Added `./verify` export to package.json pointing to lightweight public API
- Users can now import `defineVerification` from `@fairfox/polly/verify`
- Created new `public-api.ts` entry point (780 bytes, zero dependencies)
- Full verify API (adapters, analysis) remains in bundled CLI only

**Bug 2: CommonJS require() in ESM codebase**
- Replaced `require()` with ESM dynamic `import()` in verify CLI
- Added cache busting with timestamp query parameter
- Properly handles ESM default exports

**Impact:** The verify feature is now fully functional. Before this fix:
- `polly verify --setup` ✅ worked (generated config)
- `polly verify --validate` ❌ failed (couldn't load config)

After this fix, both commands work correctly.

**Technical Details:**
- Public API exports only `defineVerification` function and config types
- Heavy dependencies (ts-morph, analysis tools) only bundled in CLI
- User config files have zero runtime dependencies beyond polly itself

Fixes #10

## [0.5.3] - 2025-12-15

### Changed
- **Internal restructuring**: Consolidated monorepo into single package at repository root
- Moved tests from `packages/tests/` to `tests/`
- Moved examples from `packages/examples/` to `examples/`
- Flattened `packages/polly/` to repository root
- Integrated analysis, verify, and visualize tools as vendored code
- Updated all internal imports to use relative paths
- Unified build and development workflow

**Note:** This is an internal restructuring only - no API changes. All public exports remain the same.

## [0.5.2] - 2025-12-14

### Fixed

#### Structurizr DSL Syntax Error in Relationships
Fixes critical DSL syntax error that prevented visualization in Structurizr Lite (reported by Lingua CMS team in Issue #8).

**Problem:**
The `technology` parameter was incorrectly placed as a keyword inside the relationship block, causing Structurizr to fail with: `Unexpected tokens (expected: tags, url, properties, perspectives) at line X: technology "Function Call"`

**Before (Invalid):**
```dsl
handler -> service "Calls method()" {
  technology "Function Call"  # ❌ Invalid
  tags "Auto-detected"
}
```

**After (Valid):**
```dsl
handler -> service "Calls method()" "Function Call" {  # ✅ Correct
  tags "Auto-detected"
}
```

**Fixed Files:**
- `vendor/visualize/src/codegen/structurizr.ts` - Corrected relationship syntax for both user-provided and auto-detected relationships
- `vendor/visualize/src/__tests__/enhanced-dsl-integration.test.ts` - Updated tests to validate correct DSL syntax and prevent regression

**Impact:**
All DSL files now generate valid Structurizr syntax and can be visualized without errors. This affects both explicit relationships and auto-detected relationships from cross-file analysis.

## [0.5.1] - 2025-12-14

### Enhanced

#### Cross-File Relationship Detection
Fixes the architecture pattern mismatch reported in Issue #8 for projects with router-handler separation (like Lingua CMS).

**Problem Solved:**
v0.5.0 automatic detection only worked when handler routing and business logic were in the same function. It failed for production codebases with proper separation of concerns where handlers are in separate files.

**What's New:**
- **Cross-file AST traversal** - When detecting a handler call, Polly now resolves the import and analyzes the function body in the separate file
- **Nested property access detection** - Correctly detects patterns like `repositories.users.create()`, `db.connection.query()`
- **Function name inference** - Detects service calls from function names like `getDatabase()`, `createRepositories()`
- **Enhanced component mappings** - Added "repositories" and improved pattern matching
- **Graceful failure handling** - Silently handles missing files or parse errors without breaking analysis

**Example:**
```typescript
// server.ts (router):
if (isQueryMessage(message)) {
  response = await handleQuery(message);  // ← Polly detects handler
}

// handlers/query.ts (separate file):
export async function handleQuery(message: QueryMessage) {
  const db = getDatabase();              // ← NOW DETECTED ✅
  const repos = createRepositories(db);  // ← NOW DETECTED ✅
  return repos.users.findById(id);       // ← NOW DETECTED ✅
}

// Generated DSL (automatic):
query_handler -> db_client "Calls getDatabase()"
query_handler -> repositories "Calls createRepositories()"
query_handler -> repositories "Calls findById()"
```

**Test Coverage:**
- Added cross-file-handlers test fixture mimicking router-handler separation
- 7 new integration tests for cross-file relationship detection
- All 57 tests passing with 221 assertions

**Technical Implementation:**
- New `resolveImportedFunction()` method using ts-morph's `getModuleSpecifierSourceFile()`
- Recursive analysis preserves handler context across file boundaries
- Supports regular functions, arrow functions, and const function declarations
- Enhanced `extractFromPropertyAccess()` to handle nested property chains

**Impact:**
This enhancement makes automatic relationship detection work for real-world production codebases with proper architectural patterns. No more isolated gray boxes for projects with separated handler files!

## [0.5.0] - 2025-12-14

### Added

#### Auto-Generated, Always Up-to-Date Architecture Docs (Issue #8 Phase 2)
This release completes Phase 2 of Issue #8, implementing automatic detection features that eliminate manual configuration and ensure architecture diagrams stay in sync with code changes.

**Philosophy:** Architecture diagrams should be auto-generated from code analysis, not manually configured. When code changes, diagrams update automatically on re-run.

##### Priority 1: Automatic Relationship Detection ✅
- **Code analysis-based relationship detection** - Analyzes handler function bodies to detect component dependencies
- **Recursive function following** - Traces execution through local function calls to find actual service invocations
- **Property access detection** - Identifies patterns like `userService.listUsers()`, `authService.authenticate()`
- **Multiple relationship patterns** - Supports function calls, database queries, HTTP requests
- **Service name inference** - Maps object names to component IDs (user → user_service, auth → auth_service, db → db_client)
- **Automatic service component generation** - Creates service component definitions when relationships detected
- **Confidence scoring** - Relationships include confidence level (high/medium/low) and evidence
- **AST traversal** - Uses ts-morph to analyze TypeScript syntax trees
- **Deduplication** - Prevents duplicate relationships within a handler
- **Zero configuration** - Works automatically, no manual relationship definitions needed

**Example:**
```typescript
// Handler code:
async function handleQuery(message: QueryMessage) {
  const result = await userService.listUsers();
  return { type: 'result', data: result };
}

// Generated DSL (automatic):
user_service = component "User Service" {
  tags "Service" "Auto-detected"
}

query_handler -> user_service "Calls listUsers()" {
  technology "Function Call"
  tags "Auto-detected"
}
```

##### Priority 4: Automatic Component Grouping ✅
- **4-tier grouping strategy** for intelligent component organization:
  1. **Authentication handlers** - login, logout, auth, verify, register, signup
  2. **Subscription handlers** - subscribe, unsubscribe
  3. **Entity-based grouping** - Extracts entities from message types (user_add, todo_remove → User Management, Todo Management)
  4. **Query/Command pattern** - Groups remaining handlers by read vs write operations
- **Smart thresholds** - Only creates groups when >= 50% of components can be grouped OR >= 2 groups exist
- **Minimum group size** - Requires >= 2 components per entity group
- **Lifecycle handler exclusion** - Skips connection, message, close, error handlers
- **Fallback to flat rendering** - Returns empty array when grouping doesn't add value
- **Backward compatible** - Manual groups take precedence over automatic grouping
- **Pattern matching** - Supports both snake_case (user_add) and camelCase (addUser) naming

**Example:**
```dsl
group "User Management" {
  user_add_handler = component "User Add Handler" { ... }
  user_update_handler = component "User Update Handler" { ... }
  user_remove_handler = component "User Remove Handler" { ... }
}

group "Todo Management" {
  todo_add_handler = component "Todo Add Handler" { ... }
  todo_update_handler = component "Todo Update Handler" { ... }
}

group "Query Handlers" {
  list_users_handler = component "List Users Handler" { ... }
  get_todos_handler = component "Get Todos Handler" { ... }
}
```

##### Priority 5: Auto-Generate Dynamic Diagrams ✅
- **Automatic sequence diagram generation** from detected relationships
- **Category-based organization** - Groups handlers by authentication, entity (user, todo), query/command
- **Smart diagram count** - Single overview diagram for small projects (<= 5 handlers, <= 3 categories)
- **Category-specific diagrams** - Separate diagrams per category for larger projects (max 5)
- **Handler-to-service flows** - Shows execution path from message handler through business services
- **Descriptive titles** - "Authentication Flow", "User Management Flow", "Query Processing Flow"
- **Contextual descriptions** - Explains what each diagram shows
- **Proper scope** - Uses correct container context (extension.server)
- **Auto-layout** - Left-to-right flow visualization
- **Configuration option** - Can disable via `includeDynamicDiagrams: false`
- **Backward compatible** - User-provided diagrams generated first, then automatic diagrams

**Example (small project - single overview):**
```dsl
dynamic extension.server "Message Processing Flow" "Shows message processing flow through handlers and services" {
  query_handler -> user_service "Calls listUsers()"
  command_handler -> user_service "Calls executeUserCommand()"
  auth_handler -> auth_service "Calls authenticate()"
  autoLayout lr
}
```

**Example (larger project - category-specific):**
```dsl
dynamic extension.server "Authentication Flow" "Shows authentication message processing" {
  auth_handler -> auth_service "Calls authenticate()"
  login_handler -> auth_service "Calls login()"
  logout_handler -> auth_service "Calls logout()"
  autoLayout lr
}

dynamic extension.server "User Management Flow" "Shows user management operations" {
  user_add_handler -> user_service "Calls addUser()"
  user_update_handler -> user_service "Calls updateUser()"
  user_remove_handler -> user_service "Calls removeUser()"
  autoLayout lr
}
```

#### Test Infrastructure
- **50 integration tests** with **187 assertions** - all passing
- **8 tests for Priority 1** - Relationship detection and DSL output
- **5 tests for Priority 4** - Component grouping logic
- **5 tests for Priority 5** - Dynamic diagram generation
- **Real code analysis** (not mocked) - uses actual TypeScript parsing
- **Real test project** - complete WebSocket server with service calls
- **Validates entire pipeline** from TypeScript files → Analysis → DSL output

#### Architecture Enhancements
- Added `relationships?: ComponentRelationship[]` to `MessageHandler` type
- Created `RelationshipExtractor` class with recursive AST traversal
- Enhanced `StructurizrDSLGenerator` with automatic grouping and diagram generation
- Proper deduplication and evidence tracking for detected relationships
- Smart threshold logic to prevent over-grouping and over-diagramming

### Technical Details
- **New file:** `vendor/analysis/src/extract/relationships.ts` (~415 lines) - Core relationship detection
- **Modified:** `vendor/analysis/src/types/core.ts` - Added ComponentRelationship type
- **Modified:** `vendor/analysis/src/extract/handlers.ts` - Integrated relationship extraction
- **Modified:** `vendor/visualize/src/codegen/structurizr.ts` - Added automatic features
- **Modified:** `vendor/visualize/src/__tests__/enhanced-dsl-integration.test.ts` - Comprehensive test coverage

### Value Proposition
**Before Phase 2:** Architecture diagrams required manual configuration of relationships, groups, and flows. When code changed, diagrams became stale unless manually updated.

**After Phase 2:** Architecture diagrams are auto-generated from code analysis. Re-running `polly visualize` automatically updates diagrams to reflect current code structure. Zero configuration needed.

**Impact:** This delivers on the core promise of Issue #8 - "auto-generated, always up-to-date architecture docs that require zero manual configuration."

**COMPLETES #8 Phase 2** - All 3 automatic detection priorities delivered (100%)

## [0.4.2] - 2025-12-14

### Added

#### Priority 6: Deployment Diagrams - FINAL PIECE
This release adds the final missing piece, completing ALL 7 API infrastructure priorities from Issue #8 Phase 1.

**Note:** v0.4.1 was published without deployment diagrams. This v0.4.2 release adds Priority 6: Deployment Diagrams.

- **Deployment environments** with multi-environment support (Production, Staging, Dev)
- **Nested deployment nodes** for hierarchical infrastructure (Cloud → Region → Instance)
- **Container instance mapping** with explicit deployment targets
- **Instance scaling** - specify replica counts per container
- **Deployment properties** for operational metadata (region, auto-scaling, etc.)
- **Automatic container deployment** as fallback when not explicitly configured
- **Deployment views** auto-generated for each environment
- **5 integration tests** covering all deployment scenarios
- Test suite increased from 27 to 32 tests, assertions from 95 to 112

**COMPLETES #8 Phase 1** - All 7 API infrastructure priorities delivered (100%)

## [0.4.1] - 2025-12-14

### Note
This version was published without deployment diagrams. Use v0.4.2 for complete Phase 1 functionality.

## [0.4.0] - 2025-12-14

### Added

#### Enhanced Structurizr DSL Generation (Issue #8)
Complete implementation of ALL 7 priorities with comprehensive real integration testing:

##### Priority 2: Styling System ✅
- **Default element styles** with hexagons and semantic colors
  - Query handlers: Green (#51cf66)
  - Command handlers: Orange (#ff922b)
  - Authentication: Red (#ff6b6b)
  - Subscription: Purple (#845ef7)
- **Default relationship styles** with orthogonal routing, proper colors
- **Theme URL support** (Structurizr default theme)
- **Full customization** - override any style or disable defaults entirely
- **4 integration tests** covering all styling features

##### Priority 3: Properties & Metadata ✅
- **Source file paths** with line numbers (e.g., `src/server/handlers.ts:55`)
- **Technology stack detection** (TypeScript, WebSocket, Socket.IO, Elysia)
- **Message type classification** (Query, Command, Authentication, Subscription)
- **Pattern identification** (Query Handler, Command Handler, etc.)
- **Custom properties** for user-defined metadata
- **4 integration tests** covering all property features

##### Priority 1: Component Relationships ✅
- **Explicit relationship definition** between components
- **Technology metadata** on relationships
- **Relationship tagging** (Sync, Async, Database, etc.)
- **Optional fields** for minimal syntax
- **2 integration tests** covering relationship scenarios

##### Priority 4: Groups ✅
- **User-defined groups** for organizing related components
- **Proper DSL nesting** with indentation
- **Ungrouped components** rendered outside groups
- **Multiple groups** support
- **3 integration tests** covering all grouping scenarios

##### Priority 5: Dynamic Diagrams ✅
- **User-provided dynamic diagrams** with custom steps (sequence/flow diagrams)
- **Sequence flow specification** (from → to → description)
- **Diagram title and description**
- **Configurable scope** (container, system)
- **Multiple diagrams** support
- **Auto-layout** with left-to-right flow
- **2 integration tests** covering diagram scenarios

##### Priority 7: Perspectives ✅
- **Component-level perspectives** (Security, Performance, etc.)
- **Multiple perspectives per component**
- **Name-description pairs** for architectural reasoning
- **Optional perspectives** (only added when configured)
- **2 integration tests** covering perspective scenarios

##### Priority 6: Deployment Diagrams ✅
- **Deployment environments** with multi-environment support (Production, Staging, Dev)
- **Nested deployment nodes** for hierarchical infrastructure (Cloud → Region → Instance)
- **Container instance mapping** with explicit deployment targets
- **Instance scaling** - specify replica counts per container
- **Deployment properties** for operational metadata (region, auto-scaling, etc.)
- **Automatic container deployment** as fallback when not explicitly configured
- **Deployment views** auto-generated for each environment
- **5 integration tests** covering all deployment scenarios

#### Test Infrastructure
- **32 integration tests** with **112 assertions** - all passing
- **Real code analysis** (not mocked) - uses actual TypeScript parsing
- **Real test project** - complete WebSocket server with 6 handlers
- **Validates entire pipeline** from TypeScript files → Analysis → DSL output
- **File system validation** - writes DSL to disk and verifies
- **Manual verification support** - provides Structurizr Lite instructions

#### Type System
- **Strict TypeScript typing** throughout - no `any` types
- **Comprehensive type definitions** in `vendor/visualize/src/types/structurizr.ts`
- 14 element shapes, line styles, routing options
- `ComponentProperties`, `ComponentRelationship`, `ComponentGroup`, `DynamicDiagram`, `Perspective`, `DeploymentNode`, `ContainerInstance` interfaces
- Default color palette and styles with full customization

#### Architecture Enhancements
- Added `projectRoot` field to `ArchitectureAnalysis` type for relative path computation
- Enhanced `StructurizrDSLGenerator` with reusable component generation
- Proper DSL escaping and formatting throughout
- Clean separation of concerns (properties, perspectives, groups)

### Changed
- Component generation refactored to collect definitions before rendering
- DSL generator now supports grouping and perspectives
- All features are backward compatible - additive changes only

### Example Output
```dsl
workspace "example" {
  model {
    extension = softwareSystem "example" {
      server = container "Server" {
        group "Business Logic Handlers" {
          query_handler = component "Query Handler" "..." {
            tags "Message Handler"
            properties {
              "Source" "src/server/handlers.ts:55"
              "Technology" "TypeScript, WebSocket"
              "Message Type" "Query"
              "Pattern" "Query Handler"
            }
            perspectives {
              "Security" "Read-only, low risk"
              "Performance" "Cached for 5 minutes"
            }
          }
        }
      }
    }

    deploymentEnvironment "Production" {
      deploymentNode "AWS" "Cloud infrastructure" "Amazon Web Services" {
        properties {
          "Region" "us-east-1"
          "Auto-scaling" "Enabled"
        }
        deploymentNode "EC2 Instance" "Application server" "t3.medium" {
          containerInstance extension.server 2
        }
      }
    }
  }
  views {
    dynamic extension "Message Flow" "..." {
      user -> extension.server "Sends message"
      extension.server -> extension.server.query_handler "Routes"
      autoLayout lr
    }

    deployment extension "Production" "Production environment deployment architecture" {
      include *
      autoLayout lr
    }

    styles {
      element "Message Handler" {
        shape Hexagon
        background #1168bd
      }
      element "Query" {
        background #51cf66
      }
      relationship "Relationship" {
        routing Orthogonal
      }
      theme https://static.structurizr.com/themes/default/theme.json
    }
  }
}
```

### Technical Details
- Implementation follows strict typing requirements (no `any`)
- Tests validate real code analysis (not mocked)
- Full integration from TypeScript files → DSL output
- Backward compatible - no breaking changes

**COMPLETES #8** - All 7 priorities delivered (100%)

## [0.3.8] - 2025-12-14

### Added

#### Comprehensive Test Coverage (44 Tests)
- **DSL generation tests** - 11 tests covering component diagram generation for all project types
- **Project detection tests** - 15 tests for WebSocket servers, PWAs, and generic TypeScript projects
- **Prevents regressions** - Tests explicitly check for bugs like Issue #7 before they reach users
- **Automated validation** - Tests run as part of `prepublishOnly` script

#### Critical Test Coverage
The DSL generation test suite includes a test that explicitly checks for the Issue #7 bug:
```typescript
test("should NOT generate components when context not in componentDiagramContexts")
```

This test would have caught Issue #7 immediately, preventing it from reaching production.

#### Implementation Gaps Documented
Tests revealed non-critical limitations (documented for future enhancement):
1. Generic projects default to "websocket-app" type
2. Only `server.ts` detected as entry point (not `index.ts`, `app.ts`, `main.ts`)
3. Client context detection not implemented
4. Context mapping naming inconsistent

**Impact**: Before these tests, Issue #7 reached users. After these tests, similar bugs will be caught automatically before release.

See `TEST_COVERAGE_REPORT.md` for full details.

## [0.3.7] - 2025-12-14

### Fixed

#### Visualization: Component Diagrams for All Context Types
- **Auto-detect contexts for component diagrams** - Component diagrams now generated for all detected contexts, not just "background"
- **Fixes WebSocket server visualization** - Handler components now appear in DSL for "server" contexts
- **Fixes PWA/Worker visualization** - Works for "worker", "serviceworker", and all context types
- **Backward compatible** - Chrome extensions with "background" context work identically

**Impact**: Before this fix, component diagrams were only generated for Chrome extension "background" contexts, making the visualization feature broken for all non-extension projects (WebSocket servers, PWAs, workers) despite v0.3.0 adding manifest-optional support.

**Example**: Lingua CMS WebSocket server now generates full component diagrams:
```dsl
server = container "Server" {
  query_handler = component "Query Handler" { ... }
  command_handler = component "Command Handler" { ... }
  subscribe_handler = component "Subscribe Handler" { ... }
  unsubscribe_handler = component "Unsubscribe Handler" { ... }
}

component extension.server "Components_Server" {
  include *
  autoLayout tb
}
```

Fixes #7

## [0.3.6] - 2025-12-14

### Fixed

#### Bug Fixes Found by Test Suite
- **Correct ts-morph API usage** - Fixed `Node.isTypePredicate()` call (was incorrectly using `Node.isTypePredicateNode()`)
- **Prevent duplicate handler detection** - Skip else-if statements when processing if statements (they're already handled by the chain walker)

### Added

#### Comprehensive Test Suite
- **7 automated tests** covering all type guard detection patterns
- Tests for local type guards, imported guards, .ts extensions, path aliases, else-if chains
- Prevents regressions like the v0.3.2-v0.3.5 cycle

This version actually works correctly. v0.3.5 had the right approach (AST-based detection) but had implementation bugs that were caught and fixed by the new test suite.

## [0.3.5] - 2025-12-14

### Deprecated

Had bugs in implementation (wrong API method, duplicate detection). Use v0.3.6 instead.

### Fixed

#### Use AST-Based Type Predicate Detection (The Actual Fix)
- **Check AST structure, not resolved types** - Use `getReturnTypeNode()` and `Node.isTypePredicateNode()` instead of `getReturnType().getText()`
- **Fixes imported type guard detection** - ts-morph returns `"boolean"` for type predicates when checking resolved types across files, but AST structure preserves the actual type predicate
- **Works for all import patterns** - Path aliases, relative imports, with or without `.ts` extensions

### The Real Problem

When resolving imported functions, ts-morph's type system simplifies type predicates to their structural equivalent:
```typescript
// Function signature:
function isQuery(msg: Request): msg is Query { ... }

// What we were checking (WRONG):
def.getReturnType().getText()  // Returns "boolean" ❌

// What we now check (CORRECT):
def.getReturnTypeNode()  // Returns TypePredicateNode ✅
Node.isTypePredicateNode(returnTypeNode)  // true ✅
```

### What Changed

Both `findTypePredicateFunctions()` (local) and `resolveImportedTypeGuard()` (imported) now use AST-based detection:

```typescript
const returnTypeNode = node.getReturnTypeNode()

if (returnTypeNode && Node.isTypePredicateNode(returnTypeNode)) {
  const typeNode = returnTypeNode.getTypeNode()
  const typeName = typeNode.getText()  // "QueryMessage" ✅
  const messageType = extractMessageTypeFromTypeName(typeName)  // "query"
}
```

This works because AST nodes preserve the actual syntax structure, while resolved types represent semantic equivalence.

Fixes #6

## [0.3.4] - 2025-12-14

### Deprecated

Attempted to fix with compiler options. The actual issue was checking resolved types instead of AST structure. Use v0.3.5 instead.

## [0.3.3] - 2025-12-14

### Deprecated

This version implemented a manual fallback for import resolution. Use v0.3.5 instead.

## [0.3.2] - 2025-12-13

### Added

#### Imported Type Guard Detection
- **Cross-file resolution** - Automatically follows imports using ts-morph symbol resolution
- **Path alias support** - Works with tsconfig path aliases (@ws/, @/, etc.)
- **Named imports** - Detects type guards from `import { isQuery } from './messages'`
- **Relative imports** - Handles `./` and `../` imports correctly
- **Performance optimized** - Local lookup first, import resolution as fallback
- **Graceful error handling** - Skips resolution failures silently

### Example Enhancement
```typescript
// Type guard defined in: packages/api/src/ws/messages.ts
export function isQueryMessage(msg: RequestMessage): msg is QueryMessage {
  return msg.type === 'query'
}

// Used in: packages/api/src/server.ts
import { isQueryMessage } from '@ws/messages'

if (isQueryMessage(message)) {
  handleQuery(message)  // ✅ NOW DETECTED!
}
```

### Benefits
- No manual import parsing required - ts-morph handles complexity
- Works with all import patterns automatically
- Backward compatible - existing code works identically
- Enables full handler detection for projects like Lingua CMS

Addresses #4

## [0.3.1] - 2025-12-13

### Added

#### TypeScript Type Guard Pattern Detection
- **Type predicate detection** - Automatically detects TypeScript type guard functions (`msg is QueryMessage`)
- **If/else-if chain support** - Handles message routing with if/else-if chains using type guards
- **Message type extraction** - Extracts message types from type names (e.g., `QueryMessage` → `query`)
- **Fallback analysis** - Analyzes function body when type name doesn't match pattern (`return msg.type === 'query'`)
- **Performance optimized** - WeakMap caching prevents redundant file scanning (O(n) instead of O(n²))
- **Works alongside existing patterns** - Compatible with switch/case, handler maps, and `.on()` detection

### Example Pattern Detected
```typescript
function isQueryMessage(msg: RequestMessage): msg is QueryMessage {
  return msg.type === 'query'
}

if (isQueryMessage(message)) {
  response = await handleQuery(message)
} else if (isCommandMessage(message)) {
  response = await handleCommand(message)
}
```

### Benefits
- Detects handlers in TypeScript projects using type guard patterns
- Common in well-typed codebases for type narrowing and IDE support
- Enables full handler detection for projects like Lingua CMS

### Limitations
- Only detects type guards defined in the same file (imported type guards require enhancement)
- Future versions may add cross-file type guard resolution

Addresses #2

## [0.3.0] - 2025-12-12

### Added

#### Phase 1: Manifest-Optional Architecture Visualization
- **Make manifest.json optional** - Polly Visualize now works without manifest.json for WebSocket servers, generic TypeScript projects, PWAs, and Electron apps
- **Auto-detect project type** from manifest.json, package.json, or tsconfig.json
- **Simple context naming** - Use "server/client" instead of "websocket-server/websocket-client"
- **Improved CLI messaging** - Shows detected project type (Chrome Extension vs auto-detect)
- **Updated help text** - Lists all supported project types

#### Phase 2: Enhanced WebSocket Detection
- **Content analysis** - Analyzes server files to detect frameworks without relying solely on package.json
- **Framework-specific detection** for Bun, Node ws, Socket.io, Elysia, Express, Fastify, Hono, Koa
- **Confidence scoring system** with 15+ regex patterns to find the best server entry point
- **Distinguish server types** - Automatically labels as "WebSocket Server" vs "HTTP Server"
- **Bun built-in WebSocket support** - Works even without dependencies in package.json

#### Phase 3: Generic Message Pattern Detection
- **Extended handler detection** - Supports 5 new handler patterns beyond `.on()`:
  - `addEventListener('message', handler)` for Web Workers
  - `switch(message.type) { case 'EVENT': ... }` router patterns
  - `const handlers = { 'EVENT': fn }` handler map patterns
  - `ws.on('event', handler)` WebSocket handlers
  - `socket.on('event', handler)` Socket.io handlers

- **Extended flow detection** - Supports 5 new sender patterns beyond `.send()`:
  - `ws.send(message)` WebSocket messages
  - `socket.emit('event', data)` Socket.io events
  - `postMessage(data)` Web Worker/Window messages
  - `window.postMessage(data)` cross-window communication
  - `client.send()` broadcast patterns

### Changed
- ManifestParser constructor now accepts optional parameter for graceful handling of missing manifest
- ArchitectureAnalyzer automatically uses project detector when manifest is missing
- findProjectRoot() in visualize CLI checks for manifest.json OR package.json OR tsconfig.json

### Testing
- Added 11 unit tests for ManifestParser with optional manifest handling
- Integration tested with Chrome extension examples (backward compatible)
- Integration tested with WebSocket servers (Node ws, Bun)
- Tested comprehensive message pattern detection (10 handlers detected across all patterns)

### Migration Guide
No breaking changes! This release is 100% backward compatible:
- Chrome extensions with manifest.json work identically
- No API changes required
- Existing visualizations generate the same output

To use new features:
1. Run `polly visualize` in WebSocket/generic projects without manifest.json
2. Message patterns are detected automatically (no config needed)
3. Server framework detection works out of the box

## [0.2.1] - 2025-11-11

### Fixed
- **Verification Tool**: Fixed MessageRouter.tla not being found during Docker verification
  - CLI now searches multiple locations for MessageRouter.tla template file
  - Added support for external polly directory installations (git submodules, monorepos)
  - Bundled MessageRouter.tla specs with the published package
  - Improved error messaging when MessageRouter.tla cannot be found

## [0.2.0] - Previous release

(Previous changelog entries would go here)
