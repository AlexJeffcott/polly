// Docker container management for TLA+ verification

import { spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { verifyAssetCandidates } from "../package-root";
import { CONTAINER_NAME_PREFIX, mintContainerName } from "./container-name";
import { DEFAULT_TLC_MEMORY, javaToolOptions, parseMemoryBytes } from "./memory";

import type { TLCWorkers } from "./tlc-workers";

export type { TLCWorkers } from "./tlc-workers";

export type DockerRunResult = {
  exitCode: number;
  stdout: string;
  stderr: string;
};

/**
 * polly#173: remove a container by name, best effort.
 *
 * Called from a timeout handler that is already rejecting, so this must never
 * throw and never block: a failure here would replace the caller's real timeout
 * error with a cleanup error and hide why the run stopped.
 */
export function removeContainer(name: string): void {
  try {
    spawnSync("docker", ["rm", "-f", name], { timeout: 10_000, stdio: "ignore" });
  } catch {
    // best effort
  }
}

let swept = false;

/**
 * Run {@link sweepOrphanedContainers} at most once per process.
 *
 * Called before each container is created rather than from a CLI entry point,
 * so a consumer driving `DockerRunner` or `SANYRunner` directly gets the same
 * recovery. The `docker ps` costs ~100ms and happens once.
 */
export function sweepOrphanedContainersOnce(): string[] {
  if (swept) return [];
  swept = true;
  return sweepOrphanedContainers();
}

/**
 * polly#173: remove containers this runner left behind in state `Created`.
 *
 * A container that stalls during creation never starts, so `--rm` never fires.
 * The timeout arm removes the one it was waiting on, but a hard kill of the
 * whole process runs no handler at all — this sweep is how that case recovers.
 * Each orphan degrades subsequent container creation, so leaving one behind
 * makes the next run more likely to stall.
 *
 * Returns the names removed, so a caller can report what it cleaned up.
 */
export function sweepOrphanedContainers(): string[] {
  try {
    const listed = spawnSync(
      "docker",
      [
        "ps",
        "--all",
        "--filter",
        "status=created",
        "--filter",
        `name=${CONTAINER_NAME_PREFIX}`,
        "--format",
        "{{.Names}}",
      ],
      { timeout: 10_000, encoding: "utf8" }
    );

    const names = (listed.stdout ?? "")
      .split("\n")
      .map((line) => line.trim())
      .filter((line) => line.startsWith(CONTAINER_NAME_PREFIX));

    for (const name of names) {
      removeContainer(name);
    }

    return names;
  } catch {
    // best effort
    return [];
  }
}

function dockerfilePath(): string {
  const candidates = verifyAssetCandidates("Dockerfile");
  const found = candidates.find((candidate) => fs.existsSync(candidate));
  if (found !== undefined) return found;
  const searched =
    candidates.length > 0
      ? candidates.join(", ")
      : `no @fairfox/polly root above ${import.meta.dir}`;
  throw new Error(`polly verify: its Dockerfile is missing. Searched: ${searched}`);
}

export class DockerRunner {
  private readonly IMAGE_NAME = "polly-tla:latest";
  private readonly DOCKERFILE_PATH = dockerfilePath();

  /**
   * Check if Docker is available and daemon is responsive
   * Throws an error if Docker times out (to distinguish from Docker not being installed)
   */
  async isDockerAvailable(): Promise<boolean> {
    try {
      // Use 'docker info' instead of '--version' to verify daemon is running
      // '--version' only checks the client, not the daemon
      const result = await this.runCommand("docker", ["info"], {
        timeout: 5000, // 5 second timeout
      });
      return result.exitCode === 0;
    } catch (error) {
      // Re-throw timeout errors so caller can handle them specially
      if (error instanceof Error && error.message.includes("timed out")) {
        throw error;
      }
      return false;
    }
  }

  /**
   * Check if TLA+ image exists
   * Throws an error if Docker times out
   */
  async hasImage(): Promise<boolean> {
    try {
      const result = await this.runCommand("docker", ["images", "-q", this.IMAGE_NAME], {
        timeout: 10000, // 10 second timeout
      });
      return result.stdout.trim().length > 0;
    } catch (error) {
      // Re-throw timeout errors so caller can handle them specially
      if (error instanceof Error && error.message.includes("timed out")) {
        throw error;
      }
      return false;
    }
  }

  /**
   * Build TLA+ image from Dockerfile
   */
  async buildImage(onProgress?: (line: string) => void): Promise<void> {
    const dockerfileDir = path.dirname(this.DOCKERFILE_PATH);

    await this.runCommandStreaming(
      "docker",
      ["build", "-f", this.DOCKERFILE_PATH, "-t", this.IMAGE_NAME, dockerfileDir],
      onProgress,
      300000 // 5 minute timeout for building image
    );
  }

  /**
   * Pull TLA+ image (deprecated - use buildImage instead)
   */
  async pullImage(onProgress?: (line: string) => void): Promise<void> {
    await this.buildImage(onProgress);
  }

  /**
   * Run TLC model checker on a spec
   */
  async runTLC(
    specPath: string,
    options?: {
      workers?: TLCWorkers;
      timeout?: number;
      maxDepth?: number;
      /** Docker-style container memory ceiling, e.g. "8g" (polly#181). */
      memory?: string;
      /**
       * TLC `-coverage`: per-line evaluation counts at the end of the run, read
       * by runner/handler-coverage.ts. 1.1x to 1.9x the run time.
       */
      coverage?: boolean;
    }
  ): Promise<TLCResult> {
    // Ensure spec file exists
    if (!fs.existsSync(specPath)) {
      throw new Error(`Spec file not found: ${specPath}`);
    }

    const specDir = path.dirname(specPath);
    const specName = path.basename(specPath, ".tla");
    const cfgPath = path.join(specDir, `${specName}.cfg`);

    // Ensure cfg file exists
    if (!fs.existsSync(cfgPath)) {
      throw new Error(`Config file not found: ${cfgPath}`);
    }

    // Clean up any leftover state files from previous interrupted runs.
    // Older versions of the runner let TLC's -metadir default to
    // <work>/states, so stale dirs may still exist on the host bind mount.
    const statesDir = path.join(specDir, "states");
    if (fs.existsSync(statesDir)) {
      fs.rmSync(statesDir, { recursive: true, force: true });
    }

    // Run TLC in Docker.
    //
    // -metadir points TLC's state pool at a container-internal path
    // (/tmp/states on the overlay filesystem) instead of letting it default to
    // <work>/states, which under our bind mount lands on the host via Docker
    // Desktop's file-share layer (VirtioFS/osxfs). Large runs spill millions of
    // small state-pool files; that layer isn't built for sustained small-file
    // IO and surfaces transient "No such file or directory" mid-run failures.
    // Keeping the state pool inside the container hits the native filesystem at
    // native speed, and with --rm + -cleanup it dies with the container, so no
    // multi-GB dirs leak back onto the host. See issue #152.
    // --name so a timed-out run is removable by name: --rm only fires when the
    // container exits, and killing the client does not kill the container
    // (polly#173).
    //
    // --memory + -Xmx so the run has a ceiling polly sets rather than one Docker
    // Desktop's allocation sets. Without them the JVM takes 25% of whatever the
    // daemon was given and a long run is killed by the host with no TLC message
    // at all (polly#181). JAVA_TOOL_OPTIONS rather than a Dockerfile change, so
    // the setting can move without rebuilding the image.
    const containerName = mintContainerName("tlc");
    sweepOrphanedContainersOnce();

    const memory = options?.memory ?? DEFAULT_TLC_MEMORY;
    const memoryBytes = parseMemoryBytes(memory);
    if (memoryBytes === null) {
      throw new Error(
        `Invalid verification.memory: "${memory}". Use a docker-style size such as "512m" or "8g".`
      );
    }

    const args = [
      "run",
      "--rm",
      "--name",
      containerName,
      "--memory",
      memory,
      "-e",
      `JAVA_TOOL_OPTIONS=${javaToolOptions(memoryBytes)}`,
      "-v",
      `${specDir}:/work`,
      this.IMAGE_NAME,
      "tlc",
      "-workers",
      `${options?.workers ?? "auto"}`,
      "-cleanup", // Delete state files after model checking to prevent disk space issues
      "-metadir",
      "/tmp/states", // container-internal state pool, off the host bind mount (#152)
    ];

    // Add depth limit if maxDepth is configured (bounded model checking)
    if (options?.maxDepth !== undefined && options.maxDepth > 0) {
      args.push("-depth", `${options.maxDepth}`);
    }

    // The interval is in minutes. TLC also reports at the end of the run,
    // which is the block read; 60 keeps the periodic blocks few.
    if (options?.coverage) {
      args.push("-coverage", "60");
    }

    args.push(`${specName}.tla`);

    const result = await this.runCommand("docker", args, {
      timeout: options?.timeout,
      containerName,
    });

    return this.parseTLCOutput(result, memory);
  }

  /**
   * Parse TLC output
   */
  private parseTLCOutput(result: DockerRunResult, memory?: string): TLCResult {
    const output = result.stdout + result.stderr;

    // Check for violations
    const violationMatch = output.match(/Error: Invariant (.*?) is violated/);
    if (violationMatch) {
      return {
        success: false,
        violation: {
          type: "invariant",
          name: violationMatch[1],
          trace: this.extractTrace(output),
        },
        output,
      };
    }

    // Check for errors
    if (result.exitCode !== 0 || output.includes("Error:")) {
      return {
        success: false,
        error: this.extractError(output, result.exitCode, memory),
        output,
      };
    }

    return {
      success: true,
      ...(parseTLCStats(output) ?? {}),
      output,
    };
  }

  /**
   * Extract error trace from TLC output
   */
  private extractTrace(output: string): string[] {
    const lines = output.split("\n");
    const trace: string[] = [];
    let inTrace = false;

    for (const line of lines) {
      if (line.includes("State ") && line.includes(":")) {
        inTrace = true;
        trace.push(line);
      } else if (inTrace) {
        if (line.trim() === "" || line.startsWith("Error:")) {
          break;
        }
        trace.push(line);
      }
    }

    return trace;
  }

  /**
   * Extract error message from TLC output
   */
  private extractError(output: string, exitCode?: number, memory?: string): string {
    // polly#181: the two ways a run ends for want of memory. 137 is SIGKILL,
    // which for a --memory-capped container is the cgroup OOM killer; the JVM's
    // own OutOfMemoryError means -Xmx was reached first, which is the case we
    // want, because TLC prints it.
    const cap = memory ? ` (--memory ${memory})` : "";
    if (/java\.lang\.OutOfMemoryError/.test(output)) {
      return `TLC ran out of heap${cap}. The model is too large for this ceiling — raise verification.memory, lower messages.maxInFlight, or split the subsystem.`;
    }
    if (exitCode === 137) {
      return `TLC was killed for exceeding the container memory limit${cap}. Raise verification.memory, lower messages.maxInFlight, or split the subsystem.`;
    }

    // A state-pool write/read failing against a states/.../<n> path is almost
    // never a real model problem — it's the Docker Desktop file-share layer
    // dropping a small-file IO under sustained load. Since #152 we write the
    // state pool to a container-internal -metadir, so this should no longer
    // occur; if it does, point the consumer at the IO issue rather than letting
    // them chase a phantom spec error.
    if (/StatePool\w*\.run/.test(output) && /states\/.*No such file or directory/.test(output)) {
      return "TLC state-pool IO failure (states/.../<n>: No such file or directory). This is a Docker filesystem flake, not a spec error — re-run the verification. See issue #152.";
    }

    const errorMatch = output.match(/Error: (.*?)(?:\n|$)/);
    if (errorMatch?.[1]) {
      return errorMatch[1];
    }

    // Look for common error patterns
    if (output.includes("Parse Error")) {
      return "TLA+ syntax error in specification";
    }
    if (output.includes("Semantic Error")) {
      return "Semantic error in specification";
    }

    return "Unknown error occurred during model checking";
  }

  /**
   * Run a command and return output
   * Public to allow other runners (like SANYRunner) to execute commands
   *
   * Pass `containerName` for a `docker run` whose argv carries the matching
   * `--name`: on timeout the container is then removed by that name (polly#173).
   * Without it, killing the client leaves the container on the daemon with no
   * handle to reach it by.
   */
  runCommand(
    command: string,
    args: string[],
    options?: { timeout?: number; containerName?: string }
  ): Promise<DockerRunResult> {
    return new Promise((resolve, reject) => {
      const proc = spawn(command, args);

      let stdout = "";
      let stderr = "";

      proc.stdout.on("data", (data) => {
        stdout += data.toString();
      });

      proc.stderr.on("data", (data) => {
        stderr += data.toString();
      });

      // Only set timeout if a timeout value is provided
      const timeoutValue = options?.timeout ?? 0;
      const timeout =
        timeoutValue > 0
          ? setTimeout(() => {
              // SIGKILL, not SIGTERM: `docker run` attached to a container does
              // not reliably stop on SIGTERM, and a client left alive holds the
              // pipes open (polly#173).
              proc.kill("SIGKILL");
              // Killing the client does not kill the container. Remove it by
              // name, best effort — never throw, never block, never mask the
              // timeout this promise is already rejecting with.
              if (options?.containerName) {
                removeContainer(options.containerName);
              }
              reject(
                new Error(
                  `Command timed out after ${Math.floor(timeoutValue / 1000)}s. TLC was still making progress. Consider increasing the timeout or setting timeout: 0 for no timeout.`
                )
              );
            }, timeoutValue)
          : null;

      proc.on("close", (exitCode) => {
        if (timeout) clearTimeout(timeout);

        resolve({
          exitCode: exitCode || 0,
          stdout,
          stderr,
        });
      });

      proc.on("error", (error) => {
        if (timeout) clearTimeout(timeout);
        reject(error);
      });
    });
  }

  /**
   * Run a command with streaming output
   */
  private runCommandStreaming(
    command: string,
    args: string[],
    onOutput?: (line: string) => void,
    timeout?: number
  ): Promise<void> {
    return new Promise((resolve, reject) => {
      const proc = spawn(command, args);

      // Set up timeout if provided
      const timeoutHandle =
        timeout && timeout > 0
          ? setTimeout(() => {
              proc.kill();
              reject(
                new Error(
                  `Command timed out after ${Math.floor(timeout / 1000)}s. Docker may be unresponsive.`
                )
              );
            }, timeout)
          : null;

      proc.stdout.on("data", (data) => {
        if (onOutput) {
          const lines = data.toString().split("\n");
          for (const line of lines) {
            if (line.trim()) {
              onOutput(line.trim());
            }
          }
        }
      });

      proc.stderr.on("data", (data) => {
        if (onOutput) {
          const lines = data.toString().split("\n");
          for (const line of lines) {
            if (line.trim()) {
              onOutput(line.trim());
            }
          }
        }
      });

      proc.on("close", (exitCode) => {
        if (timeoutHandle) clearTimeout(timeoutHandle);

        if (exitCode === 0) {
          resolve();
        } else {
          reject(new Error(`Command failed with exit code ${exitCode}`));
        }
      });

      proc.on("error", (error) => {
        if (timeoutHandle) clearTimeout(timeoutHandle);
        reject(error);
      });
    });
  }
}

/**
 * What TLC's own end-of-run summary block says, or nothing.
 *
 * polly#182: this used to be read with `output.match(/(\d+) distinct states/)`,
 * and TLC prints
 *
 * ```
 * Finished computing initial states: 8 distinct states generated at ...
 * 477320 states generated, 97600 distinct states found, 0 states left on queue.
 * ```
 *
 * A non-global `match` returns the first hit, so every run reported its
 * INITIAL-state count as its distinct-state count. Three different subsystems
 * printed the same `8 states  ✓ passed`, and a spec in which no action was ever
 * enabled would have printed it too — the one figure that separates an
 * exhaustive proof from an empty model.
 *
 * Absence of the summary line is itself a reading: TLC did not reach its own
 * summary, so the run did not complete and `stats` is undefined rather than
 * zero.
 */
export type TLCStats = {
  statesGenerated: number;
  distinctStates: number;
  /** Unexplored states when TLC stopped. Non-zero means the model was not exhausted. */
  statesLeftOnQueue: number;
  /** `Finished computing initial states: N ...`, when TLC got that far. */
  initialStates?: number;
  /** `The depth of the complete state graph search is N`, when reported. */
  searchDepth?: number;
  /** Summary line reached AND nothing left on the queue. */
  exhaustive: boolean;
  /**
   * True when the search never left its initial states — no action was ever
   * enabled. TLC calls that a completed exploration and it is one, of a model
   * that does nothing.
   */
  noActionEnabled: boolean;
};

export type TLCResult = {
  success: boolean;
  violation?: {
    type: "invariant" | "property" | "deadlock";
    name?: string;
    trace: string[];
  };
  error?: string;
  stats?: TLCStats;
  output: string;
};

/**
 * TLC's end-of-run summary line.
 *
 * Anchored to the start of a line on purpose. TLC's mid-run progress lines
 * carry the same three phrases — `Progress(5) at <time>: N states generated
 * (r s/min), N distinct states found (r ds/min), N states left on queue.` — and
 * the rate suffixes are absent on the first report, so an unanchored pattern
 * would read a killed run's last progress line as a completed summary.
 */
const TLC_SUMMARY =
  /^(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue/m;
// TLC writes "1 distinct state generated" for a single initial state.
const TLC_INITIAL_STATES = /Finished computing initial states: (\d+) distinct states? generated/;
const TLC_SEARCH_DEPTH = /The depth of the complete state graph search is (\d+)/;

/**
 * TLC's summary figures, or `undefined` when it printed no summary line.
 *
 * Exported for the transcript tests: the parse is the whole defect in
 * polly#182, and a captured TLC transcript is the only honest way to pin it.
 */
export function parseTLCStats(output: string): { stats: TLCStats } | undefined {
  const summary = TLC_SUMMARY.exec(output);
  if (!summary?.[1] || !summary[2] || !summary[3]) return undefined;

  const statesGenerated = Number.parseInt(summary[1], 10);
  const distinctStates = Number.parseInt(summary[2], 10);
  const statesLeftOnQueue = Number.parseInt(summary[3], 10);

  const initial = TLC_INITIAL_STATES.exec(output)?.[1];
  const initialStates = initial === undefined ? undefined : Number.parseInt(initial, 10);
  const depth = TLC_SEARCH_DEPTH.exec(output)?.[1];
  const searchDepth = depth === undefined ? undefined : Number.parseInt(depth, 10);

  return {
    stats: {
      statesGenerated,
      distinctStates,
      statesLeftOnQueue,
      ...(initialStates === undefined ? {} : { initialStates }),
      ...(searchDepth === undefined ? {} : { searchDepth }),
      exhaustive: statesLeftOnQueue === 0,
      noActionEnabled: initialStates !== undefined && distinctStates === initialStates,
    },
  };
}
