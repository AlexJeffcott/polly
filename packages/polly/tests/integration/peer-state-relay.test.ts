/**
 * Full-stack $peerState integration test.
 *
 * The unit tests for $peerState use local-only Repos to validate the
 * primitive surface in isolation. The raw-Repo integration test in
 * peer-repo-relay.test.ts validates the WebSocket transport in isolation.
 * This test bridges the two: it exercises the entire application-facing
 * API — $peerState, configurePeerState, createPeerStateClient,
 * createPeerRepoServer — against a real WebSocket connection and verifies
 * that an application using only the public surface gets correct sync
 * end to end.
 *
 * Two clients are connected to the same server. One creates a $peerState
 * with a logical key; the other registers a $peerState with the same key,
 * waits for hydration, and observes the value the first client wrote.
 * Then the second client mutates and the first observes the change.
 */

import { afterEach, beforeEach, describe, expect, test } from "bun:test";
import { mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
// The modules under test use the automerge-repo `/slim` entrypoint, which
// leaves WebAssembly initialisation to the importer (the public `peer.ts`
// entrypoint does it for real consumers). Without this the file only passes
// when an earlier test file happens to have initialised the runtime.
import "@/shared/lib/wasm-init";
import { resolveWebSocketPort } from "@fairfox/polly/test";

import { migrationRegistry } from "@/shared/lib/migrate-primitive";
import { createPeerStateClient } from "@/shared/lib/peer-relay-adapter";
import { createPeerRepoServer, type PeerRepoServer } from "@/shared/lib/peer-repo-server";
import { $peerState, configurePeerState, resetPeerState } from "@/shared/lib/peer-state";
import { primitiveRegistry } from "@/shared/lib/primitive-registry";
import type { VersionedDoc } from "@/shared/lib/schema-version";

type Notes = VersionedDoc & {
  title: string;
  body: string;
};

let pendingServers: PeerRepoServer[] = [];
/** Clients registered for teardown. A client left running keeps its retry
 *  interval alive, and every retry against a closed port throws out of the
 *  adapter's error handler (Bun's WebSocket error carries no `code`, so
 *  automerge's `!== "ECONNREFUSED"` guard rethrows it). Bun charges that
 *  throw to whichever test is running at the time, so one failure here
 *  fails unrelated tests in other files. */
let pendingClients: { repo: { shutdown: () => Promise<void> } }[] = [];

beforeEach(() => {
  primitiveRegistry.clear();
  migrationRegistry.clear();
});

afterEach(async () => {
  resetPeerState();
  primitiveRegistry.clear();
  migrationRegistry.clear();
  for (const c of pendingClients) {
    try {
      await c.repo.shutdown();
    } catch {
      // best effort
    }
  }
  pendingClients = [];
  for (const s of pendingServers) {
    try {
      await s.close();
    } catch {
      // best effort
    }
  }
  pendingServers = [];
}, 30000);

/** Start the relay server on a kernel-assigned port and report that port.
 *  Port 0 removes the collision window a random port draw leaves open —
 *  the server owns the port from the moment it is assigned (polly#174). */
async function startServer(): Promise<{ server: PeerRepoServer; port: number }> {
  const dir = mkdtempSync(join(tmpdir(), "polly-relay-test-"));
  const s = await createPeerRepoServer({ port: 0, host: "127.0.0.1", storagePath: dir });
  pendingServers.push(s);
  return { server: s, port: resolveWebSocketPort(s.webSocketServer) };
}

/** Register a client for teardown in afterEach and return it. */
function registerClient<T extends { repo: { shutdown: () => Promise<void> } }>(client: T): T {
  pendingClients.push(client);
  return client;
}

async function waitFor(
  predicate: () => boolean | Promise<boolean>,
  timeoutMs = 5000
): Promise<void> {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    if (await predicate()) return;
    await new Promise((r) => setTimeout(r, 25));
  }
  throw new Error(`Timed out after ${timeoutMs}ms waiting for predicate`);
}

describe("$peerState end-to-end over the relay transport", () => {
  test("a $peerState created against a real server hydrates and writes through", async () => {
    const { server, port } = await startServer();

    const client = registerClient(
      createPeerStateClient({
        url: `ws://127.0.0.1:${port}`,
        retryInterval: 100,
      })
    );
    configurePeerState(client.repo);

    await waitFor(() => client.repo.peers.length > 0);

    const notes = $peerState<Notes>("end-to-end-notes", { title: "draft", body: "" });
    await notes.loaded;

    notes.value = { title: "published", body: "this is the body" };
    await Promise.resolve();

    // Wait for the document to land on the server.
    await waitFor(async () => {
      try {
        const sh = await server.repo.find<Notes>(
          notes.handle?.documentId ?? ("" as unknown as never)
        );
        return sh.doc().title === "published";
      } catch {
        return false;
      }
    });

    expect(notes.handle).toBeDefined();
    const docId = notes.handle?.documentId;
    if (!docId) throw new Error("expected handle to be populated after loaded");
    const serverHandle = await server.repo.find<Notes>(docId);
    expect(serverHandle.doc().title).toBe("published");
    expect(serverHandle.doc().body).toBe("this is the body");
  });

  test("a server-side mutation propagates back to the $peerState signal", async () => {
    const { server, port } = await startServer();

    const client = registerClient(
      createPeerStateClient({
        url: `ws://127.0.0.1:${port}`,
        retryInterval: 100,
      })
    );
    configurePeerState(client.repo);
    await waitFor(() => client.repo.peers.length > 0);

    const notes = $peerState<Notes>("server-mutate-notes", { title: "before", body: "" });
    await notes.loaded;
    notes.value = { title: "before", body: "initial" };
    await Promise.resolve();

    const docId = notes.handle?.documentId;
    if (!docId) throw new Error("expected handle to be populated after loaded");
    await waitFor(async () => {
      try {
        const sh = await server.repo.find<Notes>(docId);
        return sh.doc().body === "initial";
      } catch {
        return false;
      }
    });

    // Mutate from the server side; the change should arrive at the signal.
    const serverHandle = await server.repo.find<Notes>(docId);
    serverHandle.change((doc) => {
      doc.title = "after-server-change";
    });

    await waitFor(() => notes.value.title === "after-server-change");
    expect(notes.value.title).toBe("after-server-change");
  });
});
