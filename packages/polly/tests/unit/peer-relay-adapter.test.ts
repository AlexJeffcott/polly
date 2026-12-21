/**
 * Unit tests for createPeerStateClient — the one-call factory that builds a
 * Repo wired to the WebSocket peer-relay transport, with a reactive
 * connection-state signal and optional sign-only MeshNetworkAdapter wrapping.
 *
 * Mutation testing surfaced this module at 0% in the unit suite: it is
 * exercised only by the integration tests, which sit outside the mutation
 * kill-path. The factory hard-constructs a real WebSocketClientAdapter whose
 * socket would leak reconnect activity into the shared test process, so these
 * tests inject a fake adapter via `adapterFactory` and drive the lifecycle by
 * emitting events on it — entirely off the network.
 */
import { afterEach, describe, expect, test } from "bun:test";

import {
  NetworkAdapter,
  type PeerId,
  type StorageAdapterInterface,
} from "@automerge/automerge-repo/slim";

import {
  createPeerStateClient,
  type CreatePeerStateClientOptions,
  type PeerRelayNetworkAdapter,
  type PeerStateClient,
} from "@/shared/lib/peer-relay-adapter";
import { generateSigningKeyPair } from "@/shared/lib/signing";

import { peerId } from "./helpers/branded";

const URL = "ws://localhost:9/polly/peer";

/** A network adapter that opens no socket. Repo accepts it as a real adapter;
 * isReady()/whenReady() report ready immediately and send/disconnect are
 * no-ops. NetworkAdapterEvents has no "ready" event, so connect() emits none. */
class FakeAdapter extends NetworkAdapter {
  connect(peerId: PeerId): void {
    this.peerId = peerId;
  }
  disconnect(): void {}
  send(): void {}
  isReady(): boolean {
    return true;
  }
  whenReady(): Promise<void> {
    return Promise.resolve();
  }
}

/** Every option except the factory, which each helper supplies itself. */
type ClientOpts = Partial<Omit<CreatePeerStateClientOptions, "adapterFactory">>;

const clients: PeerStateClient<PeerRelayNetworkAdapter>[] = [];

function make(opts: ClientOpts = {}): {
  client: PeerStateClient<FakeAdapter>;
  adapter: FakeAdapter;
} {
  const adapter = new FakeAdapter();
  const client = createPeerStateClient({
    url: URL,
    adapterFactory: () => adapter,
    ...opts,
  });
  clients.push(client);
  return { client, adapter };
}

function makeKeyring() {
  return {
    identity: generateSigningKeyPair(),
    knownPeers: new Map<string, Uint8Array>(),
    documentKeys: new Map<string, Uint8Array>(),
    revokedPeers: new Set<string>(),
  };
}

afterEach(async () => {
  for (const c of clients) {
    try {
      await c.close();
    } catch {
      // best effort
    }
  }
  clients.length = 0;
});

describe("createPeerStateClient — construction", () => {
  test("returns a repo, a connecting signal, the adapter, and a close fn", () => {
    const { client, adapter } = make();
    expect(client.repo).toBeDefined();
    expect(client.connectionState.value).toBe("connecting");
    expect(client.adapter).toBe(adapter);
    expect(typeof client.close).toBe("function");
  });

  test("signEnabled is false by default", () => {
    expect(make().client.signEnabled).toBe(false);
  });

  test("uses the injected adapter factory instead of a real socket", () => {
    const { client, adapter } = make();
    expect(client.adapter).toBe(adapter);
  });
});

describe("createPeerStateClient — signing guard", () => {
  test("throws when sign is true but no keyring is supplied", () => {
    expect(() =>
      createPeerStateClient({
        url: URL,
        sign: true,
        adapterFactory: () => new FakeAdapter(),
      })
    ).toThrow(/requires a keyring/);
  });

  test("does not throw for sign:true with a keyring, and reports signEnabled", () => {
    expect(make({ sign: true, keyring: makeKeyring() }).client.signEnabled).toBe(true);
  });

  test("a keyring without sign does not enable signing", () => {
    expect(make({ keyring: makeKeyring() }).client.signEnabled).toBe(false);
  });
});

describe("createPeerStateClient — connection state transitions", () => {
  test("peer-candidate moves the signal to connected", () => {
    const { client, adapter } = make();
    adapter.emit("peer-candidate", { peerId: peerId("relay"), peerMetadata: {} });
    expect(client.connectionState.value).toBe("connected");
  });

  test("peer-disconnected moves the signal to disconnected", () => {
    const { client, adapter } = make();
    adapter.emit("peer-candidate", { peerId: peerId("relay"), peerMetadata: {} });
    expect(client.connectionState.value).toBe("connected");
    adapter.emit("peer-disconnected", { peerId: peerId("relay") });
    expect(client.connectionState.value).toBe("disconnected");
  });

  test("a socket close moves the signal to disconnected", () => {
    const { client, adapter } = make();
    adapter.emit("peer-candidate", { peerId: peerId("relay"), peerMetadata: {} });
    adapter.emit("close");
    expect(client.connectionState.value).toBe("disconnected");
  });
});

describe("createPeerStateClient — repo wiring", () => {
  // These assertions reach into Repo internals deliberately: the sign/keyring
  // adapter selection and the storage spread are otherwise only observable
  // through real network/storage behaviour (the integration tests' job).
  function repoNetworkAdapterName(client: PeerStateClient<PeerRelayNetworkAdapter>): string {
    const ns = client.repo.networkSubsystem;
    return ns?.adapters?.[0]?.constructor.name ?? "(none)";
  }
  function repoHasStorage(client: PeerStateClient<PeerRelayNetworkAdapter>): boolean {
    return Boolean(client.repo.storageSubsystem);
  }
  const fakeStorage: StorageAdapterInterface = {
    load: async () => undefined,
    save: async () => {},
    remove: async () => {},
    loadRange: async () => [],
    removeRange: async () => {},
  };

  test("wraps the adapter in a MeshNetworkAdapter only when signing", () => {
    expect(repoNetworkAdapterName(make().client)).toBe("FakeAdapter");
    expect(repoNetworkAdapterName(make({ sign: true, keyring: makeKeyring() }).client)).toBe(
      "MeshNetworkAdapter"
    );
  });

  test("gives the Repo a storage subsystem only when storage is supplied", () => {
    expect(repoHasStorage(make().client)).toBe(false);
    expect(repoHasStorage(make({ storage: fakeStorage }).client)).toBe(true);
  });
});

describe("createPeerStateClient — close", () => {
  test("close awaits the repo shutdown", async () => {
    const { client } = make();
    let shutdownCalls = 0;
    const realShutdown = client.repo.shutdown.bind(client.repo);
    client.repo.shutdown = async () => {
      shutdownCalls += 1;
      await realShutdown();
    };
    await client.close();
    expect(shutdownCalls).toBe(1);
  });
});

describe("createPeerStateClient — socket-error containment", () => {
  /** Reproduces automerge's real `onError`: it rethrows any carried error
   *  whose `code` is not "ECONNREFUSED". Bun's WebSocket error event has no
   *  `code`, so under Bun that is every connection failure. */
  class ThrowingAdapter extends FakeAdapter {
    calls = 0;
    onError = (event: unknown): void => {
      this.calls += 1;
      if (typeof event !== "object" || event === null || !("error" in event)) return;
      const carried = event.error;
      if (carried === undefined || carried === null) return;
      const code = typeof carried === "object" && "code" in carried ? carried.code : undefined;
      if (code !== "ECONNREFUSED") throw carried;
    };
  }

  function makeThrowing(opts: ClientOpts = {}): {
    client: PeerStateClient<ThrowingAdapter>;
    adapter: ThrowingAdapter;
  } {
    const adapter = new ThrowingAdapter();
    const client = createPeerStateClient({
      url: URL,
      adapterFactory: () => adapter,
      ...opts,
    });
    clients.push(client);
    return { client, adapter };
  }

  const bunErrorEvent = { error: new Error("Failed to connect") };

  test("a rethrown socket error does not escape the handler", () => {
    const { adapter } = makeThrowing({ onSocketError: () => {} });
    expect(() => adapter.onError(bunErrorEvent)).not.toThrow();
  });

  test("the original handler still runs", () => {
    const { adapter } = makeThrowing({ onSocketError: () => {} });
    adapter.onError(bunErrorEvent);
    expect(adapter.calls).toBe(1);
  });

  test("reports the carried error to onSocketError", () => {
    const seen: Error[] = [];
    const { adapter } = makeThrowing({ onSocketError: (e) => seen.push(e) });
    adapter.onError(bunErrorEvent);
    expect(seen).toEqual([bunErrorEvent.error]);
  });

  test("moves the connection signal to disconnected", () => {
    const { client, adapter } = makeThrowing({ onSocketError: () => {} });
    adapter.emit("peer-candidate", { peerId: peerId("relay"), peerMetadata: {} });
    expect(client.connectionState.value).toBe("connected");
    adapter.onError(bunErrorEvent);
    expect(client.connectionState.value).toBe("disconnected");
  });

  test("a browser-shaped event with no carried error still reports, naming the url", () => {
    const seen: Error[] = [];
    const { adapter } = makeThrowing({ onSocketError: (e) => seen.push(e) });
    adapter.onError({});
    expect(seen[0]?.message).toBe(`WebSocket connection to ${URL} failed`);
  });

  test("a non-Error payload is wrapped rather than dropped", () => {
    const seen: Error[] = [];
    const { adapter } = makeThrowing({ onSocketError: (e) => seen.push(e) });
    adapter.onError({ error: "ECONNRESET" });
    expect(seen[0]?.message).toBe("ECONNRESET");
  });

  test("falls back to console.warn when no callback is supplied", () => {
    const warnings: unknown[][] = [];
    const original = console.warn;
    console.warn = (...args: unknown[]): void => {
      warnings.push(args);
    };
    try {
      const { adapter } = makeThrowing();
      adapter.onError(bunErrorEvent);
    } finally {
      console.warn = original;
    }
    expect(warnings).toHaveLength(1);
    expect(String(warnings[0]?.[0])).toContain(URL);
  });

  test("an adapter with no onError is left alone", () => {
    const { adapter } = make();
    expect(Reflect.get(adapter, "onError")).toBeUndefined();
  });
});
