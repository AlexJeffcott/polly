/**
 * Browser tests for MeshWebRTCAdapter in multi-peer topologies.
 *
 * Proves that the peer-discovery protocol scales beyond a pair:
 *
 *   - A three-peer mesh converges on three WebRTC connections (one per
 *     ordered pair) and documents written on any peer propagate to the
 *     other two without manual reconnection.
 *   - A bystander that joins the signalling server but is in no one's
 *     `knownPeers` does not cause any offer attempts and does not
 *     disrupt the pair that is already trusted.
 *
 * Same harness as mesh-webrtc-late-join.browser.ts — see that file for
 * the detailed comment on peer construction and the signalling URL
 * injection.
 */

import { type PeerId, Repo } from "@automerge/automerge-repo";

import { toPeerId } from "../../src/shared/lib/branded";
import { generateDocumentKey } from "../../src/shared/lib/encryption";
import {
  DEFAULT_MESH_KEY_ID,
  type MeshKeyring,
  MeshNetworkAdapter,
} from "../../src/shared/lib/mesh-network-adapter";
import { MeshSignalingClient } from "../../src/shared/lib/mesh-signaling-client";
import { MeshWebRTCAdapter } from "../../src/shared/lib/mesh-webrtc-adapter";
import { generateSigningKeyPair } from "../../src/shared/lib/signing";
import { describe, done, expect, test, waitFor } from "../../tools/test/src/browser/harness";

const SIGNALING_URL = process.env.SIGNALING_URL ?? "ws://127.0.0.1:39000/polly/signaling";

type Doc = {
  title: string;
  count: number;
};

interface Peer {
  identity: ReturnType<typeof generateSigningKeyPair>;
  keyring: MeshKeyring;
  signaling: MeshSignalingClient;
  webrtc: MeshWebRTCAdapter;
  mesh: MeshNetworkAdapter;
  repo: Repo;
  peerId: string;
}

type Identities = Map<string, ReturnType<typeof generateSigningKeyPair>>;

function preGenerateIdentities(peerIds: string[]): Identities {
  const identities: Identities = new Map();
  for (const id of peerIds) identities.set(id, generateSigningKeyPair());
  return identities;
}

function buildPeer(
  peerId: string,
  knownPeerIds: string[],
  docKey: Uint8Array,
  identities: Identities
): Peer {
  const identity = identities.get(peerId);
  if (!identity) throw new Error(`missing identity for ${peerId}`);
  const knownPeers = new Map<string, Uint8Array>();
  for (const knownId of knownPeerIds) {
    const knownIdentity = identities.get(knownId);
    if (!knownIdentity) throw new Error(`peer ${peerId} lists unknown peer ${knownId}`);
    knownPeers.set(knownId, knownIdentity.publicKey);
  }
  const keyring: MeshKeyring = {
    identity,
    knownPeers,
    documentKeys: new Map([[DEFAULT_MESH_KEY_ID, docKey]]),
    revokedPeers: new Set(),
  };
  // The signalling callbacks reach the adapter through this closure,
  // which is assigned as soon as the client exists.
  let adapter: MeshWebRTCAdapter | undefined;
  const signaling = new MeshSignalingClient({
    url: SIGNALING_URL,
    peerId,
    onSignal: (from, payload) => adapter?.handleSignal(from, payload),
    onPeersPresent: (ids) => adapter?.handlePeersPresent(ids),
    onPeerJoined: (id) => adapter?.handlePeerJoined(id),
    onPeerLeft: (id) => adapter?.handlePeerLeft(id),
  });
  const webrtc = new MeshWebRTCAdapter({ signaling, peerId, knownPeerIds });
  adapter = webrtc;
  const mesh = new MeshNetworkAdapter({ base: webrtc, keyringSource: () => keyring });
  const repo = new Repo({ network: [mesh], peerId: toPeerId(peerId) });
  return { identity, keyring, signaling, webrtc, mesh, repo, peerId };
}

async function shutdown(peer: Peer): Promise<void> {
  await peer.repo.shutdown();
  peer.signaling.close();
}

describe("MeshWebRTCAdapter in multi-peer topologies", () => {
  test("three-peer mesh: every pair connects and writes converge on all three", async () => {
    const docKey = generateDocumentKey();
    const identities = preGenerateIdentities(["peer-a", "peer-b", "peer-c"]);
    // peer-c > peer-b > peer-a under string comparison — so peer-c
    // initiates to both, peer-b initiates to peer-a.
    const a = buildPeer("peer-a", ["peer-b", "peer-c"], docKey, identities);
    const b = buildPeer("peer-b", ["peer-a", "peer-c"], docKey, identities);
    const c = buildPeer("peer-c", ["peer-a", "peer-b"], docKey, identities);

    await a.signaling.connect();
    await b.signaling.connect();
    await c.signaling.connect();

    console.log("[test] waiting for each peer to reach two Automerge peers");
    await waitFor(
      () => a.repo.peers.length === 2 && b.repo.peers.length === 2 && c.repo.peers.length === 2,
      15000
    );

    // Each adapter should have exactly two slots — one for each of the
    // two other peers. No duplicates from glare.
    await new Promise((r) => setTimeout(r, 300));
    expect(a.webrtc.peerSlotCount()).toBe(2);
    expect(b.webrtc.peerSlotCount()).toBe(2);
    expect(c.webrtc.peerSlotCount()).toBe(2);

    const handleA = a.repo.create<Doc>({ title: "three-peer", count: 1 });
    await handleA.whenReady();
    const handleB = await b.repo.find<Doc>(handleA.documentId);
    const handleC = await c.repo.find<Doc>(handleA.documentId);
    await waitFor(() => {
      try {
        return handleB.doc().title === "three-peer" && handleC.doc().title === "three-peer";
      } catch {
        return false;
      }
    }, 10000);

    handleC.change((d) => {
      d.count = 99;
    });
    await waitFor(() => handleA.doc().count === 99 && handleB.doc().count === 99, 10000);
    expect(handleA.doc().count).toBe(99);
    expect(handleB.doc().count).toBe(99);

    await shutdown(a);
    await shutdown(b);
    await shutdown(c);
  });

  test("stranger in the lobby: an untrusted peer does not derail trusted pairs", async () => {
    const docKey = generateDocumentKey();
    // A and B are pairwise trusted. D joins the signalling server with
    // a completely unrelated peer id and is in no one's knownPeers.
    const identities = preGenerateIdentities(["peer-alpha", "peer-beta", "peer-delta"]);
    const a = buildPeer("peer-alpha", ["peer-beta"], docKey, identities);
    const b = buildPeer("peer-beta", ["peer-alpha"], docKey, identities);
    const dDocKey = generateDocumentKey(); // D does not share A/B's document key either
    const d = buildPeer("peer-delta", [], dDocKey, identities);

    await a.signaling.connect();
    await b.signaling.connect();
    await d.signaling.connect();

    await waitFor(() => a.repo.peers.length > 0 && b.repo.peers.length > 0, 10000);

    // D is joined but should never have ended up in anyone's slot map,
    // nor should D have created a slot of its own.
    await new Promise((r) => setTimeout(r, 500));
    expect(d.webrtc.peerSlotCount()).toBe(0);
    expect(a.webrtc.peerSlotCount()).toBe(1);
    expect(b.webrtc.peerSlotCount()).toBe(1);

    const handleA = a.repo.create<Doc>({ title: "no-stranger", count: 7 });
    await handleA.whenReady();
    const handleB = await b.repo.find<Doc>(handleA.documentId);
    await waitFor(() => {
      try {
        return handleB.doc().title === "no-stranger";
      } catch {
        return false;
      }
    }, 10000);
    expect(handleB.doc().count).toBe(7);

    await shutdown(a);
    await shutdown(b);
    await shutdown(d);
  });
});

done();
