// Verification configuration for WebRTC P2P Chat
// Demonstrates verification for real-time connection state management
import { defineVerification } from "@fairfox/polly/verify";

// eslint-disable-next-line import/no-default-export -- verification configs use default export by convention
export default defineVerification({
  state: {
    // Verified peer count (exercises { type: "number" })
    peerCount: { type: "number", min: 0, max: 5 },
  },

  messages: {
    maxInFlight: 2,
    maxTabs: 1,
  },

  onBuild: "warn",
  onRelease: "error",
});
