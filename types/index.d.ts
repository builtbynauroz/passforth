// What Passforth's Claude Code mod keeps in $.state (ADR-0021). Connect writes this file to
// ~/.passforth/claude/types/index.d.ts, beside the mod it describes.

/** One banner in the transcript: a message that arrived or went out, or news of one. */
export type PassforthBanner = {
  /** The message's id, or a key for news that has none. */
  id: string;
  /**
   * task, question, note, reply, held, opened, declined, expired, cancelled, sent or scheduled; notice (a task to
   * acknowledge), received, queued or started (ADR-0022).
   */
  kind: string;
  /** Who it's from or to: #id for your own session, @handle or @handle#id for someone else's. */
  peer: string;
  /** The keys its colour is looked up by, the most specific first. */
  keys: string[];
  project: string;
  team: string;
  /** What it answers or concerns: "your note cmx…", or the kind of a held or sent message. */
  about: string;
  /** Its first line, or what the news means. */
  hint: string;
  files: string[];
};

/** One of your sessions, or a friend's or teammate's, as Passforth's who tool lists them. */
export type PassforthPeer = {
  key: string;
  label: string;
  keys: string[];
  /** waiting (idle, can be woken), online, or "seen … ago". */
  presence: string;
  isOnline: boolean;
};

declare module "claude-code" {
  interface PluginState {
    passforth: {
      colors: Record<string, string>;
      peers: PassforthPeer[] | null;
      isBandShown: boolean;
      seen: string[];
      self: string;
      /** The tasks waiting for this session's acknowledgement, by message id (ADR-0022). */
      pending: string[];
    };
  }
}
