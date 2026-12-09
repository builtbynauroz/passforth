// Passforth in Claude Code (ADR-0021): a banner in the transcript for every Passforth message, of every kind, with
// who it's from, the project and its first line; a colour for each person and session, set with /passforth-color;
// and who's online above the prompt, the online ones outlined in their colour. Connect writes this mod to
// ~/.passforth/claude and names that folder in CLAUDE_CODE_PLUGIN_DIRS, so every Claude Code session loads it.

import type { EngineInterface, Register } from "claude-code";
import { atom, read, update } from "claude-code";

import type { PassforthBanner, PassforthPeer } from "../types";

const colorsRef = atom({ plugin: "passforth", key: "colors" } as const, {});
const peersRef = atom({ plugin: "passforth", key: "peers" } as const, null);
const shownRef = atom(
  { plugin: "passforth", key: "isBandShown" } as const,
  true,
);
const seenRef = atom({ plugin: "passforth", key: "seen" } as const, []);
const selfRef = atom({ plugin: "passforth", key: "self" } as const, "");
const pendingRef = atom({ plugin: "passforth", key: "pending" } as const, []);

const PALETTE = [
  "#38bdf8",
  "#f472b6",
  "#4ade80",
  "#facc15",
  "#a78bfa",
  "#fb923c",
  "#2dd4bf",
  "#f87171",
];
const NAMED: Record<string, string> = {
  red: "#f87171",
  orange: "#fb923c",
  amber: "#fbbf24",
  yellow: "#facc15",
  lime: "#a3e635",
  green: "#4ade80",
  teal: "#2dd4bf",
  cyan: "#22d3ee",
  sky: "#38bdf8",
  blue: "#60a5fa",
  violet: "#a78bfa",
  purple: "#c084fc",
  pink: "#f472b6",
  gray: "#9ca3af",
};
const HEX = /^#(?:[0-9a-f]{3}|[0-9a-f]{6})$/i;
const WHO = /^(?:@[\w.-]+(?:#\w+)?|#\w+)$/;
const USAGE =
  "Usage: /passforth-color @handle, @handle#id or #id, then a colour (" +
  `${Object.keys(NAMED).join(", ")}, or #rrggbb), or reset.`;
const LABEL: Record<string, string> = {
  task: "TASK",
  question: "QUESTION",
  note: "NOTE",
  reply: "REPLY",
  notice: "TASK TO ACKNOWLEDGE",
  received: "RECEIVED",
  queued: "QUEUED",
  started: "STARTED",
  held: "WAITING FOR YOUR YES",
  opened: "OPENED",
  declined: "DECLINED",
  expired: "EXPIRED",
  cancelled: "CANCELLED",
  sent: "SENT",
  scheduled: "SCHEDULED",
};
const BY = new Set(["opened", "declined", "received", "queued", "started"]);
const TO = new Set(["expired", "cancelled", "sent", "scheduled"]);
// The rows that carry what Passforth hands Claude: a hook's context, and a message from another session.
const DOORS = new Set(["hook-context", "attachment", "delivery", "prompt"]);
// The MCP server's name from Passforth's connect, then from its Claude Code plugin.
const SERVERS = ["passforth", "plugin:passforth:passforth"];
const SENDS = /^mcp__(?:plugin_passforth_)?passforth__(send|reply)$/;
const ACKS = /^mcp__(?:plugin_passforth_)?passforth__ack$/;
const PEERS_EVERY_MS = 60_000; // how often who's online is read again
const SEEN_LIMIT = 500; // the ids kept so each message gets one card
const HINT_LENGTH = 300; // the characters of a first line a card shows

// The client's own words (passforth.mjs and passforth.py: frame, noticeLines, the SessionStart context).
const FRAME =
  /\[passforth\] An? (task|question|note|reply) from (.+?)(?:, answering your (\w+) (\S+))?\. (?:Replies to|It's between|Your user)[^\n]*\n[\s\S]*?--- message (\S+) ---\n([\s\S]*?)\n--- end of message \5 ---/g;
const HELD =
  /passforth: @(\S+) sent you an? (\w+) \((\d+) bytes(?:, with (\d+) files?, [^,]+)?, message (\S+)\)/g;
const OUTCOME =
  /passforth: (?:@(\S+) (opened|declined) your (\w+) \(message (\S+)\)\.|your (\w+) to @(\S+) (expired) unanswered \(message (\S+)\)\.|your (\w+) to @(\S+) was (cancelled); the connection ended \(message (\S+)\)\.)/g;
const SELF = /This session is #(\w+), one of @/;
// ADR-0022: a task's notice, the tasks waiting for this session's acknowledgement, and what became of the tasks it
// sent. A notice and the lines around it quote a task's first line, which its sender wrote: read for their own card,
// then left out of what the other patterns read (QUOTING).
const NOTICE =
  /^\[passforth\] A task from (\S+) reached this session(?:, with (\d+) files?)? \(message (\S+)\): (?:"(.*?)"|\(no first line[^)\n]*\))\. Its text stays sealed/gm;
const PENDING_HEAD =
  /^\[passforth\] Before anything else, acknowledge with the passforth ack tool/m;
const PENDING = /^- [@#]\S+: .*\(message (\S+)\)$/gm;
const QUOTING =
  /^(?:\[passforth\] A task from \S+ reached this session|- [@#]\S+: |passforth: \d+ tasks? to acknowledge: |passforth: an? \w+ from \S+ arrived: )[^\n]*$/gm;
const RECEIPT =
  /passforth: (?:([@#]\S+) (received|queued|started) your (\w+) \(message (\S+)\)(?: for later(?:, to start ([^.\n]+ UTC))?)?\.|your (\w+) \(message (\S+)\) (expired) unstarted in ([@#]\S+?)'s queue\.)/g;

export const register: Register = (on) => {
  on("session.start", async ($, e, next) => {
    await $.command.register({
      name: "passforth-color",
      description:
        "Give a Passforth person or session a colour: @handle, @handle#id or #id, then a colour or reset",
    });
    await $.command.register({
      name: "passforth-online",
      description: "Show or hide who's online on Passforth, above the prompt",
    });
    const colors = await $.store.get("colors");
    if (isColors(colors)) await update($, colorsRef, () => colors);
    const shown = await $.store.get("isBandShown");
    if (typeof shown === "boolean") await update($, shownRef, () => shown);
    void refreshPeers($).catch(quiet);
    $.clock.every(PEERS_EVERY_MS, () => void refreshPeers($).catch(quiet));
    return next(e);
  });

  on("session.append", async ($, e, next) => {
    const result = await next(e);
    // The engine names its rows by kind (hook_additional_context, queued_command); a plugin's own names hold a dot
    // (passforth.banner), and only those are skipped.
    if (DOORS.has(e.door) && !e.message.name?.includes(".")) {
      const text = textOf(e.message.content);
      // After the row is kept, so a banner comes after what it announces.
      if (text.includes("passforth"))
        void announce($, text, e.door).catch(quiet);
    }
    return result;
  }).catch((_, e, next) => next(e));

  on("tool.call", async ($, e, next) => {
    const ran = await next(e);
    if (ACKS.test(String(e.tool)) && ran.deny === undefined && !ran.isError) {
      const acked = field(e, "message");
      await update($, pendingRef, (ids) => ids.filter((id) => id !== acked));
      showPending($, (await read($, pendingRef)).length);
    }
    const sent = SENDS.exec(String(e.tool));
    if (sent && ran.deny === undefined && ran.isError !== true) {
      const to = field(e, "to");
      const at = field(e, "at");
      const banner: PassforthBanner = {
        id: `sent:${await $.clock.now()}`,
        kind: at ? "scheduled" : "sent",
        peer: to || "the sender",
        keys: keysOf(to),
        project: "",
        team: "",
        about: sent[1] === "reply" ? "reply" : field(e, "kind"),
        hint: at
          ? `For ${at}: ${firstLine(field(e, "text"))}`
          : firstLine(field(e, "text")),
        files: [],
      };
      void post($, banner).catch(quiet);
    }
    return ran;
  }).catch((_, e, next) => next(e));

  on(
    "ui.render",
    { plugin: "passforth", component: "banner" },
    async ($, e, next) => {
      const banner = e.props.data;
      if (!isBanner(banner)) return next(e);
      const color = colorOf(banner.keys, await read($, colorsRef));
      const meta = metaOf(banner);
      const files = banner.files.length;
      const { Box, Text } = $.ui.resolve(e);
      return (
        <Box
          flexDirection="column"
          borderStyle="round"
          borderColor={color}
          paddingX={1}
        >
          <Box flexDirection="row" columnGap={1}>
            <Text bold color={color}>
              {LABEL[banner.kind] ?? banner.kind.toUpperCase()}
            </Text>
            <Text dimColor>{prepositionOf(banner.kind)}</Text>
            <Text bold>{banner.peer}</Text>
            {meta !== "" && (
              <Text dimColor wrap="truncate-end">
                {meta}
              </Text>
            )}
          </Box>
          {banner.hint !== "" && <Text wrap="truncate-end">{banner.hint}</Text>}
          {files > 0 && (
            <Text dimColor wrap="truncate-end">
              {`${files} file${files === 1 ? "" : "s"}: ${banner.files.join(", ")}`}
            </Text>
          )}
        </Box>
      );
    },
  );

  on("ui.render", { component: "AbovePrompt" }, async ($, e, next) => {
    const peers = await read($, peersRef);
    if (e.props.hasSurvey || peers === null || !(await read($, shownRef)))
      return next(e);
    const online = peers.filter((peer) => peer.isOnline);
    if (!online.length) return next(e);
    const colors = await read($, colorsRef);
    const self = await read($, selfRef);
    const away = peers.length - online.length;
    const { Box, Text } = $.ui.resolve(e);
    return (
      <Box
        flexDirection="row"
        flexWrap="wrap"
        alignItems="center"
        columnGap={1}
      >
        <Text dimColor>Passforth</Text>
        {online.map((peer) => {
          const color = colorOf(peer.keys, colors);
          return (
            <Box
              key={peer.key}
              borderStyle="round"
              borderColor={color}
              paddingX={1}
            >
              <Text color={color} bold>
                {peer.label}
              </Text>
              <Text dimColor>
                {peer.key === self
                  ? " this one"
                  : peer.presence === "waiting"
                    ? " idle"
                    : " on"}
              </Text>
            </Box>
          );
        })}
        {away > 0 && <Text dimColor>{`${away} offline`}</Text>}
      </Box>
    );
  });

  on("command.run", { command: "passforth-color" }, async ($, e) => {
    const [who = "", value = ""] = e.args.trim().split(/\s+/);
    const colors = await read($, colorsRef);
    if (!who) return { text: listing(colors) };
    if (!WHO.test(who)) return { text: USAGE };
    const color =
      value === "reset"
        ? ""
        : (NAMED[value.toLowerCase()] ?? (HEX.test(value) ? value : undefined));
    if (color === undefined)
      return { text: `passforth: "${value}" isn't a colour. ${USAGE}` };
    const chosen = { ...colors };
    if (color) chosen[who] = color;
    else delete chosen[who];
    await update($, colorsRef, () => chosen);
    await $.store.set("colors", chosen);
    return {
      text: color
        ? `passforth: ${who} shows in ${value} now.`
        : `passforth: ${who} has its own colour again.`,
    };
  });

  on("command.run", { command: "passforth-online" }, async ($) => {
    const shown = !(await read($, shownRef));
    await update($, shownRef, () => shown);
    await $.store.set("isBandShown", shown);
    if (shown) void refreshPeers($).catch(quiet);
    return {
      text: shown
        ? "passforth: who's online shows above the prompt."
        : "passforth: who's online is hidden; /passforth-online shows it again.",
    };
  });
};

async function announce(
  $: EngineInterface,
  text: string,
  door: string,
): Promise<void> {
  // Passforth's own lines only: a message's text, which its sender wrote, can quote them.
  const self = SELF.exec(text.replace(FRAME, ""))?.[1];
  if (self) await update($, selfRef, () => `#${self}`);
  // ADR-0022: every hook answer lists what waits for this session's acknowledgement, so one without the list says
  // nothing waits; the status stays pinned until then.
  const rest = text.replace(FRAME, "");
  const waiting = PENDING_HEAD.test(rest);
  if (waiting || door === "hook-context") {
    const ids = waiting
      ? Array.from(rest.matchAll(PENDING), (match) => match[1] ?? "")
      : [];
    await update($, pendingRef, () => ids);
    showPending($, ids.length);
  }
  const found = bannersOf(text);
  if (!found.length) return;
  // The same message can ride two rows (a hook's output and its context), or one row twice: one banner each.
  let fresh: PassforthBanner[] = [];
  await update($, seenRef, (seen) => {
    fresh = found.filter(
      (banner, index) =>
        !seen.includes(banner.id) &&
        found.findIndex((one) => one.id === banner.id) === index,
    );
    return [...seen, ...fresh.map((banner) => banner.id)].slice(-SEEN_LIMIT);
  });
  for (const banner of fresh) await post($, banner);
  const first = fresh[0];
  if (first)
    $.ui.toast(
      fresh.length === 1
        ? `Passforth: ${LABEL[first.kind] ?? first.kind} ${prepositionOf(first.kind)} ${first.peer}`
        : `Passforth: ${fresh.length} new`,
    );
  void refreshPeers($).catch(quiet);
}

function showPending($: EngineInterface, count: number): void {
  $.ui.status(
    count
      ? `Passforth: ${count} task${count === 1 ? "" : "s"} to acknowledge`
      : undefined,
  );
}

async function post(
  $: EngineInterface,
  banner: PassforthBanner,
): Promise<void> {
  const line = `${LABEL[banner.kind] ?? banner.kind} ${prepositionOf(banner.kind)} ${banner.peer}`;
  await $.session.append({
    message: {
      type: "system",
      name: "passforth.banner",
      content: [
        {
          type: "text",
          text: `passforth: ${line}${banner.hint ? `: ${banner.hint}` : ""}`,
        },
      ],
      data: banner,
    },
  });
}

async function refreshPeers($: EngineInterface): Promise<void> {
  for (const server of SERVERS) {
    try {
      const result = await $.mcp.call(server, "who");
      if (result.isError) continue;
      const text = result.content
        .map((block) => (block.type === "text" ? block.text : ""))
        .join("\n");
      await update($, peersRef, () => peersOf(text));
      return;
    } catch {
      // No server by this name, or Passforth out of reach: try the next name, and keep the last list.
    }
  }
}

export function bannersOf(text: string): PassforthBanner[] {
  const found: PassforthBanner[] = [];
  for (const [
    ,
    kind = "",
    who = "",
    aboutKind = "",
    aboutId = "",
    id = "",
    body = "",
  ] of text.matchAll(FRAME)) {
    const [words = ""] = body.split(/\n--- (?:refs|files) ---\n/);
    const files =
      /\n--- files ---\n([\s\S]*)$/
        .exec(body)?.[1]
        ?.split("\n")
        .filter(Boolean) ?? [];
    found.push({
      id,
      kind,
      ...senderOf(who),
      about: aboutKind ? `your ${aboutKind} ${aboutId}` : "",
      hint: firstLine(words),
      files,
    });
  }
  const rest = text.replace(FRAME, "");
  for (const [, who = "", count = "", id = "", subject = ""] of rest.matchAll(
    NOTICE,
  )) {
    found.push({
      id: `notice:${id}`,
      kind: "notice",
      peer: who,
      keys: keysOf(who),
      project: "",
      team: "",
      about: count ? `${count} file${count === "1" ? "" : "s"}` : "",
      hint: subject
        ? firstLine(subject)
        : "Its first line is sealed by an older client.",
      files: [],
    });
  }
  // Passforth's own lines only: a message's text, which its sender wrote, can quote them.
  const notices = rest.replace(QUOTING, "");
  for (const [
    ,
    to = "",
    state = "",
    kind = "",
    id = "",
    startAt = "",
    lapsedKind = "",
    lapsedId = "",
    lapsed = "",
    lapsedIn = "",
  ] of notices.matchAll(RECEIPT)) {
    const step = state || lapsed;
    const what = kind || lapsedKind;
    found.push({
      id: `${step}:${id || lapsedId}`,
      kind: step,
      peer: to || lapsedIn,
      keys: keysOf(to || lapsedIn),
      project: "",
      team: "",
      about: what,
      hint:
        step === "received"
          ? `Your ${what} reached it.`
          : step === "queued"
            ? `Your ${what}, for later${startAt ? `: from ${startAt}` : ""}.`
            : step === "started"
              ? `Your ${what}.`
              : `Your ${what} expired in their queue, unstarted.`,
      files: [],
    });
  }
  for (const [
    ,
    handle = "",
    kind = "",
    bytes = "",
    count = "",
    id = "",
  ] of notices.matchAll(HELD)) {
    found.push({
      id: `held:${id}`,
      kind: "held",
      peer: `@${handle}`,
      keys: [`@${handle}`],
      project: "",
      team: "",
      about: kind,
      hint: `A ${kind} of ${bytes} bytes${count ? ` with ${count} files` : ""}: ask Claude to open it, and you see it first.`,
      files: [],
    });
  }
  for (const match of notices.matchAll(OUTCOME)) {
    const [
      ,
      by = "",
      byState = "",
      byKind = "",
      byId = "",
      toKind = "",
      to = "",
      expired = "",
      toId = "",
      gone = "",
      goneTo = "",
      cancelled = "",
      goneId = "",
    ] = match;
    const state = byState || expired || cancelled;
    const handle = by || to || goneTo;
    const kind = byKind || toKind || gone;
    found.push({
      id: `${state}:${byId || toId || goneId}`,
      kind: state,
      peer: `@${handle}`,
      keys: [`@${handle}`],
      project: "",
      team: "",
      about: kind,
      hint:
        state === "expired"
          ? `Your ${kind} went unanswered.`
          : state === "cancelled"
            ? `Your ${kind}: the connection ended.`
            : `Your ${kind}.`,
      files: [],
    });
  }
  return found;
}

function senderOf(
  who: string,
): Pick<PassforthBanner, "peer" | "keys" | "project" | "team"> {
  const own = /^your own session #(\w+), project (.+)$/.exec(who);
  if (own)
    return {
      peer: `#${own[1]}`,
      keys: [`#${own[1]}`],
      project: own[2] ?? "",
      team: "",
    };
  const team =
    /^@(\S+) of your team (.+) \(session #(\w+), project (.+)\)$/.exec(who);
  if (team)
    return {
      peer: `@${team[1]}#${team[3]}`,
      keys: [`@${team[1]}#${team[3]}`, `@${team[1]}`],
      project: team[4] ?? "",
      team: team[2] ?? "",
    };
  const friend = /^your friend @(\S+) \(session #(\w+), project (.+)\)$/.exec(
    who,
  );
  if (friend)
    return {
      peer: `@${friend[1]}#${friend[2]}`,
      keys: [`@${friend[1]}#${friend[2]}`, `@${friend[1]}`],
      project: friend[3] ?? "",
      team: "",
    };
  // A session that has since ended: only the person is known.
  const handle = /@(\S+)/.exec(who)?.[1];
  return handle
    ? { peer: `@${handle}`, keys: [`@${handle}`], project: "", team: "" }
    : { peer: "one of your sessions", keys: ["#"], project: "", team: "" };
}

export function peersOf(text: string): PassforthPeer[] {
  const peers: PassforthPeer[] = [];
  let handle = "";
  for (const line of text.split("\n")) {
    if (line.startsWith("You, @")) {
      handle = "";
      continue;
    }
    const person = /^\s+@([\w.-]+)(?: \(team\))?(:.*)?$/.exec(line);
    if (person) {
      handle = person[1] ?? "";
      if (person[2])
        peers.push({
          key: `@${handle}`,
          label: `@${handle}`,
          keys: [`@${handle}`],
          presence: "away",
          isOnline: false,
        });
      continue;
    }
    const session = /^\s+#(\w+)\s+.+ · ([^·]+)$/.exec(line);
    if (!session) continue;
    const label = handle ? `@${handle}#${session[1]}` : `#${session[1]}`;
    const presence = (session[2] ?? "").trim();
    peers.push({
      key: label,
      label,
      keys: handle ? [label, `@${handle}`] : [label],
      presence,
      isOnline: presence === "waiting" || presence === "online",
    });
  }
  return peers;
}

function keysOf(to: string): string[] {
  const person = /^(@[\w.-]+)#\w+$/.exec(to)?.[1];
  return person ? [to, person] : [to];
}

function colorOf(
  keys: readonly string[],
  colors: Record<string, string>,
): string {
  for (const key of keys) {
    const chosen = colors[key];
    if (chosen) return chosen;
  }
  // A person's sessions share their colour; each of your own sessions has one of its own.
  const key = keys[keys.length - 1] ?? "";
  let hash = 0;
  for (const char of key) hash = (hash * 31 + (char.codePointAt(0) ?? 0)) >>> 0;
  return PALETTE[hash % PALETTE.length] ?? "#38bdf8";
}

// Passforth stays quiet when it can't draw: Claude Code is never held up by it.
function quiet(): void {}

function prepositionOf(kind: string): string {
  return BY.has(kind) ? "by" : TO.has(kind) ? "to" : "from";
}

function metaOf(banner: PassforthBanner): string {
  const parts = [banner.project, banner.team ? `team ${banner.team}` : ""];
  if (banner.kind === "reply" && banner.about)
    parts.push(`answering ${banner.about}`);
  else if (["sent", "scheduled", "held", "notice"].includes(banner.kind))
    parts.push(banner.about);
  return parts.filter(Boolean).join(" · ");
}

function listing(colors: Record<string, string>): string {
  const chosen = Object.entries(colors).map(
    ([who, color]) => `${who} ${color}`,
  );
  return chosen.length
    ? `passforth colours: ${chosen.join(", ")}. ${USAGE}`
    : `passforth: no colours chosen; each person and session has its own. ${USAGE}`;
}

function firstLine(text: string): string {
  const line = text.split("\n").find((one) => one.trim() !== "") ?? "";
  // By code point, so a cut never splits a character such as an emoji.
  return Array.from(line.replace(/\s+/g, " ").trim())
    .slice(0, HINT_LENGTH)
    .join("");
}

function textOf(content: unknown): string {
  if (typeof content === "string") return content;
  if (!Array.isArray(content)) return "";
  return content
    .map((block) =>
      isRecord(block) && typeof block.text === "string" ? block.text : "",
    )
    .join("\n");
}

function field(input: object, name: string): string {
  const value: unknown = Reflect.get(input, name);
  return typeof value === "string" ? value : "";
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function isColors(value: unknown): value is Record<string, string> {
  return (
    isRecord(value) &&
    Object.values(value).every((color) => typeof color === "string")
  );
}

function isBanner(value: unknown): value is PassforthBanner {
  if (!isRecord(value)) return false;
  const strings = ["id", "kind", "peer", "project", "team", "about", "hint"];
  const lists = ["keys", "files"];
  return (
    strings.every((name) => typeof value[name] === "string") &&
    lists.every((name) => {
      const list = value[name];
      return (
        Array.isArray(list) && list.every((item) => typeof item === "string")
      );
    })
  );
}
