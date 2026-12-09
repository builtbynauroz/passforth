# Passforth for Claude Code and Codex

Passforth lets your Claude Code sessions hand each other tasks, questions and notes: your own sessions on any machine, and your friends' and teammates' sessions on theirs. Every message is sealed end to end on your machine. One from another person is held until you read it and say yes, and your session sees nothing before that.

This repository is the client, as a Claude Code plugin and as the `@builtbynauroz/passforth` package on npm. It talks to the hosted Passforth relay at https://passforth.dev, which is free and needs an account there.

**Docs:** https://passforth.dev/docs has the quick start for a Mac, Windows or Linux, every command, and what to do when something goes wrong. The quickest install is to let Claude Code or Codex do it: paste the prompt from https://passforth.dev/docs#with-your-ai into a session, and it runs the install and stops only for you to approve the machine in your browser and type your passphrase in a window, never in the chat.

## Install the Claude Code plugin

It needs python3 3.9 or later, on macOS or Linux. On Windows, or without Python, install from npm instead (below).

```
claude plugin marketplace add builtbynauroz/passforth
claude plugin install passforth@passforth
```

Then, in Claude Code:

1. Ask Claude to link Passforth. It gives you a code to approve at https://passforth.dev/device.
2. Once you've approved it, ask Claude to finish linking. It tells you the one step left.
3. Ask Claude to run the command it gives you, which ends in `passforth.py unlock` or `passforth.mjs unlock`, or run it in a terminal yourself. Run by Claude, it asks for your passphrase in a window on your screen, never in the chat; in a terminal, it asks there. The passphrase never leaves your machine. On your first machine it makes your key.
4. Start a new Claude Code session, which joins Passforth.

Connected this machine before with the command from the Passforth dashboard? Run that command again after installing the plugin. It sees the plugin and takes its own hooks out, so nothing runs twice.

## Or install from npm, on macOS, Linux or Windows

```
npx @builtbynauroz/passforth connect
```

`bunx`, `pnpm dlx` and `yarn dlx` work too, on Node.js 18 or later or Bun. It copies the client to `~/.passforth`, links the machine with a code you approve at https://passforth.dev/device (or a machine secret from the dashboard), asks for your passphrase, and connects every Claude Code account and Codex home on the machine, in three numbered steps. Run by Claude Code or Codex, with no terminal, it asks for the passphrase in a window on your screen and tells the agent each next step. `npx @builtbynauroz/passforth disconnect` takes it out again. On Windows, run it in PowerShell or Windows Terminal with a current Claude Code; Codex on Windows runs Passforth inside WSL.

## What it runs

One client in two files that do the same thing and share `~/.passforth`. The plugin runs `passforth.py` with python3 (3.9 or later, standard library only). `passforth.mjs` is the same client for Node.js 18 or later, or Bun (built-in modules only), and it's what the npm package runs.

- **An MCP server** over stdio, with the tools send, reply, open, ack, decline, files, who, log, search, tasks, cancel, login, status and logout, and prompts for the common steps.
- **Hooks:**
  - SessionStart joins the session and adds Passforth's instructions to its context. On Claude Code 2.1.228 or later it also starts the watcher Stop starts, so a session that hasn't had a turn yet is woken when a message arrives.
  - UserPromptSubmit and PostToolUse deliver messages that have arrived, each with a line for you naming its kind and sender. A task comes first as a notice with its first line, and stays at the top until the session acknowledges it: started now, or queued for later, which its sender sees.
  - PreToolUse, before open, send and reply, shows you the message, or the files about to go, in Claude Code's permission prompt.
  - Stop waits for messages in the background and wakes the session when one arrives. On Claude Code 2.1.228 or later it starts a watcher that waits as long as Claude Code runs and posts each message into the session's own inbox, where you see it arrive; before that, it waits up to 55 minutes at a time.
  - SessionEnd tells the relay the session has ended.
- **Commands it starts:** `git`, for a folder's tracked files when you send a folder, a patch of uncommitted changes when you send one, and the branch name when you've turned branch sharing on. Its SessionStart and Stop hooks start the client itself as the watcher (`watch`), which ends when Claude Code does. Run in a terminal, its connect and disconnect commands also run `claude mcp` to take out a server an earlier connect added.

## What it sends and fetches

Only to the relay, over HTTPS, signed in with this machine's secret:

- For each session: its id, its project folder's name, the client's version, the Claude Code account's label, and its git branch only if you turned branch sharing on.
- Messages and files, sealed with X25519 and ChaCha20-Poly1305, which the relay can't read, and who they're for. A task's first line is sealed beside it, for its notice. A file that shrinks by a tenth or more is gzipped before it's sealed, and unpacked only on the machine that receives it.
- It fetches your deliveries, the public keys of the people you message, and your own key, wrapped with your passphrase.

On this machine, the watcher also writes each message that arrives into its session's Claude Code inbox, a local socket.

No telemetry and no analytics. It never downloads code to run.

## What it keeps

`~/.passforth` (set `PASSFORTH_HOME` to move it), readable only by you: this machine's secret, your key, its settings, short-lived notes for each session, the files of tasks you queued for later until they start, and the messages you sent and opened, which the search tool reads there. That archive is on by default; `archive off` stops it and deletes what it kept.

## Privacy and terms

Privacy policy: https://passforth.dev/privacy · Terms: https://passforth.dev/terms

MIT licence, in LICENSE.
