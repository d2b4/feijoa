# `V3` Interactive Tooling, Revalidated Module Cache & LSP (`Feijoa/LSP/` & `Feijoa/CLI/Cache.lean`)

> **Status (2026-11-24):** **Implemented & verified (Phase 7b `M7.1`–`M7.6` concluded).** Built over the frozen `F1`–`F5c` core calculus (dependent paths, Cartesian cofibrations & Kan `com`, Tarski universes & `Glue`, `List`, `S¹`, `Susp A`, `Trunc A`, declaration-level universe polymorphism `Lvl`, and Swan's `Id` with strict `J`) with **zero modifications to `Feijoa/Syntax/`, `Feijoa/Rules/`, `Feijoa/Kernel/`, `Feijoa/Model/`, or `Feijoa/Extract/`**.

This document specifies Feijoa's **Phase 7b (`V3`)** interactive tooling and caching architecture ([ADR-16](../decisions.md#adr-16-v3-revalidated-checked-module-cache-and-incremental-lsp-architecture)):

1. **Verified incremental prefix resumption** (`checkSModules_resume_sound` and `checkDeclPrefix_resume_sound` in `Feijoa/Frontend/Resolve.lean`) and **verified hint-assisted checking** (`checkV2CharModulesWithHints_sound` in `Feijoa/Frontend/V2/Lower.lean`), all strictly within **`[propext, Quot.sound]`** and pinned in `Feijoa/Audit.lean` (audited theorems (live count in `Feijoa/Audit.lean`)).
2. **Shared total RFC 8259 JSON codec & content-addressed revalidated disk module cache** (`Feijoa/CLI/Json.lean`, `Feijoa/CLI/Cache.lean`, `.fjc` `feijoa-cache-v1` artifacts, `feijoa check --cache-dir DIR [--strict-cache]`) that skips `V2` re-elaboration while **never** skipping `Validate.lean` or `Feijoa.Kernel.checkDecl`.
3. **Total, zero-`partial` Language Server Protocol (`LSP 3.17`) server** (`Feijoa/LSP/{Protocol,Index,Server,IO}.lean`, `Feijoa/LSP.lean`, `feijoa lsp`) delivering immutable document snapshots, in-memory verified prefix reuse (`8.70 ms` / `37.8×` speedup on `LoopSpace.fj`, `7.16 ms` / `162.6×` speedup on `Identity.fj`), last-known-good downstream preservation, live diagnostics, hover (signatures, assumptions, and cubical goals-at-cursor), go-to-definition, document symbols, completion, and the custom `feijoa/goals` and `feijoa/stats` queries.

---

## 1. Design Principles & Non-Negotiable Trust Invariants

1. **De Bruijn criterion preserved on disk (zero cache-skipping loophole in batch mode):**
   A disk `.fjc` artifact may supply an untrusted elaborated canonical `V1` `SModule` hint to bypass `V2` elaboration, **never** to bypass `Validate.lean` (`V2ModsMatch`) or `Feijoa.Kernel.checkDecl` (`SigWf`). Even if an attacker arbitrarily mutates `.fjc` files on disk, `feijoa check --cache-dir DIR` remains covered by **`checkV2CharModulesWithHints_sound`** (exact same 7 clauses as `checkV2CharModules_sound`, strictly `[propext, Quot.sound]`).
2. **Verified in-memory incremental prefix reuse (`feijoa lsp`):**
   Inside a long-lived `feijoa lsp` process, the server retains the actual in-memory Lean `CheckState` (`sig`, `syms`, `ledger`, `revDecls`, `nextId`), `V2MetaEnv`, and `List GlobalInfo` produced by prior runs of `checkModList` / `checkDeclList` in the same process. Resuming from a verified prefix (`checkSModules_resume_sound` / `checkDeclPrefix_resume_sound`) avoids re-checking unchanged imported modules (`Prelude.fj`, `UniversePoly.fj`) and unchanged leading declarations of the edited buffer—cutting tail-edit latency on 80–100-declaration files (`LoopSpace.fj`, `Identity.fj`) to interactive speeds while remaining backed by Lean soundness theorems.
3. **Total code across all mainline layers (ADR-04, Gate `[5/7]`):**
   Every module under `Feijoa/CLI/` and `Feijoa/LSP/` obeys `scripts/verify.sh` Gate `[5/7]`: zero `partial`, `unsafe`, `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `csimp`, or `opaque`. Pure JSON parsing uses explicit fuel; the stdio server loop in `Feijoa/LSP/IO.lean` uses Lean's total `IO` `repeat` loop (`forIn Lean.Loop.mk`).
4. **Strict DAG placement (Gate `[5/7]`):**
   `LSP` sits strictly above `CLI`:
   ```text
   LSP -> { Syntax, Rules, Kernel, Frontend, Extract, CLI, LSP }
   ```
   No lower layer (`Syntax`, `Rules`, `Kernel`, `Model`, `Extract`, `Frontend`, `CLI`) may import `Feijoa.LSP`. Enforced mechanically by `scripts/verify.sh` Gate `[5/7]` and negative-control self-tests in `scripts/test-verify-gates.sh`.
5. **Non-goals for Phase 7b:**
   Hosted CI workflows, release packaging binaries, repository licensing, general typeclass search, and disk-cached kernel proofs that skip re-checking remain explicitly out of scope for Phase 7b.

---

## 2. Verified Incremental Core (`Resolve.lean` & `V2/Lower.lean`)

### 2.1 Hint-Assisted Verified `V2` Checking (`Feijoa/Frontend/V2/Lower.lean`)

```lean
/-- Per-module elaboration hint map supplying optional cached canonical `V1` `SModule`s. -/
abbrev V1ModuleHints := ModName → Option SModule

def elabV2ModulesWithHints (fuel : Nat) (hints : V1ModuleHints) (mods : List V2Module) :
    Except V2ElabErr (List SModule)

def checkV2CharModulesWithHints (files : ModName → Option (List Char)) (hints : V1ModuleHints)
    (root : ModName) (fuel : Nat) : Except V2FrontErr CheckV2Report
```

- When `hints m.name = some cachedV1`, `elabV2ModulesWithHints` skips `elabV2Module` for `m` (updating `GlobalInfo` from the validated signature or falling back to `elabV2Module` on any structural mismatch) and passes the resulting `List SModule` straight through `checkV2ValidatedModules` (`checkV2ModsMatches` + verified `checkSModules`).
- **`checkV2CharModulesWithHints_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** Proves the **exact same 7 clauses** as `checkV2CharModules_sound` universally over *any* arbitrary `hints : ModName → Option SModule` — proving mathematically that **no malicious or corrupted cache hint can ever cause an invalid file or tampered statement/definition to be accepted**.

### 2.2 Verified Prefix Resumption (`Feijoa/Frontend/Resolve.lean`)

`Resolve.lean` checks declarations sequentially via `checkModDecls` / `checkModList` threading `CheckState` (`sig`, `syms`, `ledger`, `revDecls`, `nextId`) with invariant `StateInv mods st`. Exposing:

- Public `initCheckState`, `reportOfCheckState`, `checkModDeclsTrace` (`checkModDeclsTrace_end_eq`), `checkSModulesFrom`, and `checkDeclPrefixFrom`,
- **`checkSModules_resume_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** If checking a prefix `pref : List SModule` succeeds yielding `st₁`, and resuming `checkSModulesFrom pref suffix st₁ fuel` succeeds yielding `report`, then `checkSModules (pref ++ suffix) fuel = .ok report` with `SigWf report.sig`, exact 1-to-1 declaration coverage of `allSourceDecls (pref ++ suffix)`, `ElaboratesDecl`, and `AssumptionsSound`!
- **`checkDeclPrefix_resume_sound` (`[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`):** For a module `m` whose declarations split as `m.decls = prefDecls ++ tailDecls`, checking `deps` into `stDeps`, checking `prefDecls` into `stDecls`, and resuming `checkDeclPrefixFrom deps m prefDecls tailDecls stDecls fuel` yields the exact same `CheckCharReport` (`SigWf`, `ElaboratesDecl`, `AssumptionsSound`, exact `allSourceDecls` coverage) as checking `deps ++ [m]` from scratch!

---

## 3. Revalidated Disk Module Cache (`Feijoa/CLI/Cache.lean`)

### 3.1 Artifact Schema (`feijoa-cache-v1`, `.fjc` JSON)

One `.fjc` file per module stored under `<cache-dir>/<Mod.Name>.fjc` (sanitizing module segments safely to alphanumeric/`_`/`-`/`.`):

```json
{
  "schemaVersion": "feijoa-cache-v1",
  "mode": "v2",
  "moduleName": "V2.LoopSpace",
  "fuel": 1024,
  "sourceHash": "a1b2c3d4e5f60718:4821",
  "depHashes": [
    { "module": "Foundations.Prelude", "artifactHash": "9f8e7d6c5b4a3210:2104" }
  ],
  "artifactHash": "1122334455667788",
  "v1Source": "module V2.LoopSpace\nimport Foundations.Prelude\n...",
  "declarations": [
    { "name": "loopSpaceEquiv", "kind": "def", "levelParams": [], "declId": 80, "line": 212, "col": 1, "assumptions": [] }
  ]
}
```

- **Deterministic 64-bit FNV-1a fingerprint (`fnv1a64`):** Pure total Lean `UInt64` FNV-1a over UTF-8/char streams paired with exact char length (`"<hex16>:<len>"`), zero external dependencies.
- **Transitive dependency hash (`artifactHash`):** Computed over `(schemaVersion, mode, moduleName, fuel, sourceHash, depHashes)`. Modifying *any* character in an upstream imported module (whether a transparent `def` or an opaque `theorem`) changes the upstream `artifactHash`, which invalidates `depHashes` for every downstream module in the DAG.

### 3.2 CLI Flags & Behavior

```sh
feijoa check [--cache-dir DIR] [--strict-cache] [--v1-strict] [--emit-v1] [--goals] [--fuel N] [--max-imports N] [--json] [--root DIR]... <file.fj>
```

- **`--cache-dir DIR` (opt-in):**
  1. Loads the reachable module graph and computes each module's `(sourceHash, depHashes)` in topological order.
  2. For each module whose `<DIR>/<Mod>.fjc` matches `(schemaVersion, mode, moduleName, fuel, sourceHash, depHashes)` and whose `v1Source` parses cleanly via verified `parseChars`: supplies `cachedV1` as a hint to `checkV2CharModulesWithHints` (skipping `V2` elaboration while **always** running verified `checkV2ModsMatches` + `checkSModules`).
  3. On a hash/schema/dep-hash miss or malformed `.fjc` JSON: transparently falls back to normal `V2` elaboration + verification and writes refreshed `.fjc` artifacts upon success.
  4. If a hash-matching cached hint fails `Validate.lean` (`V2_STMT_MISMATCH` / `V2_BODY_MISMATCH`) or kernel checking (indicating **on-disk cache tampering**):
     - Under `--strict-cache`: fails immediately with exit `1` and structured diagnostic stage `cache`, code **`CACHE_TAMPERED`** (never silently accepting!).
     - Under default `--cache-dir`: automatically discards the tampered hint, re-elaborates and re-checks from scratch, and overwrites the corrupted `.fjc` only if the true source checks cleanly.
- `--strict-cache` without `--cache-dir` fails with exit `2` (`USAGE_ERROR`).

---

## 4. Language Server Protocol (`Feijoa/LSP/`, `feijoa lsp`)

### 4.1 CLI Entry Point

```sh
feijoa lsp [--root DIR]... [--fuel N] [--max-imports N]
```

Communicates over `stdin`/`stdout` using standard **LSP 3.17 JSON-RPC 2.0** (`Content-Length: N\r\n\r\n<body>`). All protocol diagnostics and internal errors stay strictly off `stdout` (using `stderr` only for CLI usage errors).

### 4.2 Module Decomposition (`Feijoa/CLI/Json.lean` & `Feijoa/LSP/`)

| Module | Responsibility |
| --- | --- |
| `Feijoa/CLI/Json.lean` | Shared total fuel-bounded RFC 8259 JSON AST (`JsonVal`), parser (`parseJson`), object lookup helpers, and renderer (used by both `.fjc` cache and LSP JSON-RPC) |
| `Feijoa/LSP/Protocol.lean` | `Content-Length` frame encoder/decoder, LSP 3.17 data types (`LspPos`, `LspRange`, `LspLocation`, `LspDiagnostic`, `LspDocSymbol`, `LspCompletionItem`), `file://` URI codecs, JSON-RPC 2.0 request/response/error builders |
| `Feijoa/LSP/Index.lean` | Symbol & hover index over `V2Module` + optional `CheckCharReport` + `List DisplayGoal`; identifier-at-cursor extraction; `hover` (incl. goal-at-cursor), `definition`, `documentSymbol`, `completion`, and `feijoa/goals` |
| `Feijoa/LSP/Server.lean` | Pure stateful LSP state machine (`ServerState` → `handleMessage : WorkspaceDiskMap → ServerState → JsonVal → ServerState × List JsonVal`); immutable document snapshots; in-memory verified prefix cache (`modPrefixCache`, `declPrefixCache`); last-known-good downstream snapshot preservation (`lastGood`) |
| `Feijoa/LSP/IO.lean` | Thin total stdio transport loop (`runLspServer` via `repeat do`), `file://` URI ↔ filesystem path resolution, bounded workspace `.fj` disk scanner for unopened imported modules |
| `Feijoa/LSP.lean` | Thin re-export barrel |

### 4.3 Supported LSP Methods & Capabilities

| Method | Kind | Behavior |
| --- | --- | --- |
| `initialize` | Request | Negotiates server capabilities (`textDocumentSync: Full (1)`, `hoverProvider`, `definitionProvider`, `documentSymbolProvider`, `completionProvider`, `feijoaGoalsProvider: true`) and server info (`name: "feijoa"`, `version: "0.7-F5c"`). |
| `initialized` | Notification | Transitions lifecycle to ready. |
| `shutdown` / `exit` | Request / Notif | Marks server shut down (`shutdown` returns `null`); `exit` terminates cleanly with code `0` (if shut down) or `1` (otherwise), per LSP 3.17 Base Protocol (`exit` notification). |
| `textDocument/didOpen`, `didChange`, `didSave`, `didClose` | Notification | Updates immutable document snapshot (`uri ↦ (version, text)`), runs incremental verification + goal inspection, updates `lastGood` on clean check (preserving prior `lastGood` on broken edits for downstream dependents!), and emits `textDocument/publishDiagnostics`. |
| `textDocument/hover` | Request | On a declaration name or reference: renders Markdown code block with declaration kind, level parameters, signature type, and `assumptions: [...]`. On/inside a `?h` hole or `by { ... }` tactic block with open goals: renders the live cubical goal context (`dims`, `faces`, `locals`, `|- target`). |
| `textDocument/definition` | Request | Resolves unqualified and qualified (`Mod.name`) references at cursor to the target declaration's `(uri, range)` across open buffers and workspace disk modules. |
| `textDocument/documentSymbol` | Request | Returns all declarations in the document (`def`, `theorem`, `opaque`, `axiom`) with LSP `SymbolKind` and line/col ranges. |
| `textDocument/completion` | Request | Suggests visible local declarations, imported module declarations, `V2` cubical keywords, and batch tactics inside `by { ... }`. |
| `feijoa/goals` | Custom Request | Accepts `{ textDocument: { uri }, position?: { line, character } }` and returns `{ status, goals: [{ module, declaration, span, hole, dims, faces, locals, target }] }` (all document goals, or filtered/ranked to the enclosing declaration & nearest hole when `position` is supplied). |
| `feijoa/stats` | Custom Request | Returns `{ reusedDepMods, reusedDecls, checkedDecls, totalDecls }` for the most recent incremental document analysis (used by integration tests and `scripts/bench.sh` Section 4b). |

### 4.4 Incremental Prefix Reuse & Snapshot Isolation in `Server.lean`

When a document `M` changes (`didChange`):
1. Parse `M` via `parseV2Chars` (fast, `< 2 ms`). If parsing fails, publish the exact lex/parse diagnostic immediately and keep `M`'s previous `lastGood` snapshot untouched so downstream modules importing `M` continue working against the last valid checked interface.
2. Resolve `M`'s transitive imports from open buffers (falling back to workspace disk files, or `lastGood` when an imported module currently has an incomplete edit!).
3. **Module-prefix hit:** If all imported dependencies `M₁, …, Mₖ` match the cached `(modName, artifactHash, fuel)` in `ServerState.modPrefixCache`, reuse their verified `(CheckState, V2MetaEnv, List GlobalInfo)` directly without re-elaborating or re-checking any dependency!
4. **Declaration-prefix hit (within `M`):** Compare `M.decls` against the cached `DeclCheckpoint`s checked under the same dependency prefix. Find the longest identical leading prefix `0..p-1` (comparing parsed `V2Decl` ASTs ignoring line/col shifts via `v2DeclKey`!). Reuse the verified `(CheckState, V2MetaEnv, GlobalInfo)` at declaration `p` and only elaborate, validate, and kernel-check declarations `p..end` one-by-one (preserving every verified checkpoint up to the first error/hole, backed by `checkDeclPrefix_resume_sound`)!
5. Run goal inspection (`inspectV2DeclsGoals`) when open `?h` holes or incomplete `by { ... }` blocks are present, publishing `Information`-severity diagnostics for open holes alongside exact `Error`-severity diagnostics for type/kernel errors.

### 4.5 Agent-Usable Bridges (`tools/`, Milestone `M7.6`)

Raw stdio LSP (`Content-Length` framing + interleaved `publishDiagnostics` notifications) is awkward for shell-oriented coding agents because each shell tool call exits and discards the warm in-memory `modPrefixCache`/`declPrefixCache` (`~1.2 s` cold open vs. `~7 ms` incremental tail edit). Feijoa therefore provides **zero-dependency Python 3 stdlib** agent interfaces under `tools/` wrapping a persistent `.lake/build/bin/feijoa lsp` worker:

| File | Role |
| --- | --- |
| `tools/feijoa_lsp_client.py` | Shared pure-stdlib `FeijoaLspSession` managing a persistent `feijoa lsp` child process: exact UTF-8 `Content-Length` framing, thread-safe request/response correlation, unsolicited `publishDiagnostics` capture, automatic mtime-based workspace disk sync (pushing `didOpen`/`didChange` for edited imported modules so cross-file edits stay live), 1-based ↔ 0-based coordinate conversion, and in-memory speculative `try_edit` without touching disk (auto-reconciling real disk state before checking other files). |
| `tools/feijoa-lsp-ctl.py` | Persistent Unix-domain-socket daemon CLI (`0o700` per-user runtime dir, idle auto-exit timeout, automatic stale-socket recovery) giving any shell-capable agent `< 10 ms` warm one-liners: `check`, `goals`, `hover`, `def`, `symbols`, `complete`, `try` (`--append` / `--replace` / `--stdin`), `status`, and `stop` (all supporting `--json`, 1-based line/column arguments). |
| `tools/feijoa-mcp.py` | Zero-dependency **Model Context Protocol (MCP)** stdio JSON-RPC 2.0 server (auto-detecting newline-delimited JSON and `Content-Length` framing) backed by `FeijoaLspSession`, exposing 7 typed native tools to MCP-capable agents (`feijoa_check`, `feijoa_goals`, `feijoa_hover`, `feijoa_definition`, `feijoa_symbols`, `feijoa_complete`, `feijoa_try_edit`) with clean EOF/SIGTERM child shutdown. |

**Agent coordinate convention:** Every command in `tools/feijoa-lsp-ctl.py` and every tool parameter/response in `tools/feijoa-mcp.py` uses **1-based `line` and 1-based `column`** matching `feijoa check` diagnostics and standard line-numbered file readers, converting to/from LSP 0-based coordinates internally.

---

## 5. Trust Boundary Accounting (`V3` Additions)

| Component | Verified in Lean? | Allowed Lean axioms | Remaining TCB / Unverified assumptions |
| --- | --- | --- | --- |
| Hint-assisted `V2` checking (`checkV2CharModulesWithHints_sound`) | **Yes** (exact 7 clauses) | `[propext, Quot.sound]` | Same TCB as `V2` (`parseV2Chars`); cached hints sit **100% outside** the TCB |
| Incremental prefix resumption (`checkSModules_resume_sound`, `checkDeclPrefix_resume_sound`) | **Yes** | `[propext, Quot.sound]` | Pure `CheckState` prefix composition proved equivalent to full-signature checking |
| Disk `.fjc` cache codec & FNV-1a fingerprint (`Feijoa/CLI/Cache.lean`) | **No** (untrusted hint store) | N/A | Cannot compromise soundness because batch `--cache-dir` always re-runs verified `checkV2ValidatedModules` (`V2ModsMatch` + `SigWf`) |
| LSP server & JSON-RPC transport (`Feijoa/LSP/*`) | **No** (interactive shell over verified checker) | N/A | Interactive editor responses (`hover`, `definition`, `completion`, `feijoa/goals`); batch soundness remains governed by `feijoa check` |
| Agent CLI daemon & MCP server (`tools/feijoa*.py`) | **No** (Python stdlib client shell over `feijoa lsp`) | N/A | Interactive convenience layer only; 100% outside the soundness TCB; batch checking & extraction remain governed by `feijoa check` / `feijoa extract` |

---

## 6. Mandatory Phase 7b Negative & Adversarial Test Corpus

Per [`AGENTS.md`](../../AGENTS.md) #9, Phase 7b requires executable negative & adversarial tests in `FeijoaTests/V2.lean`, `FeijoaTests/LSP.lean`, `scripts/test-verify-gates.sh`, and `tests/extraction.sh`:

1. **Adversarial cache hint tampering (Lean unit test + CLI integration test):**
   - Supplying a tampered `V1` `SModule` hint (altering a `theorem` type or transparent `def` body to a kernel-valid fake!) is **rejected** by `checkV2CharModulesWithHints` (`V2_STMT_MISMATCH` / `V2_BODY_MISMATCH`).
   - Mutating `v1Source` inside a `.fjc` file on disk while preserving matching `sourceHash`/`depHashes` is rejected with exit `1` (`CACHE_TAMPERED`) under `--strict-cache` and safely re-elaborated/healed under default `--cache-dir`.
2. **Transitive dependency invalidation:**
   - Editing an imported transparent `def` (changing its behavior) or an imported `theorem` invalidates all downstream `.fjc` artifacts and LSP `modPrefixCache` entries cleanly.
3. **Malformed & incompatible cache files:**
   - Truncated JSON, invalid UTF-8, wrong `schemaVersion`, or wrong `fuel` in `.fjc` never crash `feijoa check --cache-dir` (clean cache miss + rebuild).
4. **Incremental prefix parity & soundness:**
   - Editing declaration #1 vs. middle vs. final declaration in `Server.lean` produces identical diagnostics/goals/assumptions to a fresh clean check, and breaking a declaration preserves `lastGood` for downstream modules.
5. **LSP protocol negative controls:**
   - Malformed JSON (`-32700`), unknown request method (`-32601`), request before `initialize` (`-32002`), request after `shutdown` (`-32600`), invalid `Content-Length`, and `exit` before `shutdown` (exit code `1`) all conform to LSP 3.17 / JSON-RPC 2.0.
6. **Layer DAG negative control (`scripts/test-verify-gates.sh`):**
   - Planted `import Feijoa.LSP.Server` inside `Feijoa/CLI/` or `Feijoa/Frontend/` is rejected by Gate `[5/7]`.
7. **Agent bridge negative & lifecycle tests (`tests/extraction.sh`, `M7.6`):**
   - `feijoa-lsp-ctl.py`: cold check, warm `try --append` (`reusedDecls >= 50`), `goals`/`hover`/`def`/`symbols`/`complete`, live invalidation after editing an imported `.fj` file on disk, invalid file / bad arguments returning non-zero cleanly, and clean daemon `stop` removing the socket.
   - `feijoa-mcp.py`: full MCP JSON-RPC lifecycle (`initialize` → `tools/list` → `feijoa_check`, `feijoa_definition`, `feijoa_hover`, `feijoa_try_edit` + `feijoa_goals`, unknown tool error handling, clean EOF child exit).

## Review hardening (2026-11-26, defects `D6`–`D9`)

The full-repository review exercised the tooling boundary. Four behaviours changed; `tests/boundaries.sh` holds the regression tests.

- **`ok` means "batch `feijoa check` would accept this file".** The server publishes an open goal (`?h`, or an unfinished `by { ... }`) as an *information* diagnostic from source `feijoa/goals`, so an editor shows it without an error marker. The Python client used to compute `ok` from error diagnostics only, so `feijoa-lsp-ctl.py check` and the MCP `feijoa_check` tool reported `ok` and exited `0` on a file that batch check rejects with `UNSOLVED_HOLE`. `diags_accepted` in `tools/feijoa_lsp_client.py` now counts open goals; the human output tags such a file `goals`, and the exit status is `1`.
- **The pinned theorem is about the checker that runs.** `feijoa check --cache-dir` calls `checkV2FilesWithHintsStrict`. The audit used to pin only the non-strict sibling. `CLI.checkV2FilesWithHintsStrict_sound` and `Frontend.V2.checkV2CharModulesWithHintsStrict_sound` are now pinned and required, and Gate `[4/7]` fails if `Main.lean` calls an accepting entry point that has no pinned theorem.
- **A cache is an optimisation.** If the cache directory cannot be written, the check result is reported as usual and a `CACHE_WRITE_FAILED` warning goes to stderr (as a JSON object under `--json`). `--strict-cache` still fails on a tampered artifact.
- **A frame without a usable length ends the session.** After a missing or malformed `Content-Length` the server cannot know where the body ends. It replies once with `-32700` and exits `1`. A body that was read in full but is not valid JSON or UTF-8 still gets an error reply and the session continues, because the stream is still in step.
- **The daemon's default socket directory must be private.** `feijoa-lsp-ctl.py` creates it with mode `0700`, does not follow a symlink, refuses a directory owned by another user (exit `2`), and tightens the mode of a directory it owns. `--socket PATH` remains available for an explicit location.

The LSP server composes verified pieces (`checkModList`, `checkV2DeclMatches`, `elabV2Decl`) in `Feijoa/LSP/Server.lean` without an end-to-end theorem of its own. Batch `feijoa check` is the acceptance authority.
