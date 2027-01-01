# Feijoa Compatibility Policy (`.fj` Syntax, CLI & JSON Output)

This document defines the stability and evolution rules for Feijoa's author-facing `.fj` language, command-line interface, machine-readable JSON schemas, and LSP protocol surface.

---

## 1. Versioning & Scope

Feijoa is currently pre-1.0 (`F1`–`F6b`). The compatibility contract below distinguishes **frozen interchange surfaces** (which external tools and archived proof artifacts rely on) from **additive ergonomic surfaces** (which may grow backwards-compatibly).

- **Non-breaking (minor/patch) changes:** additive `.fj` syntax (contextual keywords or new declarations), new optional CLI flags with safe defaults, new additive JSON object fields, new diagnostic `code` strings, and performance improvements that preserve verdicts.
- **Breaking changes:** removing or changing the meaning of a CLI flag or exit code, removing or renaming a documented JSON field, or changing a JSON field's type. Breaking changes require an explicit decision in [`docs/decisions.md`](../decisions.md) or [`docs/decisions/`](../decisions/README.md) and (for versioned artifacts) a schema-version bump.

---

## 2. The Surface Language and the Core Language

### 2.1 The Core Language

The core language ([`language.md`](language.md)) is the fully explicit form that the kernel checks. Feijoa prints it (`--emit-core`, `--emit-core-dir`) for a reader and does not read it back. Nobody else targets it, so its syntax may change without notice ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)).

### 2.2 The Surface Language

The surface language ([`surface-grammar.md`](surface-grammar.md), [`elaborator.md`](elaborator.md)) is a superset of the core language's syntax (modulo reserved keywords such as `let`, `in`, `match`, `with`, `return`, `by`, `structure`, `extends`, `where`, `section`, `universe`, `variable`, `include`, `instance`, `end`).

- Prefer **contextual keywords** (e.g., `Path`, `qualified`, `as`, `hiding`) for new clauses so existing identifiers remain valid.
- Every file accepted by batch `feijoa check` produces an equivalent verified core signature validated by `Validate/`, with identical verdicts across `feijoa check`, `feijoa lsp`, `tools/feijoa-lsp-ctl.py`, and `tools/feijoa-mcp.py`.

---

## 3. CLI Subcommands, Flags & Exit Codes

### 3.1 Subcommands

| Subcommand | Purpose |
| --- | --- |
| `feijoa check [OPTIONS] <file.fj>` | Parse, elaborate, validate and kernel-verify `<file.fj>` and its transitive imports. |
| `feijoa check (--core FILE)... <file.fj>` | The same check, with the core of every module read from a [core file](object-files.md) instead of elaborated. Not stable yet. |
| `feijoa elaborate [OPTIONS] <file.fj>` | Write the [object files](object-files.md) of one module. It checks nothing. `--statements` skips the proofs and writes only the interface file. `--same-interface FILE` fails if the interface with the proofs differs from that file. Not stable yet. |
| `feijoa check-module --core FILE [OPTIONS] <file.fj>` | Check one module over the [checked interfaces](object-files.md) of its imports, and write its own and a check record. It does not check the imports, so a pass does not make the source *checked*. Not stable yet. |
| `feijoa join (--module CHECKED RECORD)... <Module.Name>` | Test that the [separate checks](object-files.md) of a module and of everything that it imports fit together, and report the declarations with their axioms. It checks no proof. Not stable yet. |
| `feijoa extract [OPTIONS] --entry <Mod.name> <file.fj>` | Kernel-verify and extract `<Mod.name>` to standalone Lean 4 / native C (or `--verify` `rfl` certificate). With `--run <json-args\|->`, evaluate the extracted entry in process instead and print its result (§4.10, issue #216), and with `--steps` the number of its steps. With `--steps-module <Mod>`, write a Feijoa module whose function returns the steps, and with `--counted-by <Mod.name>`, check that a function of the project does (§4.11). |
| `feijoa resolve [OPTIONS]` | Resolve one module (`--module <Mod>`) or query default roots (`--defaults`) through the exact resolver used by `check`/`extract`/`lsp`. |
| `feijoa lsp [OPTIONS]` | Run the persistent stdio JSON-RPC 2.0 / LSP 3.17 server. |

### 3.2 Exit Codes

Exit codes are part of the stable CLI contract. `feijoa check` computes its status from a typed `CheckOutcome` whose codes are pinned theorems (issue #204, [testing.md §2](../testing.md#2-cli-exit-codes--output-channels)):

| Exit code | Meaning |
| --- | --- |
| `0` | Command succeeded (`check` verified all modules with no open goals; `extract` wrote output; `resolve` found a unique offer or printed defaults; `lsp` shut down cleanly after `shutdown` + `exit`). |
| `1` | Domain failure: lex/parse error, import resolution error (`MISSING_MODULE`, `AMBIGUOUS_MODULE`, `MODULE_NAME_MISMATCH`, `IMPORT_CYCLE`, `UNKNOWN_IMPORT_NAME`), object files that are missing, out of date or given twice (`MISSING_CORE_FILE`, `MISSING_INTERFACE`, `STALE_CORE_FILE`, `STALE_CHECKED_INTERFACE`, `DUPLICATE_OBJECT_FILE`), an interface that changes once the proofs are elaborated (`INTERFACE_MISMATCH`), separate checks with different `--fuel` (`FUEL_MISMATCH`), elaboration/validation error, open holes/goals (`UNSOLVED_HOLE`), kernel type error, extraction rejection, `extract --run` arguments that do not decode as the entry's inputs (`INVALID_RUN_INPUT`), or `lsp` `exit` without prior `shutdown`. |
| `2` | CLI usage error (unknown flag, missing argument, conflicting flag combination), host I/O error (`IO_ERROR`), an object file that is damaged, of another kind or of another format version (`BAD_OBJECT_FILE`), an object file that would not read back the same (`OBJECT_FILE_DEFECT`), or a module that `--emit-core`/`--emit-core-dir` cannot print faithfully (`EMIT_CORE_FAILED`, #150). |
| `3` | Resource bound exceeded: kernel/elaborator/extraction fuel exhaustion (`OUT_OF_FUEL`), import-loader exhaustion (`IMPORT_LIMIT_EXCEEDED` from `--max-imports`), a recursion that a raised `--fuel` let go deeper than the stack holds (`STACK_LIMIT`), wall-clock expiry (`TIMEOUT` from `--timeout-ms`), or an extraction that gave up after 1,000 failed attempts that it could not remember, on terms that were too large or had already failed inside their own attempt (`EXTRACT_GAVE_UP`). |

---

## 4. Machine-Readable JSON Schemas

All CLI JSON outputs are single-line RFC 8259 UTF-8 JSON objects (stdout on success/goals; stderr for diagnostics, errors and warnings alike (§4.4), except `feijoa resolve --json` missing-module status on stdout).

### 4.1 Additive Evolution Rule

Consumers **must ignore unrecognized object keys**. Feijoa may add new top-level or nested keys to existing JSON objects in non-breaking revisions (for example, `"sources"` added to `check --json` in Phase 11.5). Existing keys keep their names and value types. The wording of a `message`, and how a type is written in `type` and `target`, may change, so do not compare these texts.

### 4.2 `feijoa check --json` (exit `0`)

```json
{
  "status": "ok",
  "modules": ["Foundations.Prelude", "Surface.Identity"],
  "sources": {
    "Foundations.Prelude": "/abs/path/to/lib/Foundations/Prelude.fj",
    "Surface.Identity": "/abs/path/to/examples/surface/Identity.fj"
  },
  "declarations": [
    { "name": "Surface.Identity.certIdAdd", "kind": "def", "declId": 42, "assumptions": [] }
  ]
}
```

- `modules`: checked module names in topological order (imports before importers).
- `sources`: object mapping each checked module name in `modules` to the canonical filesystem path (`realPath`) from which its source was loaded (`{}` only when rendered purely in-memory without filesystem provenance).
- `declarations`: all checked declarations in topological order with `name`, `kind` (`"def" | "opaque" | "theorem" | "axiom"`), `declId` (integer), and `assumptions` (transitive `axiom` dependencies; `[]` means axiom-free).

`feijoa join --json` prints an object with the same `status`, `modules` and `declarations`, but without `sources` and without the `declId` of a declaration. Like the command, it is not stable yet.

### 4.3 `feijoa check --goals --json` (exit `1` when goals remain, exit `0` with §4.2 when none remain and the file checks)

```json
{
  "status": "goals",
  "code": "UNSOLVED_HOLE",
  "goals": [
    {
      "module": "Mod",
      "declaration": "Mod.thm",
      "span": { "line": 10, "col": 1 },
      "hole": "h",
      "dims": ["i"],
      "faces": ["i = 0"],
      "locals": [{ "name": "x", "type": "Nat" }],
      "target": "x = x"
    }
  ]
}
```

### 4.4 Diagnostics (`--json` on stderr)

```json
{
  "status": "error",
  "severity": "error",
  "stage": "kernel",
  "code": "TYPE_MISMATCH",
  "module": "Mod",
  "span": { "line": 12, "col": 1 },
  "declaration": "Mod.bad",
  "message": "..."
}
```

- `status` is `"error"` on every diagnostic object, warnings included (#107). Read `severity` to tell them apart, never `status`.
- `severity`: `"error"` or `"warning"`.
  - An error diagnostic comes with exit `1`, `2` or `3` (§3.2).
  - A warning, such as `ERASED_ASSUMPTIONS`, does not change the exit code. A run whose only diagnostics are warnings exits `0` and still writes its success object (§4.2) to stdout.
- stderr carries one diagnostic object per line. A warning can come before the error that sets the exit code.
- `stage`: `"cli" | "lex" | "parse" | "import" | "elab" | "validate" | "resolve" | "kernel" | "extract"` (`DiagStage.render` in `Feijoa/CLI/Diagnostics.lean`). There is no separate I/O stage: `IO_ERROR` has stage `"cli"`.
- `module`, `span`, and `declaration` are `null` when not applicable. Lex and parse errors carry a 1-based `span` (using the position just past the last character when tokens run out, #103) and set `module` to the failing module's declared name when its `module` header parses, or `null` when the checked root file's `module` header does not parse (#131).
- Sections, structures and import aliases have their own codes (#94):
  - `DUPLICATE_PARAM` (stage `resolve`, at the `structure`, `variable` or declaration keyword): two structure parameters or fields, two section variables, or a selected section variable and a declaration's own parameter share a name;
  - `UNCLOSED_SECTION` (`parse`, at the `section` keyword);
  - `SECTION_NAME_MISMATCH` (`parse`, at the `end`);
  - `CONFLICTING_IMPORT_ALIAS` (stage value `"import"`).

  Before, these were `DUPLICATE_DECL` with an empty `module`, or `SYNTAX_ERROR`; an unclosed section was reported at line `0`.

### 4.5 `feijoa extract --json -o <file>` (exit `0`)

```json
{
  "status": "ok",
  "entry": "Surface.NatList.certAppend",
  "output": "/tmp/Out.lean",
  "verify": false,
  "liftBool": false,
  "assumptions": [],
  "erasedInputPreconditions": false
}
```

### 4.6 `feijoa resolve --json`

- `--defaults`: `{"status":"ok","roots":[...],"fallbackDir":"..."|null}` (exit `0`).
- `--module <Mod>`:
  - Unique offer: `{"status":"offered","module":"...","path":"...","realPath":"...","readable":true|false}` (exit `0`).
  - Fallback beside file: `{"status":"non_offer_fallback",...}` (exit `0`).
  - Missing: `{"status":"missing","module":"..."}` (exit `1`).
  - Ambiguous across roots: standard error diagnostic (`code: "AMBIGUOUS_MODULE"`, exit `1`).
  - Not a module name: standard error diagnostic (`code: "USAGE_ERROR"`, exit `2`). `<Mod>` must be identifiers separated by `.`, as an `import` writes it, so `../X`, `/abs/X`, `A/B` and empty segments are refused.

### 4.7 (removed)

This section described the disk cache, which [ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md) removed. The later sections keep their numbers because other documents cite them.

### 4.8 LSP 3.17

- `feijoa lsp` conforms to LSP 3.17 framing (`Content-Length`, whose value must be ASCII decimal digits; since #207 a value such as `1_000`, which Lean's `String.toNat?` accepted, ends the session as a malformed length) and standard methods (`initialize`, `initialized`, `shutdown`, `exit`, `$/cancelRequest`, `textDocument/didOpen`, `didChange`, `didSave`, `didClose`) plus the custom requests `feijoa/goals` and `feijoa/stats`. It answers `hover`, `definition`, `completion` and `documentSymbol` with method-not-found (`-32601`), and `initialize` advertises none of them ([ADR-26](../decisions/adr-26-no-editor-features.md)).

### 4.9 `feijoa check --json --stats` (issue #125)

`--stats` adds a `"stats"` object to the §4.2 report on acceptance and to the §4.4 diagnostic on a check failure. Without `--stats` the output is unchanged. On `main` at `6ab9338`, `feijoa check --json --stats --root lib` reports

```json
"stats": { "allocations": 1241787, "loadedModules": 2, "sourceBytes": 27837 }
"stats": { "allocations": 868013, "loadedModules": 2, "sourceBytes": 25716 }
```

for `examples/surface/Identity.fj` and `examples/surface/LoopSpace.fj` respectively.

- `allocations`: the Lean runtime's small-object allocations in the checking thread while the pure check function runs (`countAllocations` in `Main.lean`). It covers parsing, elaboration, validation and the kernel, but not loading files or printing. A run of one binary on the same sources gives the same count, with or without `--timeout-ms`, whatever the host's load. A different binary or toolchain may give a different count, so compare counts only within one build. It is a coarse step count: it grows with the work done, but allocations larger than a small object are not counted, and a loop that does not allocate costs nothing.
- `loadedModules`, `sourceBytes`: the modules loaded for the check and the UTF-8 bytes of their sources.
- The counter is read beside the check and never passed to it, so it cannot change a verdict. `tests/boundaries.sh` (`[#125]`) checks that the report or diagnostic with `--stats` equals the one without it plus the `"stats"` field, and that counts repeat exactly.
- `--stats` requires `--json` and cannot be combined with `--goals` or `--emit-core-dir` (exit `2`, `USAGE_ERROR`), because a goal listing changes the work counted. Every diagnostic the check function returns carries `"stats"`, including `MISSING_MODULE`, `SYNTAX_ERROR` and `OUT_OF_FUEL`. Usage errors, I/O errors and the other errors reported while loading files, before the check runs, carry none; neither does `TIMEOUT`.
- `feijoa extract --json --stats --output <path.lean>` adds the same `"stats"` object to the extraction report on stdout and to the §4.4 diagnostic on an extraction or check failure (issue #365). Its `allocations` count the whole pure extraction function: the check, the extraction and, with `--verify`, the certificate text, whose strings are mostly larger than a small object and so add little. `--stats` needs both `--json` and `--output`, because without `--output` stdout carries the Lean source and there is no report to extend (exit `2`, `USAGE_ERROR`). `tests/extraction.sh` checks that the output with `--stats` equals the output without it plus `"stats"`, with and without `--verify`, that the extracted file is unchanged, and that the counts repeat exactly, also under `--timeout-ms`.
- Scaling ladders: `tests/boundaries.sh` (`[#125]`) runs each workload at `N`, `2N` and `4N` and fails when either doubling ratio exceeds `1.25 · 2^p`, or when the log₂ of the second ratio exceeds that of the first by more than `0.5` (a rising exponent). The cases, their `p` and the reasons for both thresholds are listed beside the test, and how to read and extend them is in [`testing.md`](../testing.md#allocation-ladders-issue-365). The bounds are empirical ceilings at the pinned `N`, not the workloads' degrees: the ratio keeps rising with `N` for #97 and #98 (at least cubic over `N ≤ 128`) and for #249 (superlinear); see the [research log](../research-log.md#2026-12-16--issue-125-item-2-allocation-counts-under---stats-and-n-vs-2n-ratios) and [the ladder measurements](../research-log/2026-12-17-allocation-ladders.md). They still catch the exponential growth each defect caused. Negative controls: D10's `blow n` must grow more than fiftyfold from `n = 8` to `16`; a planted quadratic declared linear must fail on its `2N`-to-`4N` ratio, which the earlier `N`-vs-`2N` check passed; and `blow` under a loose bound must fail for its rising exponent alone.

### 4.10 `feijoa extract --run <json-args|->` (issue #216)

`--run` checks and extracts the entry as `feijoa extract` does, then evaluates it in process and writes no Lean file. The evaluator is `IRExpr.run` (`Feijoa/Extract/CoreIR/Run.lean`), which is proved equal to `IRExpr.eval` and keeps less on the stack (#627). The pure function it calls is `CLI.runExtracted` (`Feijoa/CLI/Extract/Run.lean`); `CLI.runExtracted_ok`, pinned in `Feijoa/Audit.lean`, says a success prints `encodeJsonChars` of `evalArgs … (prog.ir.eval ()) vals`, where `vals` decodes the arguments and `prog` is the extracted program. `CLI.runExtracted_extractSurfaceFromFiles_sound` (`Feijoa/CLI/Extract/RunSound.lean`, pinned, issue #386) composes it with `CLI.extractSurfaceFromFiles_sound` on the call `Main.lean` makes: the extraction of the same files and entry returned that program, and it is related to the entry's source constant by `ExtRel`.

- The argument is the JSON argument array the native program takes (the wire format in [guide.md §7](../guide.md#7-verified-program-extraction-feijoa-extract)); `-` reads it from stdin.
- On success stdout carries exactly what the native program prints: the encoded result and a newline (exit `0`). `--json` changes only the format of diagnostics on stderr.
- Arguments that do not decode as the entry's inputs (wrong type, wrong count, trailing characters) are a domain failure: diagnostic `INVALID_RUN_INPUT`, stage `extract`, exit `1`, nothing on stdout. The native program exits `1` on the same input. A failure to read stdin, including stdin that is not UTF-8, is `IO_ERROR`, exit `2`, where the native wrapper exits `1`.
- An entry with erased input preconditions still runs, and a warning `ERASED_INPUT_PRECONDITIONS` on stderr says the result is proved only for arguments that satisfy them (exit `0`).
- Under `--allow-erased-assumptions`, an entry that rests on assumptions still runs, and a warning `ERASED_ASSUMPTIONS` on stderr names them, as the Lean file header and the `--json --output` report do; stdout is unchanged (exit `0`).
- Check, extraction, fuel and timeout failures keep the codes of `feijoa extract`. `--fuel` does not bound evaluation; `--timeout-ms` does (`TIMEOUT`, exit `3`). `--run` with `--output`, `--verify` or `--stats` is a usage error (exit `2`).
- With `--steps`, stdout carries one JSON object and a newline, `{"result":RESULT,"steps":N}`. `RESULT` is what `--run` prints without it, and `N` is the number of steps that [program-cost.md](program-cost.md#what-a-step-is) defines, for this run of the extracted program ([ADR-33](../decisions/adr-33-program-cost.md)). `CLI.runExtractedSteps_eq`, pinned in `Feijoa/Audit.lean`, says that the outcome is otherwise that of `--run`, errors included, and which number `N` is. Everything else in this section holds as well. `--steps` without `--run` is a usage error (exit `2`).
- `N` is the same in every run and on every machine for one version of Feijoa. It is not stable between versions, because the extractor improves programs. `tests/steps.py` tests the output and the growth of `N` for some programs.

### 4.11 `feijoa extract --steps-module` and `--counted-by` ([ADR-33](../decisions/adr-33-program-cost.md))

- **`--steps-module <Mod>`** prints the Feijoa module `<Mod>`, or writes it to `--output` (exit `0`). It has a function whose name is the last part of the entry's and `_steps`, which returns the steps of the extracted program and its result, and a definition for each loop. With `--output`, stdout has one line that names the function, and with `--json` too it is `{"status":"ok","entry":...,"output":...,"counter":...}`.
- **`--counted-by <Mod.name>`** checks that `<Mod.name>` is that function for the entry. The file has to import both, directly or not. On success stdout has one line, or with `--json` `{"status":"ok","entry":...,"countedBy":...}`. `CLI.countedByFromFiles_sound`, pinned in `Feijoa/Audit.lean`, says what success means: for all inputs the function equals the pair of the steps and the result that `--run --steps` prints.
- A function that is not the one that this version of Feijoa writes is refused with `NOT_COUNTED`, stage `extract`, exit `1`. The message names the first definition that differs, or the function of `Programs.Steps` that is missing or different. The check compares definitions and does not look for proofs, so it can refuse a function that returns the right numbers. A name that the project does not have is `ENTRY_NOT_FOUND`, exit `1`, and a word that is not a qualified name is `INVALID_ENTRY`, exit `2`.
- Neither goes with the other, nor with `--run`, `--verify` or `--stats`, and `--counted-by` not with `--output` (usage errors, exit `2`). Check, extraction, fuel and timeout failures keep the codes of `feijoa extract`.
- **What is not stable:** the text of the module, the names of its loops and the number of steps change when the extractor improves programs. Write the module again after an update of Feijoa. `tests/counted.py` tests both options.
