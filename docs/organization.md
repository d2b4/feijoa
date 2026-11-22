# Organizing the Effort

This document specifies how Feijoa's codebase, verification gates, proof-of-concept experiments, and human/agent development workflow are organized. It applies lessons from running Quince and Loquat at scale while stripping away machinery that belongs only to multi-system Rocq libraries.

It does not list specific milestones or PoC technical plans; see [PLAN.md](../PLAN.md), [capability-map.md](capability-map.md), and [pocs.md](pocs.md).

## Lessons applied from Quince and Loquat

| Lesson observed in Quince / Loquat | How Feijoa designs for it from day 1 |
| --- | --- |
| **Agents copy-paste unless prevented** (Loquat reached ~31% duplicated lines across copied cubical rungs before adding mechanical copy checks) | One evolving `Feijoa/` codebase instead of separate `F1`/`F2`/`F3` directory clones (ADR-14). PoCs live in isolated `Feijoa/Experiments/` directories with explicit delete-or-graduate exit rules. |
| **Written rules drift without mechanical checks** (both repos found that only checks enforced by `make verify` held across unattended sessions) | A single verification command (`scripts/verify.sh`) enforces builds, unit tests, `Feijoa/Audit.lean` (`#print axioms` + exact signatures), zero `sorry`, negative tests, and native extraction tests. |
| **Statement faithfulness is the top risk** (Quince's audits exist because kernels check proofs, not whether a statement matches intent) | `Feijoa/Audit.lean` locks the exact type signatures of every claimed headline theorem (especially `checkFiles` and `extract`), and negative tests plant statement-tampering bugs to verify they fail. |
| **History in standing docs goes stale and bloats context** (Loquat moved batch history to `git log` and kept `system-map.md` state-only) | [capability-map.md](capability-map.md) holds current state only; completed PoCs become concise records under `docs/experiments/`; `git log` is the history. |
| **Bounded experiments beat speculative rewrites** (Loquat's 6-batch experiment budget prevented unbounded detours) | Every PoC in [pocs.md](pocs.md) states its question, decision matrix, explicit omissions, and hard scope/attempt budget before any code is written. |
| **Keep process lean** (excessive process documents eat session context without improving proofs) | Every rule lives once, in the file where an actor looks for it, and is replaced by a script check whenever a script can decide it. |

## Codebase layout and dependency direction

Feijoa is organized as a strict directed acyclic graph (DAG) of Lean namespaces under `Feijoa/`. Lower layers must never import higher layers, and `Feijoa/Experiments/` must never be imported by mainline modules.

```mermaid
flowchart TD
    Syntax["Feijoa.Syntax\n(AST, dims, cofibrations, subst)"]
    Rules["Feijoa.Rules\n(declarative typing & equality)"]
    Kernel["Feijoa.Kernel\n(entailment, NbE, bidirectional checker,\nsoundness proofs)"]
    Model["Feijoa.Model\n(Lean cubical presheaf model,\nconsistency & adequacy)"]
    Frontend["Feijoa.Frontend\n(lexer, parser, resolver, elaborator,\nstatement correspondence)"]
    Extract["Feijoa.Extract\n(residualizer, CoreIR, Lean emitter,\ncodecs, agreement proofs)"]
    CLI["Feijoa.CLI / Main\n(pure checkFiles & extractFile\n+ thin IO driver)"]
    Audit["Feijoa.Audit\n(headline theorem signatures\n& #print axioms checks)"]
    Tests["FeijoaTests\n(positive & negative tests)"]

    Syntax --> Rules
    Syntax --> Kernel
    Rules --> Kernel
    Syntax --> Model
    Rules --> Model
    Syntax --> Frontend
    Rules --> Frontend
    Kernel --> Frontend
    Syntax --> Extract
    Rules --> Extract
    Kernel --> Extract
    Model -.->|"optional semantic spec\n(never imports Classical into Kernel)"| Extract
    Frontend --> CLI
    Kernel --> CLI
    Extract --> CLI
    CLI --> Audit
    Model --> Audit
    Kernel --> Audit
    Extract --> Audit
    CLI --> Tests
```

### Target directory structure

```text
feijoa/
├── AGENTS.md                  # Routing and non-negotiable rules for agent sessions
├── PLAN.md                    # Phases, critical path, milestones, risk register
├── README.md                  # Front door: vision summary, quickstart, doc index
├── lakefile.toml              # Pinned Lake targets (Feijoa, feijoa, FeijoaAudit, FeijoaTests)
├── lean-toolchain             # Pinned Lean release (leanprover/lean4:v4.36.0)
├── Main.lean                  # Thin IO wrapper over Feijoa.CLI
├── Feijoa.lean                # Library root exports
├── Feijoa/
│   ├── Syntax/                # Dimensions, cofibrations, terms, types, substitutions, laws
│   ├── Rules/                 # Declarative judgments, signatures, stability lemmas
│   ├── Kernel/                # Cofibration decider, evaluator/NbE, checker, soundness
│   ├── Model/                 # Cubical presheaf model, interpretation, consistency
│   ├── Frontend/              # Surface AST, parser, resolver, elaborator, correspondence
│   ├── Extract/               # Residualizer, CoreIR, Lean emitter, codecs, preservation
│   ├── CLI/                   # Pure checkFiles / extractFile entry points, diagnostics
│   ├── Audit.lean             # Headline theorem type pins & #print axioms verification
│   └── Experiments/           # Temporary time-boxed PoC code (never imported by Feijoa.lean)
├── FeijoaTests/               # Positive unit tests + negative soundness/tampering corpus
├── examples/                  # Checked .fj example programs & libraries (from F1 onward)
├── scripts/
│   └── verify.sh              # Single command enforcing all mechanical checks
├── tests/
│   └── extraction.sh          # End-to-end native compile & execution integration tests
└── docs/
    ├── vision.md              # Product vision, v1 boundary, commitments, owner decisions
    ├── capability-map.md      # Living state matrix of fragments, subsystems, PoCs, defects
    ├── pocs.md                # Sequenced PoC program with decision matrices & budgets
    ├── organization.md        # This file: layout, workflow, verification, decision authority
    ├── decisions.md           # Architectural decision log (ADRs)
    ├── prototype.md           # Record of the F0 Boolean path prototype
    ├── experiments/           # Concise write-ups of completed PoCs (created as PoCs finish)
    └── design/                # Technical specifications (README, rule-sheet, kernel, model, language, correctness, extraction)
```

Note: During Phase 0 (before `F1` starts), the existing `Feijoa/Cubical.lean` prototype remains untouched and green as `F0` until `F1` supersedes it.

## Workstreams and ownership

The effort splits into five technical workstreams that can advance in parallel once shared interfaces freeze:

| Workstream | Owns | Frozen interfaces it consumes / produces |
| --- | --- | --- |
| **WS1: Theory & Kernel** | `Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel` | Produces declarative judgments (`HasType`, `TyEq`, `TmEq`), checked signatures, and sound `checkDecl` |
| **WS2: Semantic Model** | `Feijoa/Model` | Consumes `Feijoa/Syntax` and `Feijoa/Rules`; produces cubical interpretation `⟦-⟧`, consistency, and adequacy theorems |
| **WS3: Front End & File Correctness** | `Feijoa/Frontend`, `Feijoa/CLI` (`checkFiles`) | Consumes `Feijoa/Rules` and `Feijoa/Kernel`; produces `.fj` parser, elaborator, diagnostics, and top-level `checkFiles` soundness theorem |
| **WS4: Extraction & Codecs** | `Feijoa/Extract`, `tests/extraction.sh` | Consumes checked signatures (and optionally `Feijoa/Model`); produces residualizer, `CoreIR`, self-certifying Lean emitter, codecs, and preservation theorems |
| **WS5: Verification & Tooling** | `Feijoa/Audit.lean`, `FeijoaTests/`, `scripts/verify.sh` | Enforces axiom budgets, exact theorem statements, negative test corpus, and doc/map hygiene |

### Avoiding merge bottlenecks across workstreams

- **Freeze syntax and rules per fragment (`F1`, `F2`, `F3`, `F4`) before fanning out.** Within a fragment, WS1 defines `Syntax` and `Rules` first. Once the fragment's `Rules` compile, WS1 (Kernel), WS2 (Model), WS3 (Front End), and WS4 (Extraction) work against the same immutable `Rules` interface.
- **Keep files focused and short.** Target under ~300 lines per Lean module, split by mathematical concern (e.g., `Syntax/Dim.lean`, `Syntax/Cof.lean`, `Syntax/Term.lean`, `Syntax/SubstLaws.lean`). Short files minimize Lean incremental rebuilds and fit cleanly into a single agent session's context.

## Development workflow (for humans and agents)

Work lands in small, reviewable batches—one coherent slice per commit, always leaving `main` green.

### Work selection order

When starting a session without a specific user task, select the first actionable item in this priority order:

1. **Broken build or failing verification gate** (`scripts/verify.sh` failure).
2. **Open soundness, statement-faithfulness, or trust-boundary defect** listed in [capability-map.md](capability-map.md).
3. **In-progress batch** (any partial work explicitly marked in the current milestone).
4. **An open PoC whose decision gates the next phase** ([pocs.md](pocs.md)).
5. **Prerequisites for the current fragment** (`Syntax` → `Rules` → `Kernel`/`Model`/`Frontend`/`Extract` → `Audit` + negative tests).
6. **Next unfinished cell in the current fragment** of [capability-map.md](capability-map.md).
7. **Cleanup and refactoring** (deleting expired experiments, consolidating duplicated lemmas, updating stale docs).

### Batch lifecycle

1. **Check prerequisites:** Confirm which fragment (`F1`–`F4`) or PoC the batch targets and read the relevant section of `docs/design/` and `docs/decisions.md`.
2. **State before proving:** Write the exact Lean data types and theorem signatures first (matching `docs/design/correctness.md` or `docs/design/extraction.md`). Verify statements against the rule sheet before investing effort in proofs.
3. **Implement and prove with total functions:** No `partial` in verified modules; no `sorry` in merged headline theorems.
4. **Add negative tests alongside positive tests:** Every new typing check, boundary check, cofibration check, or export guard gets at least one test that must be *rejected*.
5. **Audit:** Register any new headline theorem in `Feijoa/Audit.lean` and confirm its `#print axioms` output fits the axiom policy (ADR-05).
6. **Verify and update state:** Run `scripts/verify.sh` (currently `lake build && lake test && tests/extraction.sh` until `scripts/verify.sh` is created), update the affected cells in [capability-map.md](capability-map.md), and record any reversible decision in [decisions.md](decisions.md).

## Proof-of-concept (PoC) lifecycle

PoCs exist to answer high-risk architectural questions cheaply, not to grow into permanent shadow codebases.

- **Location:** `Feijoa/Experiments/<poc_name>/` (separate Lake library target or standalone `.lean` files, never imported by `Feijoa.lean` or `Main.lean`).
- **Required charter:** Every PoC starts from an entry in [pocs.md](pocs.md) stating its question, measurable criteria, decision matrix, explicit omissions, and hard budget (max lines and sessions).
- **Mandatory exit:** When a PoC finishes or hits its budget, the session writes a concise report in `docs/experiments/<poc_name>.md`, updates the gated ADR in [decisions.md](decisions.md), and either:
  - **graduates** the winning design into mainline `Feijoa/` and deletes the experiment copy; or
  - **deletes** the experiment code after recording its findings (git history retains the code if ever needed).

## Verification gates (`scripts/verify.sh`)

Once Phase 1 begins, `scripts/verify.sh` becomes the single gate for every commit and CI run:

1. **Toolchain check:** Confirm active `lean --version` matches [lean-toolchain](../lean-toolchain).
2. **Build:** `lake build` compiles all mainline targets with zero errors and no new warnings on verified modules.
3. **Unit and negative tests:** `lake test` executes `FeijoaTests`, including negative tests for invalid scopes, false path boundaries, invalid cofibration covers (`i = 0 ∨ i = 1`), type errors, statement-tampering regressions, and rejected exports.
4. **Axiom & `sorry` audit:** Build `Feijoa/Audit.lean` and check its output mechanically:
   - Every claimed theorem in [capability-map.md](capability-map.md) appears in `Feijoa/Audit.lean` with its pinned type.
   - Zero occurrences of `sorryAx` or `Lean.ofReduceBool` / `Lean.trustCompiler` in `#print axioms` output.
   - Zero occurrences of `Classical.choice` in checker/extractor theorems.
   - Zero `partial` or `unsafe` declarations inside `Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`, `Feijoa/Frontend` (verified subset), and `Feijoa/Extract` (verified subset).
5. **Native extraction integration test:** Run `tests/extraction.sh` to verify end-to-end emission, C compilation, native execution, and self-certifying Lean checking in a clean temporary directory.
6. **Hygiene:** `git diff --check` passes cleanly.

## How preferences and decisions evolve

Feijoa treats development process notes as **documented rationale and working preferences**, not permanent hard rules. Every preference states the problem it was introduced to prevent so a later session can tell whether the problem still applies—and propose an evidence-backed alternative when a better design emerges:

- **Reversible engineering choices** (internal data structures, tactics, file splitting, diagnostic formatting, PoC designs): decide locally, test with code/measurements, and record the reasoning in [decisions.md](decisions.md) and [research-log.md](research-log.md).
- **High-leverage architectural preferences** (v1 scope, checking architecture ADR-03, Lean axiom budget ADR-05, adding Mathlib ADR-12, changing foundational type formers ADR-13, or reshaping audited headline theorem signatures): proceed under explicit **working assumptions** during trials to gather empirical data, log trade-offs and alternatives clearly in [research-log.md](research-log.md), and flag major boundary shifts for owner discussion before locking them into mainline `Feijoa/`.
