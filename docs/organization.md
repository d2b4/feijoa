# Organizing the Effort

This document specifies how Feijoa's codebase, verification gates, proof-of-concept experiments, and human/agent development workflow are organized. It applies lessons from running Quince and Loquat at scale while stripping away machinery that belongs only to multi-system Rocq libraries.

It does not list specific milestones or PoC technical plans; see [PLAN.md](../PLAN.md), [capability-map.md](capability-map.md), and [pocs.md](pocs.md).

## Lessons applied from Quince and Loquat

| Lesson observed in Quince / Loquat | How Feijoa designs for it from day 1 |
| --- | --- |
| **Agents copy-paste unless prevented** (Loquat reached ~31% duplicated lines across copied cubical rungs before adding mechanical copy checks) | One evolving `Feijoa/` codebase instead of separate `F1`/`F2`/`F3` directory clones (ADR-14). PoCs live in isolated `Feijoa/Experiments/` directories with explicit delete-or-graduate exit rules. |
| **Written rules drift without mechanical checks** (both repos found that only checks enforced by `make verify` held across unattended sessions) | A single verification command (`scripts/verify.sh`) enforces builds, unit tests, `Feijoa/Audit.lean` (`#print axioms` + exact signatures), zero `sorry`, negative tests, and native extraction tests. |
| **Statement faithfulness is the top risk** (Quince's audits exist because kernels check proofs, not whether a statement matches intent) | `Feijoa/Audit.lean` locks the exact type signatures of every claimed headline theorem (especially `checkSurfaceFiles` and `extract`), and negative tests plant statement-tampering bugs to verify they fail. |
| **History in standing docs goes stale and bloats context** (Loquat moved batch history to `git log` and kept `system-map.md` state-only) | [capability-map.md](capability-map.md) holds current state only; completed PoCs become concise records under `docs/experiments/`; `git log` is the history. |
| **Bounded experiments beat speculative rewrites** (Loquat's 6-batch experiment budget prevented unbounded detours) | Every PoC in [pocs.md](pocs.md) states its question, decision matrix, explicit omissions, and hard scope/attempt budget before any code is written. |
| **Keep process lean** (excessive process documents eat session context without improving proofs) | Every rule lives once, in the file where an actor looks for it, and is replaced by a script check whenever a script can decide it. |

## Codebase layout and dependency direction

Feijoa is organized as a strict directed acyclic graph (DAG) of Lean namespaces under `Feijoa/`. Lower layers must never import higher layers, and `Feijoa/Experiments/` must never be imported by mainline modules.

```mermaid
flowchart TD
    Syntax["Feijoa.Syntax\n(Dim, Cof, Term, Subst, SubstLaws)"]
    Rules["Feijoa.Rules\n(CofEntails, Judgments, Stability, Inversion)"]
    Kernel["Feijoa.Kernel\n(Cof decider, Outcome, Eval, Conv, Check, Complete)"]
    Model["Feijoa.Model\n(Step, Universe, Kan, Interp, Soundness)"]
    Frontend["Feijoa.Frontend\n(Span, Lexer, AST, Resolve)"]
    Extract["Feijoa.Extract\n(CoreIR, Reduce, Residualize, Codec, EmitLean)"]
    CLI["Feijoa.CLI / Main\n(Diagnostics, Json, Check, Extract + thin IO driver)"]
    LSP["Feijoa.LSP\n(Protocol, Goals, Server, ElabMemo, Objects, ObjectsSound, IO, BeqSound, ElabMemoSound, Sound, CheckpointElab, Complete, DeclSpan, CompleteWarm)"]
    Bridge["Feijoa.Bridge\n(End-to-End Semantic Extraction Bridge)"]
    Cost["Feijoa.Cost\n(size measure & cost proofs; FeijoaCost library)"]
    Audit["Feijoa.Audit\n(signature-pinned headline theorems\n& #print axioms checks)"]
    Tests["FeijoaTests\n(modular positive & Negative suites)"]

    Syntax --> Rules
    Rules --> Kernel
    Rules --> Model
    Kernel --> Extract
    Model -.->|one proof| Extract
    Kernel --> Frontend
    Frontend --> CLI
    Extract --> CLI
    CLI --> LSP
    CLI --> Bridge
    Model --> Bridge
    Bridge --> Audit
    Syntax --> Cost
    Frontend --> Cost
    Extract --> Cost
    Cost --> Audit
    LSP --> Tests
    Bridge --> Tests
```

Note that `Feijoa.Extract` imports `Feijoa.Kernel` for its evaluator ([ADR-30](decisions/adr-30-one-evaluator.md)). One of its proof files, `Residualize/Sound.lean`, imports `Feijoa.Model.Soundness`, because the extractor relies on `Empty` having no closed element ([ADR-35](decisions/adr-35-finite-types-as-numbers.md)). `Feijoa.Model` itself imports nothing from `Kernel`, `Frontend`, `Extract`, `CLI` or `LSP`, no other module of those five imports it directly, and the programs do not contain it. `Feijoa.Bridge` sits as a top-level leaf above `Model` and `CLI`. `Feijoa.Frontend` imports two modules of `Extract` and no other: `Runtime`, which has no imports, for the functions that read a numeral, and `Codec` for their proofs. A program reads numerals in the same way, and `Runtime` is copied into each one, so the functions cannot move to a module below both. Furthermore, executable modules along `Main.lean`'s import spine separate total runtime definitions (`*Defs`) from `Prop` soundness proofs (`*Sound`), while existing module paths re-export both as barrels for `Feijoa.lean` and `Feijoa/Audit.lean`—so `bash scripts/bazel.sh build //:feijoa-unproved`, the program for trying out a change, compiles neither `Model`, `Bridge`, `Syntax/SubstLaws`, `Rules/{Judgments,Stability,Inversion}`, nor `Kernel`/`Extract`/`Frontend`/`CLI`/`LSP` soundness proofs (Issue #149). `//:feijoa` is linked from the same modules, but only after Lean has accepted `Feijoa.Audit` and all the proofs that it states ([why](design/specification.md#what-a-bazel-build-guarantees)).

### Current directory structure

```text
feijoa/
├── AGENTS.md                  # Routing and engineering preferences for agent sessions
├── PLAN.md                    # Phases, critical path, milestones, risk register
├── README.md                  # Front door: vision summary, quickstart, doc index
├── MODULE.bazel, BUILD.bazel  # The build (bazel/README.md)
├── bazel/                     # Its Lean rules (lean/) and rules that check and extract .fj modules (feijoa.bzl)
├── lean-toolchain             # Pinned Lean release (leanprover/lean4:v4.36.0)
├── Main.lean                  # Thin IO wrapper over Feijoa.LSP.IO / Feijoa.CLI.Defs
├── Feijoa.lean                # Library root exports
├── Feijoa/
│   ├── Syntax/                # Lvl, Dim, Cof, Term, Subst, SubstLaws, LvlSubst/{Defs,Sound}, FastSubst/{Defs,Sound,Shape,Reducts,ReductsSound}, Size, Uses/{Defs}, TermEq, Room, Hash, Trim, CMap
│   ├── Rules/                 # Cof, CofDec/{Defs,Sound}, Judgments, Stability/{SigFace,DSubst,TRen,TSubst,LSubst,CMap}, Inversion/{CtxCong,KanReduct,GlueReduct,GlueAnnotations,HitReduct,QuotReduct,PushoutReduct,Presup}, Link
│   ├── Kernel/                # Cof/{Defs} (re-exports Rules.CofDec), Outcome, Eval/{Base,GlueSound,SideSound,Sound,Mono,Lit,LitBase,LitPrim,LitArith,LitWay,LitComplete,NoError,Fold,Spine,Head,HeadSound,MoreFuel,Rename,RenameLit,Shared/{Table,Eval,Meaning,TableSound,ReadSound,CollectSound,ForceSound,CallSound,ElimSound,StepSound,EvalSound,EvalMono}}, Conv/{Core,Stored,Rename,RenameLevels,RenameNeut,RenameTm,Trim,SoundTm,Sound,Mono,CodeComplete}, Question, Check/{Defs,Sound}, Complete
│   ├── Model/                 # Step, Universe/{Per,SemTy,Props}, Kan/{Base,PiSigmaPath,Glue,Universe,Equations,Trunc,Id,Quot,Pushout}, Interp/{Base,Core,F3,Trunc,Id,Quot,QuotTy,QuotRec,Pushout,PushoutRec,Main}, Soundness, HitSoundness
│   ├── Frontend/              # Core language (Span, Lexer, LexerSound, AST, Core, Resolve/{Graph,Table,Elab/{Defs,Sound,Visible},Check/{Defs,Sound},Link/{Elab,Assumptions,Module,Renumber,Interface,View,FastView,Separate,Matcher,SeparateMatcher}}) & Surface/ (AST, Lexer, Section, Struct, Parser, PrettyCore, Validate/{Levels,LvlSound,Numbered,Size,Smaller,Check,Decls}, LetShare, ElabIR/{Types,Ops,Zonk,Emit,Sound,Mono}, Infer, Unify, RingNorm, Linarith, Tactic, Elab, Lower/{Defs,Sound}; what each one does: docs/design/elaborator.md §2.1) & ObjectFile/ (Format, Core, Interface, Checked, ImportOrder, Elaborate, CheckModule, Join: stored modules, docs/design/object-files.md)
│   ├── Extract/               # Runtime, CoreIR/{Defs,Sound,Demand,DemandSound,Run,Steps,StepsSound}, Reduce/{Defs,Sound}, Residualize/{BaseDefs,Base,Fin,ExtRel,Recast,Reshape,PartOfCall,PartOfCallSound,LowerDefs,FinSound,Lower,FailedSound,Sound,EntryDefs,Entry}, Codec, EmitLean/{Defs,Sound}, RunExported, KernelRfl, Counting/{Defs,CountSound,TermDefs,TermSound,ToTermDefs,ToTermSound,CheckDefs,LibSound,CheckSound,Print}
│   ├── CLI/                   # Defs, Diagnostics, Json/{Defs,Sound}, Sha256, Import/{Defs,Sound}, Check/{Defs,Sound}, ObjectFiles, CheckModule, Join, Extract/{Defs,Sound,Run,RunSound,RunSteps,CountedDefs,Counted}
│   ├── LSP/                   # Protocol/{Defs,Sound}, Goals, Server, ElabMemo, Objects, ObjectsSound, IO (+ IO/Sound), BeqSound, ElabMemoSound, Sound, CheckpointElab, Complete, DeclSpan, CompleteWarm
│   ├── Bridge.lean            # Top-leaf end-to-end semantic extraction bridge (Model + CLI/Extract)
│   ├── Cost/                  # Size measures and size proofs (Measure, Size, ETmMeasure, Zonk, ElabLet), and bounds on the steps of our own functions (Steps, Stored, Unfolding, Matcher, MatcherSizes, MatcherStep, StructFields, Evaluator, Room, FailedTerms, ExtractSearch, Hash, StoredConv, Trim, TermOps, Levels, Contexts, ETmOps, LeftOut, Recast, CountedRun, Tables, Lists, ETmSteps, Counting{Pass,Size,Term,Fun,Check,Print}, ADR-40; `FeijoaCost` library, issues #100, #141); only Audit.lean imports them
│   └── Audit.lean             # Authoritative headline theorem signature pins & #print axioms audit
├── FeijoaTests.lean           # Thin test barrel importing all modular FeijoaTests/* suites
├── FeijoaTests/               # Modular positive (Core, SharedEval, StuckCompositions, Frontend, Extract, Kan, F3, F4, F5, F6, Link, Surface/{Base,Core,Hints,Hygiene,Features,Recent}, LSP, Sha256, QuestionHash) & Negative.lean suites, the test-only core reader (CoreText), and the audit fixtures (AuditFixtures)
├── examples/                  # Checked .fj modules: fully explicit ones (NatAdd..Circle) & surface/ (modules over lib/Foundations: NatList, Hedberg, LoopSpace, Hopf, Suspension, Truncation, UniversePoly, Identity; checked with --root lib) & review_protocol/ (a model of the review protocol, with proofs that it does not get stuck) & finite_maps/ (clients of the maps in lib/Programs) & matrices/ (the product of two matrices as a program) & services/ (two programs that answer requests, on bytes) & checkers/ (programs that test the answers of a SAT solver and of a search for shortest paths) & program_cost/ (a queue whose cost is proved)
├── lib/                       # Library (Phase 12): Foundations/ (Prelude, Equiv), ports from Quince, modules written for Feijoa such as Temporal/ and Programs/ (data structures for certified programs), Lib.fj root module, LEDGER.md, README.md; never imported by Feijoa/
├── scripts/
│   ├── verify.sh              # Every check: git diff --check, cost_list.py, then bazel test //...
│   ├── gates/                 # The gates that are scripts, one Bazel test each (axioms, source_scan, env_audit, documents, syntax, toolchain)
│   ├── bazel.sh               # Downloads and runs the Bazel that .bazelversion pins
│   ├── bazel-env.sh           # Sourced by bench.sh and test-verify-gates.sh: builds what they need and says where it is
│   ├── verify_lib.py          # Library gate implementation (verify-lib.sh is a thin shim)
│   ├── verify-lib.sh          # Library gate for lib/ (provenance, ledger review, default check, pilot numbers); self-test runs in Gate [7/7]
│   ├── test-verify-gates.sh   # Fast negative-control self-tests for Gates [1/7], [4/7], [5/7], and [7/7]
│   ├── compare-builds.py      # Corpus verdicts, emitted core and checking time under several builds, first as baseline (#281)
│   └── bench.sh               # Reproducible checking, LSP, native C, and hot-loop univalence benchmark harness
├── tools/
│   ├── EnvAudit.lean          # Compiled-environment, cost and optional kernel-replay audit (`feijoa-audit`, Issues #28 and #100)
│   ├── CountSteps.lean        # `count_steps f` defines the function that counts the calls of `f`, for the bounds in Feijoa/Cost/ (ADR-40)
│   ├── CostCoverage.lean      # Lists the recursive functions of `feijoa` that have no good bound (`cost-coverage`, ADR-45)
│   ├── FjJoin.lean            # `feijoa join` that rejects unlisted assumptions, for the Bazel build
│   ├── FjGoals.lean           # The goal pass agrees with elaboration on one module, for the Bazel build (#414)
│   ├── OldTypes.lean          # The kernel compares the statements of two builds of the library and the examples (docs/testing.md)
│   ├── UnusedIncludes.lean    # Lists the declarations of lib/ that take a hypothesis from an `include` and do not use it (#708)
│   ├── FjRewrites.lean        # Rewrites that keep the meaning must not be refused, on one module, for the Bazel build (#670)
│   ├── feijoa_lsp_client.py   # Shared zero-dependency Python 3 stdlib LSP client over `feijoa lsp`
│   ├── feijoa-lsp-ctl.py      # Persistent Unix-socket CLI daemon for warm sub-10 ms agent shell calls
│   └── feijoa-mcp.py          # Zero-dependency MCP stdio server (3 tools over `feijoa lsp`)
├── tests/
│   ├── extraction.sh          # End-to-end CLI, LSP/MCP, --verify, prelude parity, and native C tests
│   ├── boundaries.sh          # Boundary and parity tests (renaming invariance, verdict parity, roots, LSP framing)
│   ├── steps.py               # What `extract --run --steps` prints, and how the steps of extracted programs grow
│   ├── checkers.py            # The checkers of examples/checkers against others in Python, on right and damaged answers
│   ├── growth.py              # The rule for growth that steps.py and boundaries.sh share
│   ├── alpha_invariance.py    # Renaming invariance of the default pipeline
│   ├── goal_parity.py         # `check` and `check --goals` agree on the examples; negative controls for it and for tools/FjGoals.lean
│   ├── rewrites_refused.txt   # The rewrites of tools/FjRewrites.lean that are refused, with the reasons
│   └── lsp_*_precedence.py    # LSP open-document and root precedence tests
└── docs/
    ├── guide.md               # Author-facing handbook: surface syntax, cubical primitives, tactics, LSP/MCP, Foundations.Prelude & extraction
    ├── vision.md              # Product vision, v1 boundary, principles, working assumptions
    ├── research-log.md        # Open questions Q1–Q11 and the trial log up to 2026-12-17
    ├── research-log/          # One file per dated trial since 2026-12-17 (`YYYY-MM-DD-<slug>.md`)
    ├── capability-map.md      # Living state matrix of fragments, subsystems, PoCs, defects
    ├── pocs.md                # Concluded PoC program (PoCs 1–11)
    ├── plan-history.md        # Concluded phases (history, not current scope)
    ├── testing.md             # Layer-to-fast-test routing, CLI exit codes, and standalone build recipe
    ├── organization.md        # This file: layout, workflow, verification, decision evolution
    ├── decisions.md           # Status labels and ADR-01 through ADR-23 with their summary table
    ├── decisions/             # One file per ADR from ADR-24 on (`adr-NN-<slug>.md`)
    ├── prototype.md           # Record of F0, the first prototype (history)
    ├── experiments/           # Write-ups of concluded PoCs 1–11; each has a `Replay` line saying whether its code is in Git history
    └── design/                # Technical specifications; design/README.md routes to every note
```

Note: PoC 1–7 trial code under `Feijoa/Experiments/` is retained in Git history (in the tree at `50a425c`, removed by `901d640`). The spikes for PoC 8–11 were compiled outside the repository and never committed, so their reports are project reports that cannot be replayed; each report's `Replay` line says which case applies, and Gate `[7/7]` requires that line.

## Workstreams and ownership

The effort splits into five technical workstreams that can advance in parallel once shared interfaces freeze:

| Workstream | Owns | Frozen interfaces it consumes / produces |
| --- | --- | --- |
| **WS1: Theory & Kernel** | `Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel` | Produces declarative judgments (`HasType`, `TyEq`, `TmEq`), checked signatures, and sound `checkDecl` |
| **WS2: Semantic Model** | `Feijoa/Model` | Consumes `Feijoa/Syntax` and `Feijoa/Rules`; produces cubical interpretation `⟦-⟧`, consistency, and adequacy theorems |
| **WS3: Front End & File Correctness** | `Feijoa/Frontend`, `Feijoa/CLI` (`checkSurfaceFiles`) | Consumes `Feijoa/Rules` and `Feijoa/Kernel`; produces `.fj` parser, elaborator, diagnostics, and top-level `checkSurfaceFiles` soundness theorem |
| **WS4: Extraction & Codecs** | `Feijoa/Extract`, `tests/extraction.sh` | Consumes checked signatures (and optionally `Feijoa/Model`); produces residualizer, `CoreIR`, self-certifying Lean emitter, codecs, and preservation theorems |
| **WS5: Verification & Tooling** | `Feijoa/Audit.lean`, `FeijoaTests/`, `scripts/verify.sh` | Enforces axiom budgets, exact theorem statements, negative test corpus, and doc/map hygiene |

### Avoiding merge bottlenecks across workstreams

- **Freeze syntax and rules per fragment (`F1`, `F2`, `F3`, `F4`) before fanning out.** Within a fragment, WS1 defines `Syntax` and `Rules` first. Once the fragment's `Rules` compile, WS1 (Kernel), WS2 (Model), WS3 (Front End), and WS4 (Extraction) work against the same immutable `Rules` interface.
- **Split modules by mathematical concern.** Keeping syntax, rules, kernel, model, frontend, and extraction decomposed into focused modules (e.g., `Syntax/{Dim,Cof,Term,Subst,SubstLaws}.lean`) minimizes Lean incremental rebuilds; proof-heavy core files (`Model/Interp.lean`, `Extract/Residualize.lean`) should be factored further if incremental compile times grow beyond ~15–20 s.
- **Put new declarations in a new file until production code imports them (2026-12-17, #331).** A proof or a helper that no production module imports yet goes in a new leaf module, not at the end of a widely imported one. Appending to a module rebuilds everything that imports it: #317 edited 9 s of code and rebuilt 114 downstream modules for 1,747 s, and #314 edited 11 s for 1,745 s (measured in #331). When production code comes to need the declarations, it imports the new file, and that rebuild is then the cost of a production change.
- **`Feijoa/Syntax/` and `Feijoa/Rules/` are Lean `module` files (2026-12-20, #413).** A new file there starts with `module`, imports with `public import`, and puts its body in `@[expose] public section`, as [convert.py](experiments/module-files-413/convert.py) writes it. Importers then see every definition body, as before.
  - A module file can import only module files.
  - A public statement may not name a `private` definition: make the theorem `private` as well, or the definition public.
  - What it buys: an edit to comments, proofs or `private` bodies alone leaves a module importer `Replayed` rather than rebuilt. Adding a declaration, or changing a statement or a definition's body, still rebuilds every importer. So does any edit, for an importer that is an ordinary file.
  - The other layers follow bottom-up; [the entry](research-log/2026-12-20-module-files-spike.md) gives the order and the measurements.
- **Shared Markdown: add files rather than edit a shared list (2026-12-17, #331).** Parallel pull requests collided on `docs/research-log.md`, `docs/decisions.md` and `PLAN.md`; #322 needed two conflict-fix rounds. A new dated trial is a new file in [research-log/](research-log/README.md), and a new ADR is a new file in [decisions/](decisions/README.md) with no row in the summary table. A feature or bug-fix pull request does not restate its progress in `PLAN.md`, which changes only when a phase's scope, the active critical path or the risk register changes. `.gitattributes` `merge=union` is not a substitute: GitHub's server-side rebase ignores it, and a local rebase with it can silently duplicate an edited table row.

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

1. **Check prerequisites:** Confirm which fragment (`F1`–`F4`) or PoC the batch targets and read the relevant section of `docs/design/` and `docs/decisions.md`. The [guidelines for design documents](design-document-guidelines.md) say whether the batch needs a new document.
2. **State before proving:** Write the exact Lean data types and theorem signatures first (matching `docs/design/correctness.md` or `docs/design/extraction.md`). Verify statements against the rule sheet before investing effort in proofs.
3. **Implement and prove with total functions:** No `partial` in verified modules; no `sorry` in merged headline theorems.
4. **Add negative tests alongside positive tests:** Every new typing check, boundary check, cofibration check, or export guard gets at least one test that must be *rejected*.
5. **Audit:** Register any new headline theorem in `Feijoa/Audit.lean` and confirm its `#print axioms` output fits the axiom policy (ADR-05).
6. **Verify and update state:** Run `bash scripts/verify.sh`, update the affected cells in [capability-map.md](capability-map.md), and record empirical findings in a new [research-log entry](research-log/README.md) and a decision in a new [ADR file](decisions/README.md) where the [guidelines for design documents](design-document-guidelines.md#which-changes-need-one) ask for one.

## Proof-of-concept (PoC) lifecycle

PoCs exist to answer high-risk architectural questions cheaply, not to grow into permanent shadow codebases.

- **Location:** `Feijoa/Experiments/<poc_name>/` (standalone `.lean` files, never imported by `Feijoa.lean` or `Main.lean`).
- **Required charter:** Every PoC starts from an entry in [pocs.md](pocs.md) stating its question, measurable criteria, decision matrix, explicit omissions, and hard budget (max lines and sessions).
- **Mandatory exit:** When a PoC finishes or hits its budget, the session writes a concise report in `docs/experiments/<poc_name>.md`, updates the gated ADR where it lives ([decisions.md](decisions.md) or its file in [decisions/](decisions/README.md)), and either:
  - **graduates** the winning design into mainline `Feijoa/` and deletes the experiment copy; or
  - **commits** the experiment code under `Feijoa/Experiments/` at least once, records that commit in the report's `Replay` line, and only then deletes it. A spike that was never committed leaves a claim nobody can replay; the 2026-11-26 review found four such reports (PoC 8–11).
- **Citing a commit:** cite one that a fresh clone can fetch, in a `Replay` line and anywhere else.
  - Cite a commit on `main` if one holds the content. A squash merge adds one new commit to `main`, so no commit made on the branch is in `main`'s history.
  - Otherwise give the pull request number with the commit, and check that the commit is an ancestor of that pull request's head: `git fetch origin pull/<N>/head && git merge-base --is-ancestor <sha> FETCH_HEAD`. Check again after any rebase, amend or force-push, because they replace the branch's commits. The log entry of #438 cited `0a02253`, which a rebase had replaced before the merge, so nobody could fetch it.
  - Gate `[7/7]` checks only that a PoC report has a `Replay` line, not that its commit can be fetched.

## Verification gates (`scripts/verify.sh`)

[scripts/verify.sh](../scripts/verify.sh) runs every gate. It is `git diff --check`, then [`cost_list.py`](../scripts/gates/cost_list.py), then `bazel test //...`. The first two compare with other commits, so they can't be Bazel tests, and a pass of `bazel test //...` alone does not show that the list of functions without a bound got no new line. Run the script before every commit on `main`. Every other gate is one or more Bazel tests, so on one machine it runs again only when a file that it reads has changed ([how](../bazel/README.md#the-checks-as-bazel-tests)). [BUILD.bazel](../BUILD.bazel) names those files. The gates keep the numbers that they had as steps of one script:

| Gate | Bazel tests | Script |
| --- | --- | --- |
| `[1/7]` | `//:toolchain_test` | `scripts/gates/toolchain.sh` |
| `[2/7]` | `//:warnings_test` | `lean_warnings_test` in `bazel/lean/defs.bzl` |
| `[3/7]` | `//:unit_tests` | |
| `[4/7]` | `//:axioms_test` | `scripts/gates/axioms.py` |
| `[5/7]` | `//:source_scan_test`, `//:env_audit_test`, `//:proof_dependency_test`, `//:cbv_probe_test`, `//:verify_gates_test`, `//:cost_coverage_test`, `//:proof_coverage_test` | `scripts/gates/source_scan.py`, `scripts/gates/env_audit.sh` with `audit_coverage.py`, `scripts/gates/cost_coverage.sh`, `scripts/gates/coverage.py`, `lean_proof_dependency_test` in `bazel/lean/defs.bzl`, `scripts/test-verify-gates.sh` |
| `[6/7]` | `//:extraction_test`, `//:extraction_library_test`, `//:boundaries_test`, `//:boundaries_library_test`, `//:steps_test`, `//:checkers_test`, `//:counted_test`, `//:queue_counted_test` | `tests/extraction.sh`, `tests/boundaries.sh`, `tests/steps.py`, `tests/checkers.py`, `tests/counted.py`, `fj_counted_test` in `bazel/feijoa.bzl` |
| `[7/7]` | `//:documents_test`, `//:syntax_test`, `//:library_gate_self_test` | `scripts/gates/documents.py`, `scripts/gates/syntax.sh`, `scripts/verify-lib.sh` |

`bazel test //...` also runs the library gate (`//:library_gate_test`, a full check of `lib/`), checks every `.fj` module of `lib/` and `examples/` once and joins the checks, and runs the tests of the build itself. `//:unused_includes_test` compares the declarations of `lib/` that take a hypothesis from an `include` and do not use it with `scripts/gates/unused_includes.txt` (#708).

1. **Toolchain check (`[1/7]`):** Confirm that the `lean` of the build is the one named in [lean-toolchain](../lean-toolchain).
2. **Warning-free mainline build (`[2/7]`):** Bazel compiles every Lean module with every compiler warning an error. The gate checks that no compilation lacks that option.
3. **Unit and negative tests (`[3/7]`):** `//:unit_tests` executes `FeijoaTests` and `FeijoaTests.Negative`, covering scope/syntax errors, false path boundaries, `F2` cofibrations (`i = 0 ∨ i = 1` rejection) and Kan systems, statement faithfulness, fuel exhaustion, JSON codec rejections, and `LIVE_CUBICAL_OP` / axiom-export rejections.
4. **Axiom & signature audit (`[4/7]`):** Read what Lean prints when it compiles [Feijoa/Audit.lean](../Feijoa/Audit.lean), the `#print axioms` lines among it:
   - Every claimed headline theorem (`Feijoa/Audit.lean` holds the authoritative live count) appears with *both* an explicit `example : <type> :=` signature pin and a `#print axioms` check, validated against Gate `[4/7]`'s `REQUIRED_THEOREMS` inventory.
   - Zero occurrences of `sorryAx` everywhere, and no axiom outside the allowlist below. An axiom with a `_native` name component, which `native_decide` adds in Lean 4.36, is reported as native evaluation (issue #202).
   - Strictly `[propext, Quot.sound]` on all constructive core theorems; `Classical.choice` is rejected unless the theorem is on the explicit ADR-05 allowlist (the UTF-8 `String` CLI, Bridge and LSP wrappers and the JSON codec theorems listed in `CLASSICAL_BOUNDARY_ALLOWLIST`).
5. **Source hygiene, DAG scan & gate self-tests (`[5/7]`):** Scan all mainline Lean files (stripping comments and string literals, but keeping the code inside an interpolated string's `{…}`, #36) to forbid `sorry`, `admit`, `axiom`, `partial`, `unsafe`, `native_decide`, `implemented_by`, `extern`, `csimp`, `opaque`, the interpolated-string syntaxes whose string the scan cannot locate (`throwErrorAt`, `trace[…]`, `throwNamedError`, `interpolatedStr`, …), any `import Feijoa.Experiments`, and any inter-layer import edge violating the architecture DAG above (`ALLOWED_LAYER_IMPORTS`), then run [`scripts/test-verify-gates.sh`](../scripts/test-verify-gates.sh) to confirm Gates `[1/7]`, `[4/7]`, `[5/7]`, and `[7/7]` reject planted violations.
   - *Since issue #332:* the imports are read by Lean's own header parser (`lean --deps-json`), so a second import on one line and a `module` file's `public import`, `meta import` and `import all` are checked like any other import.
   - Gate `[5/7]` also checks that `feijoa-audit` loaded `Feijoa`, `Feijoa.Audit`, the main module of every program in `BUILD.bazel` except the tools, and every module under `Feijoa/Cost/`, and that their imports reach every other module under `Feijoa/` except `Feijoa/Experiments/`. So a module that nothing imports, or a new program that is not audited, fails the gate.
   - Gate `[5/7]` compares the recursive functions of `feijoa` that have no proved bound on their steps with `scripts/gates/cost_gaps.txt` and `cost_exceptions.txt`, and checks the theorems in `cost_phases.txt` ([the rule](design/checker-cost.md#the-rule)). After you prove a bound, `bash scripts/gates/cost_coverage.sh --write` takes its line out. `scripts/gates/cost_list.py` refuses a line that `cost_gaps.txt` did not have where the branch left `main`; `scripts/verify.sh` runs it. It also checks that the [map of what is proved](design/proof-coverage.md#the-map) leaves out no module and no question.
   - Gate `[5/7]` asks Bazel whether the step that links `//:feijoa` still reads `Feijoa.Audit`, and looks for a target that uses `//:feijoa-unproved` ([why](design/specification.md#what-a-bazel-build-guarantees)).
   - *Since issue #202:* `feijoa-audit` rejects any compiled declaration (`Lean.IR`) in an audited module that calls a panicking function: one with a name component that contains `!` or `panic` in any case, or starts with `outOfBounds`. `xs[i]!` compiles to a call to `Array.get!InternalBorrowed`, and `panic!`, `assert!` and `Option.get!` to a `panic` call. A Lean panic prints a message and returns `default` instead of stopping. The compiled code is checked rather than the elaborated terms because types and proofs never run. *Since #332* it is read from the `.ir` file as well, where a Lean 4.36.0 `module` file keeps its compiled bodies (its `.olean` holds only `extern` stubs); the cost audit's IR walk reads the same code. `feijoa-audit` also names an axiom with a `_native` component as native evaluation.
   - *Since issue #100:* `feijoa-audit` also runs a **cost audit** on the compiled environment, skipping proofs.
     - In the closure of the hot substitution and name roots (`FastSubst`, `nameEq`, `modNameEq`), no Feijoa constant may use `Fin.cases`, `Fin.induction`, `decide` or well-founded recursion, nor the `Init` wrappers listed with them in `forbiddenCostConsts` (such as `Fin.lastCases`, and `==` through `instBEqOfDecidableEq`). The closure is not followed into `Init` or `Std`. The compiled code they reach (`Lean.IR`, helpers such as `_redArg` included) must not build closures (`pap`). They may call through a closure (`ap`) only at the one call through a general `DSub` in `FastDSub.applyDim`. Each declaration's number of `ap` nodes is pinned in `strictIrAllow`, so a new call fails the gate, and so does a stale entry. Like the closure, the IR walk stays within Feijoa's modules: call-site specializations compiled into a Feijoa module (`List.find?._at_…`) are inspected, whereas compiled code living in `Init` or `Std` (such as `List.findRev?TR._redArg`) is not.
     - No Feijoa constant that the eight kernel entry points reach may use `WellFounded.fix` or `WellFounded.Nat.fix`; `kernelWfAllow` is empty since `tyDown0` stopped using the well-founded `cofDownAt`/`tyDownAt` (issue #327). The check follows the whole closure, because most entry points are wrappers (`inferType` forwards to `bidir`), and it includes the `_unary`/`_mutual` helpers the compiler generates. As above, it is not followed into `Init` or `Std`, so a well-founded `Init` function such as `Array.popWhile` is not seen. A new use fails the gate, and so does a stale entry.
     - Each constant reachable from `Conv`, `Whnf` and the matcher (`Numbered.check` and `Numbered.checkBody`) that uses a forbidden constant is pinned in `tools/EnvAudit.lean`, with the forbidden constants it uses (#120). A new such constant fails the gate, and so do a change in a pinned constant's forbidden uses and a stale entry, so the lists only shrink. Two kinds of change pass. A new call to an already pinned constant passes, because the closure is a set of constants, not of call sites: replacing `tsubst1Fast` with `tsubst1` on a `Whnf` path, for example, adds no constant to the list. So does a further use, inside a pinned constant, of a forbidden constant it is already pinned for, because its uses are a set.
     - *From issue #124 to #389:* the cost audit also checked counted `MonadTick` sources (ADR-22, superseded by [ADR-25](decisions/adr-25-retire-monadtick.md)); `MonadTick` is gone, and so is that check.
     - *Since issue #388:* `feijoa-audit --cbv-probe` gates call-by-value traps ([ADR-24](decisions/adr-24-cbv-trap-gate.md)): a variable bound by a recursive call, or a call through a recursive callback, whose value one path to a return uses and another ignores, the shape of #249. It reads the compiled code reached from the kernel, validator and elaborator entry points. Its findings, counted per declaration, must match `cbvProbeAllow` in `tools/EnvAudit.lean`, which pins `Linarith.polyOf` and `Rules.cofNf` and only shrinks: a finding elsewhere, a changed count and a stale pin each fail. `--cbv-all-closures`, which counts every call through a closure, reports and never fails. What the probe cannot see is listed in [its research-log entry](research-log/2026-12-19-ir-cbv-probe.md).
     - `scripts/test-verify-gates.sh` plants each violation in `FeijoaTests/AuditFixtures.lean` and checks the reason it is rejected.
     - Each command-line argument error of `feijoa-audit` carries a stable code, for example `error[RATCHET_ALLOW_NEEDS_ROOT]: …`, and the self-tests match the code rather than the wording. The errors about the build path (no module `Feijoa` on it, or no `Feijoa/Cost` in that build) keep plain `error:` messages. Each cross-flag rule has a theorem in `tools/EnvAudit.lean` saying that it fires on every configuration that meets its precondition and none of the earlier rules' (#203).
   - *Since `M10.0r`:* Gate `[4/7]` also maps every accepting entry point that `Main.lean` calls to a pinned theorem about that function (`PRODUCTION_ENTRY_THEOREMS`). *Since #138:* it finds the entry points in `Feijoa/LSP/Server.lean` by their names and maps them the same way (`LSP_ENTRY_THEOREMS`). *Since #612:* the server's loop in `IO.lean` must keep a `Session` and may not call an entry point itself ([why](design/correctness.md#axiom-audit-contract-feijoaauditlean)). Gate `[5/7]`'s scanner lexes character literals (a `'"'` literal used to hide the text after it), also bans `+native`, `ofReduceBool`, `trustCompiler`, `lcProof`, `unsafeCast`, `bv_decide` and kernel-skipping options, allows only resource options (`maxHeartbeats`, `maxRecDepth`) in `set_option`, and matches `@[implemented_by|extern|csimp …]` in raw text as a second net. Its self-tests require each planted violation to fail *for its stated reason*.
6. **CLI & native extraction integration tests (`[6/7]`):** Run [tests/extraction.sh](../tests/extraction.sh) to check all `examples/*.fj` and `examples/surface/*.fj` modules (including `--emit-core` and `--goals`), verify negative CLI diagnostics and exit codes (`1`/`2`/`3`), kernel-check `--verify` emissions (`exported_matches_ir := rfl`), compile standalone zero-import Lean files via `lean -c` and `leanc`, and execute the native binaries on unbounded JSON inputs.
   - *Since `M10.0r`:* also runs [tests/boundaries.sh](../tests/boundaries.sh): renaming invariance of the default pipeline (`tests/alpha_invariance.py`), verdict parity between batch check and the agent tools, working-directory independence, LSP frame desynchronization, socket-directory ownership and the `--timeout-ms` budget.
7. **Diff hygiene, Markdown link/anchor audit & Python syntax (`[7/7]`):** `git diff --check` passes cleanly (in `verify.sh` only, because it compares with the last commit), all repository Markdown files (`*.md`, `docs/**/*.md`) have zero dead relative links, zero out-of-repo links, and zero broken `#section-anchor` references, no document about the current state gives the number of headline theorems, and `PYTHONDONTWRITEBYTECODE=1 python3 -m py_compile tools/*.py scripts/*.py scripts/gates/*.py` succeeds. It also runs `bash -n` over the shell scripts in `scripts/`, `scripts/gates/`, `tests/` and `bazel/` (#187) and the library gate's self-test, `bash scripts/verify-lib.sh --self-test`.
   - *Since `M10.0r`:* every `docs/experiments/poc*.md` must carry a `- **Replay:**` line naming the commit that holds the spike, or saying it was not retained.

## Lean 4 & Verification Workflow Preferences (Distilled from Phases 0–5)

These working practices capture recurring Lean `4.36.0` and verification lessons learned across `F1`–`F4` and the surface front end so future contributors and phases avoid repeating solved pitfalls:

1. **Module sizing & inductive factoring:** Keep Lean modules around `~1,000–1,800` LOC (the same guideline as `AGENTS.md`; 16 of 111 mainline files exceeded it at the 2026-11-26 review, so treat it as a target for new files and for splits, not as a description of the tree) split along dependency/stability seams (e.g., stable `ElabIR.lean` separated from fast-iterated `Unify.lean`/`Tactic.lean`/`Elab.lean`, and `Feijoa/Model/{Kan,Interp}/` split by type former) so incremental rebuilds stay in the `2–6 s` range. Factor `20+`-constructor inductives into `Leaf`/`UnOp`/`BinOp` sub-enums and prefer manual 1-level outer-dispatch `beq` over `deriving BEq/DecidableEq` or simultaneous 2-arg `match x, y` (which can add `10–20 s` of tactic elaboration).
2. **Termination & fuel separation:** Never bind a partially applied recursive call (`let go := f ...`) before `match` (Lean's structural terminator rejects it); use `let rec go` or a callback-factored non-recursive step function (`stepFn (expand : T → T)`, as in `lowerTmStep`, `TacticCallbacks`, and `zonkStep`). Decrement `fuel : Nat` **only** on non-structural unfolding (whnf/beta/meta-chain expansion), never on structural AST descent, so deep terms never hit artificial depth caps and kernel `rfl`/`decide` stays fast (avoiding `@[irreducible]` `WellFounded.fix`).
3. **Constructive axiom discipline (ADR-05):** Inside verified/audited modules (`Syntax` through `Frontend/Surface` and `Extract`), avoid `String`, `String.toList`, `toString`, `Fin`/`Char` `BEq` (`==`), and arithmetic `termination_by 2 * sizeOf t`—all pull in `Classical.choice` in Lean `4.36.0`. Use explicit `List Char` patterns, `natToChars`, and `if a = b` (`DecidableEq`) instead.
4. **Fast diagnostic & test loops:** Run targeted `bash scripts/bazel.sh build //:<mod> //:FeijoaTests.<suite> //:FeijoaAudit` before invoking the full `scripts/verify.sh` gate. Keep `FeijoaTests/` `rfl`/`decide` checks on core ASTs (`< 3 s`/file) rather than parsing large `.fj` character lists in the Lean kernel, and delegate full `.fj` text/CLI/native checks to `tests/extraction.sh`. When debugging a non-obvious elaborator or compile slowdown, inspect state directly via a 2-second `bash scripts/bazel.sh run //:lean_env -- lean --stdin` script or `lean -Dprofiler=true` rather than guessing.
5. **Adversarial boundary checklist at milestone closeout:** Before closing any fragment or phase, verify four things beyond green happy-path tests: (a) every prose claim matches the exact Lean theorem statement in [Feijoa/Audit.lean](../Feijoa/Audit.lean), (b) [docs/design/rule-sheet.md](design/rule-sheet.md) matches every constructor and judgment in [Feijoa/Rules/Judgments.lean](../Feijoa/Rules/Judgments.lean), (c) external boundaries satisfy their standards (RFC 8259 JSON escaping/numbers, OS `IO.Error` handling on all file reads, exit codes `0/1/2/3`), and (d) any new elaborator/frontend feature is stress-tested early on a realistic multi-declaration nested example (such as `examples/surface/LoopSpace.fj`), not only small synthetic unit tests.

## How preferences and decisions evolve

Feijoa treats development process notes as **documented rationale and working preferences**, not permanent hard rules. Every preference states the problem it was introduced to prevent so a later session can tell whether the problem still applies—and propose an evidence-backed alternative when a better design emerges:

- **Reversible engineering choices** (internal data structures, tactics, file splitting, diagnostic formatting, PoC designs): decide locally, test with code/measurements, and record the reasoning in a [research-log entry](research-log/README.md) and in an [ADR](decisions/README.md) where the [guidelines for design documents](design-document-guidelines.md#which-changes-need-one) ask for one.
- **High-leverage design decisions** (the checking architecture, ADR-03; adding Mathlib, ADR-12; the rules and the built-in types, ADR-13; what Feijoa is for, as the [vision](vision.md) states it; an open question of the specification; a further axiom of Lean, ADR-05; relaxing an [invariant](design/specification.md#invariants)): write a [design document](design-document-guidelines.md#from-the-proposal-to-the-decision) that covers the literature and the alternatives, with trials where they help. It and the usual reviews [decide](statement-review-guidelines.md#design-decisions).
- **What the sponsor decides** is not about the design: spending, accounts, steps that cannot be undone, and how merges are approved ([who decides](governance.md)).
