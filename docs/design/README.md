# Feijoa System Architecture

Feijoa checks programs and proofs in Cartesian cubical type theory. The checker and extractor are written and verified in Lean 4. Their shared interface is the [checked signature](#central-interface-the-checked-signature), which records the core declarations and their assumptions.

The [authoring guide](../guide.md) covers everyday use. For the verification argument, start with the [dataflow](#end-to-end-dataflow) and [trust boundary](#trust-boundary-accounting). The [specification](specification.md) states what each component must guarantee.

## Design documents

### Living specifications (kept current with the code)

| Document | Responsibility |
| --- | --- |
| [Abstract specification](specification.md) | What Feijoa is for, what each component promises the others, its invariants, generated files, and its open questions, all stated apart from the code. Read it before you make a design decision |
| [Object theory rule sheet](rule-sheet.md) | Complete formal syntax, substitutions, and judgments for Fragment `F1`, plus exact staged extensions for `F2`–`F6b` |
| [Surface language grammar](surface-grammar.md) | Tokens and EBNF grammar of Feijoa's surface language (`.fj`), as `Feijoa/Frontend/Surface/{Lexer,Parser}.lean` define them |
| [Cubical kernel](kernel.md) | Lean syntax representation, cofibration entailment, fuel-bounded weak-head reduction and conversion, bidirectional checker, and soundness-first proof layers |
| [Lean cubical model](model.md) | Model of the rules as partial equivalence relations over closed-term reduction, stratified by universe level; semantic consistency and adequacy |
| [How Feijoa works, and what could go](how-it-works.md) | A short account drawn from the code, with the size, purpose and dependents of each part and the candidates for deletion |
| [Elaborator](elaborator.md) | A map of the surface front end's code, the elaborator's architecture, scoped cubical metavariables, Miller unification, `match`/recursion, HoTT `rewrite` tactics, `structure`/`section`/import controls, and the verified validator |
| [Agent tooling](agent-tooling.md) | Verified incremental prefix resumption and the total LSP 3.17 server for agents (`feijoa lsp`, `feijoa/goals`) |
| [Correctness of the prover](correctness.md) | Layered Lean theorems culminating in `checkSurfaceFiles`, `#print axioms` audit contract, negative tests, and TCB accounting |
| [Quality goals](quality-goals.md) | Each quality Feijoa tries to guarantee, such as soundness, checking speed and program speed; whether it is proved, gated, measured or only stated; and the known gaps |
| [The core language](language.md) | The grammar of the text that `--emit-core` prints, and the steps from a source file to the kernel |
| [Program extraction](extraction.md) | Translation to typed `CoreIR`, proof erasure, verified codecs, direct evaluation, Lean source emission, and the scope of `--verify` |
| [Compatibility policy](compatibility.md) | Stability rules for `.fj` syntax, CLI subcommands & exit codes, JSON schemas (incl. `sources`, `--stats`, `--run`), and LSP 3.17 |

### Designs, notes and proposals

Each of these records the reasons, measurements or alternatives for one feature or open question. Some describe work that is not finished, and none is updated for every change to the code.

| Document | Responsibility |
| --- | --- |
| [Object files](object-files.md) | Design, used by the Bazel build and with one step left: the files each step of a build writes for a module, when a step runs again, what must be proved before imports need no recheck, module boundaries, and the Bazel rules |
| [Reviewing changed statements](statement-changes.md) | What counts as a changed statement, why a check cannot judge one, and the reasons for the review rules in AGENTS.md |
| [Catching changed statements: the alternatives](statement-change-checks.md) | Draft evaluation (#484) of what to add to those rules: a report, a check, records of review, pinned statements, or theorems that test a definition |
| [Numeric literals](numerals.md) | `Tm.natLit` (`M10.0n`): rules, model steps, the kernel's verified literal evaluator, extraction to `nLit`, and decimal syntax |
| [Fast substitution & conversion dispatch](fast-subst.md) | `D17` (#2): verified zero-closure `FastSubst` (`shiftDT`, `Ctx.lookupFast`, `FastTSub`, `FastDSub`) proved equal to `Subst`, and direct mutual `convTy`/`convTm`/`convNeut` |
| [First-order approximation in unification (#12)](same-head-unification.md) | The `M10.0u` rule placed in the unification literature, the split between principled solving and a deferred guess adopted for #12, what to prove in Lean, and prototype measurements |
| [Ring and field automation](ring-automation.md) | Design note (PLAN item 3): a `ring` tactic that emits kernel-checked rewrite chains, with a spike measured on Quince's Dedekind-real identities |
| [Linear arithmetic automation](linarith.md) | Design note (PLAN item 3, #313): a `linarith` tactic priced by a certificate-search spike over the 138 goals Quince's Dedekind reals pass to `linarith` |
| [Restricted instance arguments](instance-args.md) | Design note (ADR-19, #350): instance binders, methods and declared instances, the rule for a slot (now `Numbered.InstFill`) and its theorem, with a spike over three `lib/Hierarchy` modules |
| [Native trusted base](native-tcb.md) | Comparison (#208) of four routes to shrink what a native extracted program trusts: proving the printer, translation validation, a verified-compiler back end, and running `CoreIR` inside `feijoa` (`--run`, #216) |
| [Validator determinacy](validator-determinacy.md) | Proposal (#154, #225): the free positions of the matcher's relation, a characterization theorem through an oracle-parameterized lowering, and nominal projections |
| [Higher inductive types](higher-inductive-types.md) | Proposal. [ADR-32](../decisions/adr-32-suspensions-from-pushouts.md) adopted its recommendations, and the built-in suspension has been removed. The options it compares: keep the built-in suspension, define it from pushouts, use one graph quotient, or let authors declare such types, with how other systems do it and what each choice costs |
| [What is proved for each part](proof-coverage.md) | Which kinds of defect a proof can rule out, the rule that prefers proofs, how the cost of our own functions is proved, and a map of what is proved, tested and open ([ADR-40](../decisions/adr-40-prefer-proofs.md)) |
| [Proving that the comparison does not refuse equal types](comparison-completeness.md) | Proposal for #671, with a trial: one theorem for each rule of the comparison of types, which breaks if the rule is taken out, then that the level of a code is found, then that types which the rules make equal are never told apart |
| [What a proof that Feijoa is fast has to say](checker-cost.md) | Proposal, adopted by [ADR-41](../decisions/adr-41-checker-cost.md) and [ADR-45](../decisions/adr-45-bounds-per-phase.md): the rule for new code, the problem and the algorithm of each phase, and which bound to prove for functions that walk their input, build terms, search or evaluate, and how that differs from what is proved of users' programs |
| [When the kernel has to see the value of a `let`](let-values.md) | Proposal, adopted by [ADR-43](../decisions/adr-43-let-values.md) and not built yet: a large value that types depend on becomes a definition, so that core stays small without a `let` of its own |
| [The search for a translation](extraction-search.md) | Design note behind [ADR-42](../decisions/adr-42-extraction-search.md): the extractor's search as a known problem, the algorithm chosen for it, the proved bound on how many terms it tries and what a lookup costs, and what the bound leaves out |
| [Memoizing the comparison of terms](conversion-table.md) | Design behind [ADR-44](../decisions/adr-44-conversion-table.md), built and proved: the comparison of terms is memoized with a hash table, why it still gives the same answers, what bounds its steps, how Lean, Rocq and smalltt do it, and which repeated questions are left |
| [What a program costs](program-cost.md) | [ADR-33](../decisions/adr-33-program-cost.md) defines how to count steps and relate a bound to an extracted program. See the [worked examples](../guide.md#proving-what-a-program-costs) for the queue, rate limiter, and SAT proof checker. |
| [The library of programming constructs](program-library.md) | Proposal behind [ADR-34](../decisions/adr-34-program-library.md): what an entry in the library consists of, the rules for its laws and programs, and which entries come first |
| [Computing each value once in the checker](shared-evaluation.md) | Proposal behind [ADR-36](../decisions/adr-36-shared-evaluation.md), built, proved and in use: an evaluator that runs terms in an environment and keeps each value in a table, why its answers and the kernel's promises stay the same, how Rocq, Agda and Lean share work, and what it costs |
| [Running programs over finite types](finite-types-in-programs.md) | Proposal, adopted by [ADR-35](../decisions/adr-35-finite-types-as-numbers.md) and built in part: run an element of `Fin n` as its number, so that programs with `n` as an input extract and run as loops, with a trial, how other systems do it, and what the proof needs |
| [Programs with input and output](programs-with-effects.md) | Proposal, adopted by [ADR-39](../decisions/adr-39-programs-with-effects.md) and not built yet: write a program as a state machine that asks questions, with failures in the type of the answers, and run it from a short loop whose calls to the system are tested and not proved |
| [Deterministic kernel step budget](step-budget.md) | Comparison (`D10` follow-up) of depth `fuel`, `--timeout-ms`, and threaded `StepOutcome` counters across the verified kernel |

## Checking architecture comparison

Feijoa's early notes raised an architectural question (tracked in [ADR-03](../decisions.md#adr-03-checking-architecture-standalone-verified-kernel-vs-lean-model-translation)): what role should a Lean cubical presheaf model play during `feijoa check`? Three distinct architectures are possible:

| Dimension | A. Standalone verified syntactic kernel + Lean model *(implemented)* | B. Certifying translation to Lean derivation objects | C. Direct shallow translation into a Lean cubical model |
| --- | --- | --- | --- |
| **What `feijoa check` runs** | Compiled pure Lean binary (`checkSurfaceFiles`)—no Lean compiler invoked at check time | Emits a `.lean` file building `HasType` derivations and invokes `lean` | Emits semantic presheaf terms in `.lean` and invokes `lean` |
| **Guarantee on acceptance** | Checked proof of `∃ deriv` in Feijoa's exact cubical rules for the author's file | Lean's kernel directly typechecks the emitted `HasType` term | Valid in the presheaf model, **not** necessarily derivable in Feijoa syntax (models satisfy extra semantic equalities) |
| **Diagnostics & speed** | Fast native execution; structured source-span diagnostics for humans and agents | Slow (invokes Lean per check); failure requires mapping Lean errors back to `.fj` | Slow; Lean errors expose raw presheaf-model internals and `cast` terms |
| **Metatheory needed on day 1** | Only **soundness** of bidirectional checking and evaluator preservation—*not* full normalization | Only declarative `HasType` inductive definition + parser correspondence | Full presheaf model + handling propositional vs. definitional cubical equations |
| **Role of the Lean cubical model** | Proves object-logic consistency (`¬ ⊢ t : Empty`), semantic adequacy (`⟦Nat⟧(0) ≃ Nat`), and provides a semantic extraction spec | Same as A | Serves as the checker itself (requires reflection proof to match Feijoa syntax) |

Feijoa uses **architecture A**. The [kernel soundness proofs](kernel.md) establish that every accepted core declaration follows from the typing rules. Its annotated completeness results assume successful conversion checks. They leave the [general completeness of conversion](comparison-completeness.md) open.

The [cubical model](model.md) establishes consistency, adequacy for observable data, and separation results for paths and higher inductive types. The [surface validator](elaborator.md) compares the proposed core with the parsed source before the kernel checks the declarations. Both the validator and the kernel run as compiled code.

## End-to-end dataflow

```mermaid
flowchart TD
    Src["Source files and imports"] --> Parse["Parse source"]
    Parse --> Elab["Elaborate and run tactics"]
    Parse --> Val["Compare core with source"]
    Elab --> Val
    Val --> Resolve["Resolve names to indices"]
    Resolve --> Kernel["Check core declarations"]
    Kernel --> Sig["Checked signature"]
    Sig --> Report["Report declarations and assumptions"]
    Sig --> IR["Extract to CoreIR"]
    IR --> Run["Evaluate with --run"]
    IR --> Emit["Emit Lean source"]
    Emit --> Native["Compile with Lean and leanc"]
    Emit --> Cert["Lean checks the --verify file"]
```

The [cubical model](model.md) establishes consistency and adequacy in Lean. Checking a file uses the syntactic rules directly. The model is independent of the runtime pipeline.

## The command-line contract

[`Main.lean`](../../Main.lean) handles arguments, file access, and output. The pure drivers in `Feijoa.CLI` operate on the input supplied by that wrapper. Run `feijoa --help` for the full syntax. The [compatibility policy](compatibility.md) defines exit codes, diagnostics, and JSON formats.

| Command | Operation and scope |
| --- | --- |
| `check` | Check the root and its transitive imports. `--emit-core` displays the checked root module. `--goals` reports unfinished proofs. |
| `resolve` | Resolve one module with `--module` or show the effective defaults with `--defaults`. |
| `elaborate` | Write proposed [object files](object-files.md). `--statements` skips proofs. `--same-interface` compares the resulting interface with a previous one. |
| `check --core` | Validate supplied core files against the sources and run the kernel on the entire graph. |
| `check-module` | Check a single module assuming the supplied checked interfaces of its imports. |
| `join` | Check that the records and interfaces from separate checks fit together and report the declarations and assumptions. This step does not rerun the proofs. |
| `lsp` | Serve [incremental checks](agent-tooling.md#41-cli-entry-point). `--objects` and `--program-digest` allow reuse of matching elaborations. |
| `extract` | Check the source and translate a selected definition to `CoreIR`. The output depends on the mode below. |

All import roots participate in resolution. If different roots offer distinct files for the same module, resolution fails with `AMBIGUOUS_MODULE`. The source file's directory serves as a fallback. The [guide](../guide.md#resolving-imports) gives the search paths and rules for ambiguous imports.

### Extraction modes

By default, extraction rejects entries with transitive assumptions. Even with `--allow-erased-assumptions`, executable code cannot depend on an axiom or an opaque body. The [export contract](extraction.md#the-export-contract) defines which types and cubical operations the extractor can translate.

- **Default.** The emitter embeds [`Runtime.lean`](../../Feijoa/Extract/Runtime.lean) in standalone Lean source. `--output` writes the file. Otherwise the source goes to stdout. [Native compilation](../testing.md#3-standalone-compilation--native-verification-recipe) is a separate step.
- **`--run`.** Feijoa evaluates `CoreIR` directly. The optional `--steps` flag adds the step count to the result.
- **`--verify`.** The generated Lean file contains `exported_matches_ir`. Checking the file establishes that the printed function agrees with the printed intermediate program. Both come from the same emitter, so this check still relies on the printer.
- **`--steps-module` and `--counted-by`.** The first generates a counting function in Feijoa. The second checks the correspondence between such a function and the extracted entry. A [separate theorem](../guide.md#proving-what-a-program-costs) bounds the count.

## Central interface: the checked signature

The checker hands every later step a **checked signature**. It is the `CheckCharReport` of `Feijoa/Frontend/Resolve/Check/Defs.lean`: the core modules, the checked declarations, the symbol table, the kernel's signature (`Sig`) and the ledger of assumptions. `CheckSurfaceReport` adds the surface modules that it came from.

The declarations are in the order they were checked. Each `CheckedDecl` carries:
- **Global identity:** the module (`mod`), the position in the signature (`declId`), and the core declaration it was checked from (`source`), which holds the name and the source span.
- **Kind (`DeclKind`):**
  - `defDecl` (`def`): checked body exposed to kernel δ-unfolding and to extraction.
  - `opaqueDecl` (`theorem` / `opaque`): checked body hidden from kernel conversion. Extraction refuses an entry whose running code reaches one (`DEPENDS_ON_OPAQUE`).
  - `axiomDecl` (`axiom`): well-formed type with no body; tracked transitively in every dependent declaration's assumption summary.
- **Explicit core type** and (for non-assumptions) **explicit core body**, both in Feijoa's canonical core syntax.
- **Transitive assumption set:** conservative superset of all `axiom` declarations reachable from the declaration's type and body, including through opaque declarations.

Because this holds explicit core, the elaborator and the tactics stay out of the trusted base. They submit candidates to one verified kernel, and the extractor compiles the exact body that the kernel checked.

## Trust boundary accounting

Every claim Feijoa makes distinguishes what Lean's kernel proves from what remains in the Trusted Computing Base (TCB).

| Component / Claim | Verified in Lean? | Allowed Lean axioms | Remaining TCB / Unverified assumptions |
| --- | --- | --- | --- |
| Declarative rules (`Feijoa.Rules`) | Specification (`F1`–`F6b` complete) | None (inductive definitions) | Faithful transcription of Cartesian cubical rules (audited line-by-line against [rule-sheet.md](rule-sheet.md) and Loquat) |
| Face entailment, evaluator, conversion, bidirectional checker (`Feijoa.Kernel`) | **Yes** (`F1`–`F6b` `L1`–`L4` soundness, `Cof` completeness, `Lvl` order/eq completeness, and `L5` fuel monotonicity + annotated bidirectional completeness verified) | `[propext, Quot.sound]` max; no `Classical.choice`, no `sorryAx`, no native-evaluation axiom | Lean 4 kernel verifying the proofs; Lean 4 compiler & runtime executing the compiled `feijoa` binary |
| Object-logic consistency, adequacy, `¬ UIP`, `π₂(S²) ≠ 0` & non-splitting (`Feijoa.Model`) | **Yes** (`F1`–`F6b` full stratified cubical PER verified) | `[propext, Quot.sound]` max (zero `Classical.choice`, Mathlib-free) | Relative to Lean 4's consistency; adequacy distinguishes observable constructors, open universe levels (`Lvl.Eqv`), non-equivalent codes in `U 0`, rules out `loop = refl` on `S¹` (for both `PathP` and Martin-Löf `Id`) and `surf = refl` on `S²`, separates `Id Bool true false`, and proves `Trunc Empty` empty & `Trunc Bool` non-splitting |
| Core and surface front ends (`Feijoa.Frontend`, `Feijoa.Frontend.Surface`) | **Checking and validation** (`F1`–`F6b` `checkCoreModules_sound`, `Surface.loadSurfaceModuleGraph_sound`, `Surface.checkSurfaceModMatches_sound`, `Surface.checkSurfaceCharModules_sound` verified) | `[propext, Quot.sound]` max | `parseSurfaceChars` defines the syntax; `AssumptionsSound` proves over-approximate coverage (minimality tested); the untrusted elaborator/unifier/tactics are gated by verified `Surface.Validate` (`SurfaceModsMatch` + adversarial capture/recursion/let/`Trunc`/universe-level/`Id`/wildcard guards) and the verified core kernel |
| Pure `String` CLI boundary (`Feijoa.CLI`) | **Yes** (`checkSurfaceFiles_sound`, 11-clause `extractSurfaceFromFiles_sound` — see `Feijoa/Audit.lean`) | `[propext, Classical.choice, Quot.sound]` (allowlisted per ADR-05 for Lean `4.36.0` UTF-8 `String.toList`) | `String` ↔ `List Char` boundary in Lean `Init`; lifts `SurfaceModuleGraphValid`/`ParsesSurfaceCharSource`/`SurfaceModsMatch`, `parseQualifiedEntry`, default empty assumptions, `liftBool` policy, certified `hasErasedInputPreconds = false` via `ApplyNoPrecond`, and `emitLeanModuleWith` output |
| End-to-end semantic extraction bridge (`Feijoa.Bridge`) | **Yes** (`M9.4`: `extractWith_semantic_adequacy`, `extractSurfaceCharModules_semantic_adequacy`, `extractSurfaceFromFiles_semantic_adequacy`) | `[propext, Quot.sound]` on core & char-stream theorems; `[propext, Classical.choice, Quot.sound]` allowlisted on the `String` CLI wrapper | Strictly top-level DAG leaf above `Model` and `CLI` (`CLI`/`LSP` never import `Bridge`/`Model`); proves that for assumption-free programs and any observable `DataTy` input tuple, the extracted `CoreIR` host value is the unique `Feijoa.Model.EvalObs` canonical operational normal form |
| File driver (`Main.lean`) | **No** (thin IO wrapper) | N/A | OS filesystem reads (root and imported `IO.Error` both return exit `2` + RFC 8259 JSON `IO_ERROR`), CLI flag parsing (honoring `--json` on usage errors and rejecting conflicting `--emit-core`/`--goals` flag combinations with exit `2`), exit-status mapping (`check` exits through `CheckOutcome.exitCode`, whose properties are pinned, #204), and deduplicated import-graph loading (`--max-imports`, default `4096`, exit `3` `IMPORT_LIMIT_EXCEEDED` on exhaustion) |
| Residualization, `CoreIR` lowering & strict RFC 8259 `List Char` codecs (`Feijoa.Extract`) | **Yes** (`F1`–`F6b` `extract_sound`, `extractWith_sound`, `extractToIRWith_sound_erased`, `extractToIRWith_noPreconds_sound`, strict codec round-trips) | `[propext, Quot.sound]` max | Covers source-to-`CoreIR` lowering for monomorphic (`levelParams = 0`) admitted observable entries (including polymorphic helper monomorphization, `Unit`/`Bool`/`Nat`/`Pair`/`Sum`/`List`, static `Glue`/`ua`/`S¹`/`Trunc`/`Id`+`J`, opt-in `--lift-bool`); rejects stuck runtime cubical terms (`LIVE_CUBICAL_OP`) and polymorphic entries (`NON_DATA_EXPORT_TYPE`); default `ENTRY_HAS_ASSUMPTIONS` guards erased-field axioms (opt-in `--allow-erased-assumptions`); decoded `hasErasedInputPreconds = true` flags caller proof obligations |
| Lean source emission (`EmitLean.lean`) | **Printed-form `rfl` check (`--verify`)** | no axioms on emitted `exported_matches_ir` (`kernel_rfl`; measured on five certificates, 2026-12-16) | `--verify` checks agreement between printed `exported` and printed `exportedIR` from the same in-memory `prog.ir` (not full source replay); standalone mode inlines a separate runtime/codec prelude; Lean 4 C compiler (`lean -c`, `leanc`) and OS/libc runtime stay in TCB |
| LSP server & agent bridges (`Feijoa/LSP/`, `tools/`) | **Prefix resumption proved (`checkCoreModules_resume_sound`, `checkDeclPrefix_resume_sound`); the LSP server's checked verdict proved sound (#138) and, for a cold document, complete (#205)** | `[propext, Quot.sound]` on the revalidation, resumption and cold-path theorems; the `String` server-level soundness and cold-completeness (#205) theorems are allowlisted per ADR-05 | `Feijoa/LSP/` JSON-RPC/index shell, and `tools/{feijoa_lsp_client,feijoa-lsp-ctl,feijoa-mcp}.py` sit outside Feijoa's soundness TCB. ([agent-tooling.md](agent-tooling.md)) |

## Staged language fragments

Feijoa grew through cumulative fragments on one codebase ([PLAN.md](../../PLAN.md), [capability-map.md](../capability-map.md)):

1. **`F0` (first prototype, retired):** Single named Boolean path, dimension substitution, 2-row table extraction ([prototype.md](../prototype.md)).
2. **`F1` (Dependent Path Core — verified):** Multi-file `.fj` modules, global signatures, `Empty`/`Unit`/`Bool`/`Nat`/`Sum`, `Π` (βη), `Σ` (βη), dependent `PathP`, unbounded `Nat` extraction, end-to-end `checkSurfaceFiles_sound`.
3. **`F2` (Cartesian Cofibrations & Kan Composition — verified):** Cofibrations (`=, ∨, ∧, ∀`), sound+complete entailment decider, `abort`, `split`, dependent `com` and Cohen `fhcom` for all `F1` formers, face-aware kernel, Mathlib-free 0-dimensional cubical PER model, static `com`/`coe`/`fhcom`/`split` (including dependent `coe`) extraction, checked `examples/Path.fj` and `examples/NatPaths.fj`.
4. **`F3` (Universes, `Glue` & Computational Univalence — verified):** Predicative Tarski universes `U l` with `El` and lifts, `Glue`/`glueTm`/`unglue`, `com` in `Glue` and `U l`, full `F3` Mathlib-free stratified open-dimension cubical PER model (`consistency`, `adequacy_bool`/`nat`, `universe_level_disjoint`, `path_empty_bool_disjoint` strictly in `[propext, Quot.sound]`), verified `examples/Univalence.fj` (`ua`, `negByUA`, `dynUA`) and `examples/BinNat.fj` (`natAddViaParity`, 45 decls across 3 modules, `assumptions: []`), verified static cubical residualization (`extractWith_sound`) compiling `negByUA` (`0.894×` direct `notBool` via reproducible `scripts/bench.sh`) and `natAddViaParity` to standalone native C binaries, plus opt-in `--lift-bool`.
5. **`F4` (Built-in `List A`, Circle HIT `S¹` & Layer `L5` — verified, v1 complete):** Polymorphic `List A` (`listRec`, `CoreIR.listFold`, tail-recursive `listFoldHost`, `[...]` JSON codec, `adequacy_list`, `examples/List.fj`), Circle HIT `S¹` (`base`, `loop`, `s1Rec`, `s1RecFhcomReduct`, `examples/Circle.fj` with `helix`/`winding`/`winding_*`/`loop_ne_refl`, and model `circle_loop_ne_refl` + `circle_loop_refl_path_empty` proving failure of UIP), Layer `L5` fuel monotonicity & annotated bidirectional completeness (`Feijoa/Kernel/Complete.lean`), and certified `extractToIRWith_noPreconds_sound`.
6. **Surface language and tactics (verified validator, Phase 5 complete):** Total surface parser (`loadSurfaceModuleGraph_sound`), untrusted scoped cubical Miller unifier, `{x : A}` implicits/`@f`, bidirectional `El`/`lift`, dual `let`, `match` with structural recursion, batch cubical tactics (`by { ... }` + HoTT-respecting `rewrite`), `--goals`, and `--emit-core`, gated by the verified validator (`Feijoa/Frontend/Surface/Validate.lean`), plus `CLI.extractSurfaceFromFiles_sound` (pinned in `Feijoa/Audit.lean`) and the zero-assumption proof of **`Ω¹(S¹) ≃ ℤ`** in `examples/surface/LoopSpace.fj` ([elaborator.md](elaborator.md)).
7. **`F5` (Parameterized HIT `Trunc A` — verified, Phase 6 complete):** Propositional Truncation `Trunc A` (`inTrunc`, `squash`, `truncRec`, `coeTrunc`, `cTrunc`, `PathP`-encoded `truncSqTy`) across `Syntax`, `Rules`, `Kernel` (with `Phase 7a` `8.72×` `Conv.lean` speedup), `Model` (`Kan/Trunc`, `Interp/Trunc`, `HitSoundness`: `susp_empty_north_ne_south`, `susp_s1_surf_ne_refl`, constructive **`π₂(S²) ≠ 0` (`susp_s1_surf_refl_path_empty`)**, `trunc_empty_empty`, and **`trunc_no_choice_bool`** strictly in `[propext, Quot.sound]`), `Extract`, and core and surface front ends (with 6 adversarial `Validate.lean` regressions and zero-assumption `examples/surface/Truncation.fj`). Phase 6 also built in a suspension type, which [ADR-32](../decisions/adr-32-suspensions-from-pushouts.md) replaced by the pushout in `examples/surface/Suspension.fj`.
8. **`F5b` (Declaration-Level Universe Polymorphism — verified, Phase 6b complete):** Level algebra `Lvl` (`zero`/`succ`/`lmax`/`lvar`, sound+complete normal-form `leDec`/`eqDec`/`ltDec`, constructive `exists_ne_of_not_eqv`), polymorphic `Decl.levelParams` & `Tm.const c ls`, level substitution stability `LSubst.lean`, heterogeneous `cSum`/`cPi`/`cSigma` at `U (max u v)`, binary ground-`eval0` `Model/Interp` bridge (generalizing `universe_level_disjoint` to open levels without level-env threading in `Model/Kan/*`), polymorphic helper monomorphization in `Extract/Residualize/*`, core and surface `.{u, v}` / `Mod.name.{l1, l2}` syntax with automatic level-meta inference + 7 adversarial `Validate.lean` universe-tampering regressions, and zero-assumption [`examples/surface/UniversePoly.fj`](../../examples/surface/UniversePoly.fj) (`ua.{u}`, `Equiv.{u, v}`, `Lift.{u, v}`, higher-universe **`ua.{1}` on `U 0` & `U 0 * U 0`**, and certified native C `certPolyUA` / `certPolyLiftNat`).
9. **`F5c` (Swan's Identity Type `Id` with Strict Judgmental `J` — verified, Phase 6c complete):** Swan's Martin-Löf identity type (`Id A a₀ a₁`, `idIn φ p` / `reflId`, `idRec`/`J` with connection-free Cartesian reduction yielding strict judgmental `J` β even on non-regular motives `S¹`/`Trunc`/`U l`, `coeId`, `cId`, ADR-13) across `Syntax`, `Rules`, `Kernel` (`L1`–`L5`), `Model` (`Kan/Id.lean`, `Interp/Id.lean`, `HitSoundness.lean`: `id_bool_disjoint` and Martin-Löf **`id_s1_not_uip`** strictly in `[propext, Quot.sound]`), `Extract` (`Id` proof erasure & static `idRec`/`coeId` reduction), core and surface front ends (`Id` tactics `rfl`/`sym`/`trans`/`ap`, automatic `Id ↦ cId` reification, `NOT_ID`/`BAD_ID_CONSTANT`, + 6 adversarial `Validate.lean` regressions), and zero-assumption [`examples/surface/Identity.fj`](../../examples/surface/Identity.fj) (`reflId.{u}`, `J.{u, v}`, strict `J_beta` by `rfl`, `Id A a b ≃ PathP (_. A) a b`, `funextId`, `uaId`, `loop_ne_refl_id`, and certified native C `certIdAdd` / `certIdNotByUA`).
10. **Agent server (LSP 3.17, verified prefix reuse, Phase 7b `M7.1`–`M7.6` complete):** Total zero-`partial` LSP 3.17 server (`Feijoa/LSP/`, `feijoa lsp`) backed by Lean-proved in-memory module/declaration prefix resumption (`checkCoreModules_resume_sound`, `checkDeclPrefix_resume_sound`), and zero-dependency Python agent bridges (`tools/feijoa-lsp-ctl.py`, `tools/feijoa-mcp.py`) ([agent-tooling.md](agent-tooling.md)).
