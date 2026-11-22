# Feijoa System Architecture

Feijoa is a standalone theorem prover and verified program extractor for Cartesian cubical type theory, implemented and verified in Lean 4 (`v4.36.0`). Authors write programs and proofs together in `.fj` source files; `feijoa check` verifies those files against Feijoa's cubical rules, and `feijoa extract` compiles selected definitions into standalone native executables.

This document defines the overall system architecture, compares the candidate checking strategies (resolving the tension between model-based and syntactic checking), specifies the CLI contract and core interfaces, and records the end-to-end trust boundary. Detailed rules and subsystem specifications live in the six linked documents below.

## Design documents

| Document | Responsibility |
| --- | --- |
| [Object theory rule sheet](rule-sheet.md) | Complete formal syntax, substitutions, and judgments for Fragment `F1`, plus exact staged extensions for `F2`–`F4` |
| [Cubical kernel](kernel.md) | Lean syntax representation, cofibration entailment, fuel-bounded NbE, bidirectional checker, and soundness-first proof layers |
| [Lean cubical model](model.md) | Presheaf model of Cartesian cubes in Lean (`Type`-valued paths, `Prop`-valued laws), semantic consistency, and adequacy |
| [Language and proof development](language.md) | Staged `.fj` surface grammar (`V1` annotated core → `V2` elaborator/tactics → `V3` LSP), diagnostics, and module artifacts |
| [Correctness of the prover](correctness.md) | Layered Lean theorems culminating in `checkFiles`, `#print axioms` audit contract, negative tests, and TCB accounting |
| [Program extraction](extraction.md) | Static cubical residualization, typed `CoreIR`, self-certifying Lean emission, verified codecs, and computational univalence extraction |

## Checking architecture comparison

Feijoa's early notes raised an architectural question (tracked in [ADR-03](../decisions.md#adr-03-checking-architecture-standalone-verified-kernel-vs-lean-model-translation)): what role should a Lean cubical presheaf model play during `feijoa check`? Three distinct architectures are possible:

| Dimension | A. Standalone verified syntactic kernel + Lean model *(recommended)* | B. Certifying translation to Lean derivation objects | C. Direct shallow translation into a Lean cubical model |
| --- | --- | --- | --- |
| **What `feijoa check` runs** | Compiled pure Lean binary (`checkFiles`)—no Lean compiler invoked at check time | Emits a `.lean` file building `HasType` derivations and invokes `lean` | Emits semantic presheaf terms in `.lean` and invokes `lean` |
| **Guarantee on acceptance** | Checked proof of `∃ deriv` in Feijoa's exact cubical rules for the author's file | Lean's kernel directly typechecks the emitted `HasType` term | Valid in the presheaf model, **not** necessarily derivable in Feijoa syntax (models satisfy extra semantic equalities) |
| **Diagnostics & speed** | Fast native execution; structured source-span diagnostics for humans and agents | Slow (invokes Lean per check); failure requires mapping Lean errors back to `.fj` | Slow; Lean errors expose raw presheaf-model internals and `cast` terms |
| **Metatheory needed on day 1** | Only **soundness** of bidirectional checking and evaluator preservation—*not* full normalization | Only declarative `HasType` inductive definition + parser correspondence | Full presheaf model + handling propositional vs. definitional cubical equations |
| **Role of the Lean cubical model** | Proves object-logic consistency (`¬ ⊢ t : Empty`), semantic adequacy (`⟦Nat⟧(0) ≃ Nat`), and provides a semantic extraction spec | Same as A | Serves as the checker itself (requires reflection proof to match Feijoa syntax) |

**Recommended synthesis:** Adopt **Architecture A** for mainline `feijoa check` and `feijoa extract`.
- Soundness of a standalone fuel-bounded bidirectional checker (`checkDecl = .ok ⇒ HasType`) does **not** wait on a 300,000-line Sterling–Angiuli normalization proof; completeness and decidability can be proved incrementally per fragment while soundness holds from day one ([kernel.md](kernel.md)).
- The Lean cubical presheaf model ([model.md](model.md)) remains high-value in its natural role: proving **semantic consistency and adequacy** of Feijoa's rules and giving an independent denotational specification for extraction.
- **PoC 1** ([pocs.md](../pocs.md#poc-1-cubical-presheaf-model-ergonomics-in-lean-4)) measures the model's exact proof burden in Lean 4 before committing further effort to it, and **Architecture B** remains a clean fallback for V2 untrusted elaborators (certifying elaboration witnesses checked by Feijoa's own verified validator rather than invoking Lean).

## End-to-end dataflow

```mermaid
flowchart LR
    Src[".fj Source Files\n(modules + imports)"]
    Parse["Parser & Resolver\n(Feijoa.Frontend)"]
    Elab["Elaborator\n(V1: verified direct;\nV2: certifying)"]
    Kernel["Verified Cubical Kernel\n(Feijoa.Kernel)\nEntailment + NbE + Bidir Check"]
    Sig["Checked Signature\n(Resolved Core + Assumptions\n+ Source Map)"]
    Model["Lean Cubical Model\n(Feijoa.Model)\nConsistency & Adequacy\n(proved once in Lean)"]
    Resid["Static Cubical Residualizer\n& CoreIR Lowering\n(Feijoa.Extract)"]
    Emit["Self-Certifying Lean Emitter\n+ Verified Codecs"]
    Bin["Standalone Native Binary\n(compiled via pinned lean/leanc)"]

    Src --> Parse --> Elab --> Kernel --> Sig
    Kernel -. "soundness proved\nagainst Feijoa.Rules" .-> Model
    Sig -->|"feijoa check:\nreport + diagnostics"| User["Author / Agent"]
    Sig -->|"feijoa extract"| Resid --> Emit --> Bin
```

## The command-line contract

The CLI is a thin `IO` shell (`Main.lean`) around pure, total Lean functions in `Feijoa.CLI`:

```sh
feijoa check Library.fj [--json] [--fuel N]
feijoa extract Library.fj --entry Library.operation --output operation [--fuel N]
./operation < input.json
feijoa extract Library.fj --entry Library.operation --emit lean --output Operation.lean [--verify]
```

- **`feijoa check`:** Reads the root file and its transitive imports, checks every declaration in dependency order, and exits `0` only if every reachable module is complete, hole-free, and well typed.
  - Exit codes distinguish outcomes cleanly: `0` accepted, `1` parse/scope/type/boundary error, `2` CLI usage error, `3` resource/fuel limit reached (`outOfFuel` is never reported as a type error), `4` I/O error.
  - `--json` emits structured diagnostics (file, byte/line span, judgment kind, expected/inferred pretty-printed terms, failing face or overlap, transitive assumption list) for editors and coding agents.
- **`feijoa extract`:** Runs the exact same pure check, verifies that the chosen entry point has an exportable first-order data interface and no unimplemented runtime assumptions or unsupported live transport, and produces either:
  - a self-contained native executable wrapped with a documented JSON codec (relocatable without Feijoa sources), or
  - a standalone `.lean` source file (`--emit lean`) that optionally includes a Lean-checked agreement theorem (`--verify`) validated by the pinned Lean compiler.

Note: The existing `F0` CLI (`lake exe feijoa` and `lake exe feijoa extract`) stays working until `F1` replaces it.

## Central interface: the checked signature

Every subsystem communicates through one central data structure: a **checked signature** (`CheckedSig`).

A signature is an ordered list of resolved declarations. Each declaration carries:
- **Global identity:** module path + resolved declaration name + unique ordinal index (plus original user spelling and source span for diagnostics).
- **Kind (`DeclKind`):**
  - `transparent` (`def`): checked body exposed to kernel δ-unfolding and to extraction.
  - `opaque` (`theorem` / `opaque def`): checked body hidden from kernel conversion; extraction may access an `opaque def` only when explicitly permitted by export policy, while `theorem` bodies are proof-only.
  - `assumption` (`axiom`): well-formed type with no body; tracked transitively in every dependent declaration's assumption summary.
- **Explicit core type** and (for non-assumptions) **explicit core body**, both in Feijoa's canonical core syntax.
- **Transitive assumption set:** conservative superset of all `assumption` declarations reachable from the declaration's type and body, including through opaque declarations.

Keeping one explicit core representation inside `CheckedSig` enforces the de Bruijn criterion: untrusted future elaborators, tactics, and caches all submit candidates to the same verified kernel, and the extractor compiles the exact body the theorem concerns.

## Trust boundary accounting

Every claim Feijoa makes distinguishes what Lean's kernel proves from what remains in the Trusted Computing Base (TCB).

| Component / Claim | Verified in Lean? | Allowed Lean axioms | Remaining TCB / Unverified assumptions |
| --- | --- | --- | --- |
| Declarative rules (`Feijoa.Rules`) | Specification | None (inductive definitions) | Faithful transcription of Cartesian cubical rules (audited by human reading against [rule-sheet.md](rule-sheet.md) and Loquat) |
| Face entailment, NbE evaluator, bidirectional checker (`Feijoa.Kernel`) | **Yes** (soundness from day 1; completeness per fragment) | `[propext, Quot.sound]` max; no `Classical.choice`, no `sorryAx`, no `ofReduceBool` | Lean 4 kernel verifying the proofs; Lean 4 compiler & runtime executing the compiled `feijoa` binary |
| Object-logic consistency & adequacy (`Feijoa.Model`) | **Yes** (per completed fragment) | Audited explicitly (`Classical.choice` allowed if needed for models) | Relative to Lean 4's consistency (plus model axioms); adequacy must distinguish observable constructors |
| V1 annotated parser, resolver, elaborator (`Feijoa.Frontend`) | **Yes** (correspondence to source bytes & grammar) | `[propext, Quot.sound]` max | Exact specification of V1 surface grammar; V2 heuristic elaborator is untrusted and validated by the verified core |
| File driver (`Main.lean`) | **No** (thin IO wrapper) | N/A | OS filesystem reads, CLI flag parsing, exit-status mapping (tested via integration tests) |
| Residualization & `CoreIR` lowering (`Feijoa.Extract`) | **Yes** (termination + constructor-relation preservation) | `[propext, Quot.sound]` max | Only covers admitted export fragments; rejects unsupported live transport |
| Lean source emission & codecs | **Partially → Self-certifying** | `[propext, Quot.sound]` max | Round-trip codec proved in Lean; self-certifying emission lets Lean's kernel catch emitter bugs; Lean 4 C compiler (`lean -c`, `leanc`) and OS/libc runtime stay in TCB |

## Staged language fragments

Feijoa grows through four cumulative fragments on one codebase ([PLAN.md](../../PLAN.md), [capability-map.md](../capability-map.md)):

1. **`F0` (Current prototype):** Single named Boolean path, dimension substitution, 2-row table extraction ([prototype.md](../prototype.md)).
2. **`F1` (Dependent Path Core):** Multi-file `.fj` modules, global signatures, `Empty`/`Unit`/`Bool`/`Nat`/`Sum`, `Π` (βη), `Σ` (βη), dependent `PathP` (no cofibrations or `com` yet), unbounded `Nat` extraction, first end-to-end `checkFiles` theorem.
3. **`F2` (Cartesian Cofibrations & Kan Composition):** Cofibrations (`=, ∨, ∧, ∀`), sound+complete entailment decider, `abort`, partial systems, dependent `com` for all `F1` formers, fuel-bounded NbE.
4. **`F3` (Universes, `Glue` & Computational Univalence):** Predicative Tarski universes `U l` with `El` and lifts, `Glue`/`glue`/`unglue`, `com` in `Glue` and `U l`, library proof of `ua` and univalence, static cubical residualization of `transport (ua e)` to native Lean code.
5. **`F4` (Circle HIT, Lists & Extensions):** Circle `S¹` (`base`, `loop`, `S1Rec`, `fhcom`), `List`, optional Swan `Id` with judgmental `J` (ADR-13), and post-v1 V2 elaboration/tactics and universe polymorphism.
