# Feijoa Project Plan

Feijoa's version 1 deliverable is a **standalone, machine-verified batch checker (`feijoa check`) and verified program extractor (`feijoa extract`)** for Cartesian cubical type theory, written and proved sound in Lean 4 (`v4.36.0`). See [docs/vision.md](docs/vision.md) for the product boundary, [docs/design/README.md](docs/design/README.md) for the system architecture, and [docs/capability-map.md](docs/capability-map.md) for live status.

## Starting point (2026-11-21)

The repository builds a working Lean `4.36.0` library (`Feijoa`), CLI (`feijoa`), unit tests (`FeijoaTests`), and native compilation test (`tests/extraction.sh`) for the **`F0` Boolean path prototype** ([docs/prototype.md](docs/prototype.md)). All three prototype theorems in [Feijoa/Cubical.lean](Feijoa/Cubical.lean) compile with zero `sorry` and depend only on `[propext]`. What remains to build is the real prover: multi-module `.fj` source checking, dependent cubical rules (`F1`–`F4`), semantic consistency, unbounded recursive extraction, and computational univalence.

## Roadmap and phase gates

The project advances through five phases. Every phase ends with an **observable end-to-end exit gate** and keeps `main` green. Risky bets are resolved up front by time-boxed PoCs ([docs/pocs.md](docs/pocs.md)) rather than discovered mid-rewrite.

```mermaid
flowchart LR
    P0["Phase 0: Decision PoCs\n(PoC 1–4 + Owner ADRs)"]
    P1["Phase 1: F1 Vertical Slice\n(Dependent Path Core +\ncheckFiles + Nat Extract +\nAudit & verify.sh)"]
    PoC5["PoC 5 Gate\n(Cofibrations + com +\nNbE Speed)"]
    P2["Phase 2: F2 Full Kan Core\n(Cofibrations, Systems,\ncom on all F1 types,\nF2 Model)"]
    PoC6["PoC 6 Gate\n(Static ua/Glue\nResidualization)"]
    P3["Phase 3: F3 Univalent Core\n(Tarski U l, Glue, ua,\nVerified Univalent Extract)"]
    P4["Phase 4: F4 & v1 Release\n(S1, List, Optional Swan Id,\nFlagship Certified Programs)\n→ V2 Elaborator/Tactics"]

    P0 --> P1 --> PoC5 --> P2 --> PoC6 --> P3 --> P4
```

---

### Phase 0: Architectural De-Risking (PoCs 1–4 & Owner Decisions)

**Goal:** Resolve every lock-in architectural choice with measured Lean 4 evidence before writing mainline `F1` code.

**Parallel tracks:**
1. **Run [PoC 1](docs/pocs.md#poc-1-cubical-presheaf-model-ergonomics-in-lean-4)** (Lean cubical presheaf model ergonomics, diagonal path restriction, `cast` overhead) → informs **ADR-03** & **ADR-12**.
2. **Run [PoC 2](docs/pocs.md#poc-2-binder-and-syntax-representation-shootout)** (well-scoped `Fin` vs. unscoped `Nat` dual-scope syntax and `subst_dsubst_comm`) → decides **ADR-06**.
3. **Run [PoC 3](docs/pocs.md#poc-3-end-to-end-annotated-fj-file-checker-with-soundness)** (total `V1` parser + `checkFiles_sound` on a 2-file `.fj` program) → decides **ADR-07**.
4. **Run [PoC 4](docs/pocs.md#poc-4-unbounded-nat-extraction-and-self-certifying-lean-emission)** (`CoreIR` + unbounded `Nat` extraction + self-certifying Lean emission + verified JSON codec) → informs **ADR-11**.
5. **Review initial working assumptions** in [docs/vision.md](docs/vision.md#current-working-assumptions-validated-through-phase-2-open-to-revision) against the empirical data collected in PoCs 1–4, updating [docs/decisions.md](docs/decisions.md) and [docs/research-log.md](docs/research-log.md).

**Exit gate (concluded 2026-11-21):** All four PoC reports exist in `docs/experiments/` ([PoC 1](docs/experiments/poc1-presheaf-model.md), [PoC 2](docs/experiments/poc2-binders.md), [PoC 3](docs/experiments/poc3-file-check.md), [PoC 4](docs/experiments/poc4-nat-extract.md)), `lake build FeijoaExperiments` compiles cleanly (5.84 s, 0 warnings, 0 `sorry`), and ADRs 03, 05, 06, 07, 11, and 12 are updated in [docs/decisions.md](docs/decisions.md) and [docs/research-log.md](docs/research-log.md) with empirical findings and revisable working preferences.

---

### Phase 1: Fragment `F1` End-to-End Vertical Slice

**Goal:** Deliver the first real standalone Feijoa prover and extractor: multi-file `.fj` modules, dependent functions (`Π` βη), dependent pairs (`Σ` βη), `Empty`/`Unit`/`Bool`/`Nat`/`Sum` with dependent eliminators, dependent paths (`PathP`), global signatures, end-to-end `checkFiles_sound`, `F1` semantic consistency, and unbounded `Nat` native extraction.

**Build order (minimizing rework across workstreams):**
1. **Verification harness first (`WS5`):** Add `Feijoa/Audit.lean`, `FeijoaTests/Negative.lean`, and `scripts/verify.sh` enforcing build, tests, `#print axioms`, zero `sorryAx`/`ofReduceBool`, and no `partial` in verified modules.
2. **Frozen core specification (`WS1`):** Implement `Feijoa/Syntax/` (with PoC 2's winning binder encoding + `subst_dsubst_comm`) and `Feijoa/Rules/` matching [docs/design/rule-sheet.md](docs/design/rule-sheet.md#1-fragment-f1-dependent-path-core), plus weakening and substitution stability lemmas.
3. **Parallel fan-out against frozen `F1` `Rules`:**
   - **Kernel (`WS1`):** Fuel-bounded environment `whnf`/conversion with typed η and bidirectional `checkDecl`, plus `checkDecl_sound`.
   - **Model (`WS2`):** `F1` Lean cubical presheaf model (`Feijoa/Model/`), `interp_sound`, consistency (`¬ HasType ... Empty`), and ground `Bool`/`Nat` adequacy.
   - **Front End (`WS3`):** `V1` annotated `.fj` lexer, parser, acyclic import loader, scope resolver, elaborator, structured `--json` diagnostics, and `checkFiles_sound`.
   - **Extraction (`WS4`):** Stage 1 residualizer + `CoreIR` + self-certifying Lean emitter + verified JSON codecs for `Unit`/`Bool`/`Nat`/`Pair`/`Sum`, plus `extract_sound`.
4. **CLI & integration (`WS3`/`WS4`):** Replace `Main.lean` with thin driver for `feijoa check` and `feijoa extract`; add checked `.fj` examples (`examples/NatAdd.fj`, `examples/Funext.fj`) compiled and executed natively via `tests/extraction.sh`.

**Exit gate (concluded 2026-11-22):**
- `feijoa check examples/NatAdd.fj`, `examples/Funext.fj`, and multi-file `examples/NatClient.fj` succeed with empty assumption lists `[]`; `feijoa extract examples/NatAdd.fj --entry Examples.NatAdd.add` and proof-erased `Examples.NatAdd.certAdd` self-certify via Lean's kernel (`--verify`, `rfl`), compile standalone via `lean -c` and `leanc`, and compute `[500000, 1] -> 500001` via JSON arg/stdin/stdout in `tests/extraction.sh`.
- `Feijoa/Audit.lean` pins `40` headline theorems (including `checkCharModules_sound`, `Model.consistency`, `Model.adequacy_nat`, `Extract.extract_sound`, `Extract.decodeArgsChars_encodeArgsChars`, `CLI.checkFiles_sound`, and `CLI.extractFromFiles_sound`) with zero `sorryAx`, zero `ofReduceBool`, and all `38` core theorems strictly within `[propext, Quot.sound]` (with Lean `4.36.0` UTF-8 `String` `Classical.choice` isolated to the two allowlisted `Feijoa.CLI` boundary theorems per ADR-05).
- All `F1` negative tests (last-declaration failure, false path boundary, import cycle, ambiguous import, axiom/opaque-in-export rejection, malformed JSON, and `.outOfFuel` exit code `3`) pass under `scripts/verify.sh` (all 7 gates green, `0` warnings).

---

### Phase 2: Fragment `F2` — Cartesian Cofibrations & Dependent Kan Composition

**Entry gate:** Run **[PoC 5](docs/pocs.md#poc-5-open-cartesian-cofibrations-com-and-fuel-bounded-nbe-speed)** (cofibration decider + face-aware NbE speed and soundness on `Bool`/`Π`/`PathP` `com`).

**Deliverables:**
1. **Cofibrations (`Feijoa/Syntax/Cof.lean`, `Feijoa/Kernel/Cof.lean`):** `=, ∨, ∧, ∀` (ADR-08), DNF + unifier `entailsDec`, soundness and completeness for the cube model, negative test rejecting `i = 0 ∨ i = 1`.
2. **Systems & Kan `com` (`Feijoa/Rules/`, `Feijoa/Kernel/`):** `abort`, `split`, `TE_absurd`/`TE_split`, dependent `com` with endpoint-reflexivity (`com_refl`, `r = r'`), tube face equation, type-directed computation on `Unit`/`Π`/`Σ`/`PathP`, and Cohen-style `fhcom` on `Bool`/`Nat`/`Sum` (ADR-09).
3. **Face-aware NbE & soundness:** Extend `eval_sound`, `convTm_sound`, `checkDecl_sound`, `checkFiles_sound`, and `V1` `.fj` syntax for `com`/`split`/`abort`.
4. **Standard library (`examples/Path.fj`):** Derive `coe`, `transport`, `sym`, `trans`, `cong`, and propositional `J` in Feijoa `.fj` source files without axioms.
5. **Semantic model (`WS2`):** Upgrade `Feijoa/Model` to Kan fibrant families and re-prove `F2` consistency (explicitly auditing any axioms in `Feijoa/Audit.lean`).
6. **Extraction (`WS4`):** Extend Stage 1 residualization to eliminate static `com`/`coe` over `F2` types and diagnose unreduced runtime `com`.

**Exit gate (concluded 2026-11-22):**
- `feijoa check examples/Path.fj` (`12` declarations: `coeNat`, `transportCert`, `refl`, `transport`, `sym`, `trans`, `cong`, `funext`, Cartesian connection `conn`, singleton contractibility `contr`, `symRefl`, and propositional `J` proof `symSym : sym (sym p) = p`) and multi-file `examples/NatPaths.fj` (`3` modules, `19` declarations including `add_zero_right`, `add_succ_right`, `add_comm`, and `certAddComm`) succeed with empty assumption lists `[]`.
- `feijoa extract` eliminates static `com`/`coe`/`fhcom`/`split`—including **dependent-type `coe`** (`Examples.Path.transportCert` and `Examples.NatPaths.certAddComm` transporting a `Σ` certificate across `add_comm m n`)—with zero runtime overhead; `--verify` emissions check by Lean kernel `rfl`, and standalone zero-import native binaries run stack-safely on `[500000]` / `[500000, 1] -> 500001` in `tests/extraction.sh`.
- `Feijoa/Audit.lean` audits `#print axioms` on `45` headline declarations (`43` constructive core theorems—including `entailsDec_sound`/`complete`, `models_iff_entails`, `cofEqDec_sound`/`complete`, `checkSig_sound`, `Model.consistency`/`adequacy_nat`/`path_bool_disjoint`, `checkCharModules_sound`, and `extract_sound`—strictly within `[propext, Quot.sound]`, zero `sorryAx`, zero `ofReduceBool`, `0` warnings; `34/45` explicitly signature-pinned at `066311a`, completed to `45/45` in `M2.6`).
- All `F2` negative tests (Boolean EM `i = 0 ∨ i = 1` rejection, uncovered `split`, overlapping incompatible systems, diagonal overlap/cover mismatches, bad `com` cap, `abort` under satisfiable face, non-discrete `fhcom`, fuel exhaustion in `com`, CLI JSON diagnostics `COVER_NOT_ENTAILED`/`BAD_OVERLAP`/`BAD_CAP` with exact spans, and `LIVE_CUBICAL_OP` extraction rejections) pass under `scripts/verify.sh` (all 7 gates green).

---

### Milestone `M2.6`: Pre-Phase-3 Hardening — `F2` Audit Remediation

**Goal:** Close open defects `D1`–`D3` surfaced by the 2026-11-22 independent `F2` milestone audit before expanding into `F3` universes and `Glue`.

**Deliverables:**
1. **Complete `Audit.lean` signature pins & full DAG gate (`D1`):** Added explicit `example : <type> := @...` pins for all `11` remaining `#print axioms` targets (`45/45` coverage); upgraded `scripts/verify.sh` Gate `[4/7]` to verify 1-to-1 pin coverage + a 45-theorem `REQUIRED_THEOREMS` inventory, and Gate `[5/7]` to enforce every inter-layer import rule in [docs/organization.md](docs/organization.md#codebase-layout-and-dependency-direction) across all `43` mainline Lean files.
2. **Fix CLI import-loader truncation (`D2`):** Updated `Main.lean`'s `loadImportsIO` (`dropSeen` deduplication) to deduplicate already-loaded modules before charging budget, exposed `--max-imports N` (default `4096`) on `check` and `extract`, returned exit `3` (`IMPORT_LIMIT_EXCEEDED`) on exhaustion (never `MISSING_MODULE`), updated the `--help` banner to `F1–F2`, and added neighboring-size (`--max-imports 3` passing on `3` distinct + `1` duplicate import vs. exit `3` on `4` imports) + genuinely missing-import (`MISSING_MODULE`, exit `1`) tests to `tests/extraction.sh`.
3. **Tighten extraction certification & erasure transparency (`D3`):**
   - Strengthened `Feijoa.CLI.extractFromFiles_sound` (and its pin in `Audit.lean`) to 7 clauses, binding `parseQualifiedEntry entry = some (out.entryDecl.mod, out.entryDecl.source.name)`, `allowErasedAssumptions = false → out.entryDecl.assumptions = []`, and `out.leanSource = emitLeanModuleWith ... verify out.prog`.
   - Added polymorphic structural `hasErasedInputPreconds` + `emitLeanModuleWith` provenance headers (`entry`, `assumptions`, `erased-input-preconditions`, `mode`), `--json` assumption/precondition fields, default `ENTRY_HAS_ASSUMPTIONS` rejection (opt-in `--allow-erased-assumptions`), and tests covering in-domain (`[10, 10, 10]`) vs. erasure-only (`[10, 20, 500000]`) `transportCert` calls, `Conditional.witness`/`Conditional.clean`, `AxExport.bad`, and same-typed `Examples.SameType.fZero` vs. `fOne`.
4. **Bidirectional annotation regression pair (Finding 1):** Added `HasType .nil [] .nil (.fst (.pair .zero .zero)) .nat` + `∀ fuel, checkDecl fuel .nil ⟨.nat, .defDecl (.fst (.pair .zero .zero))⟩ = .error .cannotInfer := rfl` in `FeijoaTests/Negative.lean` paired with annotated `fst ((zero, zero) : Sigma (x : Nat) * Nat)` passing in `FeijoaTests.lean`.

**Exit gate (concluded 2026-11-22):** `D1`–`D3` closed in [docs/capability-map.md](docs/capability-map.md#4-open-defects), `45/45` signature pins + required-theorem inventory + full inter-layer DAG gate green under `scripts/verify.sh` (`0` warnings, `0` forbidden axioms, `0` hygiene/DAG violations), and all new positive/negative and CLI tests passing.

---

### Phase 3: Fragment `F3` — Tarski Universes, `Glue`, and Computational Univalence (`M3.0`–`M3.7`)

**Entry gate (cleared 2026-11-22):** [PoC 6](docs/experiments/poc6-ua-extract.md) validated single-universe `Glue` + Angiuli et al. §2.11 `com_glue` residualization (`1.00×` hand-written `CoreIR`, `4.39–4.56 ns/call`, `[propext, Quot.sound]`, `0` dependent casts). Full formal specification is in [docs/design/rule-sheet.md](docs/design/rule-sheet.md#3-fragment-f3-predicative-tarski-universes-glue-and-univalence).

**Sequenced milestones (every commit keeps `scripts/verify.sh` green, `0` `sorry`):**
1. **`M3.0`–`M3.1` — `F3` Syntax, Rules, Kernel & `IsF2Sig` Model Staging (`Feijoa/Syntax/`, `Rules/`, `Kernel/`, `Model/`):**
   - Add well-scoped `Ty` (`U l`, `El a`, `Glue φ T e B`) and `Tm` (`cEmpty l`..`cNat l`, `cU l j` with `j < l`, `cSum`/`cPi`/`cSigma`/`cPathP`/`cGlue`, `lift`, `glue`, `unglue`), substitution laws (`0` casts), and `comGlueReduct` (Angiuli et al. §2.11) + `comUReduct` (Angiuli et al. §2.12 via `cGlue (α ∨ r = r')`).
   - Implement `F3` declarative judgments, stability, inversion, `whnfTy`/`whnfTm`/`convTy`/`convTm`, bidirectional `inferType`/`checkType`/`checkDecl` soundness (`[propext, Quot.sound]`), and explicitly scope the existing `F2` 0-dimensional PER model to `IsF2Sig` until `M3.7` so `F2` consistency stays verified throughout.
2. **`M3.2` — `F3` Kernel Positive & Negative Test Suite (`FeijoaTests.lean`, `FeijoaTests/Negative.lean`):**
   - Positive tests: `U 0 : U 1`, `El`/`lift` equations, `Glue`/`glue`/`unglue` face/β/η, `com` in `Glue` (`ua negEquiv` flipping `true`/`false`), `com` in `U 0`, `coe` in `Π` along `ua`.
   - Mandatory negative tests: `cU 0 0` / `U 0 : U 0` (`INVALID_UNIVERSE_LEVEL`), level mismatches, Girard-style self-membership, invalid `Glue` equivalence, `glue` boundary mismatch, and `com`-in-`Glue` fuel exhaustion.
3. **`M3.3` — `F3` `V1` Front End & ADR-07 Parser Checkpoint (`Feijoa/Frontend/`):**
   - Add `F3` surface syntax (`U`, `El`, `lift`, `cEmpty`..`cU`, `Glue`, `cGlue`, `glue`, `unglue`) and re-prove `checkCharModules_sound` / `CLI.checkFiles_sound`. Evaluate ADR-07 budget (`≤ ~1,450` LOC direct LL(1) vs. untrusted parser + verified canonical AST validator).
4. **`M3.4` — Checked `examples/Univalence.fj` & `examples/NatBinUA.fj` (Zero Assumptions `[]`):**
   - Derive `hfiber`, `isContr`, `Equiv`, `idEquiv`, `ua`, `negEquiv`, `negByUA`, and `Nat ≃ BinNat` transport purely in `.fj` source files with empty assumption lists `[]`.
5. **`M3.5` — `F3` Static `Glue`/`ua` Residualization & ANF `letIn` (`Feijoa/Extract/`, `tests/extraction.sh`):**
   - Graduate PoC 6's `com_glue` residualizer, `CoreIR.letIn` ANF sharing, `El` type-erasure decoding (restricting `F2`'s `com_refutable_extRel` strictly to dimension-invariant type lines), and opt-in `--lift-bool` (keeping `[propext, Quot.sound]`).
   - **Decisive `F3` product exit test:** check `examples/Univalence.fj` (`assumptions: []`), prove `extract_sound` relates `negByUA` to `CoreIR` on **both** `true ↦ false` and `false ↦ true`, verify `--verify` (`rfl`), and compile & run standalone native binaries for `negByUA` (both inputs) and unbounded `Nat`/`BinNat` transport.
6. **`M3.6` — Production Benchmarks & `F3` Product Closeout:**
   - Measure compiled CLI timings on `Univalence.fj`, repeated-import graphs, and wider independent face constraints (`R4` DNF watchpoint), plus native `negByUA` vs. direct `neg`. Update `docs/capability-map.md`, `docs/research-log.md`, `PLAN.md`, and `README.md` (separating `F3` product verification from `M3.7` consistency).
7. **`M3.7` — `F3` Semantic Universe Model & Consistency (`Feijoa/Model/`):**
   - Evaluate Route 1 (Kripke open-dimension cubical PER) vs. Route 2 (`HEq` fibrant presheaves from PoC 1) vs. Route 3 (optional Mathlib `FeijoaModel` package, ADR-12) and re-establish closed `Empty` consistency and ground adequacy for full `F3`.

**Exit gates (tracked separately per review guidance):**
- *`F3` product gate (`M3.6`):* `examples/Univalence.fj` checks with empty assumption list `[]`; `feijoa extract` relates `negByUA` to both Boolean outcomes in `CoreIR` and compiles `negByUA` (flipping both bits) and `Nat`/`BinNat` transport to standalone native binaries passing `tests/extraction.sh`; `cU 0 0` / `U 0 : U 0`, Girard encodings, and bad `Glue`/`glue` terms fail in `FeijoaTests/Negative.lean`.
- *`F3` consistency gate (`M3.7`):* `Feijoa.Model.consistency` and `adequacy_nat` hold for full `F3` signatures without `IsF2Sig` restriction, with any model axioms explicitly audited in `Feijoa/Audit.lean`.

---

### Phase 4: Fragment `F4` (v1 Completion) & Path to `V2`

**v1 completion deliverables (`F4`):**
1. **Circle HIT (`S¹`):** `base`, `loop`, `S1Rec` (computing on `base`, `loop`, `fhcom`), plus checked `examples/Circle.fj` (winding number / `Ω¹(S¹) ≃ ℤ` over `Nat`/`Int`).
2. **`List A` and unbounded list extraction:** Built-in `List` with `listRec`, `CoreIR.listFold`, verified JSON list codec, and checked `append` with length path proof extracted natively.
3. **Optional Swan `Id` (ADR-13):** Add only if `F3` `Equiv`/`Univalence` authoring shows judgmental `J` is needed; reuses `F2`'s cofibration `∧`.
4. **Annotated bidirectional completeness (`L5`):** Define the explicit bidirectional checking/synthesis discipline (`BidirectionalCheck`/`BidirectionalSynth`, distinguishing synthesizing forms from checking-only introductions like `pair`/`inl`/`inr`/`plam`/`split`/`abort`) and prove completeness over that annotated fragment (`∃ fuel, checkDecl ... = .ok ...`)—or prove an annotation-inserting elaboration theorem mapping declarative `HasType` derivations into accepted annotated terms. *(Note: unrestricted completeness over raw declarative derivations is false for the present checker because e.g. `fst (pair zero zero)` is declaratively well typed yet rejected with `.error .cannotInfer` for every `fuel`; adding `ann` makes `fst ((zero, zero) : Sigma (x : Nat) * Nat)` pass.)*

**Post-v1 (`V2` / `V3`):**
- Certifying `V2` elaborator (implicit arguments, scoped metavariables, Miller pattern unification, surface `match` → eliminators, transport-based `rewrite`, batch tactics) validated by the `V1` verified checker.
- Universe polymorphism (level variables + constraints, following Loquat `D5-Lvl`).
- `V3` LSP server, revalidated module caches, and certified-program library tooling (proof transfer, certificate rendering).

---

## Risk register

| Risk | Severity | Current status & active signal | Mitigation / Fallback |
| --- | --- | --- | --- |
| **R1: Dimension-indexed fibrant universe model (`F3`)** | High | **Active for `F3`:** `F1`–`F2` 0-dimensional cubical PER succeeded Mathlib-free (`[propext, Quot.sound]`), but `ua`/`Glue` requires non-constant dimension-indexed families | Keep `F3` checker soundness and extraction unblocked by `Feijoa/Model` (ADR-03); evaluate `HEq` presheaf families (PoC 1) vs. optional Mathlib model-only package (ADR-12) |
| **R2: Dual-scope binder churn (`Fin` vs. `Nat`)** | Low | **Mitigated through `F3`:** Well-scoped `Fin` needed `0` dependent casts across `F1`–`F2` mainline and PoC 6's `F3` `Glue` prototype | Monitor only if `F4` HITs or universe-polymorphic telescopes introduce arithmetic index casts (`n + k`) |
| **R3: Direct parser/elaborator proof burden slows grammar iteration** | Medium | **Active checkpoint at `F3`:** `Feijoa/Frontend/Parser.lean` reached `1,150` LOC in `F2` (crossing the `~1,000` LOC watch-threshold) | Keep direct LL(1) verification if `F3` syntax stays under `~1,400` LOC, or split early into untrusted parser + verified canonical AST validator preserving `checkFiles_sound` Clause 4 (ADR-07) |
| **R4: Face-decider DNF expansion or nested `Glue` face splits slow checking** | Medium | **Watch in larger libraries & `F3`:** `NatAdd`/`Path`/`NatPaths` check in `3.5–23.3 ms` CLI wall time, and `C.map eqc` cut 5D splits `17.9×`, but DNF conjunction distribution can grow exponentially on wider independent face constraints | Measure repeated imports and wider independent face constraints on production `Cof.lean`; add face-keyed conversion memoization or lazy neutral trees if `F3` `Glue` checks exceed `~5 ms` |
| **R5: `Glue`/`com` residualization code blowup or dynamic universe paths** | Low | **Mitigated by PoC 6:** ANF `letIn` sharing held `natAddViaUA` to `1.00×` hand-written size (`4.39 ns/call` native) | Port ANF `letIn` and opt-in `--lift-bool` into mainline `F3` `Residualize.lean`; fall back to verified interpreter backend only if real workloads need unbounded dynamic `ua` |
| **R6: Scope creep into tactics, LSP, or Mathlib-scale libraries before v1 ships** | Medium | **Active:** Enforce v1 non-goals through `F3`–`F4` | Enforce v1 non-goals ([docs/vision.md](docs/vision.md#explicit-non-goals-for-version-1)) and work-selection order ([docs/organization.md](docs/organization.md#work-selection-order)) |
| **R7: Audit drift (unpinned theorem signatures, missing theorems, or DAG bypasses)** | Medium | **Mitigated (`M2.6`, 2026-11-22):** `45/45` headline declarations carry matching explicit signature pins + `REQUIRED_THEOREMS` check in Gate `[4/7]`, and Gate `[5/7]` mechanically enforces every inter-layer DAG edge across all `43` mainline Lean files | Extend `REQUIRED_THEOREMS`, `Audit.lean` pins, and `ALLOWED_LAYER_IMPORTS` as `F3`–`F4` theorems and modules land |

## Immediate next steps

1. **Execute `M3.0`–`M3.1` (Phase 3 — `F3` Syntax, Rules, Kernel & `IsF2Sig` Model Staging):** add predicative Tarski universes `U l`/`El`/`lift`/level-indexed codes (ADR-10), `Glue`/`glue`/`unglue`, Angiuli et al. §2.11–§2.12 `com` in `Glue` and `U l`, bidirectional kernel soundness (`[propext, Quot.sound]`), and `IsF2Sig` staging for the existing `F2` PER model.
2. **Execute `M3.2`–`M3.4` (`F3` Negative Tests, `V1` Front End & `examples/Univalence.fj`):** verify universe-cycle / Girard / bad-`Glue` rejections, add `F3` surface syntax (evaluating the ADR-07 parser checkpoint at `~1,450` LOC), and check `examples/Univalence.fj` (`Equiv`, `ua`, `negByUA`) and `examples/NatBinUA.fj` with empty assumption lists `[]`.
3. **Execute `M3.5`–`M3.6` (`F3` Verified `Glue`/`ua` Extraction & Benchmarks):** graduate [PoC 6](docs/experiments/poc6-ua-extract.md)'s `com_glue` residualizer + ANF `letIn` sharing + `--lift-bool`, prove `extract_sound` on `negByUA` flipping both Boolean bits from `.fj` source through `CoreIR` to standalone native execution, and benchmark `Univalence.fj` + wider face constraints (`R4`).
4. **Execute `M3.7` (`F3` Semantic Universe Model & Consistency):** evaluate Kripke open-dimension cubical PER vs. `HEq` fibrant presheaves vs. optional Mathlib `FeijoaModel` (ADR-12) to re-establish closed `Empty` consistency and ground adequacy for full `F3` without `IsF2Sig`.
