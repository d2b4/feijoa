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
    P4["Phase 4: F4 & v1 Release\n(S1, List, L5 Completeness,\nM4.7–M4.8 Hardening)"]
    PoC7["PoC 7 Gate (M5.0)\n(V2 Certifying Elab &\nSkeleton Validator)"]
    P5["Phase 5: V2 Ergonomic Front End\n(M5.1–M5.5: Implicits, Miller Metas,\nmatch, HoTT rewrite, Ω¹(S¹) ≃ ℤ)"]
    PoC8["PoC 8 Gate (M6.0)\n(coeSusp/coeTrunc,\ntruncSqTy, 2-Cocycle)"]
    P6["Phase 6: F5 Parameterized HITs\n(M6.1–M6.4: Susp A, π₂(S²) ≠ 0,\nTrunc A, Non-Splitting)"]
    P7a["Phase 7a Speedup\n(8.72× Conv.lean)"]

    P0 --> P1 --> PoC5 --> P2 --> PoC6 --> P3 --> P4 --> PoC7 --> P5 --> P7a --> PoC8 --> P6
```

---

### Phase 0: Architectural De-Risking (PoCs 1–4 & Owner Decisions)

**Goal:** Resolve every lock-in architectural choice with measured Lean 4 evidence before writing mainline `F1` code.

**Parallel tracks:**
1. **Run [PoC 1](docs/pocs.md#poc-1-cubical-presheaf-model-ergonomics-in-lean-4)** (Lean cubical presheaf model ergonomics, diagonal path restriction, `cast` overhead) → informs **ADR-03** & **ADR-12**.
2. **Run [PoC 2](docs/pocs.md#poc-2-binder-and-syntax-representation-shootout)** (well-scoped `Fin` vs. unscoped `Nat` dual-scope syntax and `subst_dsubst_comm`) → decides **ADR-06**.
3. **Run [PoC 3](docs/pocs.md#poc-3-end-to-end-annotated-fj-file-checker-with-soundness)** (total `V1` parser + `checkFiles_sound` on a 2-file `.fj` program) → decides **ADR-07**.
4. **Run [PoC 4](docs/pocs.md#poc-4-unbounded-nat-extraction-and-self-certifying-lean-emission)** (`CoreIR` + unbounded `Nat` extraction + self-certifying Lean emission + verified JSON codec) → informs **ADR-11**.
5. **Review initial working assumptions** in [docs/vision.md](docs/vision.md#current-working-assumptions-validated-through-v1-f1f4-open-to-revision-for-v2) against the empirical data collected in PoCs 1–4, updating [docs/decisions.md](docs/decisions.md) and [docs/research-log.md](docs/research-log.md).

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

**Sequenced milestones (`M3.0`–`M3.7` ALL CONCLUDED 2026-11-23):**
1. **`M3.0`–`M3.1` (concluded) — `F3` Syntax, Rules, Kernel & `F2` Model Staging (`Feijoa/Syntax/`, `Rules/`, `Kernel/`, `Model/`):**
   - Added well-scoped `Ty` (`U l`, `El a`, `Glue φ T e B`) and `Tm` (`cEmpty l`..`cNat l`, `cU l j` with `j < l`, `cSum`/`cPi`/`cSigma`/`cPathP`/`cGlue`, `lift`, `glue`, `unglue`), substitution laws (`0` casts), and `comGlueReduct` (Angiuli et al. §2.11) + `comUReduct` (Angiuli et al. §2.12 via `cGlue (α ∨ r = r')`).
   - Proved full `F3` declarative judgments, stability, inversion, `whnfTy`/`whnfTm`/`convTy`/`convTm`, and bidirectional `inferType`/`checkType`/`checkDecl` soundness (`[propext, Quot.sound]`).
2. **`M3.2` (concluded) — `F3` Kernel Positive & Negative Test Suite (`FeijoaTests.lean`, `FeijoaTests/Negative.lean`):**
   - Verified positive tests (`U 0 : U 1`, `El`/`lift` equations, `Glue`/`glue`/`unglue` face/β/η, forward & reverse `com` in `Glue` flipping `true`/`false`, `com` in `U 0`, `coe` in `Π` along `uaNeg`) and mandatory negative tests (`cU 0 0` / `INVALID_UNIVERSE_LEVEL`, level mismatches, Girard self-membership, invalid `Glue` equivalence, `BAD_GLUE_BOUNDARY`, `GLUE_EQUIV_MISMATCH`, and `com`-in-`Glue` fuel exhaustion).
3. **`M3.3` (concluded) — `F3` `V1` Front End & ADR-07 Parser Checkpoint (`Feijoa/Frontend/`):**
   - Added `F3` surface syntax (`U`, `El`, `lift`, `cEmpty`..`cGlue`, `Glue`, `glue`, `unglue`) and re-proved `checkCharModules_sound` / `CLI.checkFiles_sound`. Cleared the ADR-07 budget at `1,449` LOC (`Feijoa/Frontend/Parser.lean`).
4. **`M3.4` (concluded) — Checked `examples/Univalence.fj` & `examples/BinNat.fj` (Zero Assumptions `[]`):**
   - Derived `hfiber`, `isContr`, `Equiv`, `idEquiv`, `ua`, `negEquiv`, `uaNeg`, `negByUA`, `negByUARev`, 4 β-theorems, `dynUA`, `dynNatUA` in [`examples/Univalence.fj`](examples/Univalence.fj) (`19` decls) and `conn0`/`conn1`/`haEquiv`/`ParityNat`/`parityEquiv`/`uaParity`/`natAddViaParity` in [`examples/BinNat.fj`](examples/BinNat.fj) (`3` modules, `45` decls), all with `assumptions: []`.
5. **`M3.5` (concluded) — `F3` Static `Glue`/`ua` Residualization, ANF `letIn` & `--lift-bool` (`Feijoa/Extract/`, `tests/extraction.sh`):**
   - Added `Feijoa/Extract/Reduce.lean` (zero `Kernel` imports, open `defDecl`-only `TyRed`/`TmRed`, `stripFresh0Aux` refuting `∀ i. (i = 0 ∨ i = 1)` via `CofEntails.all_fresh`, `tryUnshiftTm0`, `tryUnshiftTyVar0`), `EShape`-indexed `ExtRelSh` restricting `com_refutable_extRelSh` strictly to `A'.isF2Skeleton = true`, `com_glue`/`com_pi`/`com_sigma`/`com_u` residualization, `IRExpr.letIn` sharing, and opt-in `--lift-bool` (`extractToIRWith_sound_erased` & `extractWith_sound` in `[propext, Quot.sound]`).
   - Verified `--verify` (`rfl`) and standalone zero-import native C execution on `negByUA`, `negByUARev`, `natAddViaParity` (`[500000, 1] -> 500001`), and `dynUA --lift-bool`, plus `LIVE_CUBICAL_OP` rejection of strict `dynUA` and `dynNatUA --lift-bool`.
6. **`M3.6` (concluded) — Production Benchmarks & `F3` Product Closeout:**
   - Benchmarked compiled CLI `feijoa check --json` (`NatAdd.fj` `3.88 ms`, `Path.fj` `24.33 ms`, `NatPaths.fj` `33.19 ms`, `Univalence.fj` `41.04 ms`, `BinNat.fj` `134.17 ms`), 50-module diamond graph (`8.07 ms`), `R4` DNF scaling (`k = 1..9`, `2.54–25.42 ms` up to `512` cubes), and native C `negByUA` (`1.80 ns/call` vs. `1.78 ns/call` direct `notBool`, `1.01×`) and `natAddViaParity` (`4.82 ms` on `[500000, 1]`).
7. **`M3.7` (concluded 2026-11-23) — `F3` Semantic Universe Model & Consistency (`Feijoa/Model/`):**
   - Executed Route 1 (Mathlib-free Kripke open-dimension Cartesian cubical PER across `Feijoa/Model/{Presheaf,Step,Universe,Kan,Interp,Soundness}.lean`, `18,118` LOC), retiring `CubicalPer.lean`, temporary `f3 : Bool` / `SigWfF2` staging, and the 4 Swan-regularity-colliding discrete `*_fhcom` push-through rules.
   - Proved full `F3` `sigWf_sound`, `consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`/`nat`/`nat_eq`, `path_bool_disjoint`, `universe_level_disjoint`, and `path_empty_bool_disjoint` strictly within `[propext, Quot.sound]` (`50/50` pinned headline theorems in `Feijoa/Audit.lean`, `48/50` `[propext, Quot.sound]`).

**Exit gates (BOTH CONCLUDED 2026-11-23):**
- *`F3` product gate (`M3.6` — **CONCLUDED 2026-11-23**):* `examples/Univalence.fj` and `examples/BinNat.fj` check with empty assumption lists `[]`; `feijoa extract` relates `negByUA`, `negByUARev`, `natAddViaParity`, and `dynUA --lift-bool` to `CoreIR` (`[propext, Quot.sound]`), self-certifies via `--verify` (`rfl`), and compiles standalone native binaries passing `tests/extraction.sh`; `cU 0 0` / Girard encodings / bad `Glue` / strict `dynUA` / `dynNatUA --lift-bool` fail in `FeijoaTests/Negative.lean` and `tests/extraction.sh`.
- *`F3` consistency gate (`M3.7` — **CONCLUDED 2026-11-23**):* `Feijoa.Model.consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`, `adequacy_nat`, `adequacy_nat_eq`, `path_bool_disjoint`, `universe_level_disjoint`, and `path_empty_bool_disjoint` hold for full `F3` signatures without restriction, strictly within `[propext, Quot.sound]` (zero `Classical.choice`, Mathlib-free), pinned in `Feijoa/Audit.lean` (`50/50`) and verified on checked univalent `f3Sig`.

---

### Phase 4: Fragment `F4` (v1 Completion — `M4.0`–`M4.6`) & Path to `V2`

**Settled `F4` decisions:** Kept direct LL(1) verification in `Feijoa/Frontend/Parser.lean` through `F4` (ADR-07), deferred Swan's `Id` to post-v1 (ADR-13), modularized `Feijoa/Model/{Kan,Interp}` before adding `F4` formers (`M4.0`), and separated `L5` fuel monotonicity + annotated bidirectional completeness from full Sterling–Angiuli open conversion normalization.

**Sequenced milestones (`M4.0`–`M4.6` ALL CONCLUDED 2026-11-23):**
1. **`M4.0` (concluded 2026-11-23, `08a6361`) — Model Modularization & Prep (`Feijoa/Model/{Kan,Interp}/`):**
   - Split `Feijoa/Model/Kan.lean` (`8,671` LOC) into `Feijoa/Model/Kan/{Base,PiSigmaPath,Glue,Universe,Equations}.lean` + thin re-export barrel `Kan.lean`, and split `Feijoa/Model/Interp.lean` (`4,704` LOC) into `Feijoa/Model/Interp/{Base,Core,F3,Main}.lean` + thin re-export barrel `Interp.lean`, keeping incremental builds fast (`~2–4 s`) with zero behavioral or audit change.
2. **`M4.1` (concluded 2026-11-23, `d6ba814`) — `List A` Core, Kernel & Semantic Model (`Syntax/`, `Rules/`, `Kernel/`, `Model/`):**
   - Added `Ty.list`, `Tm.{nil,cons,listRec,cList}`, `TRen.listMotive`, `TSub.listStep`, `Tm.tsubst3`, full `Rules` (`list`, `nil`, `cons`, `listRec`, `com_list_{nil,cons}`, `fhcom_{nil,cons}`, `el_cList`, `lift_cList`), `Stability`, `Inversion`, `Kernel/{Eval,Conv,Check}`, and `Model` (`ListPerN`, `ListPer`, `semTyAt_list`, `com_list`, `adequacy_list`, `adequacy_list_eq`, `list_nil_cons_disjoint`), pinned in `Audit.lean`.
3. **`M4.2` (concluded 2026-11-23, `97369fc`) — `List A` Front End, Extraction & `examples/List.fj` (`Frontend/`, `Extract/`, `examples/`, `tests/extraction.sh`):**
   - Added `List`/`cList`/`nil`/`cons`/`listRec` to `V1` LL(1) `Frontend` (`checkCharModules_sound`), added `DataTy.list`, `IRTy.list`, `IRExpr.{nil,cons,listFold}`, tail-recursive `listFoldHost`, verified `List` JSON `[...]` codec round-trip, and `Residualize` lowering (`extractWith_sound`). Authored zero-assumption [`examples/List.fj`](examples/List.fj) (`Examples.ListOps`: `length`, `append`, `map`, `reverse`, `flatten`, `append_length`, `length_map`, `certAppend`) and verified `--verify` (`rfl`) + standalone native C execution (including a 20,000-element `mapSucc` O(1)-stack test).
4. **`M4.3` (concluded 2026-11-23, `adb08fd`) — Circle HIT `S¹` Core, Kernel, Kan Model & `circle_loop_ne_refl` (`Syntax/`, `Rules/`, `Kernel/`, `Model/`, `Extract/`, `Audit.lean`):**
   - Added `Ty.s1`, `Tm.{base,loop,s1Rec,cS1}`, `loop_zero`/`loop_one`, `s1Rec_{base,loop,fhcom}`, `com_s1` → `fhcom`, `el_cS1`, `lift_cS1` across `Syntax`, `Rules`, `Kernel`, `Extract/{Reduce,Residualize,EmitLean}`, and the constructive Kan presheaf model (`S1Rel`/`S1Exp`, `S1Per`, `kanTy_s1`, `s1Rec_ind_ok`), proving **`Feijoa.Model.circle_loop_ne_refl`** (`¬ TmEq S [] .nil (.plam (.loop (.var 0))) (.plam .base) (.pathP .s1 .base .base)`) via `S1Eval`/`S1Rel_cochain` strictly within `[propext, Quot.sound]`, pinned in `Feijoa/Audit.lean`.
5. **`M4.4` (concluded 2026-11-23, `d376508`) — Circle HIT `S¹` `V1` Front End, `examples/Circle.fj` & Native Winding Extraction (`Frontend/`, `examples/`, `tests/extraction.sh`):**
   - Added `S1`/`cS1`/`base`/`loop`/`s1Rec` across `Lexer`, `AST`, `Grammar`, `Parser` (`1,582` LOC), and `Resolve`. Authored zero-assumption [`examples/Circle.fj`](examples/Circle.fj) (`Examples.Circle`, `4` modules / `76` declarations: `Int := Sum Nat Nat`, `succPredIntEquiv` via `haEquiv`, `uaSuccInt`, `helix : S1 -> U 0`, `winding : PathP (_. S1) base base -> Sum Nat Nat`, judgmental theorems `winding_{refl,loop,invLoop,loop2,cancel}`, and extractable entries `wind{Refl,Loop,InvLoop,Loop2,LoopCancel,Choice}`), verified `--verify` (`rfl`) + standalone native C execution + `PATH_BOUNDARY_MISMATCH` and `LIVE_CUBICAL_OP` CLI diagnostics.
6. **`M4.5` (concluded 2026-11-23, `742fe12`) — Layer `L5`: Fuel Monotonicity & Annotated Bidirectional Completeness (`Feijoa/Kernel/Complete.lean`):**
   - Added `OutcomeLe` fuel-refinement preorder (`Outcome.lean`), proved fuel monotonicity across every kernel algorithm (`whnfTy_mono`, `whnfTm_mono`, `convTy_mono`, `convTm_mono`, `convNeut_mono`, `checkTyWf_mono`, `bidir_mono`, `inferType_mono`, `checkType_mono`, `checkDecl_mono`, `checkSig_mono`), defined fuel-free `BidirTyWf`/`BidirSynth`/`BidirCheck`/`BidirDecl`/`BidirSig` with soundness (`BidirSig_sound`) and completeness (`checkDecl_complete`, `checkSig_complete`), proved direct conversion-free canonical β-normal completeness (`canonSig_complete`), and formally proved the bidirectional annotation boundary counterexample (`unannotated_beta_redex_hasType` + `unannotated_beta_redex_uncheckable`). All `11` headline `L5` theorems pinned in `Feijoa/Audit.lean` strictly within `[propext, Quot.sound]` (`65/65` pins total).
7. **`M4.6` (concluded 2026-11-23, `a33ff5a`) — v1 Closeout, Benchmarks & Documentation:**
   - Updated `Main.lean` banner and standing/design docs for v1 completion and measured compiled CLI checking and native C extraction benchmarks.
8. **`M4.7` (concluded 2026-11-23, `5de52a8` / `a6deff3` / `54fa5d4` / `M4.7d`) — Post-Review v1 Hardening (Audit Findings 1–4, Strict Codecs, Reproducible Benchmarks & Modular Tests):**
   - **`M4.7a` (`5de52a8`) — Semantic & internal failure of UIP on `S¹`:** Upgraded `S1Rel_cochain` to cube-natural `S1Rel_cochain_nat` and proved **`Feijoa.Model.circle_loop_refl_path_empty`** (`∀ p, ¬ HasType S [] .nil p (.pathP (.pathP .s1 .base .base) (.plam (.loop (.var 0))) (.plam .base))`, strictly `[propext, Quot.sound]`, pinned in `Audit.lean`); added zero-assumption object-language proof **`Examples.Circle.loop_ne_refl : Pi (p : PathP (_. PathP (_. S1) base base) loopPath reflBase) -> Empty`** in [`examples/Circle.fj`](examples/Circle.fj) (cleanly separating the three circle claims: judgmental `circle_loop_ne_refl`, higher-path separation / `¬ UIP` `circle_loop_refl_path_empty` + `loop_ne_refl` both proved in v1, and full loop-space equivalence `Ω¹(S¹) ≃ ℤ` queued as post-v1 library work).
   - **`M4.7b` (`a6deff3`) — Verified decoded erased-input preconditions:** Replaced the syntactic `tyContainsPathP` heuristic with `ExtractedProg.shape` (from the exact `extNormTy` + `eraseCoreShape` pass used for lowering) and `EShape.hasErasedInput`; proved **`Feijoa.Extract.extractToIRWith_noPreconds_sound`** (strictly `[propext, Quot.sound]`) and strengthened **`Feijoa.CLI.extractFromFiles_sound`** so `hasErasedInputPreconds = false` certifies unconditional input validity for every runtime host argument tuple via `ApplyNoPrecond`; added unit + CLI regressions for direct, `El (cPi ...)`-decoded, nested-`Sigma`, and `El (cBool 0)` spellings across JSON, `--verify`, and standalone modes.
   - **`M4.7c` (`54fa5d4`) — CLI I/O diagnostics & strict RFC 8259 JSON:** Caught import-file `IO.Error` in `Main.lean` (`loadImportsIO` returns exit `2` + structured `IO_ERROR` JSON with failing path), escaped the full RFC 8259 §7 control-character range (`U+0000`–`U+001F`) in `Feijoa/CLI/Diagnostics.lean`, and enforced strict RFC 8259 §6 unsigned integers (rejecting leading zeros `00`/`03`) consistently in both `Feijoa/Extract/Codec.lean` (preserving round-trip theorems in `[propext, Quot.sound]`) and `Feijoa/Extract/EmitLean.lean` standalone prelude.
   - **`M4.7d` (`897c622`) — Reproducible benchmarks, modular tests & single-source docs:** Added [`scripts/bench.sh`](scripts/bench.sh) (reproducing all `feijoa check` timings, standalone native C runs, and alternating hot-loop `negByUA` vs `notBool` comparison), modularized `FeijoaTests.lean` (`217.16 s` monolithic) into dependency-grouped submodules, and consolidated single-source doc ownership across `README.md`, `docs/vision.md`, `docs/capability-map.md`, `docs/organization.md`, `docs/research-log.md`, and `docs/design/*.md`.
9. **`M4.8` (concluded 2026-11-23, `1539d88`) — v1.0.1 Polish, `rule-sheet.md` Specification-Fidelity Audit & `70×` Faster `Extract` Tests:**
   - Audited [docs/design/rule-sheet.md](docs/design/rule-sheet.md) line-by-line against `Feijoa/Rules/Judgments.lean` (fixing 6 doc-vs-code discrepancies across `glueTm`/`unglue`, structural `TyEq` injectivity rules, `Ty.isDiscreteHead`, `s1RecFhcomReduct`, and `S¹` scope) and synced `docs/design/{README,kernel}.md`, `AGENTS.md`, and `docs/organization.md`.
   - Replaced the two slow kernel-`rfl` `List Char` extraction test suites (`ExtractF1` `55.34 s` + `ExtractF2` `116.46 s` = `171.80 s`) with fast core-`Sig` `FeijoaTests/Extract.lean` (`2.45 s`, **`70×` faster**), cutting the parallel `lake test` critical path from `217.16 s` (monolithic) to `~50.5 s` (`4.3×` faster).

**v1 Exit gate (CONCLUDED 2026-11-23):** All `F1`–`F4` fragments verified across `54` mainline Lean modules (`61,203` LOC, `0` dependent syntax casts, `0` Mathlib dependencies, `0` warnings), all `67/67` signature-pinned headline theorems audited in `Feijoa/Audit.lean` (`65/67` strictly `[propext, Quot.sound]`, `2/67` allowlisted UTF-8 `String` CLI wrappers), `10` zero-assumption `.fj` example files verified end-to-end (including `Examples.Circle.loop_ne_refl`), reproducible `scripts/bench.sh` harness passing, and all 7 gates of `scripts/verify.sh` green.

---

### Phase 5: Version 2 (`V2`) — Certifying Ergonomic Elaborator, Tactics & `Ω¹(S¹) ≃ ℤ` (`M5.0`–`M5.5`)

**Goal:** Cut `.fj` authoring boilerplate dramatically (parameter telescopes, implicit arguments `{A : U 0}`, scoped cubical metavariables, `El`/`lift`/code coercion, `let`, `match`/structural recursion, and `by { ... }` batch tactics with HoTT-respecting `rewrite`) with **zero changes to the verified `F1`–`F4` kernel, model, or extractor**, backed by a small verified statement- and `def`-body-skeleton validator ([docs/design/v2-elaborator.md](docs/design/v2-elaborator.md), [ADR-15](docs/decisions.md#adr-15-certifying-v2-elaborator-and-verified-skeleton-validator)).

**Entry gate (CLEARED 2026-11-23):** [PoC 7](docs/experiments/poc7-v2-elab.md) (`M5.0`, `Feijoa/Experiments/V2ElabCore.lean` + `V2Elab.lean`) validated certifying `V2 → V1` elaboration (`70.9%` LOC reduction, `1.041×–1.073×` overhead, `[propext]`/`[propext, Quot.sound]`, `--emit-v1` → `V1`-strict round-trip, all 5 tampering/scope/face/hole negative tests rejected) and surfaced `V2Leaf`/`V2UnOp`/`V2BinOp` AST factoring to keep mainline `Validate.lean` and `ElabIR.lean` compact (`2–4 s` builds).

**Sequenced milestones (`M5.0`–`M5.5`):**
1. **`M5.0` (concluded 2026-11-23) — PoC 7 Gate (`Feijoa/Experiments/V2Elab{Core,}.lean`):**
   - Validated certifying `V2 → V1` elaboration + verified `checkV2ModMatches_sound` (`[propext]`) & `checkV2ModCore_sound` (`[propext, Quot.sound]`) across `NatPaths`, `ListOps`, and `CirclePart` (`23` decls) plus all 5 negative tests; recorded findings in [`docs/experiments/poc7-v2-elab.md`](docs/experiments/poc7-v2-elab.md) and validated ADR-15.
2. **`M5.1` (concluded 2026-11-23) — `V2` AST, Backwards-Compatible Parser, Canonical `V1` Printer & Verified Skeleton Validator (`Feijoa/Frontend/V2/{AST,Lexer,Parser,PrettyV1,Validate,Lower}.lean`):**
   - Added total fuel-bounded `V2` lexer/parser accepting 100% of existing `V1` `.fj` files (preserving `rec` as an identifier, `Examples.Path` module names, and tactic verbs as contextual identifiers) plus full `V2` syntax (`Param*`, `A -> B`, `A * B`, `Path`/`=`/`=[A]`, `let`, `match ... with ... end`, `by { ... }`, `_`, `?h`, `@f`), factored via `V2Leaf`/`V2UnOp`/`V2BinOp` (`1.4 s` incremental build).
   - Added public `Feijoa.Frontend.checkSModules`/`checkSModules_sound` in `Resolve.lean`, verified `checkV2ModMatches_sound` (`[propext]`), `checkV2ModsMatches_sound` (`[propext]`), `checkV2ValidatedModules_sound` (`[propext, Quot.sound]`), `checkV2CharModules_sound` (`[propext, Quot.sound]`), and `CLI.checkV2Files_sound` (all pinned in `Feijoa/Audit.lean`, `73/73` total); wired default `V2` `feijoa check`, `--v1-strict`, and `--emit-v1` in `Main.lean` with unit & CLI tampering/hole/tactic-in-`def` negative tests (`FeijoaTests/V2.lean`, `tests/extraction.sh`).
3. **`M5.2` (concluded 2026-11-23) — Implicit Arguments, `El`/`lift` Coercion, `let` & Scoped Cubical Metavariables (`Feijoa/Frontend/V2/{ElabIR,Unify,Elab}.lean`):**
   - Factored `ELeaf`/`EUnOp`/`EBinOp` IR (`ElabIR.lean` with 1-level outer-dispatch `ETm.beq` and pure `natToChars`), multi-module `GlobalInfo` table with exact `V1` visibility, `{x : A}` implicit insertion + `@f` override, bidirectional `El`/recursive `reifyCode`/`lift^k` coercion, dual `let` lowering (`usesVarInDepPos` guarding sharing beta-redex vs. dependent zeta-expansion), and optional `_` eliminator motives.
   - Scoped `(d, Φ, Γ)` `MetaStore`, face-monotonic Miller pattern unification (`faceMonotonic` via verified `Feijoa.Kernel.entailsDec`), postponed constraint queue with saved local contexts, `isUnsolvedTypeMeta` constructor refinement, and zero-guess `UNSOLVED_META` / `META_SCOPE_ESCAPE` / `META_FACE_ESCAPE` diagnostics + unit & CLI negative tests (zero changes to `Validate.lean`, `checkV2CharModules_sound` strictly `[propext, Quot.sound]`).
4. **`M5.3` (concluded 2026-11-23) — Surface `match`, Motive Inference, Structural Recursion & `V2` Extraction (`Feijoa/Frontend/V2/Elab.lean`, `Feijoa/CLI/Extract.lean`, `Main.lean`, `Feijoa/Audit.lean`):**
   - Compiled surface `match ... (return (x. C))? with ... end` across all 6 inductive/HIT types (`Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`) with depth-indexed `_m<depth>` motive inference and `_ih<depth>` structural self-recursion on `Nat`/`List` for **both** `def` AND `theorem`/`opaque` (including varying-accumulator `Nat -> Nat` patterns), rejecting non-decreasing / varying-param / unguarded self-calls with `NON_STRUCTURAL_RECURSION` and wrong branches with `BAD_MATCH` (zero changes to `Validate.lean`).
   - Factored `extractFromReport`/`extractFromReport_sound` in `Feijoa/CLI/Extract.lean`, added `extractV2FromFiles` + 9-clause **`Feijoa.CLI.extractV2FromFiles_sound`** (pinned in `Feijoa/Audit.lean` & `REQUIRED_THEOREMS`, `74/74` total, proving `V2ModsMatch` all the way through native C extraction), wired default `feijoa extract` through `V2` with `--v1-strict` fallback, and verified `--verify` (`rfl`) + standalone native C execution of `V2MatchExtract.certAdd` (`500000 + 1 -> 500001`) and `appendNat` (`[[1,2],[3,4,5]] -> [1,2,3,4,5]`).
5. **`M5.4` (concluded 2026-11-23) — Batch Cubical Tactics (`by { ... }`), HoTT `rewrite` & `--goals` Inspection (`Feijoa/Frontend/V2/Tactic.lean`, `Feijoa/CLI/Diagnostics.lean`, `Main.lean`):**
   - Added standalone callback-factored total tactic engine (`Tactic.lean`, `372` LOC) implementing all 12 tactics (`intro` term/dim `<i>`, `exact`, `refine`, `apply`, `rfl`, `sym`, `trans`, `ap`/`cong`, `split`, `cases`/`induction` across all 6 inductive/HIT types, and HoTT-respecting `rewrite p` / `rewrite <- p` emitting explicit `coe` with fuel-bounded subterm abstraction and self-loop/no-UIP guard rejecting UIP-assuming rewrites with `REWRITE_MOTIVE_ILL_TYPED`).
   - Added `feijoa check --goals` (human & RFC 8259 `--json` goal dumps reporting `(d, Φ, Γ)` context, open hole/tactic goals, and spans; exits `1` whenever open goals remain, runs full verified `checkV2Files` and exits `0` only if hole-free & valid), pretty-printed goal types in `TACTIC_FAILED`, strict batch rejection of `?h` (`UNSOLVED_HOLE`), and full unit + CLI + `--emit-v1` → `--v1-strict` tests (`V2M54` proving `add_comm` and `append_nil` via tactics, zero changes to `Validate.lean` or `Syntax/`–`Extract/`).
6. **`M5.5` (concluded 2026-11-23) — `V2` Flagship Library, Zero-Assumption `Ω¹(S¹) ≃ ℤ`, Reproducible Benchmarks & `V2` Closeout (`examples/v2/`, `scripts/bench.sh`, `tests/extraction.sh`, `FeijoaTests/V2.lean`):**
   - Authored ergonomic `examples/v2/` library (`Prelude.fj` `26` decls incl. polymorphic `ua`/`uaBeta`/`haEquiv`/`conn0`/`conn1`/constructive `isSetNat`; `NatList.fj` `21` decls rewriting `NatBase`+`NatPaths`+`List` in `50.3%` fewer code LOC using `match` and `by { induction ...; rewrite ... }` tactics; and **`LoopSpace.fj` proving the complete zero-assumption fundamental group of the circle `Ω¹(S¹) ≃ ℤ`** — `decode`, `decodeEncode`, `encodeDecode`, constructive `isSetInt`, and `def V2.LoopSpace.loopSpaceEquiv : Equiv (cPathP (_. cS1 0) base base) cInt`, `81` decls total with `assumptions: []`).
   - Fixed three real-world `V2` elaborator edge cases surfaced by `haEquiv` / `NatCode` / `isPropIntCode` (`zonkStep` unbounded AST depth, nested `match` preserving outer `activeRec?`, and `insertImplicits` returning folded `ty` when no implicit binders remain — zero edits to `Validate.lean` or `Syntax/`–`Extract/`).
   - Verified zero-trust multi-module `--emit-v1` → `--v1-strict` round-trip, `--v1-strict` rejection of `V2`-only syntax, `--verify` (`rfl`), and standalone native C execution of `V2.NatList.certAddComm` (`500000+1 -> 500001`), `V2.NatList.certAppend`, `V2.LoopSpace.windLoop2`, `V2.LoopSpace.windDecodePos3` (`+3`), and `V2.LoopSpace.windDecodeNeg2` (`-2`), plus `LIVE_CUBICAL_OP` rejection of open `windRoundTrip`.
   - Extended `scripts/bench.sh` with `V2` vs. `--v1-strict` comparison: default `V2` checking is actually **`0.575×–0.980×` faster** than `--v1-strict` on all 9 existing `V1` examples (`Circle.fj`: `114.98 ms` vs `179.50 ms`, `0.641×`) and **`0.464×–0.849×` faster** than `--emit-v1` → `--v1-strict` on `examples/v2/` (`Prelude.fj` `53.68 ms`, `NatList.fj` `72.54 ms`, `LoopSpace.fj` `Ω¹(S¹) ≃ ℤ` `1,216.42 ms`).

**Phase 5 (`V2`) Exit gate (concluded 2026-11-23):**
- All 10 existing `V1` `examples/*.fj` files pass both `feijoa check` (default `V2`) and `feijoa check --v1-strict` with identical checked signatures.
- All 3 `examples/v2/*.fj` files (`102` unique declarations total)—including zero-assumption **`Ω¹(S¹) ≃ ℤ`** (`V2.LoopSpace.loopSpaceEquiv`)—pass `feijoa check` (`assumptions: []`), round-trip cleanly via `feijoa check --emit-v1` → `feijoa check --v1-strict`, and extract runnable native C binaries via `feijoa extract` (verified by `--verify` `rfl` and standalone native C execution).
- `Feijoa/Audit.lean` pins all `74/74` headline theorems (`70/74` strictly within `[propext, Quot.sound]`, including `checkV2ModMatches_sound`, `checkV2ModsMatches_sound`, `checkV2ValidatedModules_sound`, and `checkV2CharModules_sound`, plus allowlisted UTF-8 `String` CLI wrappers `CLI.checkV2Files_sound` and 9-clause `CLI.extractV2FromFiles_sound`), `Feijoa/Syntax/`–`Feijoa/Extract/` remain completely untouched (`git diff --stat` empty since `M4.8`), all 8 categories of the mandatory `V2` negative suite ([docs/design/v2-elaborator.md](docs/design/v2-elaborator.md#8-mandatory-v2-negative-test-corpus)) pass, and all 7 gates of `scripts/verify.sh` are green.

---

### Phase 6 (`F5` Core Calculus Extensions — Parameterized Higher HITs: `Susp A` & `Trunc A`, `M6.0`–`M6.4`)

**Goal:** Extend Feijoa's verified Cartesian cubical core, Kripke presheaf model, `V1`+`V2` front ends, and static extractor with two parameterized higher inductive types — **Suspension `Susp A`** (`S² := Susp S¹`, `Susp Empty ≃ Bool`, `Susp Bool ≃ S¹`, and constructive `π₂(S²) ≠ 0`) and **Propositional Truncation `Trunc A`** (`‖A‖`, `isProp (Trunc A)`, `Trunc Empty → Empty`, `Trunc (Trunc A) ≃ Trunc A`, existential types, and semantic non-splitting `trunc_no_choice_bool`) — keeping `[propext, Quot.sound]`, zero dependent syntax casts, and all existing `F1`–`F4` + `V2` examples green.

**Entry gate (CLEARED 2026-11-23):** [PoC 8](docs/experiments/poc8-higher-hits.md) (`M6.0`) proved `evalDSub_mono`, `finVertPair_choice`, `cocycleMerid`/`surf_square_eq_one`, `ordered_prism_all16` (all 16 monotone `(r, r')` prism directions), `kuhn_cube3_boundary_zero`/`no_3cube_surf_to_refl` (`π₂(S²) ≠ 0`), and `TruncRel`/`SuspRel` separation strictly within `[propext, Quot.sound]`, locking dedicated `coeSusp`/`coeTrunc` + unconditional `com_susp`/`com_trunc` and `PathP`-encoded `truncSqTy` in [docs/design/rule-sheet.md](docs/design/rule-sheet.md#5-fragment-f5-parameterized-higher-inductive-types-susp-a-and-trunc-a).

**Sequenced milestones (`M6.0`–`M6.4` ALL CONCLUDED 2026-11-24):**
1. **`M6.0` (concluded 2026-11-23, `b1f808d`) — PoC 8 Report & `F5` Rule-Sheet Specification:**
   - Recorded [PoC 8](docs/experiments/poc8-higher-hits.md), updated [docs/pocs.md](docs/pocs.md), specified `Susp A` and `Trunc A` in [docs/design/rule-sheet.md](docs/design/rule-sheet.md#5-fragment-f5-parameterized-higher-inductive-types-susp-a-and-trunc-a), and locked `coeSusp`/`coeTrunc`, `truncSqTy`, and constructive 2-cocycle `π₂(S²) ≠ 0`.
2. **`M6.1` (concluded 2026-11-23, `6500dff`) — `Susp A` Core, Kernel, Semantic Model & Constructive `π₂(S²) ≠ 0`:**
   - Added `Ty.susp`, `Tm.{north,south,merid,suspRec,coeSusp,cSusp}`, `TSub.suspMerid`, `Ty.hasFhcom` (split from `Ty.isDiscreteHead`), `suspRecFhcomReduct`, `comSuspReduct`, and `coeSuspFhcomReduct` across `Syntax/`, `Rules/`, `Kernel/` (`Eval`, `Conv`, `Check`, `Complete`), `Extract/{Reduce,Residualize}`, and modular `Model/` (`Step`, `Universe`, `Kan/Susp.lean`, `Interp`, `Model/HitSoundness.lean`).
   - Proved and pinned in `Feijoa/Audit.lean` (`[propext, Quot.sound]`): `susp_empty_north_ne_south`, `susp_s1_surf_ne_refl`, and **`susp_s1_surf_refl_path_empty` (`π₂(S²) ≠ 0`)**; added `FeijoaTests/F5.lean` positive & negative suites.
3. **`M6.2` (concluded 2026-11-23, `d7d4bf3`) — `Susp A` `V1` + `V2` Front End, `examples/v2/Suspension.fj` & Extraction:**
   - Added `Susp`/`cSusp`/`north`/`south`/`merid`/`suspRec`/`coeSusp` across `Frontend/` (`V1` `checkCharModules_sound`) and `Frontend/V2/` (including `match`, `cases` tactic, and 6 adversarial `Validate.lean` bypass regressions in `FeijoaTests/V2.lean`).
   - Authored zero-assumption [`examples/v2/Suspension.fj`](examples/v2/Suspension.fj) (`68` transitive decls: `Susp Empty ≃ Bool`, `Susp Bool ≃ S¹`, `S² := Susp S¹`, `surf`, `coeSusp` over `uaNeg`, tactic proofs, `certSuspEmptyBit`, `openSuspBit`) and verified `--emit-v1` → `--v1-strict` round-trip, `--verify` (`rfl`), standalone native C execution, and `NOT_SUSP`/`PATH_BOUNDARY_MISMATCH`/`LIVE_CUBICAL_OP` CLI diagnostics in `tests/extraction.sh`.
4. **`M6.3` (concluded 2026-11-24, `2903f96`) — `Trunc A` Core, Kernel, Semantic Model & Non-Splitting:**
   - Added `Ty.trunc`, `Tm.{inTrunc,squash,truncRec,coeTrunc,cTrunc}`, `TSub.{inTruncSub,truncSquash}`, `truncSqTy`, `truncRecFhcomReduct`, `comTruncReduct`, and `coeTruncFhcomReduct` across `Syntax/`, `Rules/`, `Kernel/`, `Extract/`, and modular `Model/` (`Kan/Trunc.lean`, `Interp/Trunc.lean`, `Model/HitSoundness.lean`).
   - Proved and pinned in `Feijoa/Audit.lean` (`[propext, Quot.sound]`): **`trunc_empty_empty`** and **`trunc_no_choice_bool`** (`80/80` audited theorems, `76/80` strictly `[propext, Quot.sound]`); extended `FeijoaTests/F5.lean`.
5. **`M6.4` (concluded 2026-11-24) — `Trunc A` `V1` + `V2` Front End, `examples/v2/Truncation.fj`, Benchmarks & Phase 6 Closeout:**
   - Added `Trunc`/`cTrunc`/`inTrunc`/`squash`/`truncRec`/`coeTrunc` across `V1` (`checkCharModules_sound`) and `V2` front ends (`match` on `inTrunc`/`squash`, `cases` tactic on `Trunc`, `NOT_TRUNC` diagnostic, and 6 adversarial `Validate.lean` bypass regressions in `FeijoaTests/V2.lean`).
   - Authored zero-assumption [`examples/v2/Truncation.fj`](examples/v2/Truncation.fj) (`83` transitive decls: `isSetOfIsProp`, `propEquiv`, `isPropTrunc`, `truncRecProp`, `truncInd`, `truncMap`/`Bind`/`Join`, `truncIsPropEquiv`, `truncIdemEquiv`, `truncEmptyEquiv`, `truncUnitEquiv`, `truncProdEquiv`, `Exists`, `isSurj`/`surjComp`, `coeTrunc` over `uaNeg`, `cases`-tactic theorems, polymorphic `Singleton` contractibility, certified native C `certTruncBit`/`certTruncTwo -> 2`, and `openTruncUnit`), wired into `tests/extraction.sh` and `scripts/bench.sh` (`Suspension.fj` `96.13 ms`, `Truncation.fj` `123.13 ms`).

**Phase 6 (`F5` Parameterized HITs) Exit gate (CONCLUDED 2026-11-24):**
- All `F1`–`F5` fragments verified with zero Mathlib dependencies, zero dependent syntax casts, zero warnings, and all `80/80` signature-pinned audited theorems in `Feijoa/Audit.lean` (`76/80` strictly `[propext, Quot.sound]`, including all 5 new `F5` semantic theorems: `susp_empty_north_ne_south`, `susp_s1_surf_ne_refl`, `susp_s1_surf_refl_path_empty`, `trunc_empty_empty`, and `trunc_no_choice_bool`).
- All 5 `examples/v2/*.fj` libraries (`Prelude`, `NatList`, `LoopSpace`, `Suspension`, `Truncation`) and all 10 `examples/*.fj` `V1` modules check with `assumptions: []`, round-trip cleanly via `--emit-v1` → `--v1-strict`, and compile/run certified standalone native C binaries in `tests/extraction.sh` and `scripts/bench.sh`, with all 7 gates of `scripts/verify.sh` green.

*(Deferred optional core option: Swan `Id` per ADR-13.)*

### Phase 6b (`F5b` Core Calculus Extension — Declaration-Level Universe Polymorphism, `M6.6`–`M6.9`)

**Goal:** Eliminate the `U 0`-only ceiling across Feijoa's HoTT libraries by adding Lean/Agda-style declaration-level universe polymorphism (`Lvl`, `def f.{u, v}`, heterogeneous `cSum`/`cPi`/`cSigma` at `U (max u v)`, automatic `V2` level inference, verified `Validate.lean` checks, and polymorphic `ua.{u}` / `Equiv.{u, v}` / `Lift.{u, v}`) before freezing any `V3` cache/LSP schema — preserving `[propext, Quot.sound]`, zero dependent syntax casts, and 100% backwards compatibility with all `F1`–`F5` examples.

**Entry gate (CLEARED 2026-11-24):** [PoC 9](docs/experiments/poc9-universe-poly.md) (`M6.6`) proved sound+complete normal-form `leDec_iff`/`eqDec_iff`/`ltDec_iff`, constructive `exists_ne_of_not_eqv`, and binary ground-`eval0` preservation `eval0_lmap_list_ext` strictly within `[propext, Quot.sound]` (zero `Classical.choice`, zero casts, zero 3rd AST index).

**Sequenced milestones (`M6.5`–`M6.9`):**
1. **`M6.5` (concluded 2026-11-24, `114f14f`) — Core Build Health & Doc Sync:**
   - Modularized `Feijoa/Rules/Stability.lean` (`128.6 s`) into `Stability/{SigFace,DSubst,TRen,TSubst}.lean` and `Feijoa/Rules/Inversion.lean` (`49.8 s`) into `Inversion/{CtxCong,KanReduct,GlueReduct,HitReduct,Presup}.lean` + synced `docs/design/` and `docs/decisions.md` to `F1`–`F5`.
2. **`M6.6` (concluded 2026-11-24) — PoC 9 Report & `F5b` Rule-Sheet Lock:**
   - Recorded [PoC 9](docs/experiments/poc9-universe-poly.md), updated [docs/pocs.md](docs/pocs.md), and specified `F5b` in [docs/design/rule-sheet.md](docs/design/rule-sheet.md#6-fragment-f5b-declaration-level-universe-polymorphism).
3. **`M6.7` — `F5b` Universe Polymorphism Core, Kernel, Model & Extraction:**
   - Add `Feijoa/Syntax/Lvl.lean`, upgrade `Ty.u` / `Tm.c*` / `Decl.levelParams` / `Tm.const c ls`, add `Feijoa/Rules/Stability/LSubst.lean`, update `Rules/` (`Judgments`, `Stability`, `Inversion`), `Kernel/` (`Eval`, `Conv`, `Check`, `Complete`), `Model/` (`eval0` + binary ground-map `Interp` + generalized `universe_level_disjoint` + polymorphic `Sig` consistency), `Extract/` (ground level instantiation), `FeijoaTests/F5.lean`, and `Feijoa/Audit.lean`.
4. **`M6.8` — `F5b` `V1` + `V2` Front End, Level Inference & Adversarial `Validate.lean` Suite:**
   - Extend `V1` LL(1) (`checkCharModules_sound`) with `.{u, v}` headers, `SLvl` expressions (`0`, `u`, `succ l`, `max l1 l2`), and `Mod.name.{l1, l2}` instantiations; extend `V2` with level metavariables/unification + verified `Validate.lean` checks and 6 adversarial universe-tampering regressions in `FeijoaTests/V2.lean`.
5. **`M6.9` — Polymorphic HoTT Library (`examples/v2/UniversePoly.fj`), `ua.{1}` on `U 0`, Benchmarks & Closeout:**
   - Author zero-assumption `examples/v2/UniversePoly.fj` (polymorphic `refl.{u}`, `Equiv.{u, v}`, `haEquiv.{u, v}`, `ua.{u}`, `Lift.{u, v}`, higher-universe **`ua.{1}` on `U 0`**, and certified native C extraction through polymorphic univalence), wire into `tests/extraction.sh` and `scripts/bench.sh`, and sync standing docs.

### Phase 7 (`V3` Interactive Tooling, Performance & Distribution — separate track)

- *Completed (`Phase 7a`):* Kernel conversion speedup via zero-fuel `stripLazyHead`, head-first `sameFastHead` neutral comparison, and higher-`DeclId` 1-step δ-unfolding in `Feijoa/Kernel/Conv.lean` (`[propext, Quot.sound]`, `L5` monotonicity preserved) — dropped `examples/v2/LoopSpace.fj` (`Ω¹(S¹) ≃ ℤ`, `81` decls) from `1,216.42 ms` to **`139.44 ms` (`8.72×` faster)** via `scripts/bench.sh`, clearing the `< 500 ms` interactive target cleanly.
- *Remaining scope options:* Revalidated checked-module caches, LSP server (`Feijoa/LSP/`) built over `inspectV2FileGoals`, hosted CI workflows, binary release packaging, and explicit repository licensing.

---

## Risk register

| Risk | Severity | Current status & active signal | Mitigation / Fallback |
| --- | --- | --- | --- |
| **R1: Dimension-indexed fibrant universe & HIT model (`F3`–`F5`)** | Low | **Resolved across `F1`–`F5` (`M3.7`, `M4.1`, `M4.3`, `M4.7a`, `M6.1`, `M6.3`):** Mathlib-free Kripke open-dimension cubical PER (`Feijoa/Model/`, modular `Kan/` & `Interp/` + `HitSoundness.lean`) proved full `F1`–`F5` consistency, universe separation, `List` adequacy/disjointness, `S¹` `¬ UIP` (`circle_loop_refl_path_empty`), `Susp Empty` pole separation, constructive **`π₂(S²) ≠ 0` (`susp_s1_surf_refl_path_empty`)**, `Trunc Empty` emptiness (`trunc_empty_empty`), and `Trunc` non-splitting (`trunc_no_choice_bool`) strictly within `[propext, Quot.sound]` | Revisit only if future cell complexes (e.g. pushouts, general HIT schemas) require a presheaf rewrite |
| **R2: Dual-scope binder churn (`Fin` vs. `Nat`)** | Low | **Resolved across `F1`–`F5`:** Well-scoped `Fin` needed **0 dependent syntax casts** across all mainline `F1`–`F5` files (incl. `Susp` & `Trunc` via `PathP`-encoded `truncSqTy`) | Monitor only if universe-polymorphic telescopes introduce arithmetic index casts (`n + k`) |
| **R3: Direct parser/elaborator proof burden slows grammar iteration** | Low | **Cleared across `F1`–`F5` (`M3.3`, `M4.2`, `M4.4`, `M6.2`, `M6.4`):** Direct LL(1) `V1` parser + elaborator keeps all 6 clauses of `checkCharModules_sound` directly verified within `[propext, Quot.sound]`, while `V2` ergonomics live in `Frontend/V2/` (ADR-07 / ADR-15) | Keep new surface sugar in `V2` validated by `Validate.lean` |
| **R4: Face-decider DNF expansion or nested `Glue` face splits slow checking** | Low | **Resolved (`Phase 7a` + `M6.4` `scripts/bench.sh`):** Default `V2` checks `List.fj` `14.4 ms`, `Path.fj` `15.9 ms`, `Univalence.fj` `23.9 ms`, `BinNat.fj` `86.6 ms`, `Circle.fj` (`78` decls) `115.1 ms`, `examples/v2/Prelude.fj` `55.6 ms`, `NatList.fj` `73.5 ms`, `Suspension.fj` (`68` decls) **`96.1 ms`**, `Truncation.fj` (`83` decls) **`123.1 ms`**, and full **`Ω¹(S¹) ≃ ℤ` (`LoopSpace.fj`, `81` decls) in `143.8 ms`** (down `~8.5×` from `1,216.4 ms` via `Conv.lean` `Phase 7a`) | Add revalidated checked-module caching only if future multi-hundred-decl libraries exceed interactive targets |
| **R5: `Glue`/`com` residualization code blowup or dynamic universe paths** | Low | **Resolved across `F1`–`F5` (`M3.5`–`M6.4`):** Static residualization + `letIn` + `--lift-bool` + `listFoldHost` + certified `hasErasedInputPreconds` extracts `negByUA` (`0.894×` direct `notBool`, `0.300 ns/call` in `-O3` hot loop), `V2.NatList.certAddComm` (`17.0 ms` on `500000+1`), `ListOps.mapSucc` (`35.5 ms` on 20k elements), `V2.LoopSpace.windDecode{Pos3,Neg2}` (`2.07–2.16 ms`), `V2.Suspension.certSuspEmptyBit` (`2.06 ms`), and `V2.Truncation.certTrunc{Bit,Two}` (`1.91–1.92 ms` native C) | Fall back to verified interpreter backend only if future workloads need unbounded dynamic `ua` |
| **R6: Scope creep into tactics, LSP, or Mathlib-scale libraries** | Low | **Controlled:** v1 (`F1`–`F4`), `V2`, `Phase 7a` speedup, and Phase 6 (`F5` `Susp A` & `Trunc A`) shipped strictly on scope; universe polymorphism, Swan `Id`, and `V3` LSP/caches remain cleanly separated | Keep future work gated on explicit user direction and bounded PoCs |
| **R7: Audit drift (unpinned theorem signatures, missing theorems, or DAG bypasses)** | Low | **Mitigated (`M2.6`–`M6.4`):** All `80/80` headline declarations carry matching explicit signature pins + `REQUIRED_THEOREMS` check in Gate `[4/7]` (`Feijoa/Audit.lean`); Gate `[5/7]` mechanically enforces every inter-layer DAG edge plus `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`/`implemented_by`/`extern`/`csimp`/`opaque` bans and runs `scripts/test-verify-gates.sh` negative-control self-tests | Maintain Gate `[4/7]` & `[5/7]` invariants and `test-verify-gates.sh` across any future phase |
| **R8: Cubical face-context & Miller unification complexity (`V2`)** | Low | **Resolved in mainline (`M5.2`–`M6.4`):** `faceMonotonic` (`Feijoa.Kernel.entailsDec` freeze) passes `META_SCOPE_ESCAPE`/`META_FACE_ESCAPE` negative tests and cleanly elaborated all 5 `examples/v2/` libraries (`LoopSpace`, `Suspension`, `Truncation`) | Revisit only if future work adds universe-level metavariables |
| **R9: Statement/`def`-body skeleton validator complexity & soundness (`V2`)** | Low | **Hardened in mainline (`M5.1`–`M6.4`):** Factored `V2Leaf`/`V2UnOp`/`V2BinOp` keeps `Validate.lean` compact and fast; `loadV2ModuleGraph_sound` (`[propext, Quot.sound]`), `checkV2ModMatches_sound` (`[propext]`), and 7-clause `checkV2CharModules_sound` (`[propext, Quot.sound]`) are pinned in `Audit.lean` with adversarial kernel-valid bypass regressions covering capture, recursion, `let`, `Susp`, and `Trunc` (`20` adversarial regressions in `FeijoaTests/V2.lean`) | Preserve `Validate.lean` separation and adversarial red-team tests (`AGENTS.md` #9) for any future surface sugar |
| **R10: `V2` elaboration + `V1` recheck latency overhead** | Low | **Resolved & exceeded target (`M5.5`–`M6.4` `scripts/bench.sh`):** Default `V2` checking is **`0.572×–0.990×` faster** than `--v1-strict` on all 9 existing `V1` examples and **`0.339×–0.471×` faster** than `--emit-v1` → `--v1-strict` on all 5 `examples/v2/` modules | Keep `scripts/bench.sh` tracking `V2/V1` ratio across future work |

## Immediate next step

**Phase 6 (`F5` Parameterized HITs: `Susp A` & `Trunc A`) and Phase 7a (`Conv.lean` `8.72×` speedup) are complete and all 7 verification gates are green.** Ready to choose the next direction with the user:
1. **Remaining `F5` Core Extensions:** Universe polymorphism (level variables + constraints) or optional Swan `Id` (ADR-13).
2. **Phase 7b (`V3` Interactive Tooling & Distribution):** LSP server (`Feijoa/LSP/`) over `inspectV2FileGoals`, revalidated checked-module caches, hosted CI, release packaging, and explicit repository licensing.
