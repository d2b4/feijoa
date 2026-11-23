# Capability Map

This file tracks the current verification and implementation state of Feijoa's language fragments, subsystems, proof-of-concept experiments, and open defects. It holds **current state only**; history lives in `git log`.

**States:**
- `verified`: implemented in mainline `Feijoa/`, covered by Lean theorems pinned in `Feijoa/Audit.lean` with passing `#print axioms` checks, positive/negative tests, and `scripts/verify.sh`.
- `prototype`: implemented with partial Lean proofs and tests, not yet meeting full v1 specification or audit contract.
- `partial`: started in mainline `Feijoa/` with some components or proofs remaining.
- `absent`: not started.
- `n/a`: does not apply to this row.

## 1. Language fragments

| Fragment | Scope | Syntax & Rules | Stability | Kernel Soundness | Model Cons & Adeq | Completeness / Dec | V1 File Check (`checkFiles`) | Extraction (`extract_sound`) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| **`F0`** | Single Boolean path (`Feijoa/Cubical.lean`) | prototype | n/a | prototype (boundary check) | n/a | prototype (symbolic reduction) | n/a (Lean constructors only) | prototype (2-row `Table`, native test passes) |
| **`F1`** | Dependent path core (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Π` βη, `Σ` βη, `PathP`, global `Sig`) | verified | verified | verified | verified | absent | verified (`checkCharModules_sound` + `CLI.checkFiles_sound`) | verified (`extract_sound`, `extractToIR_sound_erased`, `CLI.extractFromFiles_sound`, `Codec` round-trip, native `leanc` verified) |
| **`F2`** | `F1` + Cartesian cofibrations (`=, ∨, ∧, ∀`), `abort`, `split`, dependent `com`, Cohen `fhcom` | verified (`Cof`, `CofEntails`, face-indexed `F2` rules) | verified (`dsubst`, `faceWeaken`, `faceCut`, `tsubst`, `sigWeaken`) | verified (`entailsDec` sound & complete; face-aware `checkDecl_sound`/`checkSig_sound`) | verified (`consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`, `adequacy_nat`, `path_bool_disjoint` in `[propext, Quot.sound]`) | partial (`Cof` decidable & complete; annotated bidirectional term completeness in Phase 4) | verified (`F2` `V1` syntax, `checkCharModules_sound`, `CLI.checkFiles_sound`, checked `examples/Path.fj` & `examples/NatPaths.fj`, `--max-imports` with exit-`3` `IMPORT_LIMIT_EXCEEDED`) | verified to `CoreIR` (`extract_sound`, `extractToIR_sound_erased`, 7-clause `CLI.extractFromFiles_sound`, static `com`/`coe`/`fhcom`/`split` + dependent `coe` erasure, `LIVE_CUBICAL_OP`, default `ENTRY_HAS_ASSUMPTIONS` rejection, emitted provenance/precondition headers); standalone prelude & erased input preconditions remain TCB/caller obligations |
| **`F3`** | `F2` + predicative Tarski `U l`, `El`, `lift`, level-indexed codes, `Glue`, `glue`, `unglue`, `com` in `Glue`/`U l`, computational `ua` | verified (`TyWf`/`HasType`/`TyEq`/`TmEq` + `comGlueReduct` §2.11 + `comUReduct` §2.12) | verified (`dsubst`, `faceWeaken`, `faceCut`, `tsubst`, `sigWeaken`) | verified (`whnfTy`/`whnfTm`/`convTy`/`convTm`/`checkDecl_sound`/`checkSig_sound` in `[propext, Quot.sound]`; Girard & bad-`Glue` negative suite) | verified (Mathlib-free stratified open-dimension cubical PER `Feijoa/Model/`: `sigWf_sound`, `consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`, `adequacy_nat`, `adequacy_nat_eq`, `path_bool_disjoint`, `universe_level_disjoint`, `path_empty_bool_disjoint`, all strictly `[propext, Quot.sound]`) | partial (`Cof` decidable & complete; annotated bidirectional term completeness in Phase 4) | verified (`F3` `V1` syntax, `Parser.lean` 1,449 LOC, `checkCharModules_sound` + `CLI.checkFiles_sound`; checked `examples/Univalence.fj` & `examples/BinNat.fj`, `assumptions: []`) | verified to `CoreIR` (`extractToIRWith_sound_erased`, `extractWith_sound`, `extract_sound`, 7-clause `CLI.extractFromFiles_sound`, `Feijoa/Extract/Reduce.lean`, `com_glue`/`com_pi`/`com_sigma`/`com_u` residualization, `letIn` sharing, `--lift-bool`, native C `negByUA` / `negByUARev` / `natAddViaParity` / `dynUA`) |
| **`F4`** | `F3` + Circle `S¹`, `List`, optional Swan `Id` (ADR-13) | absent | absent | absent | absent | absent | absent | absent (`List` recursive extraction) |

Notes:
- `F0` is documented in [prototype.md](prototype.md). On 2026-11-21, `lake build`, `lake test`, and `tests/extraction.sh` pass on Lean `4.36.0`; `#print axioms` on `Expr.reduce_correct`, `Checked.endpoints_correct`, and `Checked.extract_correct` reports `[propext]` only.
- `F1`–`F4` share one evolving `Feijoa/` codebase (ADR-14) and are specified in [design/rule-sheet.md](design/rule-sheet.md).

## 2. Subsystems and verification infrastructure

| Subsystem | Target path | State | Notes / Next step |
| --- | --- | --- | --- |
| Toolchain & Lake build | `lean-toolchain`, `lakefile.toml` | verified | Pinned `v4.36.0`; `Feijoa`, `FeijoaAudit`, `feijoa`, `FeijoaTests`, `FeijoaExperiments` targets active |
| Axiom & signature audit | `Feijoa/Audit.lean` | verified | Audits `#print axioms` and explicit `example : <type> :=` signature pins on all `50/50` headline declarations (`0` forbidden axioms, `48/50` strictly `[propext, Quot.sound]` including all `11` `Feijoa.Model.*` theorems, `2/50` allowlisted UTF-8 `String` CLI boundary); required-theorem inventory enforced mechanically |
| Unified verification gate | `scripts/verify.sh` | verified | Enforces all 7 gates (toolchain, warning-free build, tests, `50/50` signature pins + required-theorem inventory + axiom policy, hygiene + full inter-layer DAG check across all `45` mainline files, CLI/native extraction, `git diff --check`) |
| Negative test corpus | `FeijoaTests/Negative.lean` | verified (`F1`–`F3`) | Dedicated negative suite active (`F0`, `F1`, `F2` cofibrations & Kan kernel, `F3` universe cycles `cU 0 0` / Girard encodings / level mismatches / bad `Glue` equivalences & boundaries / fuel exhaustion, `fst (zero, zero)` bidirectional annotation pair, front end, `Conditional.witness` assumption ledger, `LIVE_CUBICAL_OP` extraction including `dynUA` strict & `dynNatUA` with `--lift-bool`, JSON codecs, and CLI diagnostics/exit codes `1`/`2`/`3` in `tests/extraction.sh`); expanding in `F4` |
| CLI (`check` / `extract` / `--json`) | `Feijoa/CLI/`, `Main.lean` | verified (`F1`–`F3`) | `feijoa check [--fuel N] [--max-imports N] [--json] [--root DIR]` and `feijoa extract [--fuel N] [--max-imports N] [--json] [--verify] [--allow-erased-assumptions] [--lift-bool] [--output]`; `checkFiles_sound` (6 clauses) & `extractFromFiles_sound` (7 clauses, universal over `liftBool`) audited; deduplicating import loader returns exit `3` (`IMPORT_LIMIT_EXCEEDED`) on exhaustion |
| Verified JSON codecs | `Feijoa/Extract/Codec.lean` | verified | Total `List Char` JSON codec for all 5 `DataTy`s + `HostArgs`; unbounded round-trip theorems pinned in `Audit.lean` (`[propext, Quot.sound]`) |
| Dual-mode Lean emitter | `Feijoa/Extract/EmitLean.lean` | verified (printed-form `--verify` + provenance headers) | `emitLeanModuleWith` emits entry/assumption/erased-precondition provenance headers (`hasErasedInputPreconds`) and `IRExpr.letIn` in both modes: standalone zero-import Lean (compiled via `lean -c`/`leanc` on `add`, `certAdd`, `sumDemo`, `coeNat`, `transportCert`, `certAddComm`, `negByUA`, `negByUARev`, `natAddViaParity`, `dynUA --lift-bool`, `SameType.fZero`/`fOne`) and `--verify` files checking `exported = IRExpr.eval exportedIR () := rfl` between the two printed forms (standalone prelude and source-to-`CoreIR`-to-printer alignment remain documented in the TCB) |
| `V2` elaborator, metavariables & tactics | `Feijoa/Frontend/Elab/` | absent | Phase 4 (after `F1`–`F3` `V1` end-to-end pipeline works) |
| `V3` LSP server & module cache | `Feijoa/LSP/` | absent | Post-v1 |

## 3. Proof-of-concept experiments

Tracked in [pocs.md](pocs.md). Update state to `in-progress`, `concluded (<link to report>)`, or `dropped` as each runs.

| PoC | Gates | State | Report |
| --- | --- | --- | --- |
| PoC 1: Cubical presheaf model in Lean 4 | ADR-03, ADR-12 | concluded | [poc1-presheaf-model.md](experiments/poc1-presheaf-model.md) |
| PoC 2: Binder representation shootout | ADR-06 | concluded | [poc2-binders.md](experiments/poc2-binders.md) |
| PoC 3: Annotated `.fj` file checker + soundness | ADR-07 | concluded | [poc3-file-check.md](experiments/poc3-file-check.md) |
| PoC 4: Unbounded `Nat` extraction + self-certifying emission | ADR-11 | concluded | [poc4-nat-extract.md](experiments/poc4-nat-extract.md) |
| PoC 5: Cofibrations, `com`, and fuel-bounded NbE speed | Phase 2 (`F2`) | concluded | [poc5-cubical-nbe.md](experiments/poc5-cubical-nbe.md) |
| PoC 6: Computational univalence extraction (`ua`) | ADR-11 (`F3` extract) | concluded | [poc6-ua-extract.md](experiments/poc6-ua-extract.md) |

## 4. Open defects

*(none — defects `D1`–`D3` from the 2026-11-22 `F2` milestone audit were closed in Milestone `M2.6`; closure details live in `git log` and [research-log.md](research-log.md), and standing TCB boundaries live in [design/README.md](design/README.md#trust-boundary-accounting) and [design/extraction.md](design/extraction.md#stage-3-dual-mode-lean-emission--exact-trust-boundary-feijoaextractemitleanlean).)*
