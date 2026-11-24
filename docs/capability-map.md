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
| **`F1`** | Dependent path core (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Π` βη, `Σ` βη, `PathP`, global `Sig`) | verified | verified | verified | verified | verified (`L5` fuel monotonicity & annotated bidirectional / canonical β-normal completeness) | verified (`checkCharModules_sound` + `CLI.checkFiles_sound`) | verified (`extract_sound`, `extractToIR_sound_erased`, `CLI.extractFromFiles_sound`, `Codec` round-trip, native `leanc` verified) |
| **`F2`** | `F1` + Cartesian cofibrations (`=, ∨, ∧, ∀`), `abort`, `split`, dependent `com`, Cohen `fhcom` | verified (`Cof`, `CofEntails`, face-indexed `F2` rules) | verified (`dsubst`, `faceWeaken`, `faceCut`, `tsubst`, `sigWeaken`) | verified (`entailsDec` sound & complete; face-aware `checkDecl_sound`/`checkSig_sound`) | verified (`consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`, `adequacy_nat`, `path_bool_disjoint` in `[propext, Quot.sound]`) | verified (`Cof` decidable & complete; `L5` `Complete.lean` fuel monotonicity + `BidirSig`/`CanonSig` completeness) | verified (`F2` `V1` syntax, `checkCharModules_sound`, `CLI.checkFiles_sound`, checked `examples/Path.fj` & `examples/NatPaths.fj`, `--max-imports` with exit-`3` `IMPORT_LIMIT_EXCEEDED`) | verified to `CoreIR` (`extract_sound`, `extractToIR_sound_erased`, 7-clause `CLI.extractFromFiles_sound`, static `com`/`coe`/`fhcom`/`split` + dependent `coe` erasure, `LIVE_CUBICAL_OP`, default `ENTRY_HAS_ASSUMPTIONS` rejection, emitted provenance/precondition headers); standalone prelude & erased input preconditions remain TCB/caller obligations |
| **`F3`** | `F2` + predicative Tarski `U l`, `El`, `lift`, level-indexed codes, `Glue`, `glue`, `unglue`, `com` in `Glue`/`U l`, computational `ua` | verified (`TyWf`/`HasType`/`TyEq`/`TmEq` + `comGlueReduct` §2.11 + `comUReduct` §2.12) | verified (`dsubst`, `faceWeaken`, `faceCut`, `tsubst`, `sigWeaken`) | verified (`whnfTy`/`whnfTm`/`convTy`/`convTm`/`checkDecl_sound`/`checkSig_sound` in `[propext, Quot.sound]`; Girard & bad-`Glue` negative suite) | verified (Mathlib-free stratified open-dimension cubical PER `Feijoa/Model/`: `sigWf_sound`, `consistency`, `bool_disjoint`, `nat_injective`, `adequacy_bool`, `adequacy_nat`, `adequacy_nat_eq`, `path_bool_disjoint`, `universe_level_disjoint`, `path_empty_bool_disjoint`, all strictly `[propext, Quot.sound]`) | verified (`Cof` decidable & complete; `L5` `Complete.lean` fuel monotonicity + `BidirSig`/`CanonSig` completeness) | verified (`F3` `V1` syntax, `checkCharModules_sound` + `CLI.checkFiles_sound`; checked `examples/Univalence.fj` & `examples/BinNat.fj`, `assumptions: []`) | verified to `CoreIR` (`extractToIRWith_sound_erased`, `extractWith_sound`, `extract_sound`, 7-clause `CLI.extractFromFiles_sound`, `Feijoa/Extract/Reduce.lean`, `com_glue`/`com_pi`/`com_sigma`/`com_u` residualization, `letIn` sharing, `--lift-bool`, native C `negByUA` / `negByUARev` / `natAddViaParity` / `dynUA`) |
| **`F4`** | `F3` + polymorphic `List A`, Circle HIT `S¹` (Swan `Id` deferred post-v1 per ADR-13), Layer `L5` completeness | verified (`List`/`nil`/`cons`/`listRec`/`cList`, `S1`/`base`/`loop`/`s1Rec`/`cS1`, `s1RecFhcomReduct`) | verified (`dsubst`, `faceWeaken`, `faceCut`, `tsubst`, `sigWeaken`) | verified (`whnfTy`/`whnfTm`/`convTy`/`convTm`/`checkDecl_sound`/`checkSig_sound` in `[propext, Quot.sound]`) | verified (`ListPer`, `adequacy_list`, `adequacy_list_eq`, `list_nil_cons_disjoint`, `S1Per`, `circle_loop_ne_refl`, and higher-path separation / `¬ UIP` **`circle_loop_refl_path_empty`**, all strictly `[propext, Quot.sound]`) | verified (`Feijoa/Kernel/Complete.lean`: `OutcomeLe` fuel monotonicity, `checkDecl_complete`, `checkSig_complete`, `BidirSig_sound`, `canonSig_complete`, formal `unannotated_beta_redex_uncheckable` counterexample, all `[propext, Quot.sound]`) | verified (`F4` `V1` syntax, `checkCharModules_sound` + `CLI.checkFiles_sound`; checked `examples/List.fj` & `examples/Circle.fj` incl. `loop_ne_refl : (loopPath = reflBase) -> Empty`, `assumptions: []`) | verified to `CoreIR` (`DataTy.list`, `IRTy.list`, `CoreIR.listFold`, tail-recursive `listFoldHost`, strict RFC 8259 JSON codec, `S¹` static residualization & winding-number lowering, `extractToIRWith_noPreconds_sound`, 8-clause `CLI.extractFromFiles_sound`; native C `certAppend`/`reverseNat`/`mapSucc` 20k/`flattenNat`/`wind*`; see [design/extraction.md](design/extraction.md) for native TCB) |

Notes:
- `F0` is documented in [prototype.md](prototype.md). On 2026-11-21, `lake build`, `lake test`, and `tests/extraction.sh` pass on Lean `4.36.0`; `#print axioms` on `Expr.reduce_correct`, `Checked.endpoints_correct`, and `Checked.extract_correct` reports `[propext]` only.
- `F1`–`F4` share one evolving `Feijoa/` codebase (ADR-14) and are specified in [design/rule-sheet.md](design/rule-sheet.md).
- For `S¹`, v1 proves both judgmental non-triviality (`circle_loop_ne_refl`) and failure of UIP (`circle_loop_refl_path_empty` in the model + `Examples.Circle.loop_ne_refl` internally); proving the full equivalence `Ω¹(S¹) ≃ ℤ` (`decode (winding p) = p`) is queued post-v1 ([PLAN.md](../PLAN.md)).

## 2. Subsystems and verification infrastructure

| Subsystem | Target path | State | Notes / Next step |
| --- | --- | --- | --- |
| Toolchain & Lake build | `lean-toolchain`, `lakefile.toml` | verified | Pinned `v4.36.0`; `Feijoa`, `FeijoaAudit`, `feijoa`, `FeijoaTests`, `FeijoaExperiments` targets active |
| Axiom & signature audit | `Feijoa/Audit.lean` | verified | Authoritative live inventory of `#print axioms` + 1-to-1 `example : <type> :=` signature pins (all core/model/L5/V1-frontend/V2-validator/extraction theorems strictly `[propext, Quot.sound]`; `Classical.choice` allowlisted strictly on the 3 UTF-8 `String` CLI wrappers; `0` forbidden axioms) |
| Unified verification & benchmark scripts | `scripts/verify.sh`, `scripts/bench.sh` | verified | `verify.sh` enforces all 7 gates (toolchain, warning-free build, tests, required-theorem signature pins + axiom policy, hygiene + full inter-layer DAG scan, CLI/native extraction, `git diff --check`); `bench.sh` replays checking, native C, and hot-loop `negByUA` vs `notBool` benchmarks |
| Modular unit & negative test suite | `FeijoaTests.lean`, `FeijoaTests/{Core,Frontend,Extract,Kan,F3,F4,V2,Negative}.lean` | verified (`F1`–`F4`, `M5.1`) | Dependency-grouped positive & negative suites (`F0`–`F4`, `L5`, `V2` parser/validator/tampering/hole/tactic-in-`def`, direct/`El`-decoded/nested-`Sigma` precondition controls, RFC 8259 control-char escaping & strict JSON numbers, CLI exit codes `1`/`2`/`3` in `tests/extraction.sh`) |
| CLI (`check` / `extract` / `--json`) | `Feijoa/CLI/`, `Main.lean` | verified (`F1`–`F4`, `V2` `M5.1`) | `feijoa check` (default `V2` certifying pipeline + `--v1-strict` + `--emit-v1`) and `feijoa extract`; `checkFiles_sound` (6 clauses), `checkV2Files_sound`, & `extractFromFiles_sound` (8 clauses incl. certified `hasErasedInputPreconds = false` via `ApplyNoPrecond`); catches root & imported file `IO.Error` (exit `2`, `IO_ERROR`), escapes full RFC 8259 §7 control range `U+0000`–`U+001F`, and bounds imports via `--max-imports` (exit `3`, `IMPORT_LIMIT_EXCEEDED`) |
| Verified JSON codecs | `Feijoa/Extract/Codec.lean` | verified | Total `List Char` JSON codec for all 6 `DataTy`s (`Unit`, `Bool`, `Nat`, `Pair`, `Sum`, `List`) + `HostArgs`, enforcing strict RFC 8259 §6 unsigned integers (rejecting leading zeros `00`/`03`) with unbounded round-trip theorems pinned in `Audit.lean` (`[propext, Quot.sound]`) |
| Dual-mode Lean emitter | `Feijoa/Extract/EmitLean.lean` | verified (printed-form `--verify` + certified precondition headers) | `emitLeanModuleWith` emits entry/assumption/decoded-precondition headers (`prog.hasErasedInputPreconds`, proved meaningful by `extractToIRWith_noPreconds_sound`), `IRExpr.letIn`, strict RFC 8259 `decodeNatPrefix`, and tail-recursive `natFoldHost`/`listFoldHost` in standalone and `--verify` modes (see [design/extraction.md](design/extraction.md) for the exact native TCB) |
| `V2` certifying elaborator, skeleton validator & tactics | `Feijoa/Frontend/V2/` | partial (`M5.1` verified; `M5.2`–`M5.5` pending) | `AST`, `Lexer`, `Parser`, `PrettyV1`, `Validate` (`checkV2ModMatches_sound` `[propext]`, `checkV2ValidatedModules_sound` & `checkV2CharModules_sound` `[propext, Quot.sound]`), `Lower`, `--v1-strict`, `--emit-v1` verified in `M5.1`; next: `M5.2` metas/unification/implicits/`El`/`let` |
| `V3` LSP server & module cache | `Feijoa/LSP/` | absent | Post-`V2` (Phase 7) |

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
| PoC 7: Bounded `V2` certifying elaborator & skeleton validator | ADR-15 (`V2` Phase 5) | concluded | [poc7-v2-elab.md](experiments/poc7-v2-elab.md) |

## 4. Open defects

*(none — defects `D1`–`D3` from the 2026-11-22 `F2` milestone audit were closed in Milestone `M2.6`; closure details live in `git log` and [research-log.md](research-log.md), and standing TCB boundaries live in [design/README.md](design/README.md#trust-boundary-accounting) and [design/extraction.md](design/extraction.md#stage-3-dual-mode-lean-emission--exact-trust-boundary-feijoaextractemitleanlean).)*
