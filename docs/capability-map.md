# Capability Map

This file tracks the **current** verification and implementation state of Feijoa's language fragments, subsystems, proof-of-concept experiments, and open defects. Closed defects live in [defect-history.md](defect-history.md), concluded phases in [plan-history.md](plan-history.md), live theorem inventories in [Feijoa/Audit.lean](../Feijoa/Audit.lean), and quality-goal measurements in [design/quality-goals.md](design/quality-goals.md).

**States:**
- `verified`: implemented in mainline `Feijoa/`, covered by Lean theorems pinned in `Feijoa/Audit.lean` with passing `#print axioms` checks, positive/negative tests, and `scripts/verify.sh`.
- `prototype`: implemented with partial Lean proofs and tests, not yet meeting full v1 specification or audit contract.
- `partial`: started in mainline `Feijoa/` with some components or proofs remaining.
- `absent`: not started.
- `n/a`: does not apply to this row.

## 1. Language fragments

All fragments `F1`–`F6b` share one evolving `Feijoa/` codebase ([ADR-14](decisions.md#adr-14-single-evolving-prover-codebase-instead-of-duplicated-rungs)) and are specified in [design/rule-sheet.md](design/rule-sheet.md). Every `Feijoa/Model/` theorem assumes an assumption-free signature (`AssumptionFree`: no `axiom` declarations).

| Fragment | Scope | Syntax, Rules & Stability | Kernel Soundness & `L5` Completeness | Model Consistency & Adequacy | Front End | Extraction (`CoreIR` + Native) |
| --- | --- | --- | --- | --- | --- | --- |
| **`F0`** | Single Boolean path ([prototype.md](prototype.md)) | prototype (`Feijoa/Cubical.lean`) | prototype (boundary check) | n/a | n/a (Lean AST only) | prototype (2-row `Table`) |
| **`F1`** | `Empty`, `Unit`, `Bool`, `Nat` (incl. decimal `natLit`), `Sum`, `Π`/`Σ` βη, `PathP`, global `Sig` | verified | verified (`L1`–`L5`, `evalNatLit`) | verified (`consistency`, `adequacy_{bool,nat}`, `sum_inl_inr_disjoint`) | verified (`checkV2Files_sound`) | verified to `CoreIR`; native C tested |
| **`F2`** | Cartesian cofibrations (`=, ∨, ∧, ∀`), `abort`, `split`, dependent `com`, `fhcom` | verified | verified (`entailsDec` sound & complete) | verified (`path_bool_disjoint`) | verified (`examples/Path.fj`, `NatPaths.fj`) | verified (`com`/`coe`/`split` erasure, `LIVE_CUBICAL_OP`) |
| **`F3`** | Predicative Tarski `U l`, `El`, `lift`, `Glue`, `com` in `Glue`/`U l`, computational `ua` | verified | verified (`comGlueReduct`, `comUReduct`, Girard/Glue negative tests) | verified (`universe_level_disjoint`, `path_empty_bool_disjoint`) | verified (`examples/Univalence.fj`, `BinNat.fj`) | verified (`Glue`/`ua` residualization, `letIn`, `--lift-bool`) |
| **`F4`** | Polymorphic `List A`, Circle HIT `S¹` | verified | verified (`s1RecFhcomReduct`, `L5` `Complete.lean`) | verified (`adequacy_list`, `circle_loop_refl_path_empty` `¬ UIP`) | verified (`examples/List.fj`, `Circle.fj`) | verified (`listFold`, `S¹` static lowering, `noPreconds_sound`) |
| **`F5`** | Parameterized HITs: Suspension `Susp A` (`S² := Susp S¹`) and Propositional Truncation `Trunc A` | verified | verified (`coeSusp`/`coeTrunc`, `truncSqTy`) | verified (`susp_s1_surf_refl_path_empty` `π₂(S²) ≠ 0`, `trunc_empty_empty`, `trunc_no_choice_bool`) | verified (`examples/surface/Suspension.fj`, `Truncation.fj`) | verified (static `Susp`/`Trunc` lowering, `LIVE_CUBICAL_OP` on open) |
| **`F5b`** | Declaration-level universe polymorphism (`.{u, v}`, `Lvl` algebra, heterogeneous codes) | verified (`LSubst.lean`) | verified (`Lvl.{le,eq,lt}Dec` sound & complete) | verified (ground `eval0` bridge, open-level `universe_level_disjoint`) | verified (`examples/surface/UniversePoly.fj`, auto level inference) | verified (monomorphic entries; polymorphic helpers monomorphize) |
| **`F5c`** | Swan's Martin-Löf identity type (`Id A a₀ a₁`, `idIn`, strict judgmental `J`/`idRec`, `coeId`) | verified | verified (`NOT_ID`/`BAD_ID_CONSTANT`, `L5` `idIn`) | verified (`id_bool_disjoint`, Martin-Löf `id_s1_not_uip`) | verified (`examples/surface/Identity.fj`, `Id` tactics & `rewrite`) | verified (`Id` erasure, static `idRec`/`coeId` lowering) |
| **`F6a`** | Set quotients (`Quot A R`, `quotIn`, `quotEq`, `quotTrunc`, `quotRec`, `coeQuot`) | verified | verified (`M10.1`, `.notQuot`) | verified (`quot_empty_rel_disjoint`, `quot_parity_zero_ne_one`) | verified (`examples/surface/Quotient.fj`, `lib/Foundations/Quotient.fj`) | verified (`certQuotParity`, `certZQuotDiff`, `LIVE_CUBICAL_OP` on open) |
| **`F6b`** | Homotopy pushouts (`Pushout A B C f g`, `inlP`, `inrP`, `glueP`, `pushoutRec`, `coePushout`) | verified | verified (`M10.4a`, `.notPushout`) | verified (`pushout_empty_inl_ne_inr`, `pushout_bool_loop_ne_refl`) | verified (`examples/surface/Pushout.fj`) | verified (`certPushoutBit`, `LIVE_CUBICAL_OP` on open) |

## 2. Subsystems and verification infrastructure

| Subsystem | Target path | State | Current summary & authoritative owner |
| --- | --- | --- | --- |
| Toolchain & build | `lean-toolchain`, `MODULE.bazel`, `BUILD.bazel`, `bazel/` | verified | Pinned Lean `v4.36.0`. Bazel is the only build ([bazel/README.md](../bazel/README.md)). |
| Axiom & signature audit | `Feijoa/Audit.lean` | verified | Inventory of `#print axioms` output and one `example : <type> :=` pin for each of the `343/343` headline theorems, with no forbidden axiom. The core stays in `[propext, Quot.sound]`; `Classical.choice` is restricted to `CLASSICAL_BOUNDARY_ALLOWLIST` in `scripts/verify.sh`. Equations that must hold by `rfl` fix the shape of substitution ([ADR-25](decisions/adr-25-retire-monadtick.md)). Gate `[4/7]` also maps every accepting CLI and LSP entry point to its pinned theorem. |
| Verification & benchmark scripts | `scripts/verify.sh`, `scripts/test-verify-gates.sh`, `tools/EnvAudit.lean`, `scripts/bench.sh` | verified | `verify.sh` runs seven gates, and `test-verify-gates.sh` checks that each planted violation fails for its stated reason. [organization.md](organization.md#verification-gates-scriptsverifysh) says what each gate checks. |
| Unit, property & boundary test suites | `FeijoaTests/`, `tests/{extraction.sh,boundaries.sh,alpha_invariance.py}` | verified | Modular positive/negative Lean suites across `F0`–`F6b`, the surface language, `LSP`, `Bridge`, and `AuditFixtures`; shell/Python suites check CLI/LSP/native C extraction, renaming invariance, verdict parity, import roots, `--timeout-ms`, and `[#125]` allocation ladders ([testing.md](testing.md)). |
| Library ported from Quince | `lib/`, `scripts/verify_lib.py` | verified (`M12.1`–`M12.5` complete) | Every module is checked by `scripts/verify_lib.py` with no assumptions and has a reviewed row in [lib/LEDGER.md](../lib/LEDGER.md). [lib/README.md](../lib/README.md) owns the gate and its limits, and [PLAN.md](../PLAN.md) the stages. |
| End-to-end semantic extraction bridge | `Feijoa/Bridge.lean` | verified | Top-level DAG leaf above `Model` and `CLI` proving `extract{With,V2CharModules,V2FromFiles}_semantic_adequacy`: for assumption-free programs and observable inputs, the extracted `CoreIR` value is the unique `EvalObs` operational normal form ([extraction.md](design/extraction.md)). |
| CLI & pure drivers | `Feijoa/CLI/`, `Main.lean` | verified | `check`, `extract` (incl. `--run`, `--verify`, `--lift-bool`, `--stats`), `lsp`, `resolve`, and `elaborate` with `check --core` for [object files](design/object-files.md) (`checkFilesFromCore_sound`). One pure import resolver (`resolveImport`, `loadTransitiveImportsFrom`) and typed `CheckOutcome` exit codes (`0`/`1`/`2`/`3`; [compatibility.md](design/compatibility.md)). |
| Program extraction & JSON codecs | `Feijoa/Extract/` | verified | Proof-erasing static residualization (incl. `Empty` erasure, #410), typed `CoreIR` + `optCase`, verified strict RFC 8259 `List Char` JSON codecs, verbatim `Runtime.lean` (`exportedMain`/`runExportedChars`), in-process `extract --run` (#216), and dual-mode standalone / `--verify` (`kernel_rfl`) Lean emission ([extraction.md](design/extraction.md)). |
| Surface front end, validator & tactics | `Feijoa/Frontend/V2/` | verified | Total parser ([surface-grammar.md](design/surface-grammar.md)), `structure`/`extends`/`.field`, `section`, import controls, ADR-19 restricted instance arguments (`[R : C]`, methods, `instance def`), scoped cubical Miller unifier, `match`/recursion, batch tactics (incl. HoTT `rewrite`, `ring`, `linarith`), and verified validator (`Validate/`, `Binding/`, `checkV2CharModules_sound`). |
| Interactive proof server (`feijoa lsp`) & agent bridges | `Feijoa/LSP/`, `tools/feijoa*.py` | verified | Total zero-`partial` LSP 3.17 server with verified in-memory module/declaration prefix reuse, sound/complete cold and warm checking (`#138`, `#205`, `#416`, `#439`), `feijoa/goals`/`feijoa/stats`, and zero-dep Python CLI daemon + 3-tool MCP server (`tools/`). Design and theorems: [agent-tooling.md](design/agent-tooling.md). No text-editor features ([ADR-26](decisions/adr-26-no-editor-features.md)). |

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
| PoC 7: Bounded certifying elaborator & skeleton validator | ADR-15 (Phase 5) | concluded | [poc7-v2-elab.md](experiments/poc7-v2-elab.md) |
| PoC 8: Parameterized HITs (`Susp A`, `Trunc A`) & constructive `π₂(S²) ≠ 0` | Phase 6 (`F5` `M6.0`–`M6.4`) | concluded | [poc8-higher-hits.md](experiments/poc8-higher-hits.md) |
| PoC 9: Declaration-level universe polymorphism (`Lvl` & `eval0` bridge) | Phase 6b (`F5b` `M6.6`–`M6.9`) | concluded | [poc9-universe-poly.md](experiments/poc9-universe-poly.md) |
| PoC 10: Swan's Identity Type (`Id`) & Strict Judgmental `J` | ADR-13 (`F5c` `M6.11`–`M6.14`) | concluded | [poc10-swan-id.md](experiments/poc10-swan-id.md) |
| PoC 11: `F6` Set Quotients (`Quot A R`) & Homotopy Pushouts (`Pushout A B C f g`) | Phase 10 (`F6` `M10.0`–`M10.4`) | concluded | [poc11-f6-quot-pushout.md](experiments/poc11-f6-quot-pushout.md) |

## 4. Open defects

This table lists **currently open, narrowed, or partially mitigated** defects. Closed defects (`D1`–`D9`, `D11`–`D19`, `#98`, `#221`, `#230`, `#252`, `#258`, `#261`, `#427`, `#428`, `#432`, `#471`, `#473`, `#493`) are archived with their regression checks in [defect-history.md](defect-history.md).

| Defect | Who is affected, and how | State | Regression check / Notes |
| --- | --- | --- | --- |
| **`D10` `--fuel` bounds depth, not work** | Anyone checking untrusted input: exponential work can occur within default recursion depth. | **Mitigated.** `--timeout-ms` enforces a wall-clock cap (exit `3`, `TIMEOUT`), and `M10.0n` numerals evaluate `Nat` recursion under a step budget (`fuel × 1024`; [numerals.md](design/numerals.md)). A deterministic cross-host step budget for the rest of the kernel is deferred ([step-budget.md](design/step-budget.md)). | `tests/boundaries.sh`; `scripts/bench.sh` |
| **#154 Projection swapped between identically shaped structures** | Anyone relying on the validator to catch an elaborator bug when two visible structures share the same field layout (e.g. `IsMeetSemiLattice` and `IsJoinSemiLattice` in `lib/Hierarchy/Lattice.fj`). | **Open in the validator; no command reaches it.** `feijoa check` reads no hints, and the disk cache is gone ([ADR-27](decisions/adr-27-no-core-text-format-no-disk-cache.md)). Nominal projection checking is deferred until honest input reaches it ([validator-determinacy.md](design/validator-determinacy.md)). | `FeijoaTests/V2/Features.lean` §52c.11 records that the validator still accepts the swap |
| **#225 Omitted implicit arguments and wildcards not pinned by validator** | Anyone relying on the validator to pin every inferred core term: `V2ArgsMatch` and `V2Matches.wildcard` accept any choice that the kernel types. With `def k {n : Nat} (p : Path Bool (small n) true) : Nat := n`, where `small` holds for 0 and 1, the source `k (<i> true) = 1` is refused, but core with `n = 1` filled in passes. | **Open in the validator; no command reaches it.** Tracked in [specification.md](design/specification.md#open-questions) Q3 and [validator-determinacy.md](design/validator-determinacy.md). | None: the case needs a hint, which only the tests can pass |
| **#231 / #235 Explicit argument filling an implicit slot via non-head global** | Anyone relying on the validator to catch an elaborator bug when a global with implicit binders is reached through a bare global, `let`, or annotation (`#235`). | **Narrowed (#231); open (#235).** `noImpApp` rejects implicit-headed global applications; non-head paths (`#235`) are left as free positions until honest input reaches them. | `FeijoaTests/V2/Recent.lean` §63 |
| **#236 Annotated or local implicit-Pi global applied to an argument is rejected** | Authors applying a global annotated with a non-leading implicit binder, a local binder with an implicit-Pi type, or a multi-use typed `let` of one. With `g` a global of that type, `(g : Pi (b : Bool) -> Pi {A : U 0} -> El A -> El A) true false` fails. | **Narrowed (2026-12-12).** Leading implicits on `(e : T)` work (`V2Matches.annImplicits`); non-leading implicits and local implicit-Pi binders still fail `SURFACE_BODY_MISMATCH`. Only valid input is rejected. | `FeijoaTests/V2/Recent.lean` §67 |
| **#407 Instance slot filled with another class of the same layout** | Authors using ADR-19 instance arguments where two visible classes share a field layout, such as `IsMeetSemiLattice` and `IsJoinSemiLattice` in `Hierarchy.Lattice`. | **Fixed in instance search (`instOfClass`, 2026-12-20); narrowed gap open.** A slot solved by unification *before* search can still take a same-layout class (`solvedDecl`), and `V2InstFill` in the validator does not compare class names. The kernel still checks types, so no false theorem is accepted. | `FeijoaTests/V2/InstanceClassName.lean`; `FeijoaTests/V2/InstanceDeclared.lean` |
| **#503 Cost still explodes in nested `Glue` compositions outside the case #493 closed** | Authors who extract or check a computation through several nested compositions in the circle or another univalent family. **Extraction:** `feijoa extract` on `winding (decodePos n)` takes 3.4, 12.4 and 48.9 million allocations at `n` = 4, 6 and 8. **Checking:** a composition along `helix` whose tube has a face that can hold took 8.0 million allocations with one loop and ran past 10 s with two; the kernel also refused the one-loop example. | **Open** (2026-12-27). #503 tracks the extractor, whose reducer applies the same copying rule. The kernel's reachable tubes have no issue yet; the `Glue` rule still copies them twice, but whether that is the whole cost is not traced ([research log](research-log/2026-12-27-nested-glue-tubes.md)). | None yet |

### Standing limits

These are boundaries of the current design, not defects. Each is owned by the linked specification.

| Limit | Owner |
| --- | --- |
| An acceptance guarantees a structural match (`V2ModsMatch`) with the checked core module; inferred implicits, omitted motives, `_`, and `a = b` carriers are chosen by the unverified elaborator. `--emit-core` prints the core module for reading; it refuses names and bodies that it cannot print faithfully, but no theorem says that the printed text matches what the kernel checked. | [specification.md](design/specification.md#what-a-reader-can-rely-on), [correctness.md](design/correctness.md#why-the-elaborator-is-checked-not-verified), [ADR-27](decisions/adr-27-no-core-text-format-no-disk-cache.md) |
| The character-to-token boundary (`lexV2Chars`, `parseV2Chars`) is its own specification. | [correctness.md](design/correctness.md) |
| Assumption ledgers are proved sound (no omissions), not minimal (minimality is tested). | [correctness.md](design/correctness.md) |
| Standalone native programs trust the Lean emitter (`EmitLean`), `exportedMain`'s `IO`, `lean -c`/`leanc`, and the OS; `--verify` only compares two printed forms. `feijoa extract --run` avoids the emitter and the C toolchain: it evaluates the `CoreIR` inside `feijoa` and trusts the compiled `feijoa` program instead. | [extraction.md](design/extraction.md), [native-tcb.md](design/native-tcb.md) |
| Erased input preconditions (`PathP`, `Id`, `Empty`) are caller obligations, flagged in emitted headers and `--json`. | [extraction.md](design/extraction.md) |
| Polymorphic entries and live runtime cubical operations are rejected at extraction. | [guide.md](guide.md#7-verified-program-extraction-feijoa-extract) |
| An unannotated β-redex is derivable but uncheckable; kernel completeness is stated for annotated signatures. | [kernel.md](design/kernel.md) |
| `Main.lean`, the LSP I/O loop, and `tools/` are unverified drivers around verified functions. | [design/README.md](design/README.md#trust-boundary-accounting) |
| Whether a checked homotopy theorem is true of ordinary spaces is expected and not proved. Some injectivity rules fail in the known models of spaces, and no proof was found that they add no equations. | [model.md](design/model.md#what-the-model-says-about-spaces) |
| No repository license file yet (#10); [compatibility.md](design/compatibility.md) states the compatibility policy. | [README.md](../README.md), [PLAN.md](../PLAN.md) |
