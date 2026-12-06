# Feijoa Project Plan

Feijoa's version 1 deliverable is a **standalone, machine-verified batch checker (`feijoa check`) and verified program extractor (`feijoa extract`)** for Cartesian cubical type theory, written and proved sound in Lean 4 (`v4.36.0`). See [docs/vision.md](docs/vision.md) for the product boundary, [docs/design/README.md](docs/design/README.md) for the system architecture, and [docs/capability-map.md](docs/capability-map.md) for live status.

### Where the plan stands (2026-12-04)

Phases 0–10 and 12 are concluded. Fragments `F1`–`F6b` (`Quot A R` and `Pushout A B C f g`), the
`V1`/`V2` front ends (including named `structure`s and `section`s), `V3` tooling, the semantic
extraction bridge and the 47-module library under `lib/` are in mainline, with their theorems
pinned. [docs/plan-history.md](docs/plan-history.md) records the concluded phases. Phase 11 is
active: cost proofs on one monadic source (#124), proofs about the LSP server (#138, #205–#207),
and the native trusted base (#208).

The stage-3 library review recommends holding the library's scope. The working preferences that
the owner set on 2026-11-26 ([ADR-18 and ADR-19](docs/decisions.md)) are hypotheses under trial: a
stage report that contradicts one reopens it.

This file owns active scope, the risk register and the next step. It does not repeat live counts:
[Feijoa/Audit.lean](Feijoa/Audit.lean) and [scripts/verify.sh](scripts/verify.sh) own the theorem
inventory, and [docs/capability-map.md](docs/capability-map.md) owns current state and open defects.

## Roadmap and phase gates

The project advances through staged phases (`F1`–`F6b`, `V1`–`V3`, and Phase 8–10 hardening). Every phase ends with an **observable end-to-end exit gate** and keeps `main` green. Risky bets are resolved up front by time-boxed PoCs ([docs/pocs.md](docs/pocs.md)) rather than discovered mid-rewrite.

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
    PoC9["PoC 9 Gate (M6.5–M6.6)\n(Rules Split + Lvl Algebra\n& eval0 Bridge)"]
    P6b["Phase 6b: F5b Universe Poly\n(M6.7–M6.9: def.{u, v}, ua.{1} on U 0,\nAuto Level Inference & Extract)"]
    PoC10["PoC 10 Gate (M6.10–M6.11)\n(Residualize/Universe Split +\nSwan Id & Strict J Spike)"]
    P6c["Phase 6c: F5c Swan's Id\n(M6.12–M6.14: Id, idIn/reflId,\nStrict J, id_s1_not_uip)"]
    P7a["Phase 7a Speedup\n(8.72× Conv.lean)"]
    P7b["Phase 7b: V3 Tooling\n(M7.1–M7.6: Verified Prefix Cache,\n.fjc Disk Cache, feijoa lsp & Agent Bridges)"]
    P8["Phase 8: Library, Docs & Quality\n(M8.1–M8.5: Doc/Link Gate, Unified V2.Prelude,\ndocs/guide.md, Obs Adequacy & Monolith Splits)"]
    P9["Phase 9: HoTT Foundations, V2 Ergonomics\n& Semantic Extraction Bridge (M9.1–M9.4)"]
    P10["Phase 10: F6 Core & V2 Structures\n(PoC 11: Quot A R, Pushout,\nV2 structure/records over Σ)"]
    P11["Phase 11: Stage 3 TCB, Cold Speed\n& Library Tooling"]
    P12["Phase 12: Library Ported from Quince\n(lib/: Pilot, Algebra Tower,\nIntegers & Rationals, then a Review)"]

    P0 --> P1 --> PoC5 --> P2 --> PoC6 --> P3 --> P4 --> PoC7 --> P5 --> P7a --> PoC8 --> P6 --> PoC9 --> P6b --> PoC10 --> P6c --> P7b --> P8 --> P9 --> P10 --> P11 --> P12
```

---

### Phase 11: Stage 3 Extraction TCB Reduction, Cold Batch Speed & Library Tooling (Active)

**Goal:** Shrink the remaining native-extraction TCB and keep batch checking fast as library size scales from `~10` to `100+` modules.

- **Stage 3 [EmitLean.lean](Feijoa/Extract/EmitLean.lean) TCB reduction (concluded 2026-11-29):** Extracted zero-import [Feijoa/Extract/Runtime.lean](Feijoa/Extract/Runtime.lean) imported by `CoreIR.lean` and `Codec.lean`, and embedded it verbatim in `EmitLean.lean` via `include_str "Runtime.lean"` (eliminating ~180 lines of manual prelude duplication by construction, guarded by standalone zero-import compile + byte-for-byte identity + parity checks in `tests/extraction.sh`); evaluated `--verify-replay` and retained `--verify` (`exported_matches_ir := rfl`) because uncompiled kernel replay on multi-module `.fj` libraries is impractical (Issue #54).
- **Cold batch kernel & frontend optimization (concluded 2026-11-29, Phase 11.3a + 11.3b):** Callgrind profiling eliminated two major cold-batch bottlenecks with zero TCB expansion and zero axiom changes: (11.3a) monomorphic unboxed `nameEq`/`modNameEq`, `lvlsMatchLazy` skipping `metaEnv` scans on locals in `Validate.lean`, and `nameEq`-first symbol lookups; (11.3b) `FastTSub.spine` $O(1)$-indexed parallel multi-argument β-reduction in `whnfTm` and `stripLazyHead`. Combined cold-batch speedups: `examples/v2/Algebra.fj` `596 → 176 ms` (`3.38×` V2 / `1.84×` `--v1-strict`), `lib/Lib.fj` (13 modules) `3.43 → 1.21 s` (`2.84×` V2 / `2.36×` `--v1-strict`), `EckmannHiltonSquares.fj` `1.79 s → 948 ms` (`1.89×` V2 / `1.89×` `--v1-strict`), `Identity.fj` `305 → 197 ms` (`78.5 ms` `--v1-strict`), and `scripts/verify-lib.sh` `8.2 s → 2.9 s` (`2.83×`).
- **Selective, hiding, qualified & aliased import controls in `V2` (concluded 2026-11-29, Phase 11.4):** Added contextual `import [qualified] Mod [as Alias] [(a, b) | hiding (a, b)]` in `V2/Parser.lean` (`qualified`/`as`/`hiding` stay ordinary identifiers everywhere else), parse-time alias collision rejection + canonical alias rewriting (`buildModAliasesChecked`, `rewriteKnownModExpr`), `UNKNOWN_IMPORT_NAME` checks on nonexistent selective/hiding names, verified `Validate.lean` (`varVisibleUnqual`/`varResolvesToImport`, `varQual`/`noImpVarQual`/`globalAppQual`) + `Binding.lean` preservation preventing cache tampering, LSP alias hover/def + import-filtered completion + `impSpecs`-keyed `declPrefixCache`, and 5 specification pins in `Feijoa/Audit.lean` (`149/149` pins, strictly `[propext, Quot.sound]`).
- **Native trusted base (research note concluded 2026-12-03, issue #208):** [docs/design/native-tcb.md](docs/design/native-tcb.md) compares four routes to shrink what a native extracted program trusts. It recommends running the proved `CoreIR` evaluator inside `feijoa` first (proposed as #216, for the owner to adopt), then moving the `main` wrapper into the verified runtime and checking the shipped file. Proving the printer (#151) stays as hardening; a CakeML back end is not recommended now.
- **Remaining external distribution prerequisites (deferred until needed):** Editor client packaging (VS Code / Neovim over `feijoa lsp`), hosted CI running `scripts/verify.sh` (Issue #6, deferred by owner), and repository license when desired (Issue #10).

- **Cost proofs (issues #100, #124, #125):** Stage 1 is done (#100: size and post-zonk proofs, and the compiled-code cost audit). Stage 2 is active as #124; Stage 4 (#125) has not started. *Cost proofs on one monadic source (begun 2026-12-03, issue #124, [ADR-22](docs/decisions.md#adr-22-cost-proofs-on-a-single-monadic-source)).* `Ty.shiftDT`/`Tm.shiftDT` and `Cof.dshiftAt` are the `Id` instances of `MonadTick` sources. Their counted runs are proved to take exactly `size + cofSize` steps for a type or term and `size` for a cofibration. The cost audit checks that a counted function reaches only counted functions, non-recursive helpers (such as `Dim.dshiftAt`) and constant-time `Init` constants on a pinned list. Next, each its own batch: convert the other functions #124 names (`Span.nameEq`, conversion, `checkV2AppSpine`, `Extract/Reduce`).
- **Proofs about the LSP server (issues #138, #205, #206, #207):** The server's checked verdict is proved sound (#138). Batch acceptance is proved to give every step of the server's cold path, and `analyzeDocument` is proved to mark such a document checked; that last theorem is not pinned, because ADR-05 makes allowlist additions an owner decision (#205). Selection ranges select an identifier (#206), and the stdio header reader is a proved pure scanner (#207). #221 records a startup check where the server is stricter than batch.
- **Follow-ups from the 2026-11-26 review:**
  - *Implicit argument slots.* The validator accepts any term the elaborator puts in an implicit slot, and the kernel checks only its type. Whether such slots should be constrained, as ADR-19 proposes for instance slots, is an open question with no work scheduled (owner, 2026-11-26).
  - *`let` under a shadowing binder (concluded 2026-11-29, Phase 11.2).* `Feijoa/Frontend/V2/Elab.lean` detects when zeta-expanding a non-dependent `let` (`usesInTy == 0 && !usesVarInDepPos 0 body'`) would place a free local, dimension, or unqualified global of its RHS under a shadowing binder (`collectFreeNamesAux` + `usesVarUnderShadow`) and lowers it to an annotated β-redex with a fresh Pi binder name (accepted directly by `V2Matches.letBetaAnn` / `V2ParamsBodyMatch.nilLetBetaAnn` and `BindingPreserved.letBetaAnn`, with 0 validator/kernel changes). Genuinely dependent shadowing `let` bindings still refuse with `NAME_CAPTURE` (`FeijoaTests/V2.lean` §55, `tests/alpha_invariance.py`, `tests/boundaries.sh` `[Phase 11.2]`).
  - *Kernel step budget (design note concluded 2026-11-29).* [docs/design/step-budget.md](docs/design/step-budget.md) compares depth `fuel`, wall-clock `--timeout-ms`, and threaded `StepOutcome` counters across the 17-file / 19,225-LOC kernel (`Eval/`, `Conv/`, `Check.lean`, `Complete.lean`) and recommends keeping depth `fuel` + `--timeout-ms` until/unless deterministic cross-host rejection of untrusted inputs is needed.
  - *Module provenance in reports & compatibility policy (concluded 2026-11-29, Phase 11.5).* [docs/design/compatibility.md](docs/design/compatibility.md) defines the compatibility policy for `.fj` (`V1`/`V2`) syntax, CLI flags/exit codes, JSON schemas, `.fjc` cache artifacts, and LSP 3.17; `feijoa check --json` now emits an additive `"sources"` map (`ModulePath → canonical realPath` in `modules` order across `V2`, `--v1-strict`, and `--cache-dir`).
  - *Distribution.* A repository license (Issue #10) and a hosted CI workflow running `scripts/verify.sh` (Issue #6, deferred by owner) remain prerequisites for external distribution; `.fj`/CLI/JSON compatibility is now documented in [docs/design/compatibility.md](docs/design/compatibility.md).

---

### Phase 12: Library Ported from Quince (`lib/`, `M12.1`–`M12.3` and a review)

**Goal:** Build a library of mathematics in Feijoa's language, ported from Quince, that the verified core never imports. The outcome this phase serves is a decision: after three stages, enough measured evidence to say whether porting the rest of Quince is worth its cost. Quince stays in Rocq and stays the source of truth.

The owner set the following on 2026-11-26. Each is a working preference, to be revised if a stage report contradicts it.

- **Home:** `lib/` in this repository, with its own gate `scripts/verify-lib.sh` that also rechecks every module with `--v1-strict`. While a change is reviewed, a commit to `lib/` touches no file under `Feijoa/` or `Main.lean`; a pull request may be squashed when it lands ([lib/README.md](lib/README.md#commits)).
- **Who:** Feijoa's sessions run the stages, because every stage also files front-end defects.
- **Licensing:** the pilot proceeds. Every ported file's header and ledger row name the Quince file and commit, the original upstream source and its license. Choosing a license for this repository is a prerequisite for distributing the library, not for writing it.
- **Order:** stages follow what Feijoa can express, not Quince's directory order.

Each stage records three numbers per ported file: Feijoa lines per Rocq line, check time per declaration, and defects filed against Feijoa.

1. **`M12.1` — Pilot (completed 2026-11-29; [report & addendum](docs/experiments/m12-1-library-pilot.md)).** Created `lib/`, `lib/Lib.fj`, `scripts/verify-lib.sh` (with `--v1-strict` recheck, kernel-checked `lib/statements/` snapshots, and `--bench-module`), `lib/LEDGER.md`, and provenance headers. Ported all twelve pilot files (`Numbers/NatArithmetic.v`, `Combinatorics/NatPow.v`, `Combinatorics/NatDivides.v`, `Combinatorics/Cantor.v`, `SyntheticHomotopy/EckmannHiltonSquares.v` through `Syllepsis.v`, `Combinatorics/SchroederBernstein.v`, and `OrderTheory/{Preorders,PartialOrder,MonotoneMaps,LeastFixpoint}.v`) plus `Hierarchy/Orders.v` and the 7 transitive DCPO modules using `M10.3` structures and `M10.3s` sections (**28 modules**, `1.56×` Feijoa/Rocq lines across the 12 pilot files, `1.39×` across all 20 ported files, `21.7 s` full gate time, `0` assumptions, every row reviewed).
2. **`M12.2` — Algebra tower (completed 2026-11-30; [report](docs/experiments/m12-2-algebra-tower.md)).** Ported all nine algebra-tower files (`Hierarchy/Operations.v`, `Apartness.v`, `Monoid.v`, `Group.v`, `Ring.v`, `ApartRing.v`, `Field.v`, `OrderedRing.v`, `OrderedField.v` alongside `M12.1`'s `Hierarchy/Orders.v`) using explicit `M10.3` structures and `M10.3s` sections (**37 modules**, `1.35×` Feijoa/Rocq lines across the 9 algebra files, `278` emitted decls, `0` helpers, `0.0–16.1 ms/decl`, `24.3 s` full gate time, `0` assumptions). Measured `1.57×` surface / `2.04×` expanded char length (`3.54×` at `OrderedField`), `47.8%` (`50.4%` w/ factored parent binders) of lemma applications carrying hand-written hierarchy paths, and `24.5%` top-level (`28.1%` w/ fields, `92.9%` in `OrderedField`) operator share.
3. **`M12.3` — Integers and rationals (completed 2026-11-30; [report](docs/experiments/m12-3-integers-rationals.md)).** Added `Foundations.Quotient` (over kernel `F6a` `Quot`) and `Foundations.Integers` (`Spaces.Int`), and ported all eight integer/rational files (`Numbers/Int.v`, `IntOrder.v`, `IntSign.v`, `Rationals.v`, `RationalsRing.v`, `RationalsField.v`, `RationalsOrder.v`, `RationalsOrderedField.v`) (**47 modules**, `1.69×` Feijoa/Rocq lines across the 8 ported files, `200` emitted decls, `0` helpers, `1.8–13.1 ms/decl`, `28.2 s` full gate time, `0` assumptions), stating `Numbers.RationalsOrderedField.isorderedfield_Q` with the exact laws of Quince's `RationalsOrderedField.v`.
4. **Stage-3 review (completed 2026-11-30; [review](docs/experiments/stage-3-review.md)).** Recommends **hold**: keep the 47-module verified library (`37` ported Quince files, `1.45×` overall lines, `28.2 s` gate time, `0` assumptions) as a foundation for Feijoa's own cubical proofs and certified extraction work, and do not widen into Dedekind reals (which require `125` `linarith` + `13` `cfield_paths` + `36` `cring_paths` calls plus ADR-19 ergonomics) unless those prerequisites are prioritized.

**Stop conditions (first guesses; the pilot report replaces them with measured ones).** Stop the current stage and write up what was found if: the port finds an acceptance of a false or mis-stated declaration; after five files, Feijoa lines per Rocq line exceed 3, or more than one file in three needs a Feijoa change before it can be stated; the library gate takes more than 10 minutes; or a reviewer cannot classify a statement against its Quince original.

The seven domains this phase listed before 2026-11-26 (foundations, order theory, algebra, analysis, topology, category theory, and measure theory with probability and decision processes) remain the direction that the stage-3 review decides about. They are not a work queue.

---

## Risk register

| Risk | Severity | Current status & active signal | Mitigation / Fallback |
| --- | --- | --- | --- |
| **R1: Dimension-indexed fibrant universe & HIT model (`F3`–`F6b`)** | Low | **Resolved across `F1`–`F6b` (`M3.7`–`M10.4a`):** Mathlib-free Kripke open-dimension cubical PER (`Feijoa/Model/`, modular `Universe/*`, `Kan/*`, `Interp/*` with binary ground-`eval0` bridge + `HitSoundness.lean`) proved full `F1`–`F6b` consistency, generalized open-level universe separation, full recursive `ObsTy` observable adequacy (`adequacy_obs`/`adequacy_obs_eq`) & `sum_inl_inr_disjoint`/`list_nil_cons_disjoint`, `S¹` `¬ UIP` for both `PathP` (`circle_loop_refl_path_empty`) and Martin-Löf `Id` (**`id_s1_not_uip`**), `id_bool_disjoint`, `Susp Empty` pole separation, constructive **`π₂(S²) ≠ 0` (`susp_s1_surf_refl_path_empty`)**, `Trunc Empty` emptiness (`trunc_empty_empty`), `Trunc` non-splitting (`trunc_no_choice_bool`), `F6a` set quotient separation (`quot_empty_rel_disjoint`, `quot_parity_zero_ne_one`), and `F6b` homotopy pushout separation (`pushout_empty_inl_ne_inr`, `pushout_bool_loop_ne_refl`) strictly within `[propext, Quot.sound]` | Revisit only if future cell complexes (e.g. general HIT schemas) require a presheaf rewrite |
| **R2: Dual-scope binder churn (`Fin` vs. `Nat`)** | Low | **Resolved across `F1`–`F6b`:** Well-scoped `Fin` needed **0 dependent syntax casts** across all mainline `F1`–`F6b` files (incl. `Susp`, `Trunc` via `PathP`-encoded `truncSqTy`, declaration-scoped `Lvl`, Swan `Id`, `Quot`, and `Pushout` with unified `Tm.coeHit`) | Monitor only if future indexed inductives introduce arithmetic index casts (`n + k`) |
| **R3: Direct parser/elaborator proof burden slows grammar iteration** | Low | **Cleared across `F1`–`F6b` (`M3.3`–`M10.4b`):** Direct LL(1) `V1` parser (strictly lazy in `parseAll`, `parseCofAll`, and `parseLvlAll`) + elaborator keeps all 6 clauses of `checkCharModules_sound` directly verified within `[propext, Quot.sound]`, while `V2` ergonomics (`structure`, `section`, tactics, `match`) live in `Frontend/V2/` (ADR-07 / ADR-15) | Keep new surface sugar in `V2` validated by `Validate.lean` |
| **R4: Face-decider DNF expansion or nested `Glue` face splits slow checking** | Low | **Mitigated; #152 open** (`entailsDec` still builds all `2^k` DNF branches: 410 ms at `k = 16`). Earlier work (`Phase 7a` + `M10.0d` `FastSubst` + `D18` + `Phase 11.3`): Zero-closure `FastSubst` (`FastTSub.spine`), direct `convTy`/`convTm`/`convNeut`, `D18` non-exponential mismatch fallback, and monomorphic `nameEq`/`modNameEq` cut `EckmannHiltonSquares.fj` from ~900 s to `948 ms` (`V2`) / `619 ms` (`--v1-strict`) and `Identity.fj` to `197 ms` (`V2`) / `79 ms` (`--v1-strict`); interactive `feijoa lsp` incremental tail edits check in `< 10 ms` | Monitor batch `V1` kernel checking as Phase 12 libraries scale |
| **R5: `Glue`/`com` residualization code blowup or dynamic universe paths** | Low | **Resolved across `F1`–`F6b` (`M3.5`–`M10.4b`):** Static residualization + `letIn` + verified `CoreIR.optCase` (`natCase`/`listCase`/`sumCase`) + `--lift-bool` + `listFoldHost` + `.app` polymorphic monomorphization + `Id`/`Quot`/`Pushout` erasure & lowering + certified `hasErasedInputPreconds` + `Feijoa.Bridge` end-to-end semantic adequacy extracts cleanly to standalone native C across `F1`–`F6b` (incl. `certQuotParity`, `certZQuotDiff`, `certMonoidPow`, `certPushoutBit`) | Fall back to verified interpreter backend only if future workloads need unbounded dynamic `ua` |
| **R6: Scope creep into tactics, LSP, or Mathlib-scale libraries** | Low | **Controlled:** Phases 0–10 (`F1`–`F6b`, `V1`–`V3`, `structure`, `section`) shipped strictly on scope | Keep hosted CI, binary packaging, licensing, and future core extensions cleanly PoC-gated |
| **R7: Audit drift (unpinned theorem signatures, missing theorems, dead doc links, or DAG bypasses)** | Low | **Mitigated (`M2.6`–`M10.4b`):** All headline declarations in `Feijoa/Audit.lean` carry matching explicit signature pins + `REQUIRED_THEOREMS` & `PRODUCTION_ENTRY_THEOREMS` checks in Gate `[4/7]`; Gate `[5/7]` mechanically enforces every inter-layer DAG edge plus `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`/`implemented_by`/`extern`/`csimp`/`opaque` bans and compiled `.olean` `feijoa-audit`; Gate `[7/7]` mechanically validates all Markdown relative links/anchors, PoC `Replay` lines, and `tools/*.py` syntax; `scripts/test-verify-gates.sh` tests Gates `[4/7]`, `[5/7]`, and `[7/7]` with reason-checked negative controls | Keep Gates `[4/7]`, `[5/7]`, `[7/7]` + `test-verify-gates.sh` synced with any future public theorem, layer, or doc surface |
| **R8: Cubical face-context & Miller unification complexity (`V2`)** | Low | **Resolved across `F1`–`F6b` (`M5.2`–`M10.4b`):** `faceMonotonic` (`Feijoa.Kernel.entailsDec` freeze), `M10.0u` same-head unification (`hasSameStructHead`), and complete `inferETmType?` + `ELvl` unification (`unifyLvl`) pass `META_SCOPE_ESCAPE`/`META_FACE_ESCAPE`/`UNSOLVED_LEVEL_META` negative tests and cleanly elaborate all `examples/v2/` libraries (`Equiv`, `Hedberg`, `LoopSpace`, `Hopf`, `Suspension`, `Truncation`, `UniversePoly`, `Identity`, `Quotient`, `Algebra`, `Pushout`) | Revisit only if future work adds higher-order universe-level constraint solving (`max ?u ?v =?= ...`) |
| **R9: Statement/`def`-body skeleton validator complexity & soundness (`V2`)** | Medium | **Open: #154 and #225.** `V2ModsMatch` leaves the `V1` side free where the kernel's typing does not pin it: a projection's structure (#154), an implicit argument or a wildcard (#225). An elaborator bug could use this freedom to produce a `V1` term the source does not mean, and the validator would not catch it; edited cache objects showed the gap, but forged files are out of scope (ADR-23). The planned specification is a determinacy theorem for the validator (next steps). Earlier work, proved (`M10.0r`, Issue #16, `M10.2`–`Phase 11.4`): `Feijoa/Frontend/V2/Binding.lean` proves `v2Matches_preserves_binding` and `checkV2ModsMatches_preserves_binding` within `[propext, Quot.sound]` (pinned in `Audit.lean`); `expandStructDecl_*`, `expandSectionDecl_*`, and Phase 11.4 import-control specification theorems are pinned in `[propext, Quot.sound]`; `tests/alpha_invariance.py`, the binder-hygiene table in [v2-elaborator.md](docs/design/v2-elaborator.md#binder-hygiene-defects-d4d5), and adversarial kernel-valid bypass suites (`FeijoaTests/V2.lean` §46/§51c/§52c/§53/§54c/§56d) cover all `F1`–`F6b`, `structure`, `section`, and import-control forms | Preserve `Validate.lean` separation, formal binding-preservation proof, and adversarial red-team tests (`AGENTS.md` #9) for any future surface sugar |
| **R10: `V2` elaboration + `V1` recheck latency overhead** | Low | **Resolved (`M5.5`–`M9.3` + `Phase 11.3`):** After `Phase 11.3a` (`nameEq`/`modNameEq` & `lvlsMatchLazy`), `V2` checking is `1.1×–1.6×` `--v1-strict` across `lib/` and `examples/v2/` (with full `lib/Lib.fj` in `1.21 s` V2 / `745 ms` `--v1-strict`), while warm `.fjc` revalidated hits save `V2` elaboration cleanly and `feijoa lsp` incremental prefix reuse runs in **`~7–9 ms`** | Keep `scripts/bench.sh` Sections 1–4 tracking `V2/V1`, `--cache-dir`, and incremental LSP latency |
| **R11: Cache tampering, stale dependency reuse, or LSP framing bugs (`V3`)** | Low | **Resolved for the verified check.** Since 2026-12-04, `feijoa check --cache-dir` without `--trust-cache` runs on the sources and reads no hints, so the cache cannot make it accept anything the uncached check rejects; gate `[4/7]` fails if `Main.lean` names a hinted checker. A `--trust-cache` run passes cached objects only for the modules it trusts. Files on disk are trusted (ADR-23). Earlier work (`M7.2`–`M7.5`): `checkV2CharModulesWithHints_sound` & `check{SModules,DeclPrefix}_resume_sound` proved in `[propext, Quot.sound]` and pinned in `Feijoa/Audit.lean`; `--cache-dir` always re-runs `Validate.lean` + verified `V1` kernel (rejecting tampered `.fjc` with exit `1` `CACHE_TAMPERED` under `--strict-cache` and healing under default `--cache-dir`); transitive invalidation, `lastGood` downstream preservation, and LSP 3.17 negative protocol controls (`-32700`, `-32002`, `-32601`, `-32600`, `exit` `0`/`1`) verified in `FeijoaTests/V2.lean`, `FeijoaTests/LSP.lean`, and `tests/extraction.sh` | Keep adversarial cache/LSP negative suites in Gate `[3/7]` and Gate `[6/7]` *2026-11-26 (`M10.0r`):* the audit now pins the strict hint-assisted checker that `--cache-dir` actually runs (`D6`), a cache that cannot be written is a warning (`D8`), and a frame without a usable length ends the LSP session (`D8`). |

## Immediate next step

Phases 0–10 and 12 are complete on `main`, and the [stage-3 review](docs/experiments/stage-3-review.md) recommends holding the library's scope.

**Owner direction (2026-12-04):** "You should be relying more and more on formal proofs of correctness, you should be spending more time trying to find ways to make things provable and less time dealing with bugs discovered by chance."

#154 shows why. It existed while `checkV2CharModulesWithHints_sound` was proved and true: the theorem's conclusion was too weak. So work is chosen by the specification that would have ruled out a class of bugs, and the acceptance check for a change is a theorem where one can be stated. Each item below is a working hypothesis with that check, in priority order:

1. **Validator gap #231 ([design note](docs/design/validator-determinacy.md)).** Probing the rule choices the note marked unchecked found two places where the validator accepts a `V1` that means something else.
   - **#230, fixed 2026-12-06.** Inside `def f`, a recursive `f k` became an import's `f`, so a theorem false for the definition as written checked. Now the declaration's own unqualified name means the declaration in the elaborator, and the validator never matches it as a global (`isOwnDeclName`).
   - **#231, next.** `noImpApp` would let an elaborator bug that skips an implicit argument through. Fix it with a premise on the rule, keeping `v2Matches_preserves_binding` and the checker's soundness proof. Check: the negative test, and `lib/`, `examples/` and the alpha-invariance corpus still pass.

   Nominal projections (#154) are deferred: no projection in the corpus can be swapped (the note has the measurement).
2. **`PrettyV1` round trip (#150).** Prove that parsing `prettySModule m` gives back `m`, up to spans. `--emit-v1`, the cache's `v1Source` and the `--strict-cache` comparison rest on it.
3. **Unproved seams already recorded.** `pathToModName (modNameToPath root) = root`, which the batch half of #205's hypotheses needs. It holds for a non-empty name whose components contain no `.` (empty components are fine), and its statement mentions `String.splitOn`, which depends on `Classical.choice` in Lean `4.36.0`, so pinning it would need an allowlist addition (an owner decision). The `IO` header loop of #207 is `readHeaderFrom` since 2026-12-04, proved equal to `scanHeader` over a byte list, result and unread bytes alike (`readHeaderFrom_scanHeader`); the byte source and the step from a list to `IO` remain unproved.
4. **#151 and #152.** Scope `EmitLean`'s variable names by the IR context; replace the cofibration solver with a verified depth-first one.
5. **#98 (`let` copies) and #221 (LSP startup), as theorems.** For #98, extend `v2Matches_preserves_binding` to the sharing rule instead of relying on a differential run. For #221, route the server's startup through the proved per-document path, so batch parity follows from #205's theorems instead of rewritten tests.
6. **#124 (cost proofs).** Convert `Span.nameEq`, then conversion, `checkV2AppSpine` and `Extract/Reduce`, one batch each. Check: each `_cost` and `_val` theorem, the counted-function audit, and unchanged library check times.
7. **Native extraction over `lib/`.** The stage-3 review's second hold item: extract `Int` and `Q` arithmetic and comparisons from `lib/` to native C through `CoreIR`. Check: the extracted programs agree with the checker's evaluation on sample inputs.

#154 and #98 ask the owner to choose between options. Where the choice is reversible, the hypothesis rule in [AGENTS.md](AGENTS.md#how-to-read-our-docs-rationale-over-dogma) applies: take the option the evidence supports, record it, and test it.

Questions for the owner, because a rule, an outside commitment or an owner-reserved decision is involved:
- whether to take on nominal projections (#154) or the validator characterization theorem now, or wait for a need (the design note's steps 3 and 4);
- whether #205's server-level theorem may join the `Classical.choice` allowlist (ADR-05 makes additions an owner decision);
- whether to adopt route D (#216), which the issue leaves to the owner; its exit criteria are a pinned theorem, byte-identical output on at least three native entries, and a timing table;
- a repository license, the library gate thresholds and the `OrderTheory` pilot's disposition (#10);
- whether to change the same-head unification rule after the investigation (#12);
- which checks proved by kernel evaluation stay kernel-checked (#54);
- hosted CI (#6, deferred by the owner).

Lower priority: #125, #141, #148, #149.
