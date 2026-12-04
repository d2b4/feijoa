# Proof-of-Concept Program

Feijoa tests its highest-risk architectural bets with small, time-boxed proofs of concept (PoCs) before committing thousands of lines of mainline code to a choice that is expensive to undo. Each PoC follows the lifecycle in [organization.md](organization.md#proof-of-concept-poc-lifecycle): code lives in `Feijoa/Experiments/<name>/` (never imported by `Feijoa.lean`), runs within a hard budget, produces a short report under `docs/experiments/<name>.md`, updates its gated ADR in [decisions.md](decisions.md), and either graduates into `Feijoa/` or is deleted.

## Overview and sequencing

All eleven architectural PoCs (each report's `Replay` line says whether its spike is in Git history; PoC 8–11 are not) (PoCs 1–6 for v1, PoC 7 for Phase 5 `V2` [ADR-15](decisions.md#adr-15-certifying-v2-elaborator-and-verified-skeleton-validator), PoC 8 for Phase 6 `F5` higher HITs, PoC 9 for Phase 6b `F5b` declaration-level universe polymorphism, and PoC 10 for Phase 6c `F5c` Swan's `Id`) are **concluded**. Per the [PoC lifecycle](organization.md#proof-of-concept-poc-lifecycle), their reports are retained under `docs/experiments/` and their concluded trial code has been retired (Gate `[5/7]` retains the `import Feijoa.Experiments` ban for any future PoCs).

| PoC | Gates | Core question | Status & report |
| --- | --- | --- | --- |
| **PoC 1: Cubical presheaf model in Lean 4** | ADR-03, ADR-12 | How costly is a `Type`-valued Cartesian cubical presheaf model (`Π`, `Σ`, `Bool`, `Nat`, `PathP`, diagonals) in Lean 4 without Mathlib? | Concluded — [poc1-presheaf-model.md](experiments/poc1-presheaf-model.md) (graduated into `F1`/`F2` model architecture) |
| **PoC 2: Binder representation shootout** | ADR-06 | For dual-scoped syntax (dimensions + terms), is well-scoped `Fin` or unscoped `Nat` cheaper for `subst_dsubst_comm` and checking in Lean 4? | Concluded — [poc2-binders.md](experiments/poc2-binders.md) (well-scoped `Fin` graduated into `F1`–`F2` mainline) |
| **PoC 3: Annotated `.fj` file checker + soundness** | ADR-07 | Can we verify a total parser, resolver, elaborator, and `checkFiles_sound` directly on a multi-declaration `.fj` file? | Concluded — [poc3-file-check.md](experiments/poc3-file-check.md) (graduated into `Feijoa/Frontend/`) |
| **PoC 4: Unbounded `Nat` extraction + self-certifying emission** | ADR-11 | Can `CoreIR` lower recursive `Nat` functions and emit Lean code with a kernel-checked agreement theorem + verified JSON codec? | Concluded — [poc4-nat-extract.md](experiments/poc4-nat-extract.md) (graduated into `Feijoa/Extract/`) |
| **PoC 5: Cofibrations, `com`, and fuel-bounded NbE speed** | `F2` architecture | Is compiled Lean fuel-bounded NbE over Cartesian cofibrations (`=, ∨, ∧, ∀`) fast enough on open terms and diagonals, with soundness proved ahead of completeness? | Concluded — [poc5-cubical-nbe.md](experiments/poc5-cubical-nbe.md) (graduated into `F2` mainline) |
| **PoC 6: Computational univalence extraction (`ua`)** | ADR-11 (`F3` extraction) | Does static residualization compile `transport (ua negEquiv)` and `Nat ≃ BinNat` transport into zero-overhead native Lean code? | Concluded — [poc6-ua-extract.md](experiments/poc6-ua-extract.md) (clears `F3` extraction gate) |
| **PoC 7: Bounded `V2` certifying elaborator & skeleton validator** | ADR-15 (`V2` architecture) | Does an untrusted total `V2 → V1` elaborator (implicit args, scoped Miller unification, `El` insertion, `match`) + verified `checkV2ModMatches` stay compact, cut authoring boilerplate `≥ 40%`, and reject statement/`def`/face tampering cleanly? | Concluded — [poc7-v2-elab.md](experiments/poc7-v2-elab.md) (clears `M5.0` gate; `70.9%` LOC reduction, `1.04×–1.07×` overhead, `[propext]`/`[propext, Quot.sound]`, all 5 negative tests rejected) |
| **PoC 8: Parameterized Higher HITs (`Susp A`, `Trunc A`) & `π₂(S²) ≠ 0`** | Phase 6 (`F5` architecture) | Can parameterized HITs (`Susp A`, `Trunc A`) avoid the `S¹` regularity collision, stay `DSub`-stable with zero dependent syntax casts, and admit a constructive `[propext, Quot.sound]` 2-cocycle proof of `π₂(S²) ≠ 0`? | Concluded — [poc8-higher-hits.md](experiments/poc8-higher-hits.md) (clears `M6.0` gate; locks `coeSusp`/`coeTrunc` + unconditional `com_susp`/`com_trunc`, `PathP`-encoded `truncSqTy`, `ordered_prism_all16` & `no_3cube_surf_to_refl` in `[propext, Quot.sound]`) |
| **PoC 9: Declaration-Level Universe Polymorphism (`Lvl` & `eval0` Bridge)** | Phase 6b (`F5b` architecture) | Can declaration-level universe polymorphism avoid a 3rd AST index, decide `zero`/`succ`/`lmax`/`lvar` order without `Classical.choice`, support heterogeneous `Equiv.{u, v}`, and keep `Model/Kan/*` free of level-env threading? | Concluded — [poc9-universe-poly.md](experiments/poc9-universe-poly.md) (clears `M6.6` gate; locks `Lvl`, `leDec`/`eqDec`/`ltDec`, `exists_ne_of_not_eqv`, heterogeneous `cSum`/`cPi`/`cSigma`, and binary ground-`eval0` `Interp` in `[propext, Quot.sound]`) |
| **PoC 10: Swan's Identity Type (`Id A a₀ a₁`) with Strict `J`** | ADR-13, Phase 6c (`F5c` architecture) | Can Swan's `Id` achieve strict judgmental `J` on non-regular motives (`S¹`, `Susp`, `Trunc`, `U l`) with `0` terms in `Cof`, `0` dependent casts, `mstep_det`, and a constructive `[propext, Quot.sound]` `IdRel`/`IdExp` PER? | Concluded — [poc10-swan-id.md](experiments/poc10-swan-id.md) (clears `M6.11` gate; locks `coeId` + unconditional `com_id`, `idIn`/`idRec`/`cId`, `strict_J_beta_s1`, and mutual `IdRel`/`IdExp` in `[propext, Quot.sound]`) |
| **PoC 11: `F6` Set Quotients (`Quot A R`) & Homotopy Pushouts** | Phase 10 (`F6` architecture, `M10.0`) | Can set quotients and pushouts follow the `F5` parameterized-HIT discipline (dedicated coercions, unconditional `com`, deterministic stepping, constructive separation)? | Concluded on a project report: the spike was not committed and cannot be replayed — [report](experiments/poc11-f6-quot-pushout.md); the Phase 10 exit gate in [PLAN.md](../PLAN.md) restates what mainline must prove |

---

## PoC 1: Cubical presheaf model ergonomics in Lean 4

- **Gated decisions:** [ADR-03](decisions.md#adr-03-checking-architecture-standalone-verified-kernel-vs-lean-model-translation), [ADR-12](decisions.md#adr-12-mathlib-dependency-policy).
- **Risk targeted:** Building a dependent cubical presheaf model in Lean 4 without Mathlib may suffer severe `Eq.rec` / `HEq` dependent-transport ("cast") boilerplate, or may work cleanly enough to serve both consistency and extraction specification.
- **Concrete artifact (`Feijoa/Experiments/PresheafModel.lean`, retired):**
  1. Define `CubeSub`, `SemCtx`, `SemTy`, `SemTm`, `Empty`, `Bool`, `Nat`, `Π`, `Σ`, and `Type`-valued `PathP` (with `Prop`-valued naturality and boundary proofs) following [design/model.md](design/model.md).
  2. Restrict an open dependent path along a **diagonal** substitution `i, j ↦ i` and prove both endpoint laws and `funext` for paths.
  3. Interpret a miniature `F1` syntax fragment (`Bool`, `Nat`, `Π`, `PathP`) into the model and prove `¬ HasType ... Empty` (consistency) and `⟦t⟧.val 0 .unit : Nat` (ground adequacy).
  4. Audit `#print axioms` on every theorem.
- **Measurements to record:** Total lines of Lean, count of explicit `▸`/`cast`/`HEq` steps, which equations hold by `rfl` vs. require proofs, build time, and exact `#print axioms` output.
- **Decision matrix:**
  - *Clean build (≤ 450 LOC, manageable transport proofs, zero `Classical.choice`):* Confirm `Feijoa/Model` on Lean core for `F1`, keeping standalone verified kernel for `feijoa check` (ADR-03).
  - *Heavy transport friction in naive `SemTy`, solvable via split CwF / indexed families:* Revise `design/model.md` representation before `F1` Model begins.
  - *Intractable without Mathlib or unusable for checking:* Confirm ADR-03 strongly (never use model for checking), keep `F1` consistency via syntactic normalization/simple set model, and defer full cubical model to a separate Mathlib-backed `F3` package.
- **Explicitly leaves out:** Cofibrations, Kan `com`, `Glue`, universes, and `S¹`.

## PoC 2: Binder and syntax representation shootout

- **Gated decision:** [ADR-06](decisions.md#adr-06-binder-representation-in-core-syntax).
- **Risk targeted:** Changing binder representation after `F1` lands forces rewriting every syntax, rule, kernel, model, and extraction proof. Feijoa has *two* variable scopes (dimensions + terms), making substitution commutation (`subst_dsubst_comm`) the decisive stress test.
- **Concrete artifact (`Feijoa/Experiments/BindersScoped.lean` and `BindersUnscoped.lean`, retired):**
  Implement the same tiny dependent fragment (`Dim`, `Bool`, `Π`, `PathP`) **twice** side by side:
  - *Variant A (Well-scoped):* `Dim d`, `Tm d n` indexed by `Fin d` and `Fin n`.
  - *Variant B (Unscoped):* `Dim`, `Tm` using `Nat` indices plus `Scoped d n` predicates.
  In both variants, prove:
  1. Dimension substitution identity and composition (`dsubst_id`, `dsubst_comp`).
  2. Term substitution identity and composition (`subst_id`, `subst_comp`).
  3. **Commutation law** `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]`.
  4. One small bidirectional typechecker step for `plam` and `lam` with soundness.
- **Measurements to record:** Lines of code per variant, count of index casts / `Fin` arithmetic rewrites vs. scoping side-condition discharges, compile time, and readability for future contributors/agents.
- **Decision matrix:**
  - *Variant A is ≤ 1.25× Variant B's lines with minimal cast pain:* Adopt well-scoped `Fin` syntax (stronger invariants by construction).
  - *Variant A hits dependent-index cast friction (> 1.25× lines or fragile rewrites):* Adopt unscoped `Nat` + `Scoped` predicates (matching Loquat's proven pattern), optionally evaluating `lean-subst` as a helper.
- **Explicitly leaves out:** Global signatures, cofibrations, `com`, NbE, and surface parsing.

## PoC 3: End-to-end annotated `.fj` file checker with soundness

- **Gated decision:** [ADR-07](decisions.md#adr-07-surface-to-core-verification-boundary).
- **Risk targeted:** Proving soundness from raw `String` bytes through lexing, parsing, name resolution, elaboration, and kernel checking (`checkFiles_sound`) can easily blow up if the parser or correspondence relation is over-engineered.
- **Concrete artifact (`Feijoa/Experiments/FileCheck.lean`, retired):**
  1. Implement a total recursive-descent parser for a tiny `V1` subset (`module`, `def`, `theorem`, `axiom`, `Bool`, `Nat`, `Pi`, `PathP`) over a minimal 2-file import graph.
  2. Specify `ParsesTo`, `ElaboratesTo`, and `AssumptionsSound` in Lean.
  3. Prove `checkFiles_sound` end-to-end with zero `sorry` and zero `Classical.choice`.
  4. Write negative tests: syntax error with source span, unknown identifier, false path boundary, **ill-typed final declaration**, and a planted mutation test confirming that altering a theorem's statement breaks `ElaboratesTo`.
- **Measurements to record:** Parser + correspondence proof size relative to kernel code, diagnostic clarity, and time to extend the grammar by one new constructor.
- **Decision matrix:**
  - *Direct `parse_sound` + `resolve_elab_sound` stays clean (≤ 350 LOC proof overhead):* Graduate directly into `Feijoa/Frontend` for `V1` (`F1`–`F3`).
  - *Direct parser verification is brittle or dominates effort:* Split immediately into an untrusted parser/elaborator + a tiny verified S-expression/canonical-printer round-trip validator (or verified token-stream checker) that still proves Clause 4 of `checkFiles_sound`.
- **Explicitly leaves out:** Implicit arguments, metavariables, operator precedence sugar, and disk caching.

## PoC 4: Unbounded `Nat` extraction and self-certifying Lean emission

- **Gated decision:** [ADR-11](decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission).
- **Risk targeted:** Moving beyond `F0`'s finite 2-row Boolean truth table requires residualizing recursive definitions over unbounded inputs (`Nat`), proving termination + input/output agreement for *every* runtime input, and shrinking the string-emitter TCB.
- **Concrete artifact (`Feijoa/Experiments/NatExtract.lean`, retired):**
  1. Define a minimal `CoreIR` (`Bool`, `Nat`, `Pair`, `ite`, `natFold`, `letVal`) with a total Lean evaluator `CoreIR.eval`.
  2. Lower checked `F1`-style `add : Nat → Nat → Nat` and `mul` (plus a proof-bearing pair projection `fst (pair (add m n) proof)`) from core terms to `CoreIR`.
  3. Prove `extract_sound` quantifying over all `m n : Nat` (no finite enumeration!).
  4. Implement a **self-certifying Lean emitter** (`--emit lean --verify`) that writes `Extracted.lean` containing `def exported` *and* an automatically generated Lean proof `theorem exported_agrees : ∀ m n, exported m n = ...` verified by `lean` before `leanc` compiles the native binary.
  5. Wire a verified JSON codec (`decodeJson (encodeJson x) = .ok x`) and run the native binary on runtime inputs supplied via stdin (`0`, `17`, `10000`, malformed JSON).
- **Measurements to record:** Proof complexity of `extract_sound`, size and compile time of the self-certifying emitted `.lean` file, native runtime on `add`/`mul`, and `#print axioms`.
- **Decision matrix:**
  - *Self-certifying emission compiles fast (< 5 s) and scales to nested `natFold`:* Adopt `CoreIR` + self-certifying Lean emission as Feijoa's standard `F1`–`F4` extraction pipeline.
  - *Generated Lean proofs blow up on larger recursive functions:* Keep `CoreIR` + `extract_sound` proved in Lean, emit plain Lean without per-export generated proofs by default, and rely on a tiny audited pretty-printer + differential tests (keeping `--verify` opt-in).
- **Explicitly leaves out:** Cubical `com`, `Glue`, `List`, higher-order runtime exports, and machine-word optimization.

## PoC 5: Open Cartesian cofibrations, `com`, and fuel-bounded NbE speed

- **Gated milestone:** Phase 2 (`F2`) entry gate.
- **Risk targeted:** Two risks observed in Loquat's cubical deciders (which rely on linear fuel search via `ConstructiveEpsilon`): (1) Cartesian cofibrations with `∧` and `∀` plus face-splitting conversion can become slow or brittle on diagonals; (2) checking soundness must remain cleanly decoupled from full cubical normalization.
- **Concrete artifact (`Feijoa/Experiments/CubicalCof.lean` and `CubicalNbE.lean`, retired):**
  1. Implement `Cof` (`=, ∨, ∧, ∀`) and DNF + unifier `entailsDec` in Lean (following Loquat `C1a-Conj`), proving soundness and completeness, and passing the negative test rejecting `i = 0 ∨ i = 1`.
  2. Implement `Bool` + `Π` + `PathP` + `com` + `split` + `abort` with fuel-bounded face-aware NbE and bidirectional checker.
  3. Prove **soundness** (`checkDecl_sound`) *without* proving normalization/completeness.
  4. Benchmark native compiled Lean execution time and fuel usage on 10 stress tests: open terms under `φ ∨ ψ`, diagonals, nested `com` in `PathP` (`sym`, `trans`, `J`-transport), and deep terms with deliberate `--fuel` exhaustion.
- **Measurements to record:** Wall-clock check times (ms) and fuel consumed across the 10 stress tests; proof lines for soundness vs. Loquat's `C1b`/`C1c` sizes; whether any rule in [rule-sheet.md](design/rule-sheet.md) needs tightening for presupposition or overlap checks.
- **Decision matrix:**
  - *Native checks run in < 50 ms on stress tests and soundness stays modular:* Proceed to full `F2` across all `F1` types.
  - *Fuel-bounded NbE blows up exponentially on nested face splits:* Add conversion memoization keyed by `(Φ, Γ, t, u)` or switch face splitting to lazy neutral trees before building `F3` (`Glue` doubles face-splitting pressure).
- **Explicitly leaves out:** Universes, `Glue`, `S¹`, and completeness/gluing proofs.

## PoC 6: Computational univalence extraction (`transport (ua e)`)

- **Gated decision:** [ADR-11](decisions.md#adr-11-extraction-via-static-cubical-residualization-coreir-and-self-certifying-lean-emission) (`F3` extraction architecture).
- **Risk targeted:** Feijoa's defining claim is that programs using computational univalence (`ua` via `Glue`) extract to clean, fast, verified native code. If static cubical residualization fails to eliminate `Glue`/`com` redexes on symbolic inputs (or blows up term sizes exponentially), `F3` extraction must pivot.
- **Concrete artifact (`Feijoa/Experiments/UAExtractCore.lean` and `UAExtract.lean`, retired):**
  1. Over a single-universe (`U 0`) + `Glue` + `Bool` + `Nat` fragment, check:
     - *Case A:* `negByUA : Bool → Bool` via `coe` along `ua negEquiv`.
     - *Case B:* `binSucc : BinNat → BinNat` (or `natAddViaBin : Nat → Nat → Nat`) via `transport` along `ua natBinEquiv` (testing data refinement from unary specifications to binary representations via computational univalence).
  2. Run Stage 1 static cubical residualization into `CoreIR` and compile to native Lean code.
  3. Confirm that a **dynamic** (input-dependent) universe path `if b then ua idEquiv else ua negEquiv` is either cleanly residualized by case splitting on `b` or diagnosed with an exact `.liveCubicalOp` trace.
- **Measurements to record:** Residual `CoreIR` AST size (checking for exponential duplication in `Glue` `com`), native execution speed vs. hand-written Lean `not`/`add`, and proof effort for `Glue` residualization soundness.
- **Decision matrix:**
  - *Static residualization eliminates all `Glue`/`com` into compact `CoreIR` (`≤ 3×` hand-written size):* Adopt static residualization + `CoreIR` for `F3`–`F4`.
  - *`Glue` `com` expands into huge residual terms:* Add `let`-binding preservation (ANF / sharing) and `idEquiv` simplification passes inside Stage 1 before emitting `CoreIR`.
  - *Common programs inherently need dynamic universe paths:* Build the verified source-evaluator fallback backend described in [design/extraction.md](design/extraction.md#alternative-fallback-backend-source-evaluator-packaging).
- **Explicitly leaves out:** Full universe hierarchy (`l > 0`), `S¹`, and general proof-irrelevance erasure.

## PoC 7: Bounded `V2` certifying elaborator and statement-skeleton validator

- **Gated decision & milestone:** [ADR-15](decisions.md#adr-15-certifying-v2-elaborator-and-verified-skeleton-validator), Phase 5 (`M5.0` entry gate before mainline `Feijoa/Frontend/V2/`).
- **Risk targeted:** Three risks threaten `V2` ergonomics: (1) cubical metavariable unification over `(Ψ, Φ, Γ)` may become fragile or leak face-local equations across `split`/`Glue` boundaries; (2) validating *both* declaration statements (`V2TypeMatches`) and term-bodied transparent `def` skeletons (`V2ExprMatches`) may grow unwieldy once `let`, implicit args, `El` insertion, and `match`/recursion interact; (3) `V2` elaboration + re-checking through `V1` could slow interactive checking beyond the `< 500 ms` target.
- **Concrete artifact (`Feijoa/Experiments/V2Elab.lean`, budget ≤ 1,400 LOC, 1–2 sessions):**
  1. Define a minimal `V2` AST (`V2Expr`, `V2Decl`, `V2Module`) supporting parameter telescopes (`(x : A)`, `{A : U 0}`), `A -> B`, `Path` / `=`, `let`, `match ... with ... end` (on `Nat`/`Sum`/`List`/`S1`), `_`, and `?h`, plus a small total parser/combinator or AST builder.
  2. Implement a total fuel-bounded `V2 → V1` elaborator featuring:
     - `V2MetaEnv` tracking implicit argument slots,
     - scoped `(d, Φ, Γ)` `MetaStore` with face-monotonic Miller pattern unification (`entailsDec` freeze check),
     - type-position `El` insertion + code reification (`Nat ↔ cNat 0`) + motive inference for `match` / structural `Nat`/`List` recursion,
     - dual `let` lowering (annotated beta-redex vs. definitional zeta-expansion).
  3. Implement and prove **`checkV2ModMatches_sound`** strictly within **`[propext, Quot.sound]`**, composing it with mainline `Feijoa.Frontend.checkModList` (`SigWf` + `AssumptionsSound`) to prove a bounded end-to-end `checkV2PoC_sound`.
  4. Benchmark on three real excerpts rewritten in `V2` from `examples/NatPaths.fj` (`add`, `add_comm`), `examples/List.fj` (`append`, `append_assoc`, `length_append`), and `examples/Circle.fj` (`succInt`, `secInt`, `cohInt`, `helix`), verifying that every elaborated `V1` `SModule` passes the unmodified mainline `V1` kernel with `assumptions: []`.
  5. Run 5 mandatory negative tests inside the PoC: (a) planted statement-tampering elaborator (`theorem` type replaced with `Unit` → rejected by `checkV2ModMatches`), (b) planted `def`-tampering elaborator (`add` body replaced with `fun _ _ => zero` → rejected by `checkV2ModMatches`), (c) term/dim scope escape (`?m` solved using an inner binder → rejected), (d) cubical face-strength escape (`?m` created at `Φ = []` constrained inside `[i = 0 -> ...]` → frozen/rejected), and (e) unresolved hole `?h` rejected in batch check.
- **Measurements to record:** Authoring LOC reduction (`V2` vs. `V1` excerpts), validator + soundness proof LOC (`checkV2ModMatches_sound`), exact `#print axioms` output, compile/check wall time (`V2` elab + validate + `V1` kernel vs. `V1` alone), and whether dual `let` lowering causes any validator friction.
- **Decision matrix:**
  - *Validator + proof ≤ 450 LOC (`[propext, Quot.sound]`), `≥ 40%` boilerplate reduction on target excerpts, all 5 negative tests rejected, check latency ≤ 2× `V1`:* Graduate ADR-15 into mainline Phase 5 (`M5.1`–`M5.5`).
  - *`V2ExprMatches` on `let`/structural recursion exceeds ~500 LOC or breaks on zeta-inlining:* Keep `V2TypeMatches` verified in Lean and test either explicit `let`-witness annotations or a minimal `V1` `SExpr.letIn` sugar node before starting `M5.1`.
  - *Face-aware Miller unification stalls on nested `hcom`/`Glue` terms:* Restrict `V2` unification strictly to rigid-head first-order/Miller constraints (postponing all `com`/`Glue` constraints and requiring explicit arguments there) rather than building a higher-order cubical unifier.
- **Explicitly leaves out:** Full `V2` operator-precedence parser for all 50 `V1` keywords, `by { ... }` tactics, `--goals` JSON rendering, universe polymorphism, and LSP caching.

## PoC 8: Parameterized Higher HITs (`Susp A`, `Trunc A`) & constructive `π₂(S²) ≠ 0`

- **Gated milestone:** Phase 6 (`F5` Higher HITs: `M6.0` entry gate before modifying `Feijoa/Syntax/`).
- **Risk targeted:** Parameterized HITs face three hazards that `S¹` did not encounter: (1) a regularity collision on `Susp S¹` if `com_susp` competes with constant-`A` `com_fhcom`; (2) `tsubst4` binder explosion on `truncRec`'s `squash` branch; and (3) proving constructive 2-cell non-triviality (`π₂(S²) ≠ 0`) across all 16 monotone `(r, r')` `fhcom` prism directions strictly within `[propext, Quot.sound]` without Mathlib.
- **Concrete artifact (ephemeral standalone Lean `4.36.0` spike, recorded in [poc8-higher-hits.md](experiments/poc8-higher-hits.md)):**
  1. Prove Cartesian cube maps `τ : DSub m k` are monotone under bitwise vertex order (`evalDSub_mono`) and derive constructive finite choice on vertex pairs (`finVertPair_choice`).
  2. Define the ordered cup-product 2-cocycle `cocycleMerid` and verify `surf_square_eq_one` (`+1` on `merid (loop i) j`).
  3. Prove `ordered_prism_all16` (signed 2-triangle coboundary identity across all 16 monotone `(r, r')` prism directions) and `kuhn_cube3_boundary_zero` / `no_3cube_surf_to_refl` (6-tetrahedron Kuhn triangulation of `I³`).
  4. Verify parameterized `TruncRel` / `SuspRel` separation (`poc8_trunc_empty_empty`, `poc8_susp_empty_north_ne_south`) and lock the `coeSusp`/`coeTrunc` + unconditional `com_susp`/`com_trunc` + `truncSqTy` rule design.
- **Decision (cleared `M6.0`):** Adopt dedicated `coeSusp`/`coeTrunc` with unconditional `com_susp`/`com_trunc` (zero side conditions, 100% `DSub`-stable, deterministic `Step_det`), `PathP`-encoded `truncSqTy` (zero `tsubst4`), and ordered 2-cocycle `S2Eval` for constructive `π₂(S²) ≠ 0` in `M6.1`–`M6.4`.

---

## PoC 9: Declaration-Level Universe Polymorphism (`Lvl`, Order Decider & `eval0` Model Bridge)

- **Gated milestone:** Phase 6b (`F5b` Universe Polymorphism: `M6.6` entry gate before modifying `Feijoa/Syntax/`).
- **Risk targeted:** Avoiding a 3rd AST index (`Ty u d n`) across 83k LOC, deciding arbitrary `zero`/`succ`/`lmax`/`lvar` level equalities and inequalities without `Classical.choice`, supporting heterogeneous `Equiv.{u, v} : U (max u v)` without duplicating the 16 `lift_c*` core rules, and keeping `Feijoa/Model/{Step,Universe,Kan/*}` free of level-environment threading.
- **Concrete artifact (ephemeral standalone Lean `4.36.0` spike, recorded in [poc9-universe-poly.md](experiments/poc9-universe-poly.md)):**
  1. Define `Lvl` (`zero`, `succ`, `lmax`, `lvar i`), `Lvl.inScope`, `Lvl.lmap`/`Lvl.subst`, and prove `eval_subst`, `inScope_subst`, and `subst_comp` (`[propext]`).
  2. Prove normal-form `leDec_iff`, `eqDec_iff`, `ltDec_iff` (sound & complete across all `ρ : Nat → Nat`) and constructive counterexample witness `exists_ne_of_not_eqv` (`[propext, Quot.sound]`).
  3. Prove binary ground-`eval0` preservation `eval0_lmap_ext` and `eval0_lmap_list_ext` (`[propext, Quot.sound]`).
- **Decision (cleared `M6.6`):** Adopt declaration-scoped `Lvl` (`Decl.levelParams : Nat`, `Tm.const c ls`), normal-form `leDec`/`eqDec`/`ltDec`, heterogeneous `cSum`/`cPi`/`cSigma` at `U (.lmax l₁ l₂)` + library `Lift.{u, v}`, and binary ground-`eval0` interpretation in `M6.7`–`M6.9`.

---

## PoC 10: Swan's Identity Type (`Id A a₀ a₁`) with Strict Judgmental `J`

- **Gated decision & milestone:** [ADR-13](decisions.md#adr-13-pathp-first-swans-id-promoted-to-f5c), Phase 6c (`F5c` Swan's `Id`: `M6.11` entry gate before modifying `Feijoa/Syntax/`).
- **Risk targeted:** Achieving strict judgmental `J` (`idRec A a₀ C d (reflId a₀) ≡ d`) even on non-regular motives (`S¹`, `Susp`, `Trunc`, `U l`) without adding term-level cofibrations to `Cof`, without regularity collisions in `com_id`, with `0` dependent casts (reusing `TSub.pair2`), and with a constructive `[propext, Quot.sound]` `IdRel`/`IdExp` Kripke PER.
- **Concrete artifact (ephemeral standalone Lean `4.36.0` spike, recorded in [poc10-swan-id.md](experiments/poc10-swan-id.md)):**
  1. Verify well-scoped `Ty.id` + `Tm.{idIn,idRec,coeId}` and all 5 reducts (`comIdReduct`, `coeIdIdInReduct`, `coeIdFhcomReduct`, `idRecIdInReduct`, `idRecFhcomReduct`) with `0` casts and `MTm.dsubst_comp`.
  2. Prove boundary cofibration laws (`idRec_cof_at_zero`, `idRec_cof_at_one`, `idRec_cof_under_phi`, `idRec_overlap_entails_phi`, `coeId_cof_refl`, `coeId_cof_implies`) on real `Feijoa.Syntax.Cof`.
  3. Prove `mstep_det` and `strict_J_beta_s1` (2-step strict judgmental `J` β-reduction on non-regular `S¹` motive).
  4. Prove `idRel_sym`, `idRel_trans`, and `idRel_res` (including `fhcom_id_refl`/`fhcom_id_face` collapse) for mutual `IdRel`/`IdExp` strictly within `[propext, Quot.sound]`.
- **Decision (cleared `M6.11`):** Promote Swan's `Id` into `F5c` (`M6.12`–`M6.14`) using `coeId` + unconditional `com_id`, `idIn` (with `reflId` as abbreviation), `idRec` (`J`), and `cId`, completing Feijoa's foundational core type formers ahead of `V3` caching/LSP freeze.

---

## PoC 11: `F6` Set Quotients (`Quot A R`) and Homotopy Pushouts (`Pushout A B C f g`)

- **Gated milestone:** Phase 10 (`F6` core calculus extensions for Quince-scale algebra, analysis, and topology: `M10.0`–`M10.4`).
- **Risk targeted:** Extending `F1`–`F5c` with (1) set quotients `Quot A R` (`quotTrunc` 4-boundary determinism, binder-minimal `quotRec`, filler-based `coeQuot`, and constructive non-trivial quotient separation) and (2) homotopy pushouts `Pushout A B C f g` (untyped `Step` `glueP` endpoints, Cavallo–Harper 1-`fhcom` `coePushout` glue coherence, and empty-span/loop separation) without dependent syntax casts, regularity collisions, or `Classical.choice`.
- **Concrete artifact (ephemeral standalone Lean `4.36.0` spike, recorded in [poc11-f6-quot-pushout.md](experiments/poc11-f6-quot-pushout.md)):**
  1. Verified zero-cast `MTy`/`MTm` syntax (`MTm.dsubst_comp`), binder-minimal `quotEqTy`/`quotSetTy`, dedicated `coeQuot`/`coePushout` + Cavallo–Harper `coePushoutGlueReduct`, and exact operational determinism `mstep_det` (`[propext]`).
  2. Proved full restriction stability (`QuotRel.res`, `PushoutRel.res`), all-4-corner `quotTrunc_ok`, Cavallo–Harper `coePushoutGlue_at_{zero,one,refl}`, non-trivial mod-2 `Nat` quotient separation (`poc11_quot_parity_zero_ne_one`, `poc11_quot_parity_no_path`), empty-span separation (`poc11_pushout_empty_inl_ne_inr`), and `Pushout Unit Unit Bool` 1-cochain loop separation (`poc11_pushout_s1_glue_winding_distinct`) strictly within `[propext, Quot.sound]`.
- **Decision (cleared `M10.0`):** Land `F6a` (`Quot A R`, `M10.1`–`M10.2`), `V2` named structures over nested `Σ` (`M10.3`), and `F6b` (`Pushout A B C f g`, `M10.4`) sequentially.
