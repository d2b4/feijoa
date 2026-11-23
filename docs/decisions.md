# Architectural Decisions

This document records Feijoa's architectural decisions, working assumptions, and the reasoning behind them. Entries are **revisable rationales and preferences**, not permanent decrees: every entry states its evidence basis and what new finding or alternative would warrant changing course. See [research-log.md](research-log.md) for the chronological record of trials that test these assumptions.

Status labels:
- **Baseline:** Currently implemented in the repository or established by the project's starting premise; revisit only with strong counter-evidence.
- **Working assumption (trial):** Best-guess preference adopted to run Phase 0/Phase 1 trials and collect real data; open to revision as evidence arrives.
- **Provisional:** Working default chosen to keep design concrete; easy to revise before the named lock-in point.
- **PoC-gated:** Actively tested by a specific experiment in [pocs.md](pocs.md).

## Summary table

| ID | Topic | Status | Current preference / working assumption |
| --- | --- | --- | --- |
| ADR-01 | Host language and proof assistant | Baseline | Lean 4 (`leanprover/lean4:v4.36.0`) |
| ADR-02 | Object type theory | Baseline | Cartesian cubical type theory (Angiuli et al., MSCS 2021) |
| ADR-03 | Checking architecture: standalone verified kernel vs. Lean model translation | Working preference (`F1`–`F2` mainline verified) | Standalone verified syntactic kernel (`feijoa check`) + Mathlib-free 0-dimensional cubical PER & `Psh.line` model (`Feijoa/Model/`) for `F1`–`F2` consistency and adequacy |
| ADR-04 | Total pure core (no `partial` in verified functions) | Baseline | Keep functions covered by Lean correctness theorems total (structural/well-founded recursion or explicit `fuel` with `.outOfFuel`) |
| ADR-05 | Lean axiom preference | Working preference (`F1`–`F2` mainline verified) | Core syntax, rules, kernel, `F1`–`F2` PER model, char-level front end, and `CoreIR` extractor stay strictly `[propext, Quot.sound]` (`43/45` audited theorems); `Classical.choice` is allowlisted only on the `2` UTF-8 `String` CLI boundary theorems (and permitted if audited in `F3` semantic models); zero `sorryAx` or `ofReduceBool` |
| ADR-06 | Binder representation in core syntax | Working preference (`F1`–`F2` verified; PoC 6 `F3` tested) | Use well-scoped de Bruijn (`Fin d`, `Fin n`) through `F1`–`F3` (0 dependent casts across all `43` mainline `F1`–`F2` Lean files and PoC 6's `F3` `Glue` prototype) |
| ADR-07 | Surface-to-core verification boundary | Working preference (`F1`–`F2` verified; `F3` checkpoint) | Directly verified `V1` LL(1) single-token parser + elaborator (`checkCharModules_sound`) for `F1`–`F2`; re-evaluate at `F3` (`Parser.lean` reached `1,150` LOC) before `V2`'s certifying front end |
| ADR-08 | Cofibrations: include conjunction (`∧`) from `F2` | Working preference (`F2` mainline verified) | Include `=, ∨, ∧, ∀` and interprovability from `F2` (`Feijoa/Syntax/Cof.lean`, `Rules/Cof.lean`, `Kernel/Cof.lean`; sound & complete in `[propext, Quot.sound]`) so Swan's `Id` does not split the cofibration layer later |
| ADR-09 | Discrete type `com` rules (`Bool`, `Nat`, sums) | Working preference (`F2` mainline verified) | Follow Loquat `C1b`/`C5` (formal `fhcom` when tube/base don't match, no equality reflection, plus inconsistent-tube `⊥` check for `coe` on `abort`); Stage 1 extraction eliminates *all* `F2` refutable-tube `com`/`fhcom` (including dependent `coe`) at zero runtime cost |
| ADR-10 | Universes: predicative Tarski hierarchy with explicit lifts | Provisional (`F3` next) | Use Tarski `U l`, `El`, and explicit lifts; avoid cumulative Russell subtyping (matches Loquat `C4`/`C5` and univalent model literature) |
| ADR-11 | Extraction pipeline: residualization + `CoreIR` + self-certifying Lean emission | Working preference (`F1`–`F2` verified; PoC 6 `F3` tested) | Lower checked core via proof-erasing static cubical residualization (erasing `PathP` witnesses and static `com`/`coe`/`fhcom`/`split`, with ANF `letIn` sharing and optional `--lift-bool` planned for `F3`) to typed `CoreIR`, emit dual-mode standalone / `--verify` (`rfl`) Lean, and compile natively with verified `List Char` JSON codecs |
| ADR-12 | Mathlib dependency | Working preference (`F1`–`F2` mainline verified) | Stay Mathlib-free through `F1`–`F2` (`Feijoa/Model/` is `5,362` LOC on Lean `Init` alone, `[propext, Quot.sound]`); re-evaluate as an optional model-only dependency for `F3` univalent universe modeling |
| ADR-13 | Identity type (`PathP` vs. Swan `Id` with judgmental `J`) | Working assumption (`F2` library tested; `F3` decisive) | Start with `PathP` in `F1`–`F3` (`examples/Path.fj` and `examples/NatPaths.fj` checked cleanly with propositional `J`); add Swan's `Id` in `F4` if `F3` `Equiv`/`Univalence` work shows propositional `J`-beta is too costly |
| ADR-14 | Single evolving prover codebase (no duplicated rungs) | Active (`F1`–`F2` validated) | Maintain one evolving `Feijoa/` tree; isolate trials in `Feijoa/Experiments/` with graduate-or-retire lifecycle |

---

## Decision records

### ADR-01: Lean 4 as host and verification language
- **Status:** Baseline (2026-11-21, `d7b5c09`).
- **Decision:** Implement Feijoa and prove its correctness theorems in Lean 4, pinned in [lean-toolchain](../lean-toolchain) (`leanprover/lean4:v4.36.0`).
- **Rationale:** Lean 4 provides native C compilation for both the `feijoa` binary and extracted Lean artifacts, fast kernel checking, and an active ecosystem for presheaf/homotopy semantics if Mathlib is later used for consistency models.
- **Consequences:** Lean's built-in `Eq` lives in `Prop` with axiom K/UIP and proof erasure, so Feijoa cannot reuse Lean's `Eq` for HoTT paths. Feijoa represents its object theory as inductive data and keeps semantic path sections in Lean `Type` ([design/model.md](design/model.md)).

### ADR-02: Cartesian cubical type theory as the object foundation
- **Status:** Baseline (2026-11-21, `f38437c`).
- **Decision:** Base Feijoa on Cartesian cubical type theory (dimension endpoints `0`, `1`, variables, weakening, exchange, diagonals; dependent `com`; `Glue` types) rather than Book HoTT with axioms or De Morgan cubical type theory.
- **Rationale:** Computational univalence is required so programs transporting along equivalences can extract and execute; Cartesian cubical type theory is the variant with a published normalization proof (Sterling & Angiuli, LICS 2021; Sterling thesis 2021) and working mechanized precedents in Loquat (`C1a`–`C5`).
- **Consequences:** Dimension substitutions include diagonals (`i, j ↦ i`), which makes cube substitutions, cofibration entailment, and `com` endpoint-reflexivity (`r = r'`) rules subtler than simple De Morgan lattices, so every rule must be tested on diagonals.

### ADR-03: Checking architecture (standalone verified kernel vs. Lean model translation)
- **Status:** Working preference — PoC 1 validated (2026-11-21; [PoC 1 report](experiments/poc1-presheaf-model.md)).
- **Context:** Early design notes described two architectures side by side: (A) a standalone verified syntactic checker compiled into `feijoa`, and (B) translating `.fj` declarations into a Lean cubical model and asking Lean's kernel to validate them.
- **Evidence & analysis:** See [design/README.md](design/README.md#checking-architecture-comparison) for the three-way comparison. PoC 1 built a Mathlib-free `F1` presheaf model in 3.5 s (`[propext, Quot.sound]`, zero `Classical.choice`) and empirically confirmed that `CubeSub.comp_id` holds propositionally (`funext`), so open `PathP` endpoint laws carry `HEq` / `Γ.res_id` transport. That transport is small and clean inside a consistency/adequacy model (once `SemTy` uses `HEq` coherence and `@[reducible]` combinators), but confirms that exposing raw presheaf terms as a user-facing conversion checker would leak transport noise and validate non-syntactic equations.
- **Working preference:** Use **standalone verified syntactic checking** for `feijoa check`, and use the **Lean cubical presheaf model** for (1) semantic consistency/adequacy of the object rules and (2) an independent semantic specification for extraction.
- **What would change our mind:** Evidence that a certifying derivation-replay bridge into Lean is needed for third-party auditing of individual `.fj` proofs without trusting the compiled `feijoa` binary (this can be added later as an optional `--emit-lean-cert` backend without replacing `feijoa check`).

### ADR-04: Total pure core without `partial`
- **Status:** Baseline.
- **Decision:** Every function appearing in a soundness, adequacy, or extraction theorem (`parse`, `elaborate`, `entailsDec`, `checkDecl`, `eval`, `lower`, `checkFiles`) must be total in Lean—never `partial` or `unsafe`.
- **Rationale:** Lean treats `partial def` as opaque in its kernel, making it impossible to prove soundness theorems about it. Explicit fuel parameters (returning a distinct `.outOfFuel` error that is never equated with `.typeError` or `.accepted`) keep checking total and cleanly separate resource exhaustion from logical invalidity.
- **Consequences:** Fuel exhaustion must be tested as a first-class diagnostic case; completeness proofs for decidable fragments later prove a sufficient fuel bound exists (or replace fuel with well-founded recursion).

### ADR-05: Lean axiom policy
- **Status:** Working preference — refined by PoCs 2–6 (2026-11-22; [PoC 2](experiments/poc2-binders.md), [PoC 3](experiments/poc3-file-check.md), [PoC 4](experiments/poc4-nat-extract.md), [PoC 5](experiments/poc5-cubical-nbe.md), [PoC 6](experiments/poc6-ua-extract.md)).
- **Empirical evidence (Lean `4.36.0`):**
  1. `Feijoa/Cubical.lean` (`F0`), `PresheafModel.lean` (PoC 1), `BindersScoped.lean`/`BindersUnscoped.lean` (PoC 2), `parseModuleTokens_sound` (PoC 3), `lower_sound`/`certAdd_extract_sound`/`exported_matches_ir` (PoC 4), the 2,884-line `F2` stack in PoC 5 (`CubicalCof.lean`, `CubicalNbE.lean`), and the 3,571-line `F3` `ua`/`Glue` extraction stack in PoC 6 (`UAExtractCore.lean`, `UAExtract.lean`, plus emitted `ExtractedUA.lean`) all proved cleanly with **`[propext, Quot.sound]` max** (zero `Classical.choice`, zero `sorryAx`).
  2. **Three Lean `4.36.0` gotchas discovered empirically:**
     - `termination_by 2 * sizeOf t` silently pulls `Classical.choice` into well-founded definitions via Lean's arithmetic fallback, whereas lexicographic `(sizeOf t, 0)` or structural `bidir` avoids it completely.
     - Lean `4.36.0` represents `String` as a UTF-8 `ByteArray` + `IsValidUTF8`, so **`String.toList`, `String == String`, and `String` literals pull in `Classical.choice` from `Init`** (even though `List Char == List Char` does not). Replacing `String` diagnostics in the kernel with a structured `KernelErr` enum kept PoC 5's `check_sound` and PoC 6's `res_sound` completely free of `Classical.choice`.
     - **`m == n` on `Fin d` pulls in `Classical.choice` in Lean `4.36.0`**, whereas `if m = n` (via `DecidableEq`) or `m.val == n.val` uses **zero axioms** (dropping PoC 5's `solve` to no axioms and `entailsDec` to `[propext]`).
- **Working preference:**
  - *Zero `sorryAx`, zero `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`):* strict across all verified theorems.
  - *Core kernel (`Nat`-indexed globals, structured `KernelErr`, `=` instead of `==` on `Fin`), cofibration decider, token-stream parser, `F1`–`F2` PER model, and `CoreIR` residualizer/lowering:* keep strictly within `[propext, Quot.sound]` (zero `Classical.choice`; note these are **Lean host axioms**, distinct from `.fj` object-language `axiom` declarations).
  - *UTF-8 `String` front-end / CLI boundary and `F3` semantic models:* allow explicitly audited `Classical.choice` where Lean `Init`'s `String` or fibrant universe constructions require it, logged per theorem in `Feijoa/Audit.lean` (enforced with `45/45` explicit signature pins, a required-theorem inventory, and full inter-layer DAG checks in `scripts/verify.sh` as of `M2.6`).
- **Alternative:** If strict zero-`Classical.choice` is ever wanted all the way through the lexer and JSON codec, represent surface identifiers/errors as `List Char` / structured error enums internally and convert to/from `String` only at the `IO` CLI boundary.

### ADR-06: Binder representation in core syntax
- **Status:** Working preference — PoCs 2, 5, and 6 validated (2026-11-22; [PoC 2 report](experiments/poc2-binders.md), [PoC 5 report](experiments/poc5-cubical-nbe.md), [PoC 6 report](experiments/poc6-ua-extract.md)).
- **Evidence:**
  - *PoC 2 (`F1` shootout):* Well-scoped `Fin d`, `Fin n` (Variant A) took 572 total / 502 code lines, **0** casts, **0** `.scoped` checks, total `Ctx.lookup`, `3.05 s` compile time, `[propext, Quot.sound]` (vs. unscoped `Nat` Variant B: 595 total / 525 code lines, 15 `.scoped` checks, `1.46 s`).
  - *PoC 5 (`F2` stress test):* Scaling Variant A to `Cof d` (`=, ∨, ∧, ∀`), `abort`, `split`, `com`, `fhcom`, `ann`, `comPiReduct`, `comPathPReduct`, `DSub.insert1`, `DSub.swap01`, and `TSub.replace0` (2,884 lines total across `CubicalCof.lean` and `CubicalNbE.lean`) still needed **0 dependent casts**, and a standalone micro-benchmark showed `deriving DecidableEq` on the 3+12-constructor dual-indexed `Ty`/`Tm` elaborating in **`0.430 s`** vs. `0.268 s` for hand-written `BEq`.
  - *PoC 6 (`F3` `Glue` stress test):* Scaling Variant A further to `10` `Ty` + `33` `Tm` constructors (`U 0`, `El`, `Glue`, `cGlue`, `glueTm`, `unglue`, `letIn`, `posRec`, `binRec`, and full Angiuli et al. §2.11 `comGlueReduct` across 3,571 lines) still required **0 dependent casts** (`0` uses of `▸`, `cast`, `Eq.rec`, `Eq.mp`, or `HEq`).
- **Working preference:** Use **well-scoped de Bruijn (`Fin d`, `Fin n`)** (Variant A) through `F1`–`F3`, keeping every shift as an explicit renaming map (`Fin n → Fin m`) rather than arithmetic index addition (`n + k`) so dependent casts stay at zero, and combining it with `Nat`-indexed global signatures and `if m = n` on `Fin`.
- **What would change our mind:** Only if `F4` HITs or universe-polymorphic telescopes introduce arithmetic index casts (`▸`) or indexed `deriving DecidableEq` compilation grows substantially past `~2 s` (in which case switch `BEq` to hand-written `BEq`/`LawfulBEq`).

### ADR-07: Surface-to-core verification boundary
- **Status:** Working preference — `F1`–`F2` verified; `F3` checkpoint (`M3.3`).
- **Evidence:** PoC 3 and mainline `F1`–`F2` verified the complete `V1` pipeline (`lexChars` → LL(1) `parseModuleTokens` → independent inductive `ParsesTokens` soundness → multi-file resolution/elaboration → `checkCharModules_sound` at `[propext, Quot.sound]`). In `F2`, `Feijoa/Frontend/Parser.lean` reached `1,150` LOC (with `Grammar.lean` at `350` LOC), crossing our earlier `~1,000` LOC watchpoint.
- **Working preference:** Keep direct LL(1) verification through `F3` (`M3.3`) provided adding `F3`'s unique-keyword forms (`U`, `El`, `lift`, `cEmpty`..`cU`, `Glue`, `cGlue`, `glue`, `unglue`) stays under **`~1,450` LOC** and **`< 15 s`** compile time; otherwise pivot at `M3.3` (ahead of `V2`) to an untrusted parser + tiny verified canonical AST validator preserving all 6 clauses of `checkCharModules_sound`.

### ADR-08: Include cofibration conjunction (`∧`) from `F2`
- **Status:** Working preference — PoC 5 validated (2026-11-21; [PoC 5 report](experiments/poc5-cubical-nbe.md)).
- **Evidence & rationale:** Loquat initially omitted `∧` from `CartesianInterval` (`C1a`) and had to introduce a separate `CartesianInterval_Conj` (`C1a-Conj`) when `C5` added Swan's identity type, splitting its cubical library in two. PoC 5A (`CubicalCof.lean`, 1,230 lines, `0.65 s` compile, `[propext, Quot.sound]`) confirmed that including `=, ∨, ∧, ∀`, interprovability, DNF normalization (`nf`), unification (`solve`), and cube-model completeness from the start is clean and fast.
- **Reversibility:** Cheap to drop before `F2` lands; expensive to retrofit after `F2`.

### ADR-09: Discrete type `com` rules without equality reflection
- **Status:** Working preference — PoCs 5 & 6 validated (2026-11-22; [PoC 5 report](experiments/poc5-cubical-nbe.md), [PoC 6 report](experiments/poc6-ua-extract.md)).
- **Decision:** For `Bool`, `Nat`, and sums, follow Loquat `C1b`/`C5` (Cohen et al.'s second option): `com` reduces when base and tube match on the same constructor (`true`/`true`, `false`/`false`, `zero`/`zero`, `succ`/`succ`, `inl`/`inl`, `inr`/`inr`)—or when the tube context `φ.dshift :: FaceShift Φ` is inconsistent (`⊥`, discharging `coe` with `abort` tubes via `TmEq.absurd`)—and otherwise stays a formal composition `fhcom`. Omit Angiuli et al.'s equality-reflection rules on `Bool`/`Nat`.
- **Rationale:** Equality reflection on `Bool`/`Nat` breaks decidable judgmental equality (as documented in Loquat `CartesianPaths/Typing.v` and `CartesianTarget/Typing.v`). PoC 5B verified both `fhcom` non-reduction on mismatched tubes and `coe` reduction on `Bool`/`Π`, and PoC 6 proved that constant-type `coe` elimination on symbolic inputs works cleanly inside extraction Stage 1 by structural induction over canonical `Rep` values—so omitting equality reflection imposes zero runtime cost on extracted code.

### ADR-10: Predicative Tarski universes with level-indexed codes and explicit lifts
- **Status:** Concrete design ready for `F3` (`M3.0`–`M3.1`; specified in [design/rule-sheet.md](design/rule-sheet.md#3-fragment-f3-predicative-tarski-universes-glue-and-univalence)).
- **Decision:** Use predicative Tarski universes `U l` (`l : Nat`), explicit decoding `El a`, explicit level lifts `lift a : U (l + 1)` with lift-commutation equations, and **level-indexed base codes** (`cEmpty l`, `cUnit l`, `cBool l`, `cNat l`, `cU l j` requiring `j < l`) plus compound codes (`cSum`, `cPi`, `cSigma`, `cPathP`, `cGlue`) whose level is inferred from subterms. `com` in `U l` reduces to `cGlue (α ∨ r = r')` transporting `idEquivProof` along `coe` (Angiuli et al. §2.12 p. 450; Loquat `LibCubical/ComU.v`), making the overlap `α ∧ r = r'` hold judgmentally by one `com_refl` step.
- **Rationale:** Carrying `l` on base codes lets every universe code synthesize its exact `U l` cleanly in bidirectional `inferType` (avoiding checking-only code ambiguities), enforces strict predicativity (`j < l` rejects `cU 0 0` / `U 0 : U 0` immediately), and matches Loquat `C4`/`C5` and the univalent cubical model literature. `V2` elaboration can insert `El` and `lift` automatically later.

### ADR-11: Extraction via static cubical residualization, `CoreIR`, and self-certifying Lean emission
- **Status:** Working preference — PoCs 4 & 6 validated (2026-11-22; [PoC 4 report](experiments/poc4-nat-extract.md), [PoC 6 report](experiments/poc6-ua-extract.md)).
- **Evidence:**
  - *PoC 4 (`F1` proof erasure & `Nat`):* Lowered proof-carrying `certAdd : Nat → Nat → (Nat × Prop)` to pure `Nat → Nat → Nat` `CoreIR` (`certAdd_extract_sound : ∀ m n, ...`, `[propext, Quot.sound]`), proved unbounded JSON codec round-trip, emitted a self-certifying `Extracted.lean` whose `exported_matches_ir` agreement theorem checked **by `rfl` in 0.192 s** (`[propext]`, zero warnings), linked natively via `leanc` in 0.272 s, and ran stack-safely on `500000 + 1` via Lean's `l_Nat_recCompiled___redArg`.
  - *PoC 6 (`F3` `ua`/`Glue` residualization):* Over real Angiuli et al. §2.11 `com_glue`, residualized `negByUA` (`5/5`), `binSuccByUA` (`59/59`), `natAddViaUA` (`191/191` with ANF `letIn` sharing vs. `204` inline), and `dynUA` (`9/9` in `liftBool` mode; exact `.liveCubicalOp .comStuckOnBoolRec` in `strict` mode) to **`1.00×`** hand-written `CoreIR` by kernel `rfl`, proved unbounded `extract_sound` (`[propext, Quot.sound]`), self-certified `ExtractedUA.lean` in **`1.34 s`** (`0` warnings, `[propext]`), and ran `exportedNegByUA`/`exportedDynUA` natively at **`4.39–4.56 ns/call` (`1.00–1.02×`)**.
- **Working preference (qualified by the 2026-11-22 `F2` audit):** Compile exported definitions in three stages with explicit trust boundaries:
  1. Lower checked core via proof-erasing static cubical residualization (preserving ANF `letIn` sharing in `F3`, eliminating refutable-tube `com`/`coe` in `F2`, supporting opt-in finite-`Bool` branch lifting, and reporting exact `.liveCubicalOp` diagnostics otherwise) into typed `CoreIR`. **The strongest proved guarantee (`extract_sound` / `extractToIR_sound_erased`) sits at this source-to-`CoreIR` boundary.**
  2. Emit executable Lean code (using pattern-matching fold helpers and `_v` binders) via `emitLeanModuleWith` in two modes: `--verify` emits `exported` and `exportedIR` plus `theorem exported_matches_ir : exported = IRExpr.eval exportedIR () := rfl`, which lets Lean's kernel check agreement between the *two printed expressions* (catching emitter syntax/precedence/shadowing bugs in `emitIRExpr` relative to `emitIRExprAST`); standalone mode emits a zero-import file with an inlined runtime/codec prelude for `lean -c` + `leanc`. While `extractFromFiles_sound` proves `out.leanSource = emitLeanModuleWith ... verify out.prog` for the requested qualified entry, `exported` and `exportedIR` share a common in-memory `prog.ir` inside `emitLeanModuleWith`, so full source-to-`exportedIR` replay and standalone prelude alignment remain in the emitter TCB unless upgraded to a source-replaying verifier.
  3. Surface source entry, transitive declaration assumptions, and erased input preconditions (`hasErasedInputPreconds`, e.g. `PathP` inputs like `transportCert`) explicitly in emitted headers and `--json` output, and reject entries with non-empty transitive `entryDecl.assumptions` (including axioms appearing only inside erased proof fields) by default (`ENTRY_HAS_ASSUMPTIONS`) unless explicitly opted in via `--allow-erased-assumptions` (implemented in `M2.6`).
- **What would change our mind:** If real `F3`/`F4` user programs routinely require unbounded dynamic universe paths (e.g., casing on `Nat` to pick an equivalence) where static residualization cannot apply, add the verified source-evaluator fallback backend ([design/extraction.md](design/extraction.md#alternative-fallback-backend-source-evaluator-packaging)).

### ADR-12: Mathlib dependency policy
- **Status:** Working preference — PoC 1 validated (2026-11-21; [PoC 1 report](experiments/poc1-presheaf-model.md)).
- **Evidence:** PoC 1 built the complete `F1` Cartesian cubical presheaf model on Lean `4.36.0` `Init` alone in 3.53 s with zero `Classical.choice`, confirming that Mathlib is unnecessary for `F1` and keeping edit-compile loops in seconds.
- **Working preference:** Stay Mathlib-free through `F1` and `F2`. Re-evaluate adding Mathlib as an optional separate Lake package (`FeijoaModel`) only if `F3` univalent universe modeling genuinely needs Mathlib's category theory or cubical infrastructure.

### ADR-13: `PathP` first, Swan's `Id` optional in `F4`
- **Status:** Working assumption (`F2` library tested; `F3` decisive).
- **Evidence & recommendation:** Use dependent paths `PathP` as the primary equality in `F1`–`F3`. Authoring `examples/Path.fj` (`conn`, `contr`, `symRefl`, `symSym`) and `examples/NatPaths.fj` (`add_comm`, `certAddComm`) succeeded cleanly with zero axioms; `add_comm` used only `cong`/`trans`/`sym`, while `symSym` needed an explicit `symRefl` base homotopy. Re-evaluate adding Swan's identity type (with judgmental `J` on `refl`) in `F4` after `F3` `Equiv`/`Univalence` and `Nat`/`BinNat` proof transfer provide a larger workload test.

### ADR-14: Single evolving prover codebase instead of duplicated rungs
- **Status:** Active (`F1`–`F2` validated, 2026-11-22).
- **Rationale:** Loquat deliberately kept ~30 separate system directories to compare metatheory techniques, which caused ~31% line duplication before heavy refactoring. Feijoa is building *one* prover, not a comparative taxonomy of 30 calculi. Mainline `Feijoa/` evolved cleanly from `F1` into `F2` across one shared 43-file tree with zero rung duplication; bounded PoCs live under `Feijoa/Experiments/` (excluded from default targets and mechanically barred from mainline imports by `scripts/verify.sh`).
