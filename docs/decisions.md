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
| ADR-03 | Checking architecture: standalone verified kernel vs. Lean model translation | Working preference (`F1`–`F3` mainline verified) | Standalone verified syntactic kernel (`feijoa check`) + Mathlib-free stratified open-dimension cubical PER & `Psh.line` model (`Feijoa/Model/`) for full `F1`–`F3` consistency and adequacy |
| ADR-04 | Total pure core (no `partial` in verified functions) | Baseline | Keep functions covered by Lean correctness theorems total (structural/well-founded recursion or explicit `fuel` with `.outOfFuel`) |
| ADR-05 | Lean axiom preference | Working preference (`F1`–`F3` mainline verified) | Core syntax, rules, kernel, full `F1`–`F3` stratified cubical PER model, char-level front end, and `CoreIR` extractor stay strictly `[propext, Quot.sound]` (`48/50` audited theorems); `Classical.choice` is allowlisted only on the `2` UTF-8 `String` CLI boundary theorems; zero `sorryAx` or `ofReduceBool` |
| ADR-06 | Binder representation in core syntax | Validated (`F1`–`F3` mainline verified) | Use well-scoped de Bruijn (`Fin d`, `Fin n`) through `F1`–`F3` (0 dependent casts across all `45` mainline `F1`–`F3` Lean files) |
| ADR-07 | Surface-to-core verification boundary | Validated (`F1`–`F3` mainline verified) | Directly verified `V1` LL(1) single-token parser + elaborator (`checkCharModules_sound`) through `F3` (`Parser.lean` `1,449` LOC); re-evaluate at `F4` before `V2`'s certifying front end |
| ADR-08 | Cofibrations: include conjunction (`∧`) from `F2` | Validated (`F2`–`F3` mainline verified) | Include `=, ∨, ∧, ∀` and interprovability from `F2` (`Feijoa/Syntax/Cof.lean`, `Rules/Cof.lean`, `Kernel/Cof.lean`; sound & complete in `[propext, Quot.sound]`) so Swan's `Id` does not split the cofibration layer later |
| ADR-09 | Discrete type `com` rules (`Bool`, `Nat`, sums) | Validated (`F2`–`F3` mainline verified) | Follow Loquat `C1b`/`C5` (formal `fhcom` with constructor-matching reduction and no equality reflection; open discrete eliminator push-through `*_fhcom` removed in `M3.7` for Swan regularity, plus inconsistent-tube `⊥` check for `coe` on `abort`); Stage 1 extraction eliminates *all* `F2`-skeleton refutable-tube `com`/`fhcom` at zero runtime cost |
| ADR-10 | Universes: predicative Tarski hierarchy with explicit lifts | Validated (`F3` mainline verified) | Use Tarski `U l`, `El`, level-indexed base codes, and explicit lifts; avoid cumulative Russell subtyping (verified in both kernel and `M3.7` stratified semantic model) |
| ADR-11 | Extraction pipeline: residualization + `CoreIR` + self-certifying Lean emission | Validated (`F1`–`F3` mainline verified) | Lower checked core via proof-erasing static cubical residualization (erasing `PathP` witnesses, `F2`-skeleton `coe`, and static `Glue`/`ua` with `letIn` sharing and opt-in `--lift-bool`) to typed `CoreIR`, emit dual-mode standalone / `--verify` (`rfl`) Lean, and compile natively with verified `List Char` JSON codecs |
| ADR-12 | Mathlib dependency | Validated (`F1`–`F3` mainline verified) | Stay completely Mathlib-free across all layers through `F3` (`Feijoa/Model/` is `18,118` LOC across 6 modules on Lean `Init` alone, strictly `[propext, Quot.sound]`) |
| ADR-13 | Identity type (`PathP` vs. Swan `Id` with judgmental `J`) | Validated through `F3` | `PathP` alone cleanly handled `F2` path algebra and `F3` univalence/half-adjoint equivalence (`examples/Univalence.fj`, `examples/BinNat.fj`); keep Swan's `Id` strictly optional in `F4` |
| ADR-14 | Single evolving prover codebase (no duplicated rungs) | Validated (`F1`–`F3`) | Maintain one evolving `Feijoa/` tree (`45` mainline files); isolate trials in `Feijoa/Experiments/` with graduate-or-retire lifecycle |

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
  - *Core kernel (`Nat`-indexed globals, structured `KernelErr`, `=` instead of `==` on `Fin`), cofibration decider, token-stream parser, full `F1`–`F3` stratified cubical PER model (`Feijoa/Model/`), and `CoreIR` residualizer/lowering:* keep strictly within `[propext, Quot.sound]` (zero `Classical.choice`; note these are **Lean host axioms**, distinct from `.fj` object-language `axiom` declarations).
  - *UTF-8 `String` front-end / CLI boundary:* allow explicitly audited `Classical.choice` only where Lean `Init`'s `String` requires it, logged per theorem in `Feijoa/Audit.lean` (enforced with `50/50` explicit signature pins, a required-theorem inventory, and full inter-layer DAG checks in `scripts/verify.sh` as of `M3.7`; `48/50` theorems strictly `[propext, Quot.sound]`, including all 11 `Feijoa.Model.*` theorems).
- **Alternative:** If strict zero-`Classical.choice` is ever wanted all the way through the lexer and JSON codec, represent surface identifiers/errors as `List Char` / structured error enums internally and convert to/from `String` only at the `IO` CLI boundary.

### ADR-06: Binder representation in core syntax
- **Status:** Validated across full `F1`–`F3` mainline (2026-11-23; [PoC 2](experiments/poc2-binders.md), [PoC 5](experiments/poc5-cubical-nbe.md), [PoC 6](experiments/poc6-ua-extract.md)).
- **Evidence:**
  - *PoC 2 (`F1` shootout):* Well-scoped `Fin d`, `Fin n` (Variant A) took 572 total / 502 code lines, **0** casts, **0** `.scoped` checks, total `Ctx.lookup`, `3.05 s` compile time, `[propext, Quot.sound]` (vs. unscoped `Nat` Variant B: 595 total / 525 code lines, 15 `.scoped` checks, `1.46 s`).
  - *PoC 5 (`F2` stress test):* Scaling Variant A to `Cof d` (`=, ∨, ∧, ∀`), `abort`, `split`, `com`, `fhcom`, `ann`, `comPiReduct`, `comPathPReduct`, `DSub.insert1`, `DSub.swap01`, and `TSub.replace0` (2,884 lines total across `CubicalCof.lean` and `CubicalNbE.lean`) still needed **0 dependent casts**.
  - *Mainline `F1`–`F3` (`M3.0`–`M3.7`, 45 files):* Full predicative Tarski universes `U l`/`El`/`lift`/codes, `Glue`/`glueTm`/`unglue`, Angiuli et al. §2.11 `comGlueReduct` + §2.12 `comUReduct`, bidirectional kernel, open `F3` extraction (`Extract/Reduce.lean`, `Extract/Residualize.lean`), and the full `F3` stratified open-dimension cubical PER model (`Model/{Step,Universe,Kan,Interp,Soundness}.lean`) all compiled with **0 dependent syntax casts**.
- **Working preference:** Keep **well-scoped de Bruijn (`Fin d`, `Fin n`)** (Variant A), keeping every shift as an explicit renaming map (`Fin n → Fin m`) rather than arithmetic index addition (`n + k`) so dependent casts stay at zero, and combining it with `Nat`-indexed global signatures and `if m = n` on `Fin`.
- **What would change our mind:** Only if `F4` HITs or universe-polymorphic telescopes introduce arithmetic index casts (`▸`) or indexed `deriving DecidableEq` compilation grows substantially past `~2 s` (in which case switch `BEq` to hand-written `BEq`/`LawfulBEq`).

### ADR-07: Surface-to-core verification boundary
- **Status:** Validated through `F1`–`F3` (`M3.3` checkpoint cleared 2026-11-23).
- **Evidence:** Extending direct LL(1) verification (`lexChars` → `parseModuleTokens` → independent inductive `ParsesTokens` soundness → multi-file resolution/elaboration → `checkCharModules_sound` at `[propext, Quot.sound]`) to full `F3` (`U`, `El`, `lift`, `cEmpty`..`cGlue`, `Glue`, `glue`, `unglue`) brought `Feijoa/Frontend/Parser.lean` to **`1,449` lines** (`Grammar.lean` `432` lines)—clearing our `≤ ~1,450` LOC direct-LL(1) threshold with fast compile times and zero warnings.
- **Working preference:** Keep direct LL(1) verification through `F4` (`List` and `S1` add ~`140` LOC of unique-keyword LL(1) rules while keeping all 6 clauses of `checkCharModules_sound` directly verified within `[propext, Quot.sound]`); switch to an untrusted parser + verified canonical AST validator for post-v1 `V2` ergonomics.

### ADR-08: Include cofibration conjunction (`∧`) from `F2`
- **Status:** Validated across `F2`–`F3` mainline (2026-11-23; [PoC 5 report](experiments/poc5-cubical-nbe.md)).
- **Evidence & rationale:** Loquat initially omitted `∧` from `CartesianInterval` (`C1a`) and had to introduce a separate `CartesianInterval_Conj` (`C1a-Conj`) when `C5` added Swan's identity type, splitting its cubical library in two. Including `=, ∨, ∧, ∀`, interprovability, DNF normalization (`nf`), unification (`solve`), and cube-model completeness from the start stayed fast through `F3` (`k = 6` independent disjunctions / `64` DNF cubes check in `7.47 ms`; `k = 9` / `512` cubes in `25.42 ms`).
- **Reversibility:** Permanent for v1 (`F2`–`F4`).

### ADR-09: Discrete type `com` rules without equality reflection
- **Status:** Validated across `F2`–`F3` mainline (`M3.7` refined, 2026-11-23; [PoC 5 report](experiments/poc5-cubical-nbe.md), [PoC 6 report](experiments/poc6-ua-extract.md)).
- **Decision:** For `Bool`, `Nat`, and sums, follow Loquat `C1b`/`C5` (Cohen et al.'s second option): `com` reduces when base and tube match on the same constructor (`true`/`true`, `false`/`false`, `zero`/`zero`, `succ`/`succ`, `inl`/`inl`, `inr`/`inr`)—or when the tube context `φ.dshift :: FaceShift Φ` is inconsistent (`⊥`, discharging `coe` with `abort` tubes via `TmEq.absurd`)—and otherwise stays a formal composition `fhcom`. Omit Angiuli et al.'s equality-reflection rules on `Bool`/`Nat` and omit open discrete eliminator push-through rules (`emptyRec_fhcom`, `boolRec_fhcom`, `natRec_fhcom`, `sumRec_fhcom`), which collide with Swan regularity on non-constant motives.
- **Rationale:** Equality reflection on `Bool`/`Nat` breaks decidable judgmental equality (as documented in Loquat `CartesianPaths/Typing.v` and `CartesianTarget/Typing.v`), and open discrete `*_fhcom` push-through breaks regularity in the open-dimension cubical PER model (`M3.7`) while being redundant whenever base and tube match on a constructor (`fhcom_true`..`fhcom_inr`). Mainline `F2`–`F3` verified both `fhcom` non-reduction on mismatched tubes, full semantic soundness in `Feijoa/Model/`, and zero-overhead `F2`-skeleton `coe` erasure in Stage 1 (`com_refutable_extRelSh`).

### ADR-10: Predicative Tarski universes with level-indexed codes and explicit lifts
- **Status:** Verified in mainline `F3` (`M3.0`–`M3.4`, 2026-11-23; specified in [design/rule-sheet.md](design/rule-sheet.md#3-fragment-f3-predicative-tarski-universes-glue-and-univalence)).
- **Decision:** Use predicative Tarski universes `U l` (`l : Nat`), explicit decoding `El a`, explicit level lifts `lift a : U (l + 1)` with lift-commutation equations, and **level-indexed base codes** (`cEmpty l`, `cUnit l`, `cBool l`, `cNat l`, `cU l j` requiring `j < l`) plus compound codes (`cSum`, `cPi`, `cSigma`, `cPathP`, `cGlue`) whose level is inferred from subterms. `com` in `U l` reduces to `cGlue (α ∨ r = r')` transporting `idEquivProof` along `coe` (Angiuli et al. §2.12 p. 450; Loquat `LibCubical/ComU.v`), making the overlap `α ∧ r = r'` hold judgmentally by one `com_refl` step.
- **Rationale:** Carrying `l` on base codes let every universe code synthesize its exact `U l` cleanly in bidirectional `inferType`, enforced strict predicativity (`cU 0 0` / Girard encodings rejected immediately), and checked `examples/Univalence.fj` (`41.04 ms`) and `examples/BinNat.fj` (`134.17 ms`) with zero assumptions. `V2` elaboration can insert `El` and `lift` automatically later.

### ADR-11: Extraction via static cubical residualization, `CoreIR`, and self-certifying Lean emission
- **Status:** Verified across `F1`–`F3` mainline (`M3.5`–`M3.6`, 2026-11-23; [PoC 4](experiments/poc4-nat-extract.md), [PoC 6](experiments/poc6-ua-extract.md)).
- **Evidence:**
  - *Mainline `F1`–`F2` (`M1.6`, `M2.4`, `M2.6`):* Lowered `add`, proof-erased `certAdd`, dependent-`coe` `certAddComm`, and `transportCert` to `CoreIR` (`[propext, Quot.sound]`), verified `--verify` (`rfl`), and ran standalone zero-import C binaries on `[500000, 1] -> 500001`.
  - *Mainline `F3` (`M3.5`–`M3.6`):* Over full Angiuli et al. §2.11–§2.12 `comGlueReduct`/`comUReduct` with open `defDecl`-only `Feijoa/Extract/Reduce.lean`, `EShape`-indexed `ExtRelSh`, `IRExpr.letIn` sharing, and opt-in `--lift-bool`, residualized `negByUA` (`1.80 ns/call` vs. `1.78 ns/call` direct `notBool`, **`1.01×`**), reverse `negByUARev`, `natAddViaParity` (`[500000, 1] -> 500001` in **`4.82 ms`** standalone C vs. `2.83 ms` direct `add`), and `dynUA --lift-bool` (while rejecting strict `dynUA` and `dynNatUA --lift-bool` with `LIVE_CUBICAL_OP`), all backed by `extractToIRWith_sound_erased` and `extractWith_sound` strictly within `[propext, Quot.sound]`.
- **Working preference (qualified by the 2026-11-22 `F2` audit):** Compile exported definitions in three stages with explicit trust boundaries:
  1. Lower checked core via proof-erasing static cubical residualization (decoding `El`/static `Glue`, preserving ANF `letIn` sharing, eliminating refutable-tube `F2`-skeleton `com`/`coe`, supporting opt-in `--lift-bool`, and reporting exact `LIVE_CUBICAL_OP` diagnostics otherwise) into typed `CoreIR`. **The strongest proved guarantee (`extractWith_sound` / `extractToIRWith_sound_erased`) sits at this source-to-`CoreIR` boundary.**
  2. Emit executable Lean code (using pattern-matching fold helpers and `_v` binders) via `emitLeanModuleWith` in two modes: `--verify` emits `exported` and `exportedIR` plus `theorem exported_matches_ir : exported = IRExpr.eval exportedIR () := rfl`, which lets Lean's kernel check agreement between the *two printed expressions*; standalone mode emits a zero-import file with an inlined runtime/codec prelude for `lean -c` + `leanc`. While `extractFromFiles_sound` proves `out.leanSource = emitLeanModuleWith ... verify out.prog` for the requested qualified entry, full source-to-`exportedIR` replay and standalone prelude alignment remain in the emitter TCB.
  3. Surface source entry, transitive declaration assumptions, and erased input preconditions (`hasErasedInputPreconds`) explicitly in emitted headers and `--json` output, and reject entries with non-empty transitive `entryDecl.assumptions` (including axioms appearing only inside erased proof fields) by default (`ENTRY_HAS_ASSUMPTIONS`) unless explicitly opted in via `--allow-erased-assumptions`.
- **What would change our mind:** If real `F3`/`F4` user programs routinely require unbounded dynamic universe paths (e.g., casing on `Nat` to pick an equivalence) where static residualization cannot apply, add the verified source-evaluator fallback backend ([design/extraction.md](design/extraction.md#alternative-fallback-backend-source-evaluator-packaging)).

### ADR-12: Mathlib dependency policy
- **Status:** Validated through full `F1`–`F3` (`M3.7` concluded 2026-11-23).
- **Evidence:** Mainline `Feijoa/Model/` (`18,118` LOC across 6 modules: `Presheaf`, `Step`, `Universe`, `Kan`, `Interp`, `Soundness`) proved full `F3` semantic soundness, `Empty` consistency, universe-level separation, univalent `PathP (U 0) cEmpty cBool` disjointness, and ground `Bool`/`Nat` adequacy completely Mathlib-free on Lean `Init` alone with strictly `[propext, Quot.sound]` (Route 1 Kripke open-dimension cubical PER).
- **Working preference:** Keep the entire `Feijoa` repository Mathlib-free; revisit an optional separate `FeijoaModel` package only if future `F4`+ homotopy models show an unavoidable need.

### ADR-13: `PathP` first, Swan's `Id` deferred post-v1
- **Status:** Decided for v1 (`F3` validated, 2026-11-23).
- **Evidence & recommendation:** Authoring `examples/Path.fj`, `examples/NatPaths.fj`, `examples/Univalence.fj`, and `examples/BinNat.fj` (45 declarations including `haEquiv`, `secParity`, `retParity`, `cohParity`, `parityEquiv`, `uaParity`, `natAddViaParity`) succeeded cleanly with zero axioms using `PathP` alone—confirming that Swan's `Id` is not needed for v1 univalence or data refinement. Defer Swan's `Id` to post-v1 (`F2`'s cofibration `∧` keeps it cheap if ever wanted later).

### ADR-14: Single evolving prover codebase instead of duplicated rungs
- **Status:** Validated (`F1`–`F3`, 2026-11-23).
- **Rationale:** Mainline `Feijoa/` evolved cleanly from `F1` through `F2` and `F3` across one shared 45-file tree with zero rung duplication; bounded PoCs live under `Feijoa/Experiments/` (excluded from default targets and mechanically barred from mainline imports by `scripts/verify.sh`).
