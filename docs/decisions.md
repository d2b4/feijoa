# Architectural Decisions

This document records Feijoa's architectural decisions, distinguishes settled baseline choices from provisional or open ones, and names what evidence or owner approval changes each entry.

Status labels:
- **Baseline:** Already implemented in the repository or fixed by the project premise. Changing it requires an owner decision.
- **Provisional:** Working default chosen to keep design concrete; reversible until the named lock-in point or PoC outcome.
- **Open (PoC-gated):** Waits on a specific experiment in [pocs.md](pocs.md).
- **Open (Owner):** Requires an explicit owner decision; an implementation session may not resolve it unilaterally.

## Summary table

| ID | Topic | Status | Current position or trigger |
| --- | --- | --- | --- |
| ADR-01 | Host language and proof assistant | Baseline | Lean 4 (`leanprover/lean4:v4.36.0`) |
| ADR-02 | Object type theory | Baseline | Cartesian cubical type theory (Angiuli et al., MSCS 2021) |
| ADR-03 | Checking architecture: standalone verified kernel vs. per-file Lean model check | Open (Owner + PoC 1) | Recommend standalone verified kernel (`feijoa check`), with Lean cubical model for consistency and extraction specification |
| ADR-04 | Total pure core (no `partial` in verified functions) | Baseline | All functions covered by Lean correctness theorems must be total, using structural recursion, well-founded recursion, or explicit fuel with a distinct `outOfFuel` error |
| ADR-05 | Lean axiom policy | Open (Owner) | Recommend `[propext, Quot.sound]` max for checker/extractor (`Classical.choice` forbidden); explicit audited axioms allowed in semantic consistency models; zero `sorryAx` |
| ADR-06 | Binder representation in core syntax | Open (PoC 2) | Compare well-scoped de Bruijn (`Fin d`, `Fin n`) vs. unscoped de Bruijn (`Nat`, `Nat`) |
| ADR-07 | Surface-to-core verification boundary | Open (PoC 3) | Verify V1 annotated parser + elaborator directly vs. untrusted elaborator + verified core validator |
| ADR-08 | Cofibrations: include conjunction (`∧`) from `F2` | Provisional | Include `=, ∨, ∧, ∀` and cofibration interprovability from `F2` (after Loquat `C1a-Conj`) so Swan's `Id` does not split the cofibration layer later |
| ADR-09 | Discrete type `com` rules (`Bool`, `Nat`, sums) | Provisional | Follow Loquat `C1b`/`C5` (Cohen et al. option: formal `fhcom` when tube/base don't match, no equality reflection) to preserve decidable judgmental equality |
| ADR-10 | Universes: predicative Tarski hierarchy with explicit lifts | Provisional | Use Tarski `U l`, `El`, and explicit lifts; avoid cumulative Russell subtyping (matches Loquat `C4`/`C5` and univalent model literature) |
| ADR-11 | Extraction pipeline: residualization + `CoreIR` + self-certifying Lean emission | Open (PoC 4 & PoC 6) | Lower checked core via static cubical residualization to typed `CoreIR`, emit executable Lean + Lean-checked agreement proof, compile natively with pinned Lean |
| ADR-12 | Mathlib dependency | Open (Owner) | Keep `lakefile.toml` Mathlib-free through PoC 1–4 and `F1`–`F2`; revisit before `F3` semantic universe model |
| ADR-13 | Identity type (`PathP` vs. Swan `Id` with judgmental `J`) | Open (Owner) | Start with `PathP` in `F1`–`F3`; add Swan's `Id` in `F4` only if library work requires judgmental `J` |
| ADR-14 | Single evolving prover codebase (no duplicated rungs) | Provisional | Maintain one evolving `Feijoa/` tree; put throwaway PoCs in `Feijoa/Experiments/` with graduate-or-delete rules |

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
- **Consequences:** Dimension substitutions include diagonals (`i, j ↦ i`), which makes cube substitutions, cofibration entailment, and `com` regularity rules subtler than simple De Morgan lattices, so every rule must be tested on diagonals.

### ADR-03: Checking architecture (standalone verified kernel vs. Lean model translation)
- **Status:** Open (Owner + PoC 1).
- **Context:** The initial design documents (`README.md`, `design/model.md`, `design/kernel.md`, `design/correctness.md`) describe two architectures side by side: (A) a standalone verified syntactic checker compiled into `feijoa`, and (B) translating `.fj` declarations into a Lean cubical model and asking Lean's kernel to validate them.
- **Analysis:** See [design/README.md](design/README.md#checking-architecture-comparison) for the full three-way comparison. Pure shallow translation into a presheaf model does not guarantee Feijoa syntactic derivability (models can validate extra equations) and forces `feijoa check` to shell out to Lean with unreadable model-level error messages. Meanwhile, soundness of a standalone syntactic checker (`check = ok ⇒ HasType`) does **not** require proving full normalization first.
- **Recommendation:** Adopt **standalone verified syntactic checking** for `feijoa check`, and use the **Lean cubical presheaf model** for (1) semantic consistency/adequacy of the object rules and (2) an independent semantic specification for extraction. Use **PoC 1** ([pocs.md](pocs.md#poc-1-cubical-presheaf-model-ergonomics-in-lean-4)) to measure the exact Lean proof cost of the model before expanding it.
- **Lock-in point:** Once `F1` file checking is implemented against the chosen architecture.

### ADR-04: Total pure core without `partial`
- **Status:** Baseline.
- **Decision:** Every function appearing in a soundness, adequacy, or extraction theorem (`parse`, `elaborate`, `entailsDec`, `checkDecl`, `eval`, `lower`, `checkFiles`) must be total in Lean—never `partial` or `unsafe`.
- **Rationale:** Lean treats `partial def` as opaque in its kernel, making it impossible to prove soundness theorems about it. Explicit fuel parameters (returning a distinct `.outOfFuel` error that is never equated with `.typeError` or `.accepted`) keep checking total and cleanly separate resource exhaustion from logical invalidity.
- **Consequences:** Fuel exhaustion must be tested as a first-class diagnostic case; completeness proofs for decidable fragments later prove a sufficient fuel bound exists (or replace fuel with well-founded recursion).

### ADR-05: Lean axiom policy
- **Status:** Open (Owner).
- **Evidence:** Running `#print axioms` on `Feijoa/Cubical.lean` on 2026-11-21 showed all three prototype theorems depend on `[propext]` (via standard Lean `Init` lemmas) and on neither `Quot.sound` nor `Classical.choice`.
- **Recommendation:**
  - *Checker, parser, elaborator, and extractor theorems:* allow only `[propext, Quot.sound]`; forbid `Classical.choice` and `sorryAx`.
  - *Semantic consistency models:* allow `Classical.choice` if required for fibrant/universe constructions, recorded per theorem in `Feijoa/Audit.lean`.
- **Reversibility:** Tightening axioms later can require rewriting proofs; decide before `F1` lands.

### ADR-06: Binder representation in core syntax
- **Status:** Open (PoC 2).
- **Options:**
  1. *Well-scoped de Bruijn (`Dim d`, `Tm d n` with `Fin d`, `Fin n`):* eliminates out-of-scope states by construction (matching `Feijoa/Cubical.lean`), but dependent indices can introduce Lean `cast`/transport friction in substitution commutation lemmas.
  2. *Unscoped de Bruijn (`Nat`, `Nat`) with explicit scope predicates:* avoids index casts (matching Loquat `C1a`–`C5` and `Feijoa.lean`), at the cost of scoping side conditions on every lemma.
  3. *Locally nameless:* clean opening/closing under binders, harder parallel substitution and dimension diagonals.
- **Gate:** PoC 2 compares options 1 and 2 head-to-head on `Π + Bool + PathP` substitution commutation (`subst_dsubst_comm`) and bidirectional checking.
- **Lock-in point:** Start of `F1` core syntax; changing binders afterward rewrites the entire kernel.

### ADR-07: Surface-to-core verification boundary
- **Status:** Open (PoC 3).
- **Options:**
  1. *Directly verified V1 annotated parser + elaborator:* simple unambiguous grammar where parser and elaborator are proved sound against the specification directly.
  2. *Untrusted elaborator + verified core validator (certifying front end):* elaborator emits explicit core terms and elaboration witnesses; a small verified validator checks both correspondence to the parsed AST and core typing.
- **Recommendation:** Verify the V1 annotated front end directly (Option 1) to establish the end-to-end `checkFiles` theorem early, then transition to Option 2 when V2 implicit arguments and unification are added.
- **Gate:** PoC 3 measures parser + correspondence proof effort on a multi-declaration `.fj` file.

### ADR-08: Include cofibration conjunction (`∧`) from `F2`
- **Status:** Provisional.
- **Rationale:** Loquat initially omitted `∧` from `CartesianInterval` (`C1a`) and had to introduce a separate `CartesianInterval_Conj` (`C1a-Conj`) when `C5` added Swan's identity type, splitting its cubical library in two. Including `=, ∨, ∧, ∀` and interprovability from `F2` costs only a small DNF-based entailment extension (as Loquat's `C1a-Conj` demonstrated) and prevents a later syntax split.
- **Reversibility:** Cheap to drop before `F2` lands; expensive to retrofit after `F2`.

### ADR-09: Discrete type `com` rules without equality reflection
- **Status:** Provisional.
- **Decision:** For `Bool`, `Nat`, and sums, follow Loquat `C1b`/`C5` (Cohen et al.'s second option): `com` reduces when base and tube match on the same constructor (`true`/`true`, `false`/`false`, `zero`/`zero`, `succ`/`succ`, `inl`/`inl`, `inr`/`inr`), and otherwise stays a formal composition `fhcom`. Omit Angiuli et al.'s equality-reflection rules on `Bool`/`Nat`.
- **Rationale:** Equality reflection on `Bool`/`Nat` breaks decidable judgmental equality (as documented in Loquat `CartesianPaths/Typing.v` and `CartesianTarget/Typing.v`). Closed terms still evaluate to canonical constructors.

### ADR-10: Predicative Tarski universes with explicit lifts
- **Status:** Provisional.
- **Decision:** Use predicative Tarski universes `U l`, explicit decoding `El A`, codes per small type former, and explicit level lifts `lift`, rather than Russell-style cumulative subtyping.
- **Rationale:** Univalent models for cumulative Russell subtyping lack a clean standard reference without reducing cumulativity to lifts with naturality laws; Loquat's `D3`/`D5`/`C4`/`C5` all use Tarski universes with explicit lifts. The surface language (V2) can insert `El` and `lift` automatically during elaboration.

### ADR-11: Extraction via static cubical residualization, `CoreIR`, and self-certifying Lean emission
- **Status:** Open (PoC 4 & PoC 6).
- **Decision under test:** Compile exported definitions in three verified stages:
  1. Residualize static cubical operations (`PathP`, `com`, `Glue`, `ua`) at symbolic runtime inputs into a first-order typed `CoreIR` (algebraic data, functions, `let`, case analysis, structural recursion).
  2. Emit standalone executable Lean code **together with a Lean-checked agreement proof** (self-certifying emission) relating the emitted Lean function to `CoreIR` / model semantics.
  3. Compile the emitted Lean file natively with the pinned toolchain and wrap with verified JSON/CLI codecs.
- **Rationale:** Eliminates cubical overhead at runtime, moves beyond finite truth-table tabulation to arbitrary recursive inputs, and uses Lean's kernel to catch pretty-printer/emission bugs at export time.
- **Gates:** PoC 4 (unbounded `Nat` + self-certifying emission) and PoC 6 (residualizing `transport (ua negEquiv)` and `Nat ≃ BinNat`).

### ADR-12: Mathlib dependency policy
- **Status:** Open (Owner).
- **Recommendation:** Do not add Mathlib to `lakefile.toml` during Phase 0 (PoCs 1–4) or `F1`/`F2`. Build the first cubical presheaf model directly on Lean core (`Init`/`Std`) so builds stay in seconds, not tens of minutes, and keep `Classical.choice` out of the core package. Re-evaluate adding Mathlib as an optional separate Lake package (`FeijoaModel` or sub-workspace) only if `F3` univalent universe modeling genuinely needs Mathlib's category theory or simplicial/cubical infrastructure.

### ADR-13: `PathP` first, Swan's `Id` optional in `F4`
- **Status:** Open (Owner).
- **Recommendation:** Use dependent paths `PathP` as the primary equality in `F1`–`F3`. Add Swan's identity type (with judgmental `J` on `refl`) in `F4` only if concrete library or porting workloads show that propositional `J`-beta on `PathP` is an unacceptable burden.

### ADR-14: Single evolving prover codebase instead of duplicated rungs
- **Status:** Provisional.
- **Rationale:** Loquat deliberately kept ~30 separate system directories to compare metatheory techniques, which caused ~31% line duplication before heavy refactoring. Feijoa is building *one* prover, not a comparative taxonomy of 30 calculi. Mainline `Feijoa/` evolves cleanly from `F1` → `F4`; bounded PoCs live under `Feijoa/Experiments/<poc>/` and must either graduate into `Feijoa/` or be archived/deleted when their decision closes.
