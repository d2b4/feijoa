# The Cubical Kernel

The kernel (`Feijoa/Syntax`, `Feijoa/Rules`, `Feijoa/Kernel`) decides whether an explicit candidate declaration extends a checked signature according to the rules in [rule-sheet.md](rule-sheet.md). It is the trusted algorithmic core of `feijoa check`, and its declarative specification (`Feijoa/Rules`) fixes the meaning of terms for both the [cubical model](model.md) and the [extractor](extraction.md).

This document defines the Lean syntax representation choices, the cofibration entailment engine, the fuel-bounded evaluator and bidirectional checker, and the soundness-first proof strategy. It does not define the surface language (see [language.md](language.md)) or file-level source correspondence (see [correctness.md](correctness.md)).

## Lean implementation constraints

Implementing a verified kernel in Lean 4 introduces three hard constraints that shape every data structure:

1. **No `partial` or `unsafe` definitions in the verified core (ADR-04).** Lean's kernel treats `partial def` as opaque, blocking proofs about it. All kernel algorithms—entailment, normalization, conversion, and bidirectional typechecking—must be total Lean functions using structural recursion, well-founded recursion, or an explicit `fuel : Nat` parameter.
2. **Explicit resource exhaustion.** Any fuel-bounded function returns an outcome that separates resource exhaustion from logical rejection:
   ```lean
   inductive CheckOutcome (α : Type) where
     | ok (val : α)
     | error (diag : KernelError)
     | outOfFuel (stage : FuelStage)
   ```
   A caller must never conflate `.outOfFuel` with `.error` (a type error) or `.ok` (acceptance).
3. **Constructive axiom budget (ADR-05).** Kernel proofs must not use `Classical.choice`, `sorryAx`, or `native_decide` (`Lean.ofReduceBool`/`Lean.trustCompiler`).

## Syntax and binder representation

Feijoa has **two distinct variable scopes** (`Ψ` for dimensions, `Γ` for terms) plus resolved global indices into `S`. Two Lean representations are candidates (gated by [PoC 2](../pocs.md#poc-2-binder-and-syntax-representation-shootout)):

| Option | Representation | Strengths | Risks in Lean 4 |
| --- | --- | --- | --- |
| **Well-scoped de Bruijn** (current `F0` prototype) | `Dim d`, `Tm d n` indexed by `Fin d` and `Fin n` | Impossible to construct out-of-scope terms; no scoping side conditions on evaluators | Substitution laws across `d + 1` vs. `1 + d` can trigger Lean dependent `cast`/transport proofs |
| **Unscoped de Bruijn** (Loquat `C1`–`C5`, `Feijoa.lean`) | `Dim`, `Tm` with `Nat` indices + explicit `Scoped d n` predicates | Zero dependent casts; substitution laws rewrite cleanly with `simp` | Every lemma carries scoping premises; evaluator must handle or rule out invalid indices |

PoC 2 implements both on `Π + Bool + PathP` (proving `subst_dsubst_comm`) so the choice rests on measured Lean proof effort rather than speculation. In either representation:
- Global declarations are referenced by resolved index (`DeclId := Nat`) into `S`, never by unverified strings.
- Source spans and user binder names travel in side metadata or non-semantic fields ignored by equality and conversion.

## Declarative specification (`Feijoa/Rules`)

`Feijoa/Rules` encodes the inductive relations of [rule-sheet.md](rule-sheet.md) (`SigWf`, `CtxWf`, `TyWf`, `HasType`, `TyEq`, `TmEq`) in Lean `Prop`.

Design rules learned from Loquat's `C1`–`C5`:
- **Include typing/well-formedness premises on β-rules and binder rules** (e.g., `T_lam` takes `TyWf ... A`; `E_fst_beta` takes typing of the pair). This lets renaming, weakening, and substitution hold directly by induction on derivations without first needing type-constructor injectivity.
- **Prove stability laws immediately after defining `Rules`:**
  1. Signature weakening (`S ⊆ S'`).
  2. Cofibration weakening & cut (`Φ' ⊢ Φ` in `F2+`).
  3. Dimension substitution stability (including diagonals).
  4. Term renaming and parallel term substitution stability.
  5. Presupposition (`HasType S Ψ Φ Γ t A → TyWf S Ψ Φ Γ A` once proved or included by construction).

## Face entailment (`F2`)

Cofibration entailment (`Ψ ∣ Φ ⊢ φ`) is implemented independently of term conversion, following Loquat's `CartesianInterval_Conj/Decision.v`:

- Normalize formulas to disjunctive normal form (DNF) of finite conjunctions of dimension equalities, eliminating `∀ i . φ` by instantiating `i` with a fresh dimension and checking that no conjunct equates the fresh dimension to a term free of it.
- Decide entailment `entailsDec : (d : Nat) → List Cof → Cof → Bool` using a union-find / unifier over finite dimension equations (handling `0 = 1` contradictions).
- Prove **both soundness and completeness** for the finite cube model before building `F2` term checking on top.
- Mandatory negative test: `entailsDec 1 [] (cor (ceq (var 0) zero) (ceq (var 0) one)) = false` (rejects Boolean case-splitting on a generic dimension `i`).

## Fuel-bounded evaluation, NbE, and conversion

Conversion checking compares two well-typed types or terms in their current signature `S`, dimension scope `Ψ`, face context `Φ`, and telescope `Γ`.

### Evaluation strategy
- **In `F1`:** Weak-head reduction (`whnf`) with closure environments (evaluating terms into values `Val` containing closures and stuck neutrals) plus structural readback/comparison with type-directed η for `Π`, `Σ`, `Unit`, and `PathP`. Transparent globals unfold lazily (head comparison before δ-unfolding).
- **In `F2`–`F4`:** Face-aware environment NbE (`eval` and `readback` parameterized by dimension substitutions and active face unifiers).
  - A stuck neutral (free variable, opaque constant, assumption, or open `com`/`fhcom`/`unglue`) retains enough information to resume reduction when a later substitution specializes a dimension or enters a stronger face.
  - Under cofibration hypotheses `Φ`, conversion splits on disjunctive faces (using `entailsDec`'s DNF decomposition) and checks equality on each consistent face unifier, returning `.ok true` immediately under inconsistent faces (`Φ ⊢ ⊥`).
  - Memoization/caching of conversion queries is keyed strictly by `(S, Ψ, Φ, Γ, t, u, A)` and transparency policy—never across stronger faces or different signatures.

### Why Feijoa avoids Loquat's fuel-search bottleneck
In Loquat's cubical deciders (`CartesianGlue/Decision.v` and `Fuel.v`), normalization searches for sufficient fuel `0, 1, 2, …` via Rocq's `ConstructiveEpsilon`, re-running evaluation from scratch at each candidate fuel value. Feijoa instead takes an **explicit caller fuel budget** (e.g., default `100_000` steps, configurable via `--fuel`) and runs evaluation **once**:
- If fuel suffices, conversion finishes in a single pass with zero search overhead.
- If fuel runs out, the checker returns `.outOfFuel` honestly.
- **Soundness** holds for *every* `fuel : Nat`! (Completeness, proved separately for decidable fragments, states `∃ fuel, checkDecl fuel ... = .ok ...`.)

## Bidirectional typechecking

The executable checker splits into:
- `inferType (fuel) (S) (Ψ) (Φ) (Γ) (t) : CheckOutcome Ty` — variables, constants, `true`/`false`/`zero`/`tt`, domain-annotated `lam (x : A) t` (when `t` synthesizes), applications, `fst`/`snd`, `papp`, eliminators (which carry motives), `com`, `unglue`, and explicit type annotations `ann t A` synthesize types.
- `checkType (fuel) (S) (Ψ) (Φ) (Γ) (t) (A) : CheckOutcome Unit` — `lam (x : A) t` (checking domain conversion and body against expected `Π`), `pair`, `inl`/`inr`, `plam`, `abort`, `split`, and `glue` check against an expected type (after exposing the expected type's head via `whnf`).
  - For `plam (i . t)` against `PathP (i . A) a₀ a₁`: check `t` against `A` in `(Ψ + 1, Φ↑, Γ↑)`, then run typed conversion checking `t⟨0/i⟩ ≡ a₀ : A⟨0/i⟩` and `t⟨1/i⟩ ≡ a₁ : A⟨1/i⟩`.
  - For `com` and `split`: check pairwise overlap compatibility under combined faces (`Φ, φ, ψ`) and cap compatibility under `(Φ, φ)` at `r`.
  - Fallthrough from `checkType` to `inferType` calls `convTy` on the synthesized and expected types.
- `checkDecl (fuel) (S) (D) : CheckOutcome CheckedSig` — checks well-formedness of `D.type` in empty `(·, ·, ·)`, checks `D.body` (unless `assumption`), verifies `D.name` is fresh, computes transitive assumptions, and appends `D` to `S`.

## Soundness-first proof strategy

A major architectural advantage of Feijoa's standalone verified kernel is separating **soundness** from **completeness/normalization**:

| Layer | Proof obligation | Required for `feijoa check` soundness? | Relative proof effort |
| --- | --- | --- | --- |
| **L1. Entailment soundness** | `entailsDec d Φ φ = true → Entails d Φ φ` | **Yes** (`F2+`) | Small |
| **L2. Evaluator preservation** | Every reduction step taken by `whnf`/NbE is derivable in `TmEq` / `TyEq` | **Yes** (from `F1`) | Moderate (local per rule) |
| **L3. Conversion soundness** | `convTy = .ok true → TyEq` and `convTm = .ok true → TmEq` | **Yes** (from `F1`) | Moderate |
| **L4. Checker soundness** | `checkDecl = .ok S' → SigWf S'` (and `HasType` for body) | **Yes** (from `F1`) | Moderate (induction on `fuel` / term) |
| **L5. Completeness & decidability** | Every declaratively well-typed bidirectional term succeeds at some `fuel` | **No** (quality guarantee; proved per fragment) | Large (`F2`/`F3` require gluing/NbE completeness) |

This layering means `feijoa check` ships with a **complete, axiom-audited Lean soundness theorem** at `F1`, `F2`, `F3`, and `F4` immediately as each fragment lands—without blocking on full cubical gluing normalization first. PoC 5 tests `F2` soundness and compiled NbE performance directly before `F3` begins.
