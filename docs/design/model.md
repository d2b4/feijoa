# The Lean Cubical Presheaf Model

`Feijoa/Model` constructs a semantic model of Feijoa's Cartesian cubical type theory inside Lean 4. Its primary jobs are:

1. **Semantic consistency:** Proving that the object theory's empty type has no closed inhabitant (`¬ HasType S · · · t Empty` for assumption-free `S`).
2. **Semantic adequacy for observable data:** Showing that closed ground types denote real Lean values (`⟦Bool⟧(0) ≃ Bool`, `⟦Nat⟧(0) ≃ Nat`) so the [extractor](extraction.md) has a clean mathematical specification that distinguishes constructors.
3. **Justifying univalence and HITs (`F3`–`F4`):** Modeling `Glue`, univalent universes, and `S¹` semantically.

This document specifies the concrete Lean structures for the `F1` presheaf model, accounts for which cubical laws compute definitionally versus require explicit proofs, clarifies why the model does **not** replace the syntactic kernel for `feijoa check` (ADR-03), and outlines the extension to `F2` Kan fibrations and `F3` universes.

## Role boundary: semantic specification, not sole conversion checker

Early Feijoa notes considered translating `.fj` declarations directly into a Lean cubical model and treating Lean's kernel check of the translated term as `feijoa check`. That design has two structural limits:

1. **A model satisfies more equations than syntax.** A presheaf model validates semantic equalities (such as function extensionality or Lean-level propositional equalities) that Feijoa's intensional conversion rules do not permit. Using model equality to accept Feijoa conversions without a separate **reflection theorem** (showing semantic equality implies derivable `TmEq`) would violate [correctness.md](correctness.md)'s file-level derivability guarantee.
2. **Propositional vs. definitional cubical equations.** In Lean's presheaf encoding, several cubical rules (substitution functoriality, `PathP` boundary transport, diagonal reindexing, and `com` computation laws) hold only *propositionally* via `Eq` proofs rather than definitionally via `rfl`. Relying on Lean's elaborator to unify raw model terms directly produces opaque type errors and `cast` overhead.

Therefore, Feijoa keeps the **syntactic derivation** (`HasType` / `checkDecl`) as the authority for `feijoa check`, and interprets derivations via a sound functor `⟦-⟧ : HasType → SemTm` into `Feijoa/Model`. **PoC 1** ([pocs.md](../pocs.md#poc-1-cubical-presheaf-model-ergonomics-in-lean-4)) measures the exact ergonomics and `cast` cost of this model in Lean 4 before `F1` locks it in.

## Concrete Lean model for Fragment `F1`

The `F1` model lives directly on Lean core (`Init`/`Std`) with zero Mathlib dependency (ADR-12), keeping compilation in seconds.

### 1. The Cartesian cube category (`Cube`)

Objects are natural numbers `d : Nat` (representing the `d`-dimensional cube `𝕀^d`). Morphisms from `k` to `d` are dimension substitutions:

```lean
/-- Dimension terms over `k` variables. -/
inductive Dim (k : Nat) where
  | zero | one | var (i : Fin k)

/-- Cube morphism `σ : k → d` (substituting `d` dimensions into cube `k`). -/
abbrev CubeSub (k d : Nat) := Fin d → Dim k

def CubeSub.id {d : Nat} : CubeSub d d := Dim.var

def CubeSub.comp {m k d : Nat} (τ : CubeSub m k) (σ : CubeSub k d) : CubeSub m d :=
  fun i => (σ i).subst τ
```

Every Cartesian structural map is an ordinary function in `CubeSub`:
- Weakening (`k + 1 → k`): `fun i => .var i.succ`
- Endpoint face (`k → k + 1`): `Fin.cases .zero Dim.var` or `Fin.cases .one Dim.var`
- Diagonal (`k + 1 → k + 2`): `Fin.cases (.var 0) (Fin.cases (.var 0) (fun i => .var i.succ))`

Because `CubeSub` is a plain function type, `CubeSub.id_comp` holds **definitionally (`rfl`)**, whereas `CubeSub.comp_id` and `CubeSub.comp_assoc` require three-line inductions on `Dim` (`Dim.subst_id`, `Dim.subst_comp`) plus `funext` and therefore hold **propositionally (`Eq`)**. Tracking that boundary between definitional and propositional laws is a primary goal of PoC 1.

### 2. Presheaf contexts (`SemCtx`)

A semantic context is a contravariant functor from `Cube` to `Type u`:

```lean
structure SemCtx where
  obj : Nat → Type u
  res : ∀ {k d}, CubeSub k d → obj d → obj k
  res_id : ∀ {d} (γ : obj d), res CubeSub.id γ = γ
  res_comp : ∀ {m k d} (τ : CubeSub m k) (σ : CubeSub k d) (γ : obj d),
    res τ (res σ γ) = res (CubeSub.comp τ σ) γ
```

- Empty context `SemCtx.empty`: `obj _ := PUnit`, `res _ _ := .unit` (both laws hold by `rfl`).
- Context extension `SemCtx.ext Γ A`: `obj d := Σ (γ : Γ.obj d), A.fiber d γ`, restricting both components coherently.

### 3. Dependent presheaf families (`SemTy`) and sections (`SemTm`)

A dependent type over `Γ` assigns a Lean `Type` to each cube `d` and context valuation `γ : Γ.obj d`, with functorial restriction coherent over `Γ.res`. **PoC 1 ([report](../experiments/poc1-presheaf-model.md)) showed that stating `res_id` and `res_comp` using heterogeneous equality (`HEq`, written `≍`) instead of `Eq.rec` (`▸`)—and putting all `{}` implicits before `()` explicits in `res`—dramatically simplifies `SemCtx.ext`, `SemTy.pi`, and `SemTy.pathP` in Lean 4:**

```lean
structure SemTy (Γ : SemCtx) where
  fiber : ∀ (d : Nat), Γ.obj d → Type u
  res : ∀ {k d : Nat} {γ : Γ.obj d} (σ : CubeSub k d), fiber d γ → fiber k (Γ.res σ γ)
  res_id : ∀ {d : Nat} {γ : Γ.obj d} (a : fiber d γ),
    HEq (res CubeSub.id a) a
  res_comp : ∀ {m k d : Nat} {γ : Γ.obj d} (τ : CubeSub m k) (σ : CubeSub k d) (a : fiber d γ),
    HEq (res τ (res σ a)) (res (CubeSub.comp τ σ) a)

structure SemTm (Γ : SemCtx) (A : SemTy Γ) where
  val : ∀ (d : Nat) (γ : Γ.obj d), A.fiber d γ
  nat : ∀ {k d : Nat} (σ : CubeSub k d) (γ : Γ.obj d),
    A.res σ (val d γ) = val k (Γ.res σ γ)
```

Notice three critical Lean 4 design rules validated in PoC 1:
- **Data lives in Lean `Type u`** (`obj`, `fiber`, `val`), never in Lean `Prop`. This preserves distinct higher paths and prevents Lean's proof-irrelevance erasure from collapsing non-trivial paths.
- **Coherence laws live in Lean `Prop`** (`res_id`, `res_comp`, `nat`, and path boundary equations). Because Lean's `Eq`/`HEq` in `Prop` has UIP, proving equality of two `SemTm` values reduces to showing pointwise equality of their `.val` data fields.
- **Mark presheaf combinators `@[reducible]`** (`SemTy.subst`, `SemTy.const`, `SemTy.pi`, `SemTy.pathP`, `interpClosedTy`, `interpCtx`), so Lean's elaborator unfolds `.fiber`/`.obj` transparently during dot-projection and `OfNat` synthesis (letting closed ground adequacy reduce by `rfl`).

### 4. Type formers in `F1`

- **Discrete ground types (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`):**
  - Constant presheaves: `(SemTy.Bool Γ).fiber d _ := Bool`, `res _ b := b`. All restriction laws hold by `rfl`!
  - At the empty cube `d = 0`, `SemTm SemCtx.empty SemTy.Nat` gives a value in `Nat` directly (and naturality forces constantness on higher cubes for discrete types).
- **Dependent pairs (`Σ`):**
  - Fiber at `(d, γ)` is `Σ (a : A.fiber d γ), B.fiber d ⟨γ, a⟩`. Both `β` and `η` hold cleanly.
- **Dependent functions (`Π`):**
  - Fiber at `(d, γ)` is a natural family over all future cube stages `k` and morphisms `σ : CubeSub k d`:
    `∀ {k} (σ : CubeSub k d) (a : A.fiber k (Γ.res σ γ)), B.fiber k ⟨Γ.res σ γ, a⟩`, compatible with further cube restriction.
  - Because `Π` uses Kripke-style quantification over `σ`, it supports arbitrary open restriction and satisfies β and η cleanly (using `funext` for η).
- **Dependent paths (`PathP`):**
  - Given `A : SemTy (Γ.shiftDim)` and endpoints `a₀, a₁`, a fiber element at `(d, γ)` is a **section over one extra dimension** in Lean `Type`:
    ```lean
    structure PathVal (A : SemTy Γ.shiftDim) (a0 a1) (d : Nat) (γ : Γ.obj d) where
      line : ∀ {k} (σ : CubeSub k d) (r : Dim k),
        A.fiber k (extendDim (Γ.res σ γ) r)
      nat : ∀ {m k} (τ : CubeSub m k) (σ : CubeSub k d) (r : Dim k), ...
      atZero : ... line CubeSub.id .zero = a0.val d γ
      atOne  : ... line CubeSub.id .one  = a1.val d γ
    ```
  - Keeping `line` in `Type` with `atZero` / `atOne` in `Prop` ensures that a Feijoa path is genuine cubical data (able to distinguish `refl` from `loop` once `S¹` arrives in `F4`), while endpoint proofs never clutter equality of paths.

## Definitional vs. propositional accounting

PoC 1 ([report](../experiments/poc1-presheaf-model.md)) empirically measured which equations Lean 4 reduces definitionally (`rfl`) versus requires explicit proof terms:

| Equation / Law | Observed Lean status (PoC 1) | Why |
| --- | --- | --- |
| Ground type restriction (`Empty`, `Bool`, `Nat`) | Definitional (`HEq.rfl`) | Constant presheaf; `res` is identity |
| Closed ground computation (`add 2 3 = 5`) | Definitional (`rfl`) | Once presheaf combinators are `@[reducible]` |
| `Empty` / `Unit` context laws | Definitional (`rfl`) | `PUnit` eta in Lean 4 |
| `CubeSub.id_comp` | Definitional (`rfl`) | Plain function composition |
| `CubeSub.comp_id`, `CubeSub.comp_assoc` | Propositional (`Eq`) | Requires induction on `Dim` (`Dim.subst_id`, `Dim.subst_comp`) + `funext` |
| `SemTy.res_id` / `res_comp` on dependent families | Propositional (`HEq`) | Heterogeneous equality avoids `Eq.rec` transport blowup and aligns with `Sigma.ext` |
| `PathP` endpoint laws (`p @ 0 = a₀`, `p @ 1 = a₁`) and diagonal restriction | Propositional (`Eq` / `HEq`) | Stored as `Prop` fields on `PathVal`; open endpoints carry `Γ.res_id` transport |
| `Π` and `Σ` η-rules | Propositional (`funext` + `Prop` irrelevance) | Standard for structure/function types in Lean |

**Note on `HEq` vs. split CwF for `F2`:** Switching `SemTy` from `Eq.rec` to `HEq` kept transport lines at ~14% of PoC 1 (84 of 587 code lines). When `F2` adds Kan composition `com`, monitor transport density—if `com` naturality pushes `HEq` boilerplate past ~25%, evaluate a split CwF / strictified substitution encoding as an alternative.

## Soundness and adequacy theorems (`F1`)

The interpretation functor proves two core theorems over `Feijoa/Rules`:

1. **Semantic soundness (`interp_sound`):**
   - `TyWf S Ψ Γ A → SemTy ⟦Γ⟧`
   - `HasType S Ψ Γ t A → SemTm ⟦Γ⟧ ⟦A⟧`
   - `TyEq S Ψ Γ A B → ⟦A⟧ = ⟦B⟧` (or semantic isomorphism/equality at `Type`)
   - `TmEq S Ψ Γ t u A → ⟦t⟧ = ⟦u⟧` (up to `TyEq` transport)
2. **Consistency & ground adequacy:**
   - **Consistency:** For any assumption-free `SigWf S`, `¬ ∃ t, HasType S · · t Empty` (immediate because `(SemTy.Empty).fiber 0 .unit` is Lean's `Empty`).
   - **Ground adequacy:** For closed `t : Nat` (resp. `Bool`), `⟦t⟧.val 0 .unit : Nat` (resp. `Bool`) is a concrete Lean numeral/boolean, and `⟦zero⟧ = 0`, `⟦succ t⟧ = ⟦t⟧ + 1`.

## Extension path to `F2` and `F3`

- **`F2` (Cofibrations & Kan fibrations):**
  - Interpret cofibrations `φ` at cube `d` as **decidable sieves** (or subfunctors of the representable cube `y(d)` generated by finite dimension equalities, closed under `∨`, `∧`, `∀`).
  - Upgrade `SemTy` to **Kan fibrant families** carrying a uniform composition operation `com` satisfying regularity (`r = r'`), tube face agreement (`φ`), and naturality under cube substitution `σ`.
  - Discrete types (`Bool`, `Nat`, `Sum`) remain Kan fibrant as constant presheaves (or formal `fhcom` quotients if keeping constructive decidability—PoC 1 / `F2` design will verify whether constructive Kan composition on `Nat` requires Lean's `Quot` or `Classical.choice`, and record the exact axiom cost in `Feijoa/Audit.lean`).
- **`F3` (Universes & `Glue`):**
  - Model `U l` as a Hofmann–Streicher universe of small fibrant families at Lean universe level `Type l`, closed under `Glue`.
  - Constructing the univalent universe of fibrant cubical sets in Lean is substantial semantic work (cf. Quince's cubical-sets model and Angiuli et al. MSCS 2021 §3–§4). Because `feijoa check` soundness does **not** depend on `Feijoa/Model` (ADR-03), `F3` checker soundness and `F3` univalence extraction can ship while the `F3` semantic universe model is developed in parallel—and if Mathlib's category theory helps for `F3` models, it can be evaluated as a separate model-only dependency (ADR-12).

## Axiom accounting for the model

- `F1` presheaf model: targets `[propext]` (and `Quot.sound` only if `funext` is used—note Lean proves `funext` from `Quot.sound`!). Zero `Classical.choice` needed for `F1`.
- `F2`/`F3` fibrant models: if classical reasoning (`Classical.choice`) simplifies Kan fibrancy or universe closure, it is allowed **only** inside `Feijoa/Model`, explicitly audited in `Feijoa/Audit.lean`, and strictly isolated from `Feijoa/Kernel`, `Feijoa/Frontend`, and `Feijoa/Extract` (which never import `Feijoa/Model` for checking).
