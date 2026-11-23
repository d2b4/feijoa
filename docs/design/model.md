# The Lean Cubical Presheaf Model

`Feijoa/Model` constructs a semantic model of Feijoa's Cartesian cubical type theory inside Lean 4. Its primary jobs are:

1. **Semantic consistency:** Proving that the object theory's empty type has no closed inhabitant (`¬ HasType S · · · t Empty` for assumption-free `S`).
2. **Semantic adequacy for observable data:** Showing that closed ground types denote real Lean values (`⟦Bool⟧(0) ≃ Bool`, `⟦Nat⟧(0) ≃ Nat`) so the [extractor](extraction.md) has a clean mathematical specification that distinguishes constructors.
3. **Justifying univalence and HITs (`F3`–`F4`):** Modeling `Glue`, univalent universes, and `S¹` semantically.

This document explains why the model does **not** replace the syntactic kernel for `feijoa check` (ADR-03), documents the **implemented Mathlib-free `F1`–`F2` architecture** in `Feijoa/Model/` (combining `Type`-valued cubical presheaves `Psh.line` with a 0-dimensional cubical PER over deterministic weak-head reduction), records why we pivoted there from skeleton-erased relational presheaves, and specifies the `HEq`-coherent presheaf family design (validated in PoC 1) that prepares the extension to `F3` univalent universes (`ua`/`Glue`).

## Role boundary: semantic specification, not sole conversion checker

Early Feijoa notes considered translating `.fj` declarations directly into a Lean cubical model and treating Lean's kernel check of the translated term as `feijoa check`. That design has two structural limits:

1. **A model satisfies more equations than syntax.** A semantic model validates equalities (such as semantic function extensionality or Lean-level propositional equalities) that Feijoa's intensional conversion rules do not permit. Using model equality to accept Feijoa conversions without a separate **reflection theorem** (showing semantic equality implies derivable `TmEq`) would violate [correctness.md](correctness.md)'s file-level derivability guarantee.
2. **Propositional vs. definitional cubical equations.** In Lean's presheaf encoding (measured in [PoC 1](../experiments/poc1-presheaf-model.md)), several cubical rules (substitution functoriality, `PathP` boundary transport, diagonal reindexing, and `com` computation laws) hold only *propositionally* via `Eq`/`HEq` proofs rather than definitionally via `rfl`. Relying on Lean's elaborator to unify raw model terms directly produces opaque type errors and `cast` overhead.

Therefore, Feijoa keeps the **syntactic derivation** (`HasType` / `checkDecl`) as the authority for `feijoa check`, and uses `Feijoa/Model` to prove semantic consistency and ground adequacy of `Feijoa/Rules`.

## Implemented `F1`–`F2` model (`Feijoa/Model/`, Mathlib-free, `[propext, Quot.sound]`)

Mainline `Feijoa/Model/` (`5,362` LOC across 5 modules on Lean `Init` alone, zero `Classical.choice`) proves full `F1`–`F2` consistency and ground adequacy via a two-part architecture:

1. **Non-degenerate `Type`-valued Cartesian cubical presheaves (`Feijoa/Model/Presheaf.lean`):**
   - Defines `Psh` over Cartesian cube substitutions `DSub k d` (weakening, endpoints, diagonals) and `Psh.line` in Lean `Type` (never `Prop`).
   - Proves `pathLine_nontrivial` and `pathLine_endpoints_nontrivial`, witnessing that Cartesian cubical lines in Lean `Type` do not collapse under proof irrelevance.
2. **0-dimensional deterministic weak-head cubical PER (`Step.lean`, `CubicalPer.lean`, `Interp.lean`, `Soundness.lean`):**
   - **Why we pivoted from skeleton-erased relational presheaves (`M1.4`):** Because `HasType` lives in Lean `Prop`, interpreting extrinsic unannotated `.inl`/`.inr` + `.sumRec` relationally into skeleton-erased presheaves admitted a concrete counterexample where an unused right-branch skeleton mismatch yielded an empty `ArrRel` (logged in [research-log.md](../research-log.md)).
   - **Why we moved `Step`/`TyRel` to closed 0-dimensional terms (`M2.1`):** In `F2`, face-guarded terms like `split [i = 0 -> u | i = 1 -> v]` or `com` can be stuck at open dimension `d > 0` yet step once `i ↦ 0` or `i ↦ 1`, breaking open-dimension `step_dsubst`. Evaluating closed 0-dimensional terms (`Tm 0 0`) under deterministic weak-head reduction `Step`/`Steps` (unfolding both `defDecl` and `opaqueDecl`, with `CofSat0` deciding closed cofibrations directly) and quantifying open judgments over all satisfying 0-dimensional cube substitutions `ρ : DSub 0 d` avoids all `castSkel`/`castEnv` transport while supporting full `F2` `abort`, `split`, `com`, and `fhcom`.
   - **Ambient signature prefix induction (`SigOk S_top S`):** Fixing the ambient signature `S_top` lets `sigWf_ok` induct over `SigWf S` without lifting `TyRel` across growing signatures, then instantiates `S_top := S` (`sigWf_sound`).

### Verified `F1`–`F2` theorems pinned in `Feijoa/Audit.lean` (all `[propext, Quot.sound]`)

- `Feijoa.Model.pathLine_nontrivial`
- `Feijoa.Model.sigWf_sound`
- `Feijoa.Model.consistency`: `AssumptionFree S → SigWf S → ∀ t, ¬ HasType S [] .nil t .empty`
- `Feijoa.Model.bool_disjoint`: `AssumptionFree S → SigWf S → ¬ TmEq S [] .nil .true .false .bool`
- `Feijoa.Model.nat_injective`: `AssumptionFree S → SigWf S → TmEq S [] .nil (ofNat m) (ofNat n) .nat → m = n`
- `Feijoa.Model.adequacy_bool` & `adequacy_nat` & `adequacy_nat_eq`: every closed `Bool`/`Nat` term evaluates to a unique canonical Lean `Bool`/`Nat` value
- `Feijoa.Model.path_bool_disjoint`: `AssumptionFree S → SigWf S → ∀ p, ¬ HasType S [] .nil p (.pathP .bool .true .false)`

## Dimension-indexed presheaf family design (PoC 1 & `F3` foundation)

While the 0-dimensional PER suffices for `F1`–`F2` consistency and ground adequacy, **`F3` computational univalence (`ua`/`Glue`)** introduces genuinely non-constant type lines `El (ua negEquiv @ i)` where endpoints `0` and `1` cannot be collapsed into a cube-constant `PathP` relation. The `HEq`-coherent Cartesian presheaf family pattern validated in [PoC 1](../experiments/poc1-presheaf-model.md) (`Feijoa/Experiments/PresheafModel.lean`, `3.53 s`, `[propext, Quot.sound]`) is our blueprint for `F3` dimension-indexed fibrant semantics:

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

## Extension path to `F3` (Universes & `Glue`) and axiom accounting

- **Staging `F2` regression safety during `M3.0`–`M3.6`:**
  - Because `feijoa check` soundness and `feijoa extract` soundness do **not** depend on `Feijoa/Model` (ADR-03), `F3` syntax, rules, kernel, front end, and `negByUA` extraction (`M3.0`–`M3.6`) proceed without blocking on the full `F3` fibrant universe model.
  - During `M3.0`–`M3.6`, the existing Mathlib-free 0-dimensional cubical PER model remains 100% `sorry`-free and green by explicitly scoping `Model.consistency` and `Model.adequacy_*` to an `IsF2Sig S` fragment predicate (`F2` rules remain continuously verified against regressions).
- **`F3` semantic consistency & adequacy architecture (`M3.7` — three candidate routes):**
  Because `El (ua negEquiv @ i)` varies genuinely with dimension `i`, `M3.7` evaluates three concrete routes before committing to the full `F3` universe model:
  1. **Route 1 — Kripke open-dimension cubical PER over `F3` weak-head reduction (Mathlib-free):** Index `TyRel` by dimension `d` and face context `Φ`, stratify universes by level `l : Nat` (induction on `l` for `U l` / `El`), and interpret `Glue` / `com` fibrantly over open canonical forms. *Upside:* reuses our `Step`/PER machinery and stays Mathlib-free. *Risk:* open-dimension `step_dsubst` requires face-splitting inside the PER definition.
  2. **Route 2 — `HEq`-coherent dimension-indexed fibrant presheaf families (PoC 1 blueprint, Mathlib-free):** Upgrade PoC 1's `SemTy`/`SemTm` with decidable cofibration sieves, uniform Kan `com` structure, `Glue` closure, and a Hofmann–Streicher universe `U l` in Lean `Type l`. *Upside:* aligns directly with Angiuli et al. MSCS 2021 §§3–4. *Risk:* `HEq` transport density in `com_glue` naturality (monitor against our 25% transport threshold).
  3. **Route 3 — Optional separate Lake package `FeijoaModel` with Mathlib (ADR-12):** Only if Routes 1–2 show clear payoff from Mathlib's category/presheaf infrastructure, keeping `Feijoa` / `feijoa` strictly Mathlib-free.
- **Axiom accounting:**
  - `F1`–`F2` mainline `Feijoa/Model/`: **strictly `[propext, Quot.sound]`** (zero `Classical.choice`, zero Mathlib, all 9 theorems audited in `Feijoa/Audit.lean`).
  - `F3` fibrant universe models (`M3.7`): if classical reasoning (`Classical.choice`) simplifies Kan fibrancy or universe closure, it is allowed **only** inside `Feijoa/Model`, explicitly allowlisted under `Feijoa.Model` in `Feijoa/Audit.lean` & `scripts/verify.sh`, and strictly isolated from `Feijoa/Kernel`, `Feijoa/Frontend`, and `Feijoa/Extract` (enforced mechanically by Gate `[5/7]` full inter-layer DAG checks).
