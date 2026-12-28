# The Lean Cubical Presheaf Model

`Feijoa/Model` constructs a semantic model of Feijoa's Cartesian cubical type theory inside Lean 4. Its primary jobs are:

1. **Semantic consistency:** Proving that the object theory's empty type has no closed inhabitant (`¬ HasType S · · · t Empty` for assumption-free `S`).
2. **Semantic adequacy for observable data:** Showing that closed ground types denote real Lean values (`⟦Bool⟧(0) ≃ Bool`, `⟦Nat⟧(0) ≃ Nat`) so the [extractor](extraction.md) has a clean mathematical specification that distinguishes constructors.
3. **Justifying univalence, HITs, universe polymorphism & Swan's `Id` (`F3`–`F5c`):** Modeling `Glue`, polymorphic univalent universes, `List A`, `S¹`, `Susp A`, `Trunc A`, and Swan's `Id` semantically.

This document explains why the model does **not** replace the syntactic kernel for `feijoa check` (ADR-03), documents the **implemented Mathlib-free full `F1`–`F6b` stratified open-dimension cubical PER model** in `Feijoa/Model/` (strictly `[propext, Quot.sound]`, zero `Classical.choice`, headline theorems pinned in `Feijoa/Audit.lean`, which holds the live count), and preserves the PoC 1 `HEq`-coherent presheaf blueprint that informed the design.

## Role boundary: semantic specification, not sole conversion checker

Early Feijoa notes considered translating `.fj` declarations directly into a Lean cubical model and treating Lean's kernel check of the translated term as `feijoa check`. That design has two structural limits:

1. **A model satisfies more equations than syntax.** A semantic model validates equalities (such as semantic function extensionality or Lean-level propositional equalities) that Feijoa's intensional conversion rules do not permit. Using model equality to accept Feijoa conversions without a separate **reflection theorem** (showing semantic equality implies derivable `TmEq`) would violate [correctness.md](correctness.md)'s file-level derivability guarantee.
2. **Propositional vs. definitional cubical equations.** In Lean's presheaf encoding (measured in [PoC 1](../experiments/poc1-presheaf-model.md)), several cubical rules (substitution functoriality, `PathP` boundary transport, diagonal reindexing, and `com` computation laws) hold only *propositionally* via `Eq`/`HEq` proofs rather than definitionally via `rfl`. Relying on Lean's elaborator to unify raw model terms directly produces opaque type errors and `cast` overhead.

Therefore, Feijoa keeps the **syntactic derivation** (`HasType` / `checkDecl`) as the authority for `feijoa check`, and uses `Feijoa/Model` to prove semantic consistency and ground adequacy of `Feijoa/Rules`.

## Implemented `F1`–`F6b` model core (`Feijoa/Model/`, Mathlib-free, `[propext, Quot.sound]`)

Mainline `Feijoa/Model/` (modularized across `Presheaf.lean`, `Step.lean`, `Universe/*`, `Kan/*`, `Interp/*`, `Soundness.lean`, and `HitSoundness.lean` on Lean `Init` alone, zero `Classical.choice`, zero `sorry`) proves full `F1`–`F6b` semantic soundness, consistency, open-level universe separation, univalent path disjointness, ground `Bool`/`Nat`/`List Nat` adequacy, `S¹` `¬ UIP` (for both `PathP` and Martin-Löf `Id`), constructive `π₂(S²) ≠ 0`, `Susp Empty` pole separation, and `Trunc` non-splitting via a stratified Kripke open-dimension Cartesian cubical PER architecture (Route 1):

1. **Non-degenerate `Type`-valued Cartesian cubical presheaves (`Feijoa/Model/Presheaf.lean`):**
   - Defines `Psh` over Cartesian cube substitutions `DSub k d` (weakening, endpoints, diagonals) and `Psh.line` in Lean `Type` (never `Prop`).
   - Proves `pathLine_nontrivial` and `pathLine_endpoints_nontrivial`, witnessing that Cartesian cubical lines in Lean `Type` do not collapse under proof irrelevance.
2. **Deterministic open-dimension weak-head semantics (`Feijoa/Model/Step.lean`):**
   - Defines deterministic weak-head reduction `Step`/`Steps` on dimension-open, term-closed `Tm d 0`, unfolding both `defDecl` and `opaqueDecl` and stepping β/ι, `split`, `com`, `fhcom`, `El`/`lift`, `Glue`/`glueTm`/`unglue`, `List`, `S¹`, `Susp`, `Trunc`, Swan's `Id`/`coeId`/`idRec`, set quotients, homotopy pushouts, and numeric literals (`Step.natLit_zero`, `Step.natLit_succ`).
   - Retains `steps_det_nf`, `steps_nf_eq`, and `step_dsubst` stability cleanly (with face-guarded `split`/`com`/`Glue` terms handled uniformly by coherent expansion under all future cube substitutions `τ : DSub m k` inside `CubPer`).
3. **Stratified Tarski cubical PER universe hierarchy (`Feijoa/Model/Universe/`):**
   - Represents every semantic type at cube dimension `d` as a `CubPer d` (`rel : ∀ {k}, DSub k d → Tm k 0 → Tm k 0 → Prop`) satisfying `PerValid` (symmetry, transitivity, restriction along `DSub`, and coherent weak-head expansion).
   - Stratifies `SemTyAt S l A1 A2 R` inductively by universe level `l : Nat`, interpreting `Empty`, `Unit`, `Bool`, `Nat` (`NatPerN`), `Sum`, `List` (`ListPerN`), `Π`, `Σ`, `PathP`, `U j` (`j < l`), `El a`, `Glue φ T e B` (`EquivPer`), `S¹` (`S1Per`), `Susp A` (`SuspPer`), `Trunc A` (`TruncPer`), and `Id A a₀ a₁` (`IdPer`).
   - Defines `ElPer`, `SplitTyPer`, and `SplitElPer` purely constructively in `Prop` (avoiding `Classical.choice` completely), and proves uniqueness (`semTyAt_unique_left`/`mid`/`right`), monotonicity (`semTyAt_mono`), restriction (`semTyAt_dsubst`), and structural injectivity for every type former.
4. **Uniform Kan composition & fibrancy (`Feijoa/Model/Kan/`):**
   - Proves uniform `semTyAt_com` and `semTyAt_fhcom` across the entire stratified universe hierarchy (`Base`, `PiSigmaPath`, `Glue`, `Universe`, `Susp`, `Trunc`, `Id`, `Quot`, `Pushout`, `Equations`), strictly within `[propext, Quot.sound]`.
   - Enforces Swan-regularity soundness on open `fhcom`: removing the 4 redundant discrete `*_fhcom` eliminator push-through rules (`emptyRec_fhcom`, `boolRec_fhcom`, `natRec_fhcom`, `sumRec_fhcom`) eliminated an open-dimension regularity collision while preserving all constructor-matching reductions.
5. **Full `F1`–`F6b` semantic interpretation & ambient signature induction (`Feijoa/Model/Interp/`):**
   - Proves mutual structural soundness over all declarative judgment constructors (`interp_ctxWf`, `interp_tyWf`, `interp_hasType`, `interp_tyEq`, `interp_tmEq`) against a fixed ambient signature `S_top` (`SigPrefix S S_top`, `SigOk S_top S`) via binary ground `eval0` level instantiation, followed by `sigWf_ok` and `sigWf_sound : AssumptionFree S → SigWf S → SigOk S S`.
6. **Headline consistency, disjointness, adequacy & HIT/Id theorems (`Feijoa/Model/Soundness.lean` & `Feijoa/Model/HitSoundness.lean`; all `23` model theorems pinned in `Feijoa/Audit.lean`, strictly `[propext, Quot.sound]`):**
   - `Feijoa.Model.pathLine_nontrivial`, `Feijoa.Model.sigWf_sound`
   - `Feijoa.Model.consistency`: `AssumptionFree S → SigWf S → ∀ t, ¬ HasType S [] .nil t .empty`
   - `Feijoa.Model.bool_disjoint` & `Feijoa.Model.nat_injective`
   - `Feijoa.Model.adequacy_{bool,nat,list}` & `adequacy_{nat,list}_eq` & `list_nil_cons_disjoint` (`adequacy_bool_eq` is proved but not pinned), and the observable-type adequacy theorems `adequacy_obs`, `adequacy_obs_eq`; `sum_inl_inr_disjoint`; and the `F6` separations `quot_parity_zero_ne_one`, `quot_empty_rel_disjoint`, `pushout_empty_inl_ne_inr`, `pushout_bool_loop_ne_refl`
   - `Feijoa.Model.path_bool_disjoint`: `AssumptionFree S → SigWf S → ∀ p, ¬ HasType S [] .nil p (.pathP .bool .true .false)`
   - `Feijoa.Model.universe_level_disjoint`: `AssumptionFree S → SigWf S → ¬ Lvl.Eqv l1 l2 → ¬ TyEq S [] .nil (.u l1) (.u l2)`
   - `Feijoa.Model.path_empty_bool_disjoint`: `AssumptionFree S → SigWf S → ∀ p, ¬ HasType S [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0))`
   - `Feijoa.Model.circle_loop_ne_refl`, `circle_loop_refl_path_empty`, `susp_empty_north_ne_south`, `susp_s1_surf_ne_refl`, `susp_s1_surf_refl_path_empty` (`π₂(S²) ≠ 0`), `trunc_empty_empty`, `trunc_no_choice_bool`, `id_bool_disjoint`, and `id_s1_not_uip` (see below).

### Historical evolution (`M1.4` → `M2.1` → `M3.7`)

- **Why we pivoted from skeleton-erased relational presheaves (`M1.4`):** Because `HasType` lives in Lean `Prop`, interpreting extrinsic unannotated `.inl`/`.inr` + `.sumRec` relationally into skeleton-erased presheaves admitted a concrete counterexample where an unused right-branch skeleton mismatch yielded an empty `ArrRel` (logged in [research-log.md](../research-log.md)).
- **Why `M2.1` used a 0-dimensional PER (`CubicalPer.lean`, now retired):** In `F2`, closed 0-dimensional evaluation avoided open-dimension `step_dsubst` subtleties while covering `abort`, `split`, `com`, and `fhcom` on cube-constant type families.
- **Why `M3.7` upgraded to the Kripke open-dimension cubical PER (`Universe.lean` + `Kan.lean`):** `F3` univalence (`El (ua negEquiv @ i)`) produces genuinely non-constant type lines over open dimension `i`, requiring Kripke open-dimension `CubPer d` with coherent expansion under all future cube substitutions `τ : DSub m k` and level-stratified `SemTyAt S l`.

## What the model says about spaces

This model shows that the rules are consistent and that closed data means what it should. It does not show that a homotopy theorem checked in Feijoa is true of ordinary spaces. For that, the types must be read as spaces, and the literature has such models for most of the rules.

**What holds.** Feijoa's rules for functions, pairs, paths, `Glue`, univalent universes, `Bool` and `Nat`, apart from injectivity, follow a type theory that has a model classically equivalent to ordinary spaces ([Angiuli et al. 2021](../bibliography.md#angiuli-et-al-2021); [Cavallo and Sattler 2022](../bibliography.md#cavallo-and-sattler-2022) and [2026](../bibliography.md#cavallo-and-sattler-2026), Propositions 67 and 70). For `Bool` and `Nat`, composition in that model gives back the starting value, which satisfies Feijoa's rules for composing one constructor at a time. The same is expected, and not fully proved, for sums, lists, `Id` and the higher inductive types. The theorem `Ω(S¹) ≃ ℤ` uses the circle and a sum, so it is in the expected part.

**What fails.** The [injectivity rules](rule-sheet.md#32-predicative-tarski-universes-decoding-and-lifts-adr-10) say that equal types have equal parts. In that model of spaces the rules for functions, pairs, paths and `Id` are false:

- `Bool → Empty` and `Unit → Empty` are the same empty set, though `Bool` and `Unit` differ. `Σ Bool Empty` and `Σ Unit Empty` give the same example for pairs, and `Path Bool true false` and `Path Nat 0 1` for paths.
- `Id Bool true false` and `Id Bool false true` are both empty too, so `id_inj_left` would force `true ≡ false`.

Feijoa stays consistent, because its own model, described in this document, satisfies all these rules. To carry a checked theorem over to spaces, someone must also show that the injectivity rules add no new equations. [Sterling 2021](../bibliography.md#sterling-2021) shows it for function types in a smaller theory.

The rule-by-rule comparison, with Agda files for suspension, pushout and `Id`, is `y2026/m12/d27/feijoa_foundations/theory/feijoa-and-spaces.md` in d2b4/danblick at commit `dc43c2357` on its `main`. It read Feijoa at `39bb2da`.

## Reference blueprint: `HEq`-coherent presheaf families (PoC 1)

For reference (Route 2 in our `M3.7` evaluation, retained as a design option if `F4` HITs ever motivate a direct `Type`-valued presheaf model), [PoC 1](../experiments/poc1-presheaf-model.md) (`Feijoa/Experiments/PresheafModel.lean`, retired; replay at `50a425c`; `3.53 s`, `[propext, Quot.sound]`) established the `HEq`-coherent Cartesian presheaf family pattern below:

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

## `M3.7` Route Evaluation Outcome & Axiom Accounting

- **Selected & verified architecture (`M3.7`, 2026-11-23):** **Route 1 (Mathlib-free Kripke open-dimension cubical PER)** succeeded completely across full `F3` (`U l`, `El`, `lift`, `Glue`, `glue`, `unglue`, `com_glue` §2.11, `com_u` §2.12, `fhcom`, `split`, `abort`, `PathP`, `Π`/`Σ` βη), retiring the temporary `f3 : Bool` / `SigWfF2` staging and `CubicalPer.lean`.
  - Neither Route 2 (`HEq` presheaf rewrite) nor Route 3 (optional Mathlib `FeijoaModel` package, ADR-12) was needed—the entire `Feijoa/Model/` stack stays 100% Mathlib-free on Lean `Init` alone.
- **Axiom accounting (audited in `Feijoa/Audit.lean` & `scripts/gates/axioms.py`):**
  - **All 23 audited `Feijoa.Model.*` theorems** in `Feijoa/Audit.lean` depend **strictly on `[propext, Quot.sound]`** — zero `Classical.choice`, zero `sorryAx`, zero native-evaluation axioms.
  - Constructive `Prop`-based `ElPer`, `SplitTyPer`, and `SplitElPer` eliminated every potential `Classical.choice` dependency inside `Universe/*` and `Kan/*`, keeping `CLASSICAL_BOUNDARY_ALLOWLIST` strictly restricted to the UTF-8 `String` boundary wrappers listed in `scripts/gates/axioms.py` (none of them in `Feijoa/Model/`).
  - Layer isolation remains mechanically enforced by Gate `[5/7]`: `Feijoa.Model` imports only `{Syntax, Rules, Model}` and is never imported by `Kernel`, `Frontend`, `Extract`, or `CLI`.
- **Completed `F4` extensions (`M4.0`, `M4.1`, `M4.3`, all verified 2026-11-23):**
  - **`M4.0` modularization:** Split `Kan.lean` into `Kan/{Base,PiSigmaPath,Glue,Universe,Equations}.lean` and `Interp.lean` into `Interp/{Base,Core,F3,Main}.lean` (keeping `Kan.lean` and `Interp.lean` as thin re-export barrels; `15` files / `22,275` LOC total across `Feijoa/Model/`).
  - **`List A` (`M4.1`):** Added length-stratified `ListPerN S RA n` + `ListPer S RA` supporting varying element types `RA` in `com_list_{nil,cons}`, proving ground `adequacy_list`, `adequacy_list_eq`, and `list_nil_cons_disjoint` strictly within `[propext, Quot.sound]`.
  - **Circle `S¹` (`M4.3`, `M4.7a`):** Added inductive cubical `S1Rel`/`S1Exp`/`S1Per` + `kanTy_s1` validating `base`, `loop r`, `fhcom .s1`, and `s1Rec_{base,loop,fhcom}`. Proved both judgmental non-triviality **`Feijoa.Model.circle_loop_ne_refl`** (`¬ TmEq S [] .nil (.plam (.loop (.var 0))) (.plam .base) (.pathP .s1 .base .base)`) AND higher-path separation / failure of UIP **`Feijoa.Model.circle_loop_refl_path_empty`** (`∀ p, ¬ HasType S [] .nil p (.pathP (.pathP .s1 .base .base) (.plam (.loop (.var 0))) (.plam .base))`) constructively via cube-natural 0-cochains `S1Eval`/`S1Rel_cochain_nat` (zero `Classical.choice`, strictly `[propext, Quot.sound]`).
- **Completed `F5` parameterized HIT, `F5b` universe-polymorphism & `F5c` Swan `Id` extensions (`M6.1`, `M6.3`, `M6.7`, `M6.10`, `M6.12`, verified 2026-11-24):**
  - **Suspension `Susp A` (`Kan/Susp.lean`, `Interp/Core.lean`, `HitSoundness.lean`):** Added `SuspRel`/`SuspPer` + `kanTy_susp` + `coeSusp` and proved **`susp_empty_north_ne_south`**, **`susp_s1_surf_ne_refl`**, and constructive **`π₂(S²) ≠ 0` (`susp_s1_surf_refl_path_empty`)** via ordered 2-cocycles and the 6-tetrahedron Kuhn triangulation of `I³` (`[propext, Quot.sound]`).
  - **Propositional Truncation `Trunc A` (`Kan/Trunc.lean`, `Interp/Trunc.lean`, `HitSoundness.lean`):** Added `TruncRel`/`TruncPer` + `kanTy_trunc` + `coeTrunc` and proved **`trunc_empty_empty`** and **`trunc_no_choice_bool`** (non-splitting of `Trunc Bool → Bool`) strictly within `[propext, Quot.sound]`.
  - **Declaration-level universe polymorphism (`F5b`, `M6.7`):** Keeps `Model/{Step,Universe/*,Kan/*}` completely free of level-environment threading by interpreting open-level derivations via binary ground evaluation (`eval0 ρ` / `eval0_lmap_list_ext`) inside `Model/Interp/` (`SigOk` validates every ground instantiation `ls` of every polymorphic declaration `decl.levelParams`). Generalized **`universe_level_disjoint`** to open level expressions (`¬ Lvl.Eqv l₁ l₂ → ¬ TyEq S [] .nil (.u l₁) (.u l₂)`) via constructive `Lvl.exists_ne_of_not_eqv` (`[propext, Quot.sound]`).
  - **Swan's identity type `Id` (`F5c`, `M6.10`–`M6.12`, `Universe/{Per,SemTy,Props}.lean`, `Kan/Id.lean`, `Interp/Id.lean`, `HitSoundness.lean`):** Added mutual inductive `IdRel`/`IdExp` + `IdPer` (`kanTy_id`, `coeId_ok`, `idRec_ok`, validating strict judgmental `J` β via `com_face`) and proved **`Feijoa.Model.id_bool_disjoint`** (`¬ HasType S [] .nil e (.id .bool .true .false)`) and Martin-Löf **`Feijoa.Model.id_s1_not_uip`** (`¬ HasType S [] .nil q (.id (.id .s1 .base .base) (.idIn .cbot (.plam (.loop (.var 0)))) (.reflId .base))`) strictly within `[propext, Quot.sound]`. All **`23`** `Feijoa.Model.*` headline theorems are pinned in `Feijoa/Audit.lean`.
