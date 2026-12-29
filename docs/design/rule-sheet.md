# Object Theory Rule Sheet

This document specifies Feijoa's object type theory precisely enough that two independent implementations agree on every typing judgment and disputed conversion. Fragments **`F1`–`F6b`** are all implemented and verified in `Feijoa/Syntax/` and `Feijoa/Rules/Judgments.lean`.

It uses named presentation for readability (the Lean core encodes dual scopes with well-scoped `Fin d`, `Fin n` per [ADR-06](../decisions.md#adr-06-binder-representation-in-core-syntax), implemented with zero dependent casts in `Feijoa/Syntax/`) and leaves checking algorithms to [kernel.md](kernel.md). Where a rule follows or departs from [Angiuli, Brunerie, Coquand, Harper, Hou (Favonia), and Licata](../bibliography.md#angiuli-et-al-2021) (*Syntax and models of Cartesian cubical type theory*, MSCS 2021) or Loquat (commit `32d2e5f8`), the provenance table at the end records the exact link.

---

## 1. Fragment `F1`: Dependent Path Core

`F1` is the first full multi-declaration fragment. It has separate dimension and term scopes, global signatures, dependent functions and pairs with typed η, ground algebraic data types with dependent eliminators, and dependent paths `PathP` without cofibrations or Kan composition (`com`).

### 1.1 Scopes and syntax

A judgment operates in three contexts:
- **`S`**: an ordered global signature of declarations (`transparent`, `opaque`, `assumption`).
- **`Ψ`**: a dimension context of `d` dimension variables (`i₀, …, i_{d-1}`).
- **`Γ`**: a dependent telescope of `n` term variables (`x₀ : A₀, …, x_{n-1} : A_{n-1}`), where each `A_k` may mention dimensions in `Ψ` and earlier variables `x₀, …, x_{k-1}`.

Abstract syntax (written in named presentation for readability; core well-scoped `Fin d`, `Fin n` encoding validated in PoC 2):

```text
Dim:   r, s ::= 0 | 1 | i

Ty:    A, B, C ::=
         Empty | Unit | Bool | Nat | Sum A B
       | Pi (x : A) B
       | Sigma (x : A) B
       | PathP (i . A) a0 a1

Tm:    t, u, v ::=
         x                                       (local variable)
       | const c                                 (global declaration reference)
       | emptyRec (x . C) t                      (Empty eliminator)
       | tt                                      (Unit constructor)
       | true | false | boolRec (x . C) t u0 u1  (Bool constructors & eliminator)
       | zero | succ t | natRec (x . C) z (n r . s) t  (Nat constructors & eliminator)
       | k                                     (Nat literal, decimal, M10.0n)
       | inl t | inr t | sumRec (x . C) (y . u) (z . v) t  (Sum constructors & eliminator)
       | lam (x : A) t | app t u                 (Pi intro & elim)
       | pair t u | fst t | snd t                (Sigma intro & elims)
       | plam (i . t) | papp t r                 (PathP intro & elim)
       | ann t A                                 (explicit type annotation for synthesis)

Decl:  D ::=
         def c : A := t        (transparent)
       | opaque c : A := t     (opaque)
       | axiom c : A           (assumption)
```

Note on annotations: In the declarative rules, `lam` carries its domain annotation `A` (and checking positions for `pair`, `inl`, `inr`, `plam` are governed by the bidirectional checker in [kernel.md](kernel.md)); declarative typing rules always include well-formedness premises for bound types so renaming and substitution hold without prior injectivity (matching Loquat `C4`/`C5`).

### 1.2 Substitutions and reindexing

Two parallel substitutions act on types and terms:
- **Dimension substitution** `σ : Ψ' → Ψ` maps each dimension variable `i ∈ Ψ` to a dimension term `r ∈ Dim(Ψ')`. It includes weakening, exchange, endpoints (`0`, `1`), and **diagonals** (mapping two distinct variables to the same variable).
  - Lifting under a dimension binder: `↑_dim(σ)` maps the fresh dimension `0 ↦ i₀` and older `i ↦ shift_dim(σ(i))`.
  - Shifting a term context under a fresh dimension binder: `Γ↑_dim` applies `shift_dim` to every type in `Γ`.
  - Single dimension substitution: `A⟨r/i⟩` substitutes `r` for the innermost dimension `i` and leaves other dimensions unchanged.
- **Term substitution** `γ : (Ψ ∣ Γ') → Γ` maps each term variable `x ∈ Γ` to a term `t` in `(Ψ ∣ Γ')`.
  - Lifting under a term binder: `↑_tm(γ)` maps `0 ↦ x₀` and shifts older terms by `shift_tm`.
  - Lifting a term substitution under a dimension binder: `γ↑_dim` applies `shift_dim` to every term in `γ`.
  - Single term substitution: `A[u/x]` substitutes `u` for the innermost term variable `x`.

**Required substitution laws (proved in `Feijoa/Syntax/SubstLaws.lean`):**
1. Identity: `t⟨id_dim⟩ = t` and `t[id_tm] = t`.
2. Composition: `t⟨σ₁⟩⟨σ₂⟩ = t⟨σ₁ ∘ σ₂⟩` and `t[γ₁][γ₂] = t[γ₁ ∘ γ₂]`.
3. **Commutation of dimension and term substitution:**
   `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]`
   where `γ⟨σ⟩` applies `⟨σ⟩` pointwise to every term in `γ`. (In particular, `(t[u/x])⟨r/i⟩ = (t⟨r/i⟩)[u⟨r/i⟩/x]`.)

### 1.3 Judgment forms for `F1`

| Judgment | Meaning |
| --- | --- |
| `⊢ S sig` | Global signature `S` is well formed |
| `S ∣ Ψ ⊢ Γ ctx` | Local telescope `Γ` is well formed over signature `S` and dimensions `Ψ` |
| `S ∣ Ψ ∣ Γ ⊢ A type` | `A` is a well-formed type |
| `S ∣ Ψ ∣ Γ ⊢ t : A` | Term `t` has type `A` |
| `S ∣ Ψ ∣ Γ ⊢ A ≡ B` | Types `A` and `B` are judgmentally equal |
| `S ∣ Ψ ∣ Γ ⊢ t ≡ u : A` | Terms `t` and `u` are judgmentally equal at type `A` |

Every signature declaration is checked in the **empty dimension context and empty local context** (`Ψ = ·`, `Γ = ·`):
- `⊢ · sig`
- If `⊢ S sig`, `c ∉ dom(S)`, `S ∣ · ∣ · ⊢ A type`, and `S ∣ · ∣ · ⊢ t : A`, then `⊢ (S, def c : A := t) sig` and `⊢ (S, opaque c : A := t) sig`.
- If `⊢ S sig`, `c ∉ dom(S)`, and `S ∣ · ∣ · ⊢ A type`, then `⊢ (S, axiom c : A) sig`.

### 1.4 Structural, equivalence, and global rules

- **Contexts:** `S ∣ Ψ ⊢ · ctx` (when `⊢ S sig`); if `S ∣ Ψ ⊢ Γ ctx` and `S ∣ Ψ ∣ Γ ⊢ A type`, then `S ∣ Ψ ⊢ (Γ, x : A) ctx`.
- **Variables:** If `S ∣ Ψ ⊢ Γ ctx` and `(x : A) ∈ Γ` (properly weakened past later bindings), then `S ∣ Ψ ∣ Γ ⊢ x : A`.
- **Globals:** If `S ∣ Ψ ⊢ Γ ctx` and `c` has declared type `A` in `S`, then `S ∣ Ψ ∣ Γ ⊢ const c : A` (weakened to `Ψ, Γ`).
- **δ-unfolding (transparent only):** If `(def c : A := t) ∈ S` and `S ∣ Ψ ⊢ Γ ctx`, then `S ∣ Ψ ∣ Γ ⊢ const c ≡ t : A`. Opaque definitions (`opaque`) and assumptions (`axiom`) have **no** δ-unfolding rule in conversion.
- **Conversion:** If `S ∣ Ψ ∣ Γ ⊢ t : A` and `S ∣ Ψ ∣ Γ ⊢ A ≡ B`, then `S ∣ Ψ ∣ Γ ⊢ t : B` (and likewise for `t ≡ u : A` → `t ≡ u : B`).
- **Equivalence & congruence:** `A ≡ B` and `t ≡ u : A` are reflexive (on well-formed types/terms), symmetric, and transitive, with explicit congruence rules for every type and term constructor.

### 1.5 Ground data types (`Empty`, `Unit`, `Bool`, `Nat`, `Sum`)

All five ground types are well formed in any valid `S ∣ Ψ ⊢ Γ ctx`. Their eliminators take a dependent motive `C` over the eliminated type:

- **`Empty`:**
  - `emptyRec (x . C) t : C[t/x]` given `S ∣ Ψ ∣ Γ, x : Empty ⊢ C type` and `t : Empty`. (No β-rule.)
- **`Unit`:**
  - `tt : Unit`.
  - **Typed η:** If `t : Unit` and `u : Unit`, then `t ≡ u : Unit` (equivalently `t ≡ tt : Unit`). No separate eliminator is needed beyond `Unit`-η (if a surface eliminator is provided, it reduces directly).
- **`Bool`:**
  - `true : Bool`, `false : Bool`.
  - `boolRec (x . C) t u0 u1 : C[t/x]` given `Γ, x : Bool ⊢ C type`, `t : Bool`, `u0 : C[true/x]`, `u1 : C[false/x]`.
  - **β-rules:** `boolRec C true u0 u1 ≡ u0 : C[true/x]` and `boolRec C false u0 u1 ≡ u1 : C[false/x]`. (No η-rule for `Bool`.)
- **`Nat`:**
  - `zero : Nat`; if `t : Nat` then `succ t : Nat`.
  - `natRec (x . C) z (n r . s) t : C[t/x]` given `Γ, x : Nat ⊢ C type`, `z : C[zero/x]`, `Γ, n : Nat, r : C[n/x] ⊢ s : C[succ n/x]`, and `t : Nat`.
  - **β-rules:**
    - `natRec C z s zero ≡ z : C[zero/x]`
    - `natRec C z s (succ t) ≡ s[t/n, natRec C z s t / r] : C[succ t/x]`.
  - **Literals (`M10.0n`, [numerals.md](numerals.md)):** a decimal literal `k` (core `natLit k`) has `k : Nat` in any valid context, with
    - `0 ≡ zero : Nat`
    - `k+1 ≡ succ k : Nat` (where `k+1` and `k` are literals).

    A literal is one node whatever its value. By induction on `k`, `k ≡ succ^k zero`; with `natRec`'s congruence and β-rules, `natRec` on a literal reduces one `succ` at a time.
- **`Sum A B`:**
  - Well formed when `A type` and `B type`.
  - `inl t : Sum A B` when `A type`, `B type`, `t : A`; `inr u : Sum A B` when `A type`, `B type`, `u : B`.
  - `sumRec (x . C) (y . u) (z . v) t : C[t/x]` given `Γ, x : Sum A B ⊢ C type`, `Γ, y : A ⊢ u : C[inl y/x]`, `Γ, z : B ⊢ v : C[inr z/x]`, and `t : Sum A B`.
  - **β-rules:** `sumRec C u v (inl a) ≡ u[a/y] : C[inl a/x]` and `sumRec C u v (inr b) ≡ v[b/z] : C[inr b/x]`.

### 1.6 Dependent functions (`Π`) and dependent pairs (`Σ`)

- **`Pi (x : A) B`:**
  - Formation: `Γ ⊢ A type` and `Γ, x : A ⊢ B type` ⇒ `Γ ⊢ Pi (x : A) B type`.
  - Intro: `Γ ⊢ A type` and `Γ, x : A ⊢ t : B` ⇒ `Γ ⊢ lam (x : A) t : Pi (x : A) B`.
  - Elim: `Γ ⊢ f : Pi (x : A) B` and `Γ ⊢ u : A` ⇒ `Γ ⊢ app f u : B[u/x]`.
  - **β-rule:** `app (lam (x : A) t) u ≡ t[u/x] : B[u/x]` (with typing premises).
  - **Typed η-rule:** If `f : Pi (x : A) B`, `g : Pi (x : A) B`, and `Γ, x : A ⊢ app f x ≡ app g x : B`, then `Γ ⊢ f ≡ g : Pi (x : A) B`.
- **`Sigma (x : A) B`:**
  - Formation: `Γ ⊢ A type` and `Γ, x : A ⊢ B type` ⇒ `Γ ⊢ Sigma (x : A) B type`.
  - Intro: `Γ, x : A ⊢ B type`, `Γ ⊢ t : A`, `Γ ⊢ u : B[t/x]` ⇒ `Γ ⊢ pair t u : Sigma (x : A) B`.
  - Elims: `Γ ⊢ p : Sigma (x : A) B` ⇒ `fst p : A` and `snd p : B[fst p/x]`.
  - **β-rules:** `fst (pair t u) ≡ t : A` and `snd (pair t u) ≡ u : B[t/x]` (with typing premises).
  - **Typed η-rule:** If `p, q : Sigma (x : A) B`, `fst p ≡ fst q : A`, and `snd p ≡ snd q : B[fst p/x]`, then `p ≡ q : Sigma (x : A) B`.

### 1.7 Dependent path types (`PathP`)

- **Formation:**
  If `S ∣ (Ψ, i) ∣ Γ↑_dim ⊢ A type`, `S ∣ Ψ ∣ Γ ⊢ a₀ : A⟨0/i⟩`, and `S ∣ Ψ ∣ Γ ⊢ a₁ : A⟨1/i⟩`, then
  `S ∣ Ψ ∣ Γ ⊢ PathP (i . A) a₀ a₁ type`.
- **Introduction (`plam`):**
  If `S ∣ (Ψ, i) ∣ Γ↑_dim ⊢ t : A`, `S ∣ Ψ ∣ Γ ⊢ t⟨0/i⟩ ≡ a₀ : A⟨0/i⟩`, and `S ∣ Ψ ∣ Γ ⊢ t⟨1/i⟩ ≡ a₁ : A⟨1/i⟩`, then
  `S ∣ Ψ ∣ Γ ⊢ plam (i . t) : PathP (i . A) a₀ a₁`.
- **Elimination (`papp`):**
  If `S ∣ Ψ ∣ Γ ⊢ p : PathP (i . A) a₀ a₁` and `r ∈ Dim(Ψ)`, then
  `S ∣ Ψ ∣ Γ ⊢ papp p r : A⟨r/i⟩`.
- **Computation (β):**
  If `plam (i . t) : PathP (i . A) a₀ a₁` and `r ∈ Dim(Ψ)`, then
  `S ∣ Ψ ∣ Γ ⊢ papp (plam (i . t)) r ≡ t⟨r/i⟩ : A⟨r/i⟩`.
- **Endpoint equations (boundary reduction):**
  If `S ∣ Ψ ∣ Γ ⊢ p : PathP (i . A) a₀ a₁`, then:
  - `S ∣ Ψ ∣ Γ ⊢ papp p 0 ≡ a₀ : A⟨0/i⟩`
  - `S ∣ Ψ ∣ Γ ⊢ papp p 1 ≡ a₁ : A⟨1/i⟩`
- **Typed η-rule:**
  If `p, q : PathP (i . A) a₀ a₁` and `S ∣ (Ψ, i) ∣ Γ↑_dim ⊢ papp p i ≡ papp q i : A`, then
  `S ∣ Ψ ∣ Γ ⊢ p ≡ q : PathP (i . A) a₀ a₁`.
- **Congruence under dimension equality (strengthened in `F2`):**
  In `F1`, `papp p r ≡ papp p' r` when `p ≡ p'`. In `F2`, this generalizes to `r = r'` entailed by the face context `Φ`.

**What `F1` cannot yet prove (by design):** Without `com`, `F1` proves reflexivity (`⟨i⟩ a`), function extensionality (`funext` via swapping λ and path abstraction), and congruence (`ap`), but **cannot** define `transport`, path symmetry (`sym`), or path transitivity (`trans`). Those unlock immediately in `F2`.

---

## 2. Fragment `F2`: Cartesian Cofibrations, Systems, and Kan Composition

`F2` adds a face context `Φ` (a list of cofibrations over `Ψ`) to every typing and equality judgment: `S ∣ Ψ ∣ Φ ∣ Γ ⊢ J`. Going under a dimension binder shifts both `Φ` and `Γ` by one dimension.

### 2.1 Cofibrations and entailment (`Ψ ∣ Φ ⊢ φ`)

Following [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) (§2.4, §2.16) and Loquat `C1a-Conj` ([ADR-08](../decisions.md#adr-08-include-cofibration-conjunction--from-f2)):

```text
Cof:   φ, ψ ::= r = s | φ ∨ ψ | φ ∧ ψ | ∀ (i . φ)
       ⊥ := (0 = 1)     ⊤ := (0 = 0)
```

Entailment rules:
- Hypothesis, reflexivity, symmetry, transitivity of `r = s`, and transport across `r = s`.
- Disjunction introduction/elimination (`∨`), conjunction introduction/elimination (`∧`), ex falso from `0 = 1`.
- Universal quantifier (`∀ i . φ`): introduction (under fresh `i`), elimination at any `r ∈ Dim(Ψ)`, and **freshness** (`∀ i . (i = r) ⊢ ⊥` when `i ∉ FV(r)`, matching Loquat `C1a` so entailment is complete for the cube model and rejects `i = 0 ∨ i = 1`).
- Cofibration equality (`φ ≡_cof ψ`) is mutual entailment (`Φ ⊢ φ ↔ ψ`).

### 2.2 Partial systems and `abort`

- `abort : A` when `Ψ ∣ Φ ⊢ ⊥` and `A type`.
- `split φ t ψ u : A` when `Ψ ∣ Φ ⊢ φ ∨ ψ`, `A type`, `Φ, φ ⊢ t : A`, `Φ, ψ ⊢ u : A`, and overlap agreement `Φ, φ, ψ ⊢ t ≡ u : A`.
- Face equations: under `Φ ⊢ φ`, `split φ t ψ u ≡ t : A`; under `Φ ⊢ ψ`, `split φ t ψ u ≡ u : A`.
- Type-level face rules (following Loquat `C1b`–`C5`, omitting type-level `split`/`abort`):
  - `TE_absurd`: under `Φ ⊢ ⊥`, any two well-formed types `A, B` are equal.
  - `TE_split`: under `Φ ⊢ φ ∨ ψ`, if `Φ, φ ⊢ A ≡ B` and `Φ, ψ ⊢ A ≡ B`, then `Φ ⊢ A ≡ B`.

### 2.3 Dependent Kan composition (`com`)

- **Typing:**
  `com (i . A) r r' φ (i . t) b : A⟨r'/i⟩` given:
  - `Ψ, i ∣ Φ↑ ∣ Γ↑ ⊢ A type`
  - `Ψ, i ∣ Φ↑, φ↑ ∣ Γ↑ ⊢ t : A` (note: `φ` lives in `Ψ`, **not** mentioning `i`)
  - `Ψ ∣ Φ ∣ Γ ⊢ b : A⟨r/i⟩`
  - Boundary compatibility: `Ψ ∣ Φ, φ ⊢ t⟨r/i⟩ ≡ b : A⟨r/i⟩`.
- **Derived operations:**
  - Coercion: `coe (i . A) r r' b := com (i . A) r r' ⊥ (i . abort) b`
  - Homogeneous composition: `hcom A r r' φ (i . t) b := com (_. A) r r' φ (i . t) b`
- **Structural equations:**
  - **Endpoint-reflexivity (`com_refl`, equal endpoints):** If `Φ ⊢ r = r'`, then `com (i . A) r r' φ (i . t) b ≡ b : A⟨r'/i⟩`. *(Terminology note: [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §§1.2–1.3 distinguish this `r = r'` diagonal/endpoint-reflexivity law from **regularity**, which concerns a constant type family and constant tube in the composition direction; Feijoa's `com_refl` requires `Φ ⊢ r = r'` and does not assume general constant-family regularity.)*
  - **Tube face:** If `Φ ⊢ φ`, then `com (i . A) r r' φ (i . t) b ≡ t⟨r'/i⟩ : A⟨r'/i⟩`.
- **Type-directed computation of `com`:**
  - **`Unit`:** `com (_. Unit) r r' φ t b ≡ tt : Unit` (follows from `Unit`-η).
  - **`Pi (x : A) B`:** Computes pointwise to `lam x . com (i . B[coe^{-1} x / x]) ...` following [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) (MSCS 2021, §2).
  - **`Sigma (x : A) B`:** First projection composes in `A`; second projection composes in `B` over the filler path of the first projection ([Angiuli et al.](../bibliography.md#angiuli-et-al-2021), MSCS 2021, §2).
  - **`PathP (j . A) a₀ a₁` (where `A`, `a₀`, `a₁` vary with the composition dimension `i`):** Computes to `plam (j . com (i . A) r r' (φ ∨ j=0 ∨ j=1) [φ ↦ i. papp t j | j=0 ↦ i. a₀ | j=1 ↦ i. a₁] (papp b j))` ([Angiuli et al.](../bibliography.md#angiuli-et-al-2021), MSCS 2021, §2; Loquat `CartesianPaths/Typing.v:50`).
  - **`Empty`:** Remains formal (no closed values exist).
  - **`Bool`, `Nat`, `Sum` and formal `fhcom` (ADR-09):** Follow Loquat `C1b`/`C5` (the second option of [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2.13, after [Cohen et al.](../bibliography.md#cohen-et-al-2018), with no equality reflection):
    - `com` at a discrete head (`Bool`, `Nat`, `Sum`) reduces to `fhcom A r r' φ t b` (for `Bool`/`Nat` constant types) or reduces on matching constructors (`true`/`true`, `false`/`false`, `zero`/`zero`, `succ`/`succ`, `inl`/`inl`, `inr`/`inr`) when both base and tube match on that constructor (including when the tube face is inconsistent `Φ↑, φ↑ ⊢ ⊥` via `TmEq.absurd`, covering `coe` with `abort` tubes); otherwise it remains a formal `fhcom` value.
    - `fhcom A r r' φ t b` (valid when `A` has discrete head `Bool`, `Nat`, or `Sum`) satisfies endpoint-reflexivity (`Φ ⊢ r = r' ⇒ fhcom ... ≡ b`), tube face (`Φ ⊢ φ ⇒ fhcom ... ≡ t⟨r'/i⟩`), and constructor-matching reduction (`fhcom_true`, `fhcom_false`, `fhcom_zero`, `fhcom_succ`, `fhcom_inl`, `fhcom_inr`). *(Note: open discrete eliminator push-through rules `*_fhcom` were removed in `M3.7` to avoid Swan's regularity collision with `com_refl`/`fhcom_refl` on non-constant motives while preserving all constructor-matching reductions.)*

With `F2`, the standard library ([`examples/Path.fj`](../../examples/Path.fj) and [`examples/NatPaths.fj`](../../examples/NatPaths.fj)) derives `coe`, `transport`, `sym`, `trans`, `cong`, Cartesian connection `conn`, singleton contractibility `contr`, propositional `J` (`symSym`), and `add_comm` with zero axioms.

---

## 3. Fragment `F3`: Predicative Tarski Universes, `Glue`, and Univalence

`F3` adds predicative Tarski universes (`U l`, `El`, `lift`, level-indexed codes) and `Glue` types so univalence becomes a provable, computing theorem inside Feijoa with zero extra axioms.

### 3.1 Syntax additions (`Feijoa/Syntax/Term.lean`)

```text
Ty:    ...
       | U l                                     (universe at level l : Lvl; concrete Nat in F3, generalized in F5b §6)
       | El a                                    (decoding of code a : U l)
       | Glue φ T e B                            (partial type T glued onto B via e on φ)

Tm:    ...
       | cEmpty l | cUnit l | cBool l | cNat l   (base codes in U l; carrying l enables synthesis)
       | cU l j                                  (code of U j inside U l, requiring j < l)
       | cSum a b                                (sum code in U (max l1 l2))
       | cPi a (x . b)                           (dependent function code in U (max l1 l2))
       | cSigma a (x . b)                        (dependent pair code in U (max l1 l2))
       | cPathP (i . a) a0 a1                    (dependent path code in U l)
       | cGlue φ t e b                           (Glue code in U l)
       | lift a                                  (cumulative lift U l → U (succ l))
       | glueTm φ T e B t a                      (Glue introduction, annotated with T, e, B for stability)
       | unglue φ e B g                          (Glue elimination, annotated with φ, e, B for stability)
```

Dimension substitution `dsubst`, term renaming `tren`, and term substitution `tsubst` act structurally on every subterm (binding `x` in `cPi`/`cSigma` and `i` in `cPathP`; never introducing dependent casts under well-scoped `Fin d`, `Fin n`).

### 3.2 Predicative Tarski universes, decoding, and lifts (ADR-10)

- **Formation & decoding:**
  - `S ∣ Ψ ∣ Φ ∣ Γ ⊢ U l type` for any `l : Lvl` when `Γ ctx`.
  - If `S ∣ Ψ ∣ Φ ∣ Γ ⊢ a : U l`, then `S ∣ Ψ ∣ Φ ∣ Γ ⊢ El a type` (with congruence `a ≡ a' : U l ⇒ El a ≡ El a'`).
- **Predicative code typing (no `U l : U l`):**
  - `cEmpty l`, `cUnit l`, `cBool l`, `cNat l : U l` when `Γ ctx`.
  - `cU l j : U l` when `Γ ctx` and **`Lvl.Lt j l`** (strictly predicative; `cU l l` is ill-typed).
  - `cSum a b : U (max l₁ l₂)` when `a : U l₁` and `b : U l₂` (homogeneous `U l` when `l₁ = l₂`, generalized in `F5b` §6.2).
  - `cPi a (x . b) : U (max l₁ l₂)` and `cSigma a (x . b) : U (max l₁ l₂)` when `a : U l₁` and `Γ, x : El a ⊢ b : U l₂`.
  - `cPathP (i . a) a₀ a₁ : U l` when `Ψ, i ∣ Φ↑ ∣ Γ↑ ⊢ a : U l`, `a₀ : El (a⟨0/i⟩)`, `a₁ : El (a⟨1/i⟩)`.
  - `lift a : U (succ l)` when `a : U l`.
- **Judgmental decoding equations (`TyEq`):**
  - `El (cEmpty l) ≡ Empty`, `El (cUnit l) ≡ Unit`, `El (cBool l) ≡ Bool`, `El (cNat l) ≡ Nat`
  - `El (cU l j) ≡ U j` (when `j < l`)
  - `El (cSum a b) ≡ Sum (El a) (El b)`
  - `El (cPi a (x . b)) ≡ Pi (x : El a) (El b)`
  - `El (cSigma a (x . b)) ≡ Sigma (x : El a) (El b)`
  - `El (cPathP (i . a) a₀ a₁) ≡ PathP (i . El a) a₀ a₁`
  - `El (cGlue φ t e b) ≡ Glue φ (El t) e (El b)`
  - `El (lift a) ≡ El a`
- **Lift commutation equations (`TmEq` at `U (l + 1)`):**
  - `lift (cEmpty l) ≡ cEmpty (l + 1)` (and likewise for `cUnit`, `cBool`, `cNat`)
  - `lift (cU l j) ≡ cU (l + 1) j` (when `j < l`)
  - `lift (cSum a b) ≡ cSum (lift a) (lift b)`
  - `lift (cPi a (x . b)) ≡ cPi (lift a) (x . lift b)` (and likewise for `cSigma`)
  - `lift (cPathP (i . a) a₀ a₁) ≡ cPathP (i . lift a) a₀ a₁`
  - `lift (cGlue φ t e b) ≡ cGlue φ (lift t) e (lift b)`
- **Structural type-former injectivity rules (`TyEq` in `Judgments.lean`):**
  - `sum_inj_l`, `sum_inj_r`: `Sum A₁ B₁ ≡ Sum A₂ B₂ ⇒ A₁ ≡ A₂` and `B₁ ≡ B₂`.
  - `pi_inj_dom`, `pi_inj_cod`: `Π (x : A₁) B₁ ≡ Π (x : A₂) B₂ ⇒ A₁ ≡ A₂`, and given `a : A₁`, `B₁[a] ≡ B₂[a]`.
  - `sigma_inj_dom`, `sigma_inj_cod`: `Σ (x : A₁) B₁ ≡ Σ (x : A₂) B₂ ⇒ A₁ ≡ A₂`, and given `a : A₁`, `B₁[a] ≡ B₂[a]`.
  - `pathP_inj_ty`: `PathP A₁ a₀ a₁ ≡ PathP A₂ b₀ b₁ ⇒ A₁⟨r/i⟩ ≡ A₂⟨r/i⟩` for any `r : Dim d`.
  - `u_pred_inj`, `u_succ_cong`: `U (l₁ + 1) ≡ U (l₂ + 1) ⇔ U l₁ ≡ U l₂`.
  - `list_inj` (`F4`): `List A₁ ≡ List A₂ ⇒ A₁ ≡ A₂`.
  - The rules for `Susp`, `Trunc`, `Id`, `Quot` and `Pushout` are in §5, §7 and §8, with each type former.
  *(Feijoa's own model satisfies these rules: `Feijoa/Model/Interp/Main.lean`, via `semTyAt_*_inj`. The works found state admissibility only for the function-type rules, and in a smaller theory: [Sterling and Angiuli 2021](../bibliography.md#sterling-and-angiuli-2021), Theorem 43, and [Sterling 2021](../bibliography.md#sterling-2021) §7.2.2. Models that read types as spaces need not satisfy them; see [What the model says about spaces](model.md#what-the-model-says-about-spaces).)*

### 3.3 Equivalences & `Glue` types (Angiuli et al. §2.11; Loquat `C2`–`C5`)

Define standard contractible-fiber equivalences purely in terms of `Σ`, `Π`, and `PathP`:
- `hfiber A B f b := Sigma (x : A) * PathP (_. B) (f x) b`
- `isContr C := Sigma (c : C) * Pi (x : C) -> PathP (_. C) c x`
- `Equiv A B := Sigma (f : Pi (_ : A) -> B) * Pi (b : B) -> isContr (hfiber A B f b)`
- `idEquiv A : Equiv A A` (with forward map `fun x => x` and fiber contraction built from Cartesian `conn` in `F2`).

**`Glue` rules:**
- **Formation:** `Glue φ T e B type` when `Φ, φ ⊢ T type`, `Φ ⊢ B type`, and `Φ, φ ⊢ e : Equiv T B`.
- **Code formation:** `cGlue φ t e b : U l` when `Φ, φ ⊢ t : U l`, `Φ ⊢ b : U l`, and `Φ, φ ⊢ e : Equiv (El t) (El b)`.
- **Strict face equations:**
  - Under `Φ ⊢ φ`: `Glue φ T e B ≡ T` and `cGlue φ t e b ≡ t : U l`.
- **Introduction (`glueTm`, annotated with `T, e, B` in core syntax; the explicit `.fj` syntax omits redundant type annotations where synthesized or checked):**
  - `glueTm φ T e B t a : Glue φ T e B` when `Φ, φ ⊢ T type`, `Φ ⊢ B type`, `Φ, φ ⊢ e : Equiv T B`, `Φ, φ ⊢ t : T`, `Φ ⊢ a : B`, and boundary agreement `Φ, φ ⊢ app (fst e) t ≡ a : B`.
  - Under `Φ ⊢ φ`: `glueTm φ T e B t a ≡ t : Glue φ T e B` (which equals `T` by `glue_face`).
- **Elimination (`unglue`, carrying typed `φ, e, B` so stability needs no presupposition):**
  - `unglue φ e B g : B` when `Φ, φ ⊢ T type`, `Φ ⊢ B type`, `Φ, φ ⊢ e : Equiv T B`, and `g : Glue φ T e B`.
  - **Face equation:** Under `Φ ⊢ φ`: `unglue φ e B g ≡ app (fst e) g : B`.
  - **β-rule:** `unglue φ e B (glueTm φ T e B t a) ≡ a : B`.
  - **Typed η-rule:** `g₁ ≡ g₂ : Glue φ T e B` when `Φ, φ ⊢ g₁ ≡ g₂ : T` and `Φ ⊢ unglue φ e B g₁ ≡ unglue φ e B g₂ : B`.

### 3.4 Kan composition in `Glue` and `U l` (Angiuli et al. §§2.11–2.12)

- **`com` in `Glue` ([Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2.11; implemented in `Feijoa/Syntax/Subst.lean`):**
  Given `com (i . Glue α T f B) r r' c (i . t) b`, compose first along the base `B` via `unglue`, lift through the contractible fiber of `f⟨r'/i⟩` using `contrExtend` on the combined face `δ := c ∨ (∀ i . α) ∨ r = r'`, and assemble the result with `wglue` (`glue (α⟨r'/i⟩) ... (com B ...)`), matching `comGlueReduct` in `Feijoa/Syntax/Subst.lean`.
- **`com` in `U l` ([Angiuli et al.](../bibliography.md#angiuli-et-al-2021) §2.12; Loquat `LibCubical/ComU.v`):**
  Given `com (_. U l) r r' α (i . t) b`, reduce to `cGlue` over `α ∨ r = r'`:
  ```text
  com (_. U l) r r' α (i . t) b
    ≡ cGlue (α ∨ r = r')
        (split [α -> t⟨r'/i⟩ | r = r' -> b])
        (split [α      -> (fun x => coe (i. El t) r' r x,
                           coe (j. isEquiv (fun x => coe (i. El t) r' j x)) r' r (snd (idEquiv (El (t⟨r'/i⟩)))))
               | r = r' -> idEquiv (El b)])
        b
  ```
  - Under `Φ ⊢ r = r'`, `α ∨ r = r'` holds so `cGlue` reduces to `b` (matching `com_refl`), and on the overlap `α ∧ r = r'`, both `coe` calls reduce by `com_refl` directly to `idEquiv (El b)`.
  - Under `Φ ⊢ α`, `α ∨ r = r'` holds so `cGlue` reduces directly to `t⟨r'/i⟩` (matching `com_face`).

### 3.5 Computational univalence in the library (`examples/Univalence.fj`)

`ua` requires **zero extra core constructors or axioms**—it is defined directly in `.fj` library code:
```text
ua a b e := <i> cGlue [i = 0 \/ i = 1 -> (split [i = 0 -> a | i = 1 -> b],
                                          split [i = 0 -> e | i = 1 -> idEquiv (El b)])] b
            : PathP (_. U l) a b
```
Transporting along `ua a b e` (`coe (i. El ((ua a b e) @ i)) 0 1 x`) computes via `com` in `Glue` to `fst e x` (up to path in general, and directly to `not x` on `Bool` after Stage 1 residualization).

---

## 4. Fragment `F4`: Built-in `List A` and Circle HIT `S¹`

`F4` completed Feijoa's v1 object theory by adding a built-in polymorphic recursive data type (`List A`, with unbounded native extraction) and the flagship higher inductive type (Circle `S¹`, supporting `helix : S1 → U 0` via `ua`, `winding`, judgmental winding theorems `winding_{refl,loop,invLoop,loop2,cancel}`, object-language `loop_ne_refl : (loopPath = reflBase) -> Empty`, meta-theoretic `circle_loop_ne_refl` + `circle_loop_refl_path_empty`, and the full loop-space equivalence `Ω¹(S¹) ≃ ℤ` in `examples/surface/LoopSpace.fj`). Parameterized HITs (`F5`), universe polymorphism (`F5b`), and Swan's `Id` (`F5c`) follow in §§5–7.

### 4.1 Built-in polymorphic `List A` (`M4.1`–`M4.2`)

- **Syntax:** `Ty.list (A : Ty d n)`, `Tm.nil`, `Tm.cons (h t : Tm d n)`, `Tm.listRec (C : Ty d (n + 1)) (z : Tm d n) (c : Tm d (n + 3)) (xs : Tm d n)`, and Tarski universe code `Tm.cList (a : Tm d n)`.
  - In the cons branch `c : Tm d (n + 3)` over `Γ`, de Bruijn variables bind `var 2 : A` (head `h`), `var 1 : List A` (tail `t`), and `var 0 : C[t]` (recursive result `rec`), with context extension `((Γ.snoc A).snoc (.list A.tshift)).snoc (C.tren TRen.listMotive)` and result type `C.tsubst TSub.listStep` (`0 ↦ cons (var 2) (var 1)`, `i + 1 ↦ var (i + 3)`).
- **Formation, introduction, elimination, β-rules:**
  - `TyWf.list`: `Γ ⊢ A type ⇒ Γ ⊢ List A type`.
  - `HasType.nil`: `Γ ⊢ A type ⇒ Γ ⊢ nil : List A` (checking-only introduction in `Check.lean`, matching `inl`/`inr`/`pair`).
  - `HasType.cons`: `Γ ⊢ h : A`, `Γ ⊢ t : List A ⇒ Γ ⊢ cons h t : List A`.
  - `HasType.listRec`: given `Γ, x : List A ⊢ C type`, `Γ ⊢ z : C[nil]`, `Γ, h : A, t : List A, rec : C[t] ⊢ c : C[cons h t]`, and `Γ ⊢ xs : List A`, conclude `Γ ⊢ listRec C z c xs : C[xs]`.
  - β-rules: `listRec C z c nil ≡ z : C[nil]` and `listRec C z c (cons h t) ≡ c[h, t, listRec C z c t] : C[cons h t]`.
- **Kan composition (`com` / `fhcom`) — discrete constructor-matching pattern (ADR-09):**
  - `List A` is a discrete type head (`isDiscreteHead = true`), so constant `com (_. List A) r r' φ t b` lowers to `fhcom (List A) r r' φ t b`.
  - Varying-element `com (i. List A) r r' φ t b` reduces on matching constructors: `com_list_nil` (`nil`/`nil` → `nil`) and `com_list_cons` (`cons u1 u2` / `cons a1 a2` → `cons (com A r r' φ u1 a1) (com (List A) r r' φ u2 a2)`), and similarly `fhcom_nil` / `fhcom_cons`. No open `listRec_fhcom` push-through rule (avoiding Swan's regularity collision).
- **Universe code:** `HasType.cList` (`a : U l ⇒ cList a : U l`), `TyEq.el_cList` (`El (cList a) ≡ List (El a)`), and `TmEq.lift_cList` (`lift (cList a) ≡ cList (lift a) : U (l + 1)`).

### 4.2 Circle higher inductive type `S¹` (`M4.3`–`M4.4`)

Following [Sterling & Angiuli](../bibliography.md#sterling-and-angiuli-2021) (LICS 2021, §2 / Fig. 2) and Loquat `CartesianCircle/Typing.v`:

- **Syntax:** `Ty.s1`, `Tm.base`, `Tm.loop (r : Dim d)`, `Tm.s1Rec (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (x : Tm d n)`, and Tarski code `Tm.cS1 (l : Lvl)`.
- **Formation, constructors, boundary equations:**
  - `TyWf.s1`: `Γ ⊢ S1 type`; `HasType.base : S1`; `HasType.loop r : S1`.
  - **Loop boundary equations:** `loop 0 ≡ base : S1` and `loop 1 ≡ base : S1` (plus `loop_cong` under `Φ ⊢ r = r'`).
- **Dependent eliminator `s1Rec`:**
  - Given `Γ, x : S1 ⊢ C type`, `Γ ⊢ b : C[base]`, `Φ↑ ∣ Γ↑ ⊢ l : C↑[loop i]` with boundary equations `l⟨0/i⟩ ≡ b : C[base]` and `l⟨1/i⟩ ≡ b : C[base]`, and `Γ ⊢ x : S1`, conclude `Γ ⊢ s1Rec C b l x : C[x]`.
  - **Computation rules:**
    - `s1Rec_base`: `s1Rec C b l base ≡ b : C[base]`.
    - `s1Rec_loop`: `s1Rec C b l (loop r) ≡ l⟨r/i⟩ : C[loop r]`.
    - `s1Rec_fhcom`: `s1Rec C b l (fhcom S1 r r' φ t a) ≡ s1RecFhcomReduct C b l r r' φ t a = com (j. C[fhcom S1 r j φ t a]) r r' φ (j. s1Rec C↑ b↑ l↑ t) (s1Rec C b l a)`.
      *(Unlike discrete types, `S1` has no `fhcom_base`/`fhcom_loop` constructor-matching rule, so `fhcom S1` is a free formal constructor and `s1Rec_fhcom` has zero regularity collision.)*
- **Kan composition & universe code:**
  - `com (_. S1) r r' φ t b ≡ fhcom S1 r r' φ t b` (`Ty.isDiscreteHead` in `Feijoa/Syntax/Term.lean` returns `true` for `.empty`, `.bool`, `.nat`, `.sum _ _`, `.list _`, and `.s1`, admitting `fhcom` with `fhcom_refl` and `fhcom_face` for all six; `S1` intentionally omits constructor-matching `fhcom` rules).
  - `HasType.cS1` (`cS1 l : U l`), `TyEq.el_cS1` (`El (cS1 l) ≡ S1`), and `TmEq.lift_cS1` (`lift (cS1 l) ≡ cS1 (succ l) : U (succ l)`).

---

## 5. Fragment `F5`: Parameterized Higher Inductive Types (`Susp A` and `Trunc A`)

`F5` extends Feijoa's Cartesian cubical core with two parameterized higher inductive types following [Cavallo & Harper](../bibliography.md#cavallo-and-harper-2019) (POPL 2019) and [Angiuli et al.](../bibliography.md#angiuli-et-al-2021) (MSCS 2021): **Suspension** `Susp A` (giving `S² := Susp S¹`, `Susp Empty ≃ Bool`, `Susp Bool ≃ S¹`, and constructive `π₂(S²) ≠ 0`) and **Propositional Truncation** `Trunc A` (`‖A‖`, giving `isProp (Trunc A)`, `Trunc Empty → Empty`, existential types, and semantic non-splitting `trunc_no_choice_bool`). Validated by [PoC 8](../experiments/poc8-higher-hits.md).

### 5.1 Design principle: dedicated `coeSusp` / `coeTrunc` and unconditional `com_susp` / `com_trunc`

Because `S¹` (`S1Rel`) does not satisfy constant-line regularity, a parameterized HIT `H A` cannot have both a constant-`A` `com_fhcom` rule and a general `com` decomposition into `fhcom` + coercion (`coe (_. Susp S¹) 0 1 (merid base i) = merid (coe S¹ 0 1 base) i ≠ merid base i`). Nor may a declarative rule carry a side condition `φ ≠ ⊥`, since `(i = j)⟨0/i, 1/j⟩ = ⊥` breaks dimension-substitution stability. Therefore:

- `fhcom (Susp A)` and `fhcom (Trunc A)` remain **canonical** values (`Ty.hasFhcom` returns `true` for `.susp _` and `.trunc _` — admitting `fhcom`, `fhcom_refl`, `fhcom_face`, and `fhcom_cong` — while `Ty.isDiscreteHead` stays `false` so constant-line `com_fhcom` never fires on parameterized HITs, with no constructor-matching `fhcom` rule and no `fhcom_to_com` reduction in `Model/Step.lean`).
- Coercion along a line of `Susp A` or `Trunc A` is written **`coeSusp A r r' b`** and **`coeTrunc A r r' b`**; in `Feijoa/Syntax/Term.lean` these are `@[match_pattern]` abbreviations over the single constructor `Tm.coeHit` (see §8).
- `com` on `Susp A` and `Trunc A` reduces **unconditionally** (no `φ ≠ ⊥` or constancy side conditions) to `fhcom` of `coeSusp` / `coeTrunc` — 100% `DSub`-stable, compatible with `com_refl` and `com_face`, and deterministic in `Step.lean`.

### 5.2 Suspension `Susp A` (`M6.1`–`M6.2`)

- **Syntax (`Feijoa/Syntax/Term.lean`, zero dependent casts):**
  - `Ty.susp (A : Ty d n)` (`hasFhcom (.susp _) = true`, `isDiscreteHead (.susp _) = false`)
  - `Tm.north : Tm d n`, `Tm.south : Tm d n`, `Tm.merid (a : Tm d n) (r : Dim d) : Tm d n` (checking-only introductions in `Check.lean`, matching `nil`/`inl`/`inr`)
  - `Tm.suspRec (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (x : Tm d n) : Tm d n` (synthesizes `Susp A` from `x`)
  - `Tm.coeSusp (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n` (synthesizes `Susp (A⟨r'/i⟩)`)
  - `Tm.cSusp (a : Tm d n) : Tm d n` (Tarski universe code in `U l`)
  - Auxiliary substitution `TSub.suspMerid : TSub (d + 1) (n + 1) (n + 1)` mapping `0 ↦ merid (var 0) (var 0)` and `j + 1 ↦ var (j + 1)`.
- **Formation, constructors, boundary equations, and injectivity:**
  - `TyWf.susp`: `Γ ⊢ A type ⇒ Γ ⊢ Susp A type`.
  - `TyEq.susp`: `A₁ ≡ A₂ ⇒ Susp A₁ ≡ Susp A₂`; `TyEq.susp_inj`: `Susp A₁ ≡ Susp A₂ ⇒ A₁ ≡ A₂`.
  - `HasType.north`, `HasType.south`: `Γ ⊢ A type ⇒ Γ ⊢ north, south : Susp A`.
  - `HasType.merid`: `Γ ⊢ a : A ⇒ Γ ⊢ merid a r : Susp A`.
  - **Meridian endpoints:** `merid a 0 ≡ north : Susp A`, `merid a 1 ≡ south : Susp A`, and `merid_cong` under `a₁ ≡ a₂ : A` and `Φ ⊢ r₁ = r₂`.
- **Dependent eliminator `suspRec`:**
  - Given `Γ ⊢ A type`, `Γ, x : Susp A ⊢ C type`, `Γ ⊢ n : C[north]`, `Γ ⊢ s : C[south]`, `Φ↑ ∣ Γ↑, a : A↑ ⊢ m : C↑[TSub.suspMerid]` with boundary equations `Φ ∣ Γ, a : A ⊢ m⟨0/i⟩ ≡ n↑ : C[north]↑` and `Φ ∣ Γ, a : A ⊢ m⟨1/i⟩ ≡ s↑ : C[south]↑`, and `Γ ⊢ x : Susp A`, conclude `Γ ⊢ suspRec C n s m x : C[x]`.
  - **Computation rules:**
    - `suspRec_north`: `suspRec C n s m north ≡ n : C[north]`
    - `suspRec_south`: `suspRec C n s m south ≡ s : C[south]`
    - `suspRec_merid`: `suspRec C n s m (merid a r) ≡ (m⟨r/i⟩)[a] : C[merid a r]`
    - `suspRec_fhcom`: `suspRec C n s m (fhcom (Susp A) r r' φ t b) ≡ suspRecFhcomReduct A C n s m r r' φ t b = com (j. C↑[fhcomFill (Susp A) r φ t b]) r r' φ (j. suspRec C↑ n↑ s↑ (m[wk1]) t) (suspRec C n s m b)`
- **Coercion `coeSusp` and unconditional `com_susp`:**
  - `HasType.coeSusp`: given `Φ↑ ∣ Γ↑ ⊢ A type` and `Φ ∣ Γ ⊢ b : Susp A⟨r/i⟩`, conclude `Φ ∣ Γ ⊢ coeSusp A r r' b : Susp A⟨r'/i⟩`.
  - `coeSusp_refl`: `Φ ⊢ r = r' ⇒ coeSusp A r r' b ≡ b : Susp A⟨r'/i⟩`.
  - `coeSusp_north`: `coeSusp A r r' north ≡ north : Susp A⟨r'/i⟩`.
  - `coeSusp_south`: `coeSusp A r r' south ≡ south : Susp A⟨r'/i⟩`.
  - `coeSusp_merid`: `coeSusp A r r' (merid a s) ≡ merid (coe A r r' a) s : Susp A⟨r'/i⟩`.
  - `coeSusp_fhcom`: `coeSusp A r r' (fhcom (Susp A⟨r/i⟩) s s' ψ v c) ≡ fhcom (Susp A⟨r'/i⟩) s s' ψ (j. coeSusp (A[wk1]) r↑ r'↑ v) (coeSusp A r r' c)`.
  - **`com_susp` (unconditional):** `com (i. Susp A) r r' φ (i. u) b ≡ fhcom (Susp A⟨r'/i⟩) r r' φ (j. coeSusp (A[wk1]) j r'↑ u) (coeSusp A r r' b)`.
- **Universe code:** `HasType.cSusp` (`a : U l ⇒ cSusp a : U l`), `TyEq.el_cSusp` (`El (cSusp a) ≡ Susp (El a)`), and `TmEq.lift_cSusp` (`lift (cSusp a) ≡ cSusp (lift a) : U (l + 1)`).

### 5.3 Propositional Truncation `Trunc A` (`M6.3`–`M6.4`)

- **Syntax (`Feijoa/Syntax/Term.lean`, zero dependent casts, zero `tsubst4`):**
  - `Ty.trunc (A : Ty d n)` (`hasFhcom (.trunc _) = true`, `isDiscreteHead (.trunc _) = false`)
  - `Tm.inTrunc (a : Tm d n) : Tm d n`, `Tm.squash (x y : Tm d n) (r : Dim d) : Tm d n` (checking-only introductions in `Check.lean`)
  - `Tm.truncRec (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (x : Tm d n) : Tm d n` (synthesizes `Trunc A` from `x`)
  - `Tm.coeTrunc (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n` (synthesizes `Trunc (A⟨r'/i⟩)`)
  - `Tm.cTrunc (a : Tm d n) : Tm d n` (Tarski universe code in `U l`)
  - Auxiliary substitutions `TSub.inTruncSub : TSub d (n + 1) (n + 1)` (`0 ↦ inTrunc (var 0)`, `j + 1 ↦ var (j + 1)`) and `TSub.truncSquash : TSub (d + 1) (n + 4) (n + 1)` (`0 ↦ squash (var 3) (var 2) (var 0)`, `j + 1 ↦ var (j + 4)`).
  - Derived squash-witness type `truncSqTy A C := Π (x : Trunc A) → Π (y : Trunc A) → Π (u : C[x]) → Π (v : C[y]) → PathP (i. C[squash x y i]) u v`.
- **Formation, constructors, boundary equations, and injectivity:**
  - `TyWf.trunc`: `Γ ⊢ A type ⇒ Γ ⊢ Trunc A type`.
  - `TyEq.trunc`: `A₁ ≡ A₂ ⇒ Trunc A₁ ≡ Trunc A₂`; `TyEq.trunc_inj`: `Trunc A₁ ≡ Trunc A₂ ⇒ A₁ ≡ A₂`.
  - `HasType.inTrunc`: `Γ ⊢ a : A ⇒ Γ ⊢ inTrunc a : Trunc A`.
  - `HasType.squash`: `Γ ⊢ x : Trunc A`, `Γ ⊢ y : Trunc A ⇒ Γ ⊢ squash x y r : Trunc A`.
  - **Squash endpoints:** `squash x y 0 ≡ x : Trunc A`, `squash x y 1 ≡ y : Trunc A`, and `squash_cong`.
- **Dependent eliminator `truncRec`:**
  - Given `Γ ⊢ A type`, `Γ, x : Trunc A ⊢ C type`, `Γ, a : A ⊢ f : C[TSub.inTruncSub]`, `Γ ⊢ sq : truncSqTy A C`, and `Γ ⊢ x : Trunc A`, conclude `Γ ⊢ truncRec C f sq x : C[x]`.
  - **Computation rules:**
    - `truncRec_inTrunc`: `truncRec C f sq (inTrunc a) ≡ f[a] : C[inTrunc a]`
    - `truncRec_squash`: `truncRec C f sq (squash x y r) ≡ (sq x y (truncRec C f sq x) (truncRec C f sq y)) @ r : C[squash x y r]`
    - `truncRec_fhcom`: `truncRec C f sq (fhcom (Trunc A) r r' φ t b) ≡ truncRecFhcomReduct A C f sq r r' φ t b = com (j. C↑[fhcomFill (Trunc A) r φ t b]) r r' φ (j. truncRec C↑ f↑ sq↑ t) (truncRec C f sq b)`
- **Coercion `coeTrunc` and unconditional `com_trunc`:**
  - `HasType.coeTrunc`: given `Φ↑ ∣ Γ↑ ⊢ A type` and `Φ ∣ Γ ⊢ b : Trunc A⟨r/i⟩`, conclude `Φ ∣ Γ ⊢ coeTrunc A r r' b : Trunc A⟨r'/i⟩`.
  - `coeTrunc_refl`: `Φ ⊢ r = r' ⇒ coeTrunc A r r' b ≡ b : Trunc A⟨r'/i⟩`.
  - `coeTrunc_inTrunc`: `coeTrunc A r r' (inTrunc a) ≡ inTrunc (coe A r r' a) : Trunc A⟨r'/i⟩`.
  - `coeTrunc_squash`: `coeTrunc A r r' (squash x y s) ≡ squash (coeTrunc A r r' x) (coeTrunc A r r' y) s : Trunc A⟨r'/i⟩`.
  - `coeTrunc_fhcom`: `coeTrunc A r r' (fhcom (Trunc A⟨r/i⟩) s s' ψ v c) ≡ fhcom (Trunc A⟨r'/i⟩) s s' ψ (j. coeTrunc (A[wk1]) r↑ r'↑ v) (coeTrunc A r r' c)`.
  - **`com_trunc` (unconditional):** `com (i. Trunc A) r r' φ (i. u) b ≡ fhcom (Trunc A⟨r'/i⟩) r r' φ (j. coeTrunc (A[wk1]) j r'↑ u) (coeTrunc A r r' b)`.
- **Universe code:** `HasType.cTrunc` (`a : U l ⇒ cTrunc a : U l`), `TyEq.el_cTrunc` (`El (cTrunc a) ≡ Trunc (El a)`), and `TmEq.lift_cTrunc` (`lift (cTrunc a) ≡ cTrunc (lift a) : U (l + 1)`).

---

## 6. Fragment `F5b`: Declaration-Level Universe Polymorphism (`M6.6`–`M6.9`)

`F5b` extends `F1`–`F5` with Lean/Agda-style **declaration-level universe polymorphism**, allowing one polymorphic definition (e.g., `refl.{u}`, `Equiv.{u, v}`, `haEquiv.{u, v}`, `ua.{u}`, `isProp.{u}`, `Singleton.{u}`) to be instantiated at arbitrary concrete or symbolic universe levels (`U 0`, `U 1`, `U (max u v)`, `U (succ u)`) without duplicating libraries per universe level. Validated by [PoC 9](../experiments/poc9-universe-poly.md).

### 6.1 Universe level expressions (`Feijoa/Syntax/Lvl.lean`)

- **Syntax:** `Lvl ::= zero | succ Lvl | lmax Lvl Lvl | lvar Nat` (`ofNat : Nat → Lvl` embeds concrete levels `0, 1, 2, …`). No expression former binds level variables, so `Ty d n` and `Tm d n` keep their 2-index scope signatures with **zero dependent casts**.
- **Semantic order & decidability:** For `ρ : Nat → Nat`, `Lvl.eval ρ` interprets `zero ↦ 0`, `succ l ↦ l + 1`, `lmax a b ↦ max a b`, `lvar i ↦ ρ i`.
  - `Lvl.Le a b := ∀ ρ, a.eval ρ ≤ b.eval ρ`, `Lvl.Eqv a b := ∀ ρ, a.eval ρ = b.eval ρ`, `Lvl.Lt a b := ∀ ρ, a.eval ρ < b.eval ρ`.
  - Decided soundly and completely by normal-form `Lvl.leDec`, `Lvl.eqDec`, and `Lvl.ltDec` (`[propext, Quot.sound]`), stable under simultaneous level substitution `Lvl.lmap` / `Lvl.subst`.

### 6.2 Core syntax & judgment extensions

- **Signatures & constants:**
  - `Decl := { levelParams : Nat := 0, ty : Ty 0 0, kind : DeclKind }`. `SigWf.{defDecl,opaqueDecl,axiomDecl}` require `decl.ty.lvlScoped decl.levelParams = true` (and `body.lvlScoped decl.levelParams = true` for `defDecl`/`opaqueDecl`).
  - `Tm.const (c : DeclId) (ls : List Lvl)` replaces `Tm.const c` (`ls = []` for monomorphic declarations).
  - `HasType.const`: `CtxWf S Φ Γ → S.lookup c = some decl → ls.length = decl.levelParams → HasType S Φ Γ (.const c ls) (decl.ty.lsubst ls).closedShift`.
  - `TmEq.const_delta`: unfolds transparent `defDecl` with `body.lsubst ls` at type `A.lsubst ls`.
  - `TmEq.const_cong`: `Lvl.ListEqv ls₁ ls₂ → TmEq S Φ Γ (.const c ls₁) (.const c ls₂) (decl.ty.lsubst ls₁).closedShift`.
- **Universe formation, level congruence & heterogeneous codes:**
  - `Ty.u (l : Lvl)`, `Tm.cEmpty (l : Lvl)`, `Tm.cUnit l`, `Tm.cBool l`, `Tm.cNat l`, `Tm.cS1 l`, `Tm.cU (l j : Lvl)` (requiring `Lvl.Lt j l`).
  - `TyEq.u_cong`: `Lvl.Eqv l₁ l₂ → CtxWf S Φ Γ → TyEq S Φ Γ (.u l₁) (.u l₂)` (plus `u_pred_inj`, `u_succ_cong`, and `u_lmax_cong` on `Lvl.succ`/`Lvl.lmax`).
  - `TmEq.c{Empty,Unit,Bool,Nat,S1}_cong` (`Lvl.Eqv l₁ l₂`) and `TmEq.cU_cong` (`Lvl.Lt j₁ l₁`, `Lvl.Eqv l₁ l₂`, `Lvl.Eqv j₁ j₂`).
  - **Heterogeneous compound codes:** `HasType.cSum`, `HasType.cPi`, and `HasType.cSigma` accept `a : U l₁` and `b : U l₂` and inhabit `U (.lmax l₁ l₂)` (backwards-compatible when `l₁ = l₂` via `TyEq.u_cong`; `lift_cSum`/`cPi`/`cSigma` commute via `Lvl.Eqv (.succ (.lmax l₁ l₂)) (.lmax (.succ l₁) (.succ l₂))`).
  - Existing 1-step `Tm.lift a : U (.succ l)` stays unchanged; arbitrary cross-level lifting `U u → U (max u v)` is definable in the object language as `Lift.{u, v} A := cSigma (_ : A) * cUnit v`.

---

## 7. Fragment `F5c`: Swan's Identity Type (`Id A a₀ a₁`) with Judgmental `J`

Validated by [PoC 10](../experiments/poc10-swan-id.md) (2026-11-24; updates [ADR-13](../decisions.md#adr-13-pathp-first-swans-id-promoted-to-f5c)). Adds Martin-Löf identity types with strict judgmental `J` β-reduction (`J C d (reflId a) ≡ d`, even on non-regular motives such as `S¹`, `Susp`, `Trunc`, and `U l`) by pairing a cubical path with a constancy cofibration and reusing `F2`'s cofibration `∧` (ADR-08) plus `F5`'s `fhcom` + dedicated-coercion architecture (`0` dependent casts, `0` terms inside `Cof`).

### 7.1 Core Syntax (`Feijoa/Syntax/Term.lean`)
- **Type former:** `Ty.id (A : Ty d n) (a0 a1 : Tm d n)` (`Id A a₀ a₁`), with `Ty.hasFhcom = true`, `Ty.isDiscreteHead = false`, and `Ty.isF2Skeleton = true`.
- **Terms (four term forms; `coeId` is an abbreviation over `Tm.coeHit`):**
  - `Tm.idIn (φ : Cof d) (p : Tm d n)` — checking introduction pairing constancy cofibration `φ` with path `p : PathP (_. A) a₀ a₁`; reflexivity is the abbreviation `Tm.reflId a := .idIn .ctop (.plam a.dshift)` (zero extra core constructor).
  - `Tm.idRec (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm e : Tm d n)` — synthesizing `J` eliminator with motive `C` in `(.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0)))` (reusing `Ty.tsubst2 := Ty.tsubst (TSub.pair2 y q)`).
  - `Tm.coeId (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (b : Tm d n)` — synthesizing line coercion across `i. Id A(i) a₀(i) a₁(i)`.
  - `Tm.cId (a a0 a1 : Tm d n)` — synthesizing universe code at `U l`.

### 7.2 Formation, Introduction, Elimination & Universe Rules
- **Formation (`TyWf.id`, `TyEq.id`, `TyEq.id_inj_ty`, `TmEq.id_inj_left`, `TmEq.id_inj_right`):**
  - `TyWf S Φ Γ A → HasType S Φ Γ a₀ A → HasType S Φ Γ a₁ A → TyWf S Φ Γ (.id A a₀ a₁)`.
  - Congruence `TyEq.id` and structural injectivity `TyEq.id_inj_ty`, `TmEq.id_inj_left`, `TmEq.id_inj_right`.
- **Introduction (`HasType.idIn`, `TmEq.idIn_cong`):**
  - `TyWf S Φ Γ A → HasType S Φ Γ a₀ A → HasType S Φ Γ a₁ A → HasType S Φ Γ p (.pathP A.dshift a₀ a₁) → TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a₀.dshift A.dshift → HasType S Φ Γ (.idIn φ p) (.id A a₀ a₁)`. *(The pointwise constancy premise `p↑ @ i ≡ a₀↑` under `(φ↑, Φ↑)` is equivalent to `p ≡ <_> a₀` by `PathP` η and matches `Kernel/Check.lean`'s direct `convTm` check.)*
  - `TmEq.idIn_cong`: interprovable cofibrations `CofEq Φ φ₁ φ₂` + equal paths `TmEq S Φ Γ p₁ p₂ (.pathP A.dshift a₀ a₁)` + pointwise constancy on `p₁` yield `TmEq S Φ Γ (.idIn φ₁ p₁) (.idIn φ₂ p₂) (.id A a₀ a₁)`.
- **Eliminator `J` (`HasType.idRec`, `TmEq.idRec_cong`, `TmEq.idRec_idIn`, `TmEq.idRec_fhcom`):**
  - `TyWf S Φ Γ A → HasType S Φ Γ a₀ A → TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a₀.tshift (.var 0))) C → HasType S Φ Γ dTerm (C.tsubst2 a₀ (.reflId a₀)) → HasType S Φ Γ e (.id A a₀ a₁) → HasType S Φ Γ (.idRec A a₀ C dTerm e) (C.tsubst2 a₁ e)`.
  - **`TmEq.idRec_idIn` (Cartesian connection-free Swan reduction):**
    Let `φ_i := φ↑ ∨ (i = 0)`, `h(i, j) := com A↑↑↑ 0 j [(φ_i↑ ∨ (i = 1)) -> k. split [φ_i↑ -> a₀↑↑↑ | i = 1 -> p↑↑↑ @ k]] a₀↑↑`, `y(i) := h(i, 1)`, `q(i) := idIn φ_i (<j> h(i, j))`. Then:
    `idRec A a₀ C dTerm (idIn φ p) ≡ com (i. C↑[y(i), q(i)]) 0 1 [φ -> _. dTerm↑] dTerm`.
    *(Corollary — strict judgmental `J`: when `Φ ⊢ φ`, in particular `φ = ⊤` for `reflId a₀`, `com_face` immediately yields `idRec A a₀ C dTerm (reflId a₀) ≡ dTerm` for EVERY motive `C`, regular or non-regular!)*
  - **`TmEq.idRec_fhcom`:**
    `idRec A a₀ C dTerm (fhcom (Id A a₀ a₁) r r' φ t b) ≡ com (i. C↑[a₁↑, fhcom (Id A↑ a₀↑ a₁↑) r↑ i φ↑ t↑ b↑]) r r' [φ -> i. idRec A↑ a₀↑ C↑ dTerm↑ t] (idRec A a₀ C dTerm b)`.
- **Kan Composition & Coercion (`HasType.coeId`, `TmEq.com_id`, `TmEq.coeId_{refl,idIn,fhcom,cong}`):**
  - `TmEq.com_id` (unconditional): `com (i. Id A a₀ a₁) r r' φ t b ≡ fhcom (Id A⟨r'⟩ a₀⟨r'⟩ a₁⟨r'⟩) r r' [φ -> i. coeId A a₀ a₁ i r' t] (coeId A a₀ a₁ r r' b)`.
  - `TmEq.coeId_refl`: `CofEntails Φ (.ceq r r') → coeId A a₀ a₁ r r' b ≡ b`.
  - `TmEq.coeId_idIn`: `coeId A a₀ a₁ r r' (idIn φ p) ≡ idIn ((r = r') ∧ φ) (<j> com A r r' [j = 0 -> a₀ | j = 1 -> a₁] (p @ j))`. *(Agrees judgmentally with `coeId_refl` at `r = r'` since `(r = r) ∧ φ ⇔ φ` and `com_refl` + `PathP` η collapse the path to `p`.)*
  - `TmEq.coeId_fhcom`: `coeId A a₀ a₁ r r' (fhcom (Id A⟨r⟩ a₀⟨r⟩ a₁⟨r⟩) s s' ψ u b) ≡ fhcom (Id A⟨r'⟩ a₀⟨r'⟩ a₁⟨r'⟩) s s' [ψ -> j. coeId A a₀ a₁ r r' u] (coeId A a₀ a₁ r r' b)`.
- **Universe Code (`HasType.cId`, `TyEq.el_cId`, `TmEq.lift_cId`, `TmEq.cId_cong`):**
  - `HasType S Φ Γ a (.u l) → HasType S Φ Γ a₀ (.el a) → HasType S Φ Γ a₁ (.el a) → HasType S Φ Γ (.cId a a₀ a₁) (.u l)`.
  - `TyEq.el_cId`: `El (cId a a₀ a₁) ≡ Id (El a) a₀ a₁`; `TmEq.lift_cId`: `lift (cId a a₀ a₁) ≡ cId (lift a) a₀ a₁`.
- **Kernel & Elaborator Diagnostics:** `NOT_ID` (expected `Id` type in `idIn`/`idRec`/`coeId`) and `BAD_ID_CONSTANT` (`idIn φ p` fails constancy check `Φ, φ ⊢ p ≡ <_> a₀`).

---

## 8. Fragment `F6`: Set Quotients (`Quot A R`) and Homotopy Pushouts (`Pushout A B C f g`)

> **Status: `F6a` (`Quot A R`, §8.1, `M10.1`–`M10.2`) and `F6b` (`Pushout A B C f g`, §8.2, `M10.4a`–`M10.4b`) implemented.** Both sections document production rules implemented across `Feijoa/Syntax`, `Rules`, `Kernel`, `Model`, `Extract`, `Frontend`, the surface front end, `examples/surface/Quotient.fj`, and `examples/surface/Pushout.fj` (see the concluded Phase 10 exit gate in [PLAN.md](../../PLAN.md)).

Fragment `F6` adds the two foundational colimit/quotient HITs required for Quince-scale algebra, analysis, and synthetic homotopy theory (validated in [PoC 11](../experiments/poc11-f6-quot-pushout.md)), sequenced into `F6a` (`Quot A R`) and `F6b` (`Pushout A B C f g`). Both follow the `F5`/`F5c` parameterized-HIT discipline: `hasFhcom = true`, `isDiscreteHead = false`, `isF2Skeleton = false`, dedicated coercion operators (`coeQuot`, `coePushout`), unconditional `DSub`-stable `com` decompositions, and zero dependent AST casts.

### 8.1 Set Quotients `Quot A R` (`F6a`, `M10.1`–`M10.2`, implemented)

- **Syntax (`Ty.quot`, `Tm.{quotIn,quotEq,quotTrunc,quotRec,coeQuot,cQuot}`):**
  - `Ty.quot (A : Ty d n) (R : Ty d (n + 2)) : Ty d n` (with `(Γ, x : A, y : A ⊢ R type)`).
  - `Tm.quotIn (a : Tm d n) : Tm d n`
  - `Tm.quotEq (a0 a1 rel : Tm d n) (r : Dim d) : Tm d n`
  - `Tm.quotTrunc (x y p q : Tm d n) (r s : Dim d) : Tm d n`
  - `Tm.quotRec (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x : Tm d n) : Tm d n`
  - `Tm.coeQuot (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (b : Tm d n) : Tm d n`
  - `Tm.cQuot (a : Tm d n) (r : Tm d (n + 2)) : Tm d n`
- **Formation, Introduction & Boundaries (`TyWf.quot`, `HasType.{quotIn,quotEq,quotTrunc}`):**
  - `A type`, `x : A, y : A ⊢ R type ⟹ Quot A R type`.
  - Injectivity: `TyEq.quot_inj_A`: `Quot A₁ R₁ ≡ Quot A₂ R₂ ⟹ A₁ ≡ A₂`. `TyEq.quot_inj_R`: given also `a₀, a₁ : A₁`, `R₁[a₀, a₁] ≡ R₂[a₀, a₁]`.
  - `a : A ⟹ quotIn a : Quot A R`.
  - `a₀, a₁ : A`, `rel : R[a₀, a₁]`, `r : 𝕀 ⟹ quotEq a₀ a₁ rel r : Quot A R`, with `quotEq a₀ a₁ rel 0 ≡ quotIn a₀` and `quotEq a₀ a₁ rel 1 ≡ quotIn a₁`.
  - `x, y : Quot A R`, `p, q : PathP (_. Quot A R) x y`, `r, s : 𝕀 ⟹ quotTrunc x y p q r s : Quot A R`, with all four boundaries `r = 0 ↦ p @ s`, `r = 1 ↦ q @ s`, `s = 0 ↦ x`, `s = 1 ↦ y` (deterministic priority in `Step`: `r = 0/1` first, `s = 0/1` guarded by `r ≠ 0 ∧ r ≠ 1`).
- **Binder-Minimal Eliminator (`HasType.quotRec`, `quotEqTy`, `quotSetTy`):**
  - `C : Ty d (n + 1)` over `z : Quot A R`; `f : Tm d (n + 1)` in `(Γ, a : A ⊢ f : C[quotIn a])`; `eq : quotEqTy A R C f`; `tr : quotSetTy A R C`; `x : Quot A R ⟹ quotRec C f eq tr x : C[x]`.
  - `quotRec C f eq tr (quotIn a) ≡ f[a]`.
  - `quotRec C f eq tr (quotEq a₀ a₁ rel r) ≡ (eq a₀ a₁ rel) @ r`.
  - `quotRec C f eq tr (quotTrunc x y p q r s) ≡ (tr x y p q (rec x) (rec y) (<j> rec (p @ j)) (<j> rec (q @ j))) @ r @ s`.
  - `quotRec C f eq tr (fhcom (Quot A R) r r' φ t a) ≡ com (i. C[fhcomFill (Quot A R) r φ t a]) r r' φ (i. quotRec ... t) (quotRec ... a)`.
- **Kan Composition, `coeQuot` & Universe Code:**
  - `com (i. Quot A R) r r' φ (i. u) b ≡ fhcom (Quot A⟨r'⟩ R⟨r'⟩) r r' φ (j. coeQuot A[wk1] R[wk1] j r'↑ u) (coeQuot A R r r' b)`.
  - `coeQuot A R r r b ≡ b`; `coeQuot A R r r' (quotIn a) ≡ quotIn (coe A r r' a)`; `coeQuot A R r r' (quotEq a₀ a₁ rel s) ≡ quotEq (coe A r r' a₀) (coe A r r' a₁) (coe (j. R[j, coe A r j a₀, coe A r j a₁]) r r' rel) s`; `coeQuot A R t₀ t₁ (quotTrunc x y p q r s) ≡ quotTrunc x' y' p' q' r s` (pushing `coeQuot` inside `x, y, p, q`); `coeQuot` pushes structurally through `fhcom (Quot ...)`.
  - `a : U l₁`, `(x, y : El a ⊢ r : U l₂) ⟹ cQuot a r : U (lmax l₁ l₂)`, `El (cQuot a r) ≡ Quot (El a) (El r)`, `lift (cQuot a r) ≡ cQuot (lift a) (lift r)`.

### 8.2 Homotopy Pushouts `Pushout A B C f g` (`F6b`, `M10.4a`–`M10.4b`, implemented)

- **Syntax (`Ty.pushout`, `Tm.{inlP,inrP,glueP,pushoutRec,coePushout,cPushout}`):**
  - `Ty.pushout (A B C : Ty d n) (f g : Tm d n) : Ty d n` (`f : C → A`, `g : C → B`).
  - `Tm.inlP (a : Tm d n)`, `Tm.inrP (b : Tm d n)`, `Tm.glueP (f g c : Tm d n) (r : Dim d)` (with `glueP f g c 0 ≡ inlP (app f c)` and `glueP f g c 1 ≡ inrP (app g c)`).
  - `Tm.pushoutRec (C : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (x : Tm d n)` (with `fg⟨0⟩ ≡ fl[f c]`, `fg⟨1⟩ ≡ fr[g c]`, and `fhcom` reduction matching `suspRec`).
  - `Tm.coePushout (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (b : Tm d n)` (via unified `Tm.coeHit`) computing via `inlP (coe A ...)`, `inrP (coe B ...)`, Cavallo–Harper's 1-`fhcom` `coePushoutGlueReduct` on `glueP _ _ c s`, and structural push-through on `fhcom`.
  - `Tm.cPushout (a b c f g : Tm d n) : U (lmax l₁ (lmax l₂ l₃))` with `El (cPushout a b c f g) ≡ Pushout (El a) (El b) (El c) f g`.
- **Injectivity,** from `Pushout A₁ B₁ C₁ f₁ g₁ ≡ Pushout A₂ B₂ C₂ f₂ g₂`:
  - `TyEq.pushout_inj_A`, `pushout_inj_B`, `pushout_inj_C`: `A₁ ≡ A₂`, `B₁ ≡ B₂` and `C₁ ≡ C₂`.
  - `TmEq.pushout_inj_f`, `pushout_inj_g`: `f₁ ≡ f₂ : C₁ → A₁` and `g₁ ≡ g₂ : C₁ → B₁`.

---

## 9. Provenance and departures

| Topic | Primary reference | Loquat reference (`32d2e5f8`) | Feijoa choice / departure |
| --- | --- | --- | --- |
| Cartesian interval & cofibrations | [Angiuli et al.](../bibliography.md#angiuli-et-al-2021), MSCS 2021, §§2.3–2.4, §2.16 | `CartesianInterval/Syntax.v`, `CartesianInterval_Conj/Syntax.v` | Include `∧` and freshness rule from `F2` (ADR-08) |
| Dependent `PathP`, systems, `com` | [Angiuli et al.](../bibliography.md#angiuli-et-al-2021), §§2.4–2.10 | `CartesianPaths/Typing.v`, `CartesianPiSigma/Typing.v` | Split `F1` (no `com`) from `F2` (`com`); use `TE_absurd`/`TE_split` instead of type-level systems |
| `Bool`, `Nat`, `Sum` `com` | [Angiuli et al.](../bibliography.md#angiuli-et-al-2021), MSCS 2021, §2.13 (second option, `Bool`); [Cohen et al.](../bibliography.md#cohen-et-al-2018), TYPES 2015, §4.5 (`Nat`); `inl`/`inr` rules are the Loquat/Feijoa extension to sums | `CartesianPaths/Typing.v`, `CartesianTarget/Typing.v` | Omit equality reflection so conversion stays decidable (ADR-09) |
| Tarski universes & `Glue` | [Angiuli et al.](../bibliography.md#angiuli-et-al-2021), §§2.11–2.12 | `CartesianGlue/Typing.v`, `CartesianUniverses/Typing.v`, `CartesianTarget/UaTyping.v` | Tarski `U l`/`El`/`lift` (ADR-10); `unglue` carries typed `(φ, e)` |
| Circle `S¹` | [Sterling & Angiuli](../bibliography.md#sterling-and-angiuli-2021), LICS 2021, §2 / Fig. 2 | `CartesianCircle/Typing.v` | `S1Rec` computes on `base`, `loop r`, and `fhcom` |
| Parameterized HITs `Susp A`, `Trunc A` | [Cavallo & Harper](../bibliography.md#cavallo-and-harper-2019), POPL 2019; [Angiuli et al.](../bibliography.md#angiuli-et-al-2021), MSCS 2021 | — (new in Feijoa `F5`) | Dedicated `coeSusp`/`coeTrunc` + unconditional `com_susp`/`com_trunc` avoiding regularity collision; `PathP`-encoded `truncSqTy` avoiding `tsubst4` |
| Swan's `Id` with strict `J` | [Swan, JLA 2016](../bibliography.md#swan-2016) & [arXiv:1808.00915](../bibliography.md#swan-2018a)/[00920](../bibliography.md#swan-2018b); [Angiuli et al.](../bibliography.md#angiuli-et-al-2021), MSCS 2021, §2.16 | `C5` (`CartesianId`) | Dedicated `coeId` + unconditional `com_id` + connection-free `idRec_idIn` (`hcom`-built `q(i)`) yielding strict `J` on all motives with `0` terms in `Cof` (`F5c`, PoC 10) |
| Global signatures | Standard MLTT signatures | `MLTTTarget/Signature/` (`D5-Sig`) | Included from `F1` (unlike Loquat `C1`–`C5`, which had no globals) |
