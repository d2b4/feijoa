import Feijoa.Syntax
import Feijoa.Rules.Cof

/-!
# Fragment `F2`/`F3` Declarative Typing & Equality Judgments (`Feijoa.Rules.Judgments`)

Authoritative declarative specification of Fragments `F1`–`F3` matching
`docs/design/rule-sheet.md` §§1–3, parameterized by a uniform fragment switch
`f3 : Bool`:
- `CtxWf`, `TyWf`, `HasType`, `TyEq`, `TmEq`, `SigWf` (`f3 = true`): full `F3`
  (dependent path core, Cartesian cofibrations & Kan `com`/`fhcom`, predicative
  Tarski universes `U l`/`El`/`lift`, `Glue`/`glueTm`/`unglue`, and Angiuli et al.
  §§2.11–2.12 `com` in `Glue` and `U l`, plus explicit type-former injectivity
  rules for `Sum`/`Π`/`Σ`/`PathP`/`U` proved admissible in Sterling–Angiuli 2021).
- `CtxWfF2`, `TyWfF2`, `HasTypeF2`, `TyEqF2`, `TmEqF2`, `SigWfF2` (`f3 = false`):
  strict `F2` fragment (all `F3` rules disabled via `hf3 : f3 = true`), interpreted
  by the constructive Mathlib-free 0-dimensional cubical PER model (`Feijoa/Model`)
  until `M3.7` upgrades the semantic model to full `F3`.

All rules include explicit well-formedness premises so signature weakening, face
weakening/cut, dimension substitution (including diagonals), term renaming, and
parallel term substitution hold directly by induction on derivations.
-/

namespace Feijoa.Rules

open Feijoa.Syntax

/-- Signature `S'` extends `S` (every declaration in `S` is preserved in `S'`). -/
def SigPrefix (S S' : Sig) : Prop :=
  ∀ c d, S.lookup c = some d → S'.lookup c = some d

theorem SigPrefix.refl (S : Sig) : SigPrefix S S :=
  fun _ _ h => h

theorem SigPrefix.trans {S₁ S₂ S₃ : Sig} (h₁ : SigPrefix S₁ S₂) (h₂ : SigPrefix S₂ S₃) :
    SigPrefix S₁ S₃ :=
  fun c d h => h₂ c d (h₁ c d h)

theorem SigPrefix.snoc (S : Sig) (decl : Decl) : SigPrefix S (S.snoc decl) :=
  fun _ _ h => Sig.lookup_snoc_of_some h

/-- A global signature contains no `axiomDecl` assumptions. -/
def AssumptionFree : Sig → Prop
  | .nil => True
  | .snoc S d => AssumptionFree S ∧ d.kind ≠ .axiomDecl

/-! ## Declarative Judgments (`CtxWfFrag`, `TyWfFrag`, `HasTypeFrag`, `TyEqFrag`, `TmEqFrag`) -/

mutual
  /-- Local telescope well-formedness `S ∣ Ψ ∣ Φ ⊢ Γ ctx`. -/
  inductive CtxWfFrag (f3 : Bool) (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Prop where
    | nil {d : Nat} {Φ : FaceCtx d} : CtxWfFrag f3 S Φ (d := d) .nil
    | snoc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CtxWfFrag f3 S Φ Γ → TyWfFrag f3 S Φ Γ A → CtxWfFrag f3 S Φ (.snoc Γ A)

  /-- Type formation `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A type`. -/
  inductive TyWfFrag (f3 : Bool) (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Prop where
    | empty {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → TyWfFrag f3 S Φ Γ .empty
    | unit {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → TyWfFrag f3 S Φ Γ .unit
    | bool {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → TyWfFrag f3 S Φ Γ .bool
    | nat {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → TyWfFrag f3 S Φ Γ .nat
    | sum {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B → TyWfFrag f3 S Φ Γ (.sum A B)
    | pi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ (.snoc Γ A) B → TyWfFrag f3 S Φ Γ (.pi A B)
    | sigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ (.snoc Γ A) B → TyWfFrag f3 S Φ Γ (.sigma A B)
    | pathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        HasTypeFrag f3 S Φ Γ a0 (A.dsubst1 .zero) →
        HasTypeFrag f3 S Φ Γ a1 (A.dsubst1 .one) →
        TyWfFrag f3 S Φ Γ (.pathP A a0 a1)
    -- F3: Predicative Tarski universes, decoding, and Glue types
    | u (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TyWfFrag f3 S Φ Γ (.u l)
    | el (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a : Tm d n} :
        HasTypeFrag f3 S Φ Γ a (.u l) → TyWfFrag f3 S Φ Γ (.el a)
    | glue (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        TyWfFrag f3 S Φ Γ (.glue φ T e B)

  /-- Term typing `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t : A`. -/
  inductive HasTypeFrag (f3 : Bool) (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Ty d n → Prop where
    | var {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWfFrag f3 S Φ Γ → (x : Fin n) → HasTypeFrag f3 S Φ Γ (.var x) (Γ.lookup x)
    | const {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {decl : Decl} :
        CtxWfFrag f3 S Φ Γ → S.lookup c = some decl →
        HasTypeFrag f3 S Φ Γ (.const c) decl.ty.closedShift
    | emptyRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .empty) C →
        HasTypeFrag f3 S Φ Γ t .empty →
        HasTypeFrag f3 S Φ Γ (.emptyRec C t) (C.tsubst1 t)
    | tt {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ .tt .unit
    | true {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ .true .bool
    | false {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ .false .bool
    | boolRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t u0 u1 : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .bool) C →
        HasTypeFrag f3 S Φ Γ t .bool →
        HasTypeFrag f3 S Φ Γ u0 (C.tsubst1 .true) →
        HasTypeFrag f3 S Φ Γ u1 (C.tsubst1 .false) →
        HasTypeFrag f3 S Φ Γ (.boolRec C t u0 u1) (C.tsubst1 t)
    | zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ .zero .nat
    | succ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} :
        HasTypeFrag f3 S Φ Γ t .nat → HasTypeFrag f3 S Φ Γ (.succ t) .nat
    | natRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n}
        {s : Tm d (n + 2)} {t : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .nat) C →
        HasTypeFrag f3 S Φ Γ z (C.tsubst1 .zero) →
        HasTypeFrag f3 S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasTypeFrag f3 S Φ Γ t .nat →
        HasTypeFrag f3 S Φ Γ (.natRec C z s t) (C.tsubst1 t)
    | inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B → HasTypeFrag f3 S Φ Γ t A →
        HasTypeFrag f3 S Φ Γ (.inl t) (.sum A B)
    | inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {u : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B → HasTypeFrag f3 S Φ Γ u B →
        HasTypeFrag f3 S Φ Γ (.inr u) (.sum A B)
    | sumRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {t : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        TyWfFrag f3 S Φ (.snoc Γ (.sum A B)) C →
        HasTypeFrag f3 S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasTypeFrag f3 S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasTypeFrag f3 S Φ Γ t (.sum A B) →
        HasTypeFrag f3 S Φ Γ (.sumRec C u v t) (C.tsubst1 t)
    | lam {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} :
        TyWfFrag f3 S Φ Γ A → HasTypeFrag f3 S Φ (.snoc Γ A) t B →
        HasTypeFrag f3 S Φ Γ (.lam A t) (.pi A B)
    | app {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f u : Tm d n} :
        HasTypeFrag f3 S Φ Γ f (.pi A B) → HasTypeFrag f3 S Φ Γ u A →
        HasTypeFrag f3 S Φ Γ (.app f u) (B.tsubst1 u)
    | pair {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWfFrag f3 S Φ Γ A →
        TyWfFrag f3 S Φ (.snoc Γ A) B →
        HasTypeFrag f3 S Φ Γ t A →
        HasTypeFrag f3 S Φ Γ u (B.tsubst1 t) →
        HasTypeFrag f3 S Φ Γ (.pair t u) (.sigma A B)
    | fst {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p : Tm d n} :
        HasTypeFrag f3 S Φ Γ p (.sigma A B) → HasTypeFrag f3 S Φ Γ (.fst p) A
    | snd {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p : Tm d n} :
        HasTypeFrag f3 S Φ Γ p (.sigma A B) → HasTypeFrag f3 S Φ Γ (.snd p) (B.tsubst1 (.fst p))
    | plam {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {t : Tm (d + 1) n} {a0 a1 : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        HasTypeFrag f3 S Φ.dshift Γ.dshift t A →
        TmEqFrag f3 S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEqFrag f3 S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        HasTypeFrag f3 S Φ Γ (.plam t) (.pathP A a0 a1)
    | papp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasTypeFrag f3 S Φ Γ p (.pathP A a0 a1) → (r : Dim d) →
        HasTypeFrag f3 S Φ Γ (.papp p r) (A.dsubst1 r)
    | abort {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CofEntails Φ .cbot →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S Φ Γ .abort A
    | split {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S (φ :: Φ) Γ t A →
        HasTypeFrag f3 S (ψ :: Φ) Γ u A →
        TmEqFrag f3 S (φ :: ψ :: Φ) Γ t u A →
        HasTypeFrag f3 S Φ Γ (.split φ t ψ u) A
    | com {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        HasTypeFrag f3 S Φ Γ b (A.dsubst1 r) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) →
        HasTypeFrag f3 S Φ Γ (.com A r r' φ t b) (A.dsubst1 r')
    | fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasTypeFrag f3 S Φ Γ b A →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b A →
        HasTypeFrag f3 S Φ Γ (.fhcom A r r' φ t b) A
    | ann {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        TyWfFrag f3 S Φ Γ A → HasTypeFrag f3 S Φ Γ t A → HasTypeFrag f3 S Φ Γ (.ann t A) A
    -- F3: Universe codes, cumulative lifts, and Glue introduction/elimination
    | cEmpty (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ (.cEmpty l) (.u l)
    | cUnit (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ (.cUnit l) (.u l)
    | cBool (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ (.cBool l) (.u l)
    | cNat (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ (.cNat l) (.u l)
    | cU (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Nat} :
        j < l → CtxWfFrag f3 S Φ Γ → HasTypeFrag f3 S Φ Γ (.cU l j) (.u l)
    | cSum (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a b : Tm d n} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ Γ b (.u l) →
        HasTypeFrag f3 S Φ Γ (.cSum a b) (.u l)
    | cPi (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ (.snoc Γ (.el a)) b (.u l) →
        HasTypeFrag f3 S Φ Γ (.cPi a b) (.u l)
    | cSigma (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ (.snoc Γ (.el a)) b (.u l) →
        HasTypeFrag f3 S Φ Γ (.cSigma a b) (.u l)
    | cPathP (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        HasTypeFrag f3 S Φ.dshift Γ.dshift a (.u l) →
        HasTypeFrag f3 S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        HasTypeFrag f3 S Φ Γ a1 (.el (a.dsubst1 .one)) →
        HasTypeFrag f3 S Φ Γ (.cPathP a a0 a1) (.u l)
    | cGlue (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {φ : Cof d} {t e b : Tm d n} :
        HasTypeFrag f3 S (φ :: Φ) Γ t (.u l) →
        HasTypeFrag f3 S Φ Γ b (.u l) →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        HasTypeFrag f3 S Φ Γ (.cGlue φ t e b) (.u l)
    | lift (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a : Tm d n} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ Γ (.lift a) (.u (l + 1))
    | glueTm (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e t a : Tm d n} :
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        HasTypeFrag f3 S (φ :: Φ) Γ t T →
        HasTypeFrag f3 S Φ Γ a B →
        TmEqFrag f3 S (φ :: Φ) Γ (.app (.fst e) t) a B →
        HasTypeFrag f3 S Φ Γ (.glueTm φ T e B t a) (.glue φ T e B)
    | unglue (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e g : Tm d n} :
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        HasTypeFrag f3 S Φ Γ g (.glue φ T e B) →
        HasTypeFrag f3 S Φ Γ (.unglue φ e B g) B
    | conv {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A B : Ty d n} :
        HasTypeFrag f3 S Φ Γ t A → TyEqFrag f3 S Φ Γ A B → HasTypeFrag f3 S Φ Γ t B

  /-- Judgmental type equality `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A ≡ B`. -/
  inductive TyEqFrag (f3 : Bool) (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → Prop where
    | refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWfFrag f3 S Φ Γ A → TyEqFrag f3 S Φ Γ A A
    | sym {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        TyEqFrag f3 S Φ Γ A B → TyEqFrag f3 S Φ Γ B A
    | trans {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} :
        TyEqFrag f3 S Φ Γ A B → TyEqFrag f3 S Φ Γ B C → TyEqFrag f3 S Φ Γ A C
    | absurd {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        CofEntails Φ .cbot → TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B → TyEqFrag f3 S Φ Γ A B
    | split {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {A B : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        TyEqFrag f3 S (φ :: Φ) Γ A B →
        TyEqFrag f3 S (ψ :: Φ) Γ A B →
        TyEqFrag f3 S Φ Γ A B
    | sum {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' B B' : Ty d n} :
        TyEqFrag f3 S Φ Γ A A' → TyEqFrag f3 S Φ Γ B B' → TyEqFrag f3 S Φ Γ (.sum A B) (.sum A' B')
    | pi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyWfFrag f3 S Φ Γ A → TyEqFrag f3 S Φ Γ A A' → TyEqFrag f3 S Φ (.snoc Γ A) B B' →
        TyEqFrag f3 S Φ Γ (.pi A B) (.pi A' B')
    | sigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyWfFrag f3 S Φ Γ A → TyEqFrag f3 S Φ Γ A A' → TyEqFrag f3 S Φ (.snoc Γ A) B B' →
        TyEqFrag f3 S Φ Γ (.sigma A B) (.sigma A' B')
    | pathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm d n} :
        TyEqFrag f3 S Φ.dshift Γ.dshift A A' →
        TmEqFrag f3 S Φ Γ a0 a0' (A.dsubst1 .zero) →
        TmEqFrag f3 S Φ Γ a1 a1' (A.dsubst1 .one) →
        TyEqFrag f3 S Φ Γ (.pathP A a0 a1) (.pathP A' a0' a1')
    -- F3: Tarski El decoding, Glue face/congruence, and structural type-former injectivity
    | el_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a a' : Tm d n} :
        TmEqFrag f3 S Φ Γ a a' (.u l) → TyEqFrag f3 S Φ Γ (.el a) (.el a')
    | el_cEmpty (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TyEqFrag f3 S Φ Γ (.el (.cEmpty l)) .empty
    | el_cUnit (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TyEqFrag f3 S Φ Γ (.el (.cUnit l)) .unit
    | el_cBool (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TyEqFrag f3 S Φ Γ (.el (.cBool l)) .bool
    | el_cNat (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TyEqFrag f3 S Φ Γ (.el (.cNat l)) .nat
    | el_cU (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Nat} :
        j < l → CtxWfFrag f3 S Φ Γ → TyEqFrag f3 S Φ Γ (.el (.cU l j)) (.u j)
    | el_cSum (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a b : Tm d n} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ Γ b (.u l) →
        TyEqFrag f3 S Φ Γ (.el (.cSum a b)) (.sum (.el a) (.el b))
    | el_cPi (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ (.snoc Γ (.el a)) b (.u l) →
        TyEqFrag f3 S Φ Γ (.el (.cPi a b)) (.pi (.el a) (.el b))
    | el_cSigma (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ (.snoc Γ (.el a)) b (.u l) →
        TyEqFrag f3 S Φ Γ (.el (.cSigma a b)) (.sigma (.el a) (.el b))
    | el_cPathP (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        HasTypeFrag f3 S Φ.dshift Γ.dshift a (.u l) →
        HasTypeFrag f3 S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        HasTypeFrag f3 S Φ Γ a1 (.el (a.dsubst1 .one)) →
        TyEqFrag f3 S Φ Γ (.el (.cPathP a a0 a1)) (.pathP (.el a) a0 a1)
    | el_cGlue (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {φ : Cof d} {t e b : Tm d n} :
        HasTypeFrag f3 S (φ :: Φ) Γ t (.u l) →
        HasTypeFrag f3 S Φ Γ b (.u l) →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        TyEqFrag f3 S Φ Γ (.el (.cGlue φ t e b)) (.glue φ (.el t) e (.el b))
    | el_lift (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a : Tm d n} :
        HasTypeFrag f3 S Φ Γ a (.u l) → TyEqFrag f3 S Φ Γ (.el (.lift a)) (.el a)
    | glue_face (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
        CofEntails Φ φ →
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        TyEqFrag f3 S Φ Γ (.glue φ T e B) T
    | glue_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 : Cof d} {T1 T2 B1 B2 : Ty d n} {e1 e2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TyEqFrag f3 S (φ1 :: Φ) Γ T1 T2 →
        TyEqFrag f3 S Φ Γ B1 B2 →
        TmEqFrag f3 S (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1) →
        TyEqFrag f3 S Φ Γ (.glue φ1 T1 e1 B1) (.glue φ2 T2 e2 B2)
    -- Structural type-former injectivity rules (admissible in Sterling–Angiuli 2021;
    -- proved directly in F2 without these rules via `TyEqInj`).
    | sum_inj_l (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 B1 A2 B2 : Ty d n} :
        TyEqFrag f3 S Φ Γ (.sum A1 B1) (.sum A2 B2) → TyEqFrag f3 S Φ Γ A1 A2
    | sum_inj_r (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 B1 A2 B2 : Ty d n} :
        TyEqFrag f3 S Φ Γ (.sum A1 B1) (.sum A2 B2) → TyEqFrag f3 S Φ Γ B1 B2
    | pi_inj_dom (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} :
        TyEqFrag f3 S Φ Γ (.pi A1 B1) (.pi A2 B2) → TyEqFrag f3 S Φ Γ A1 A2
    | pi_inj_cod (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} {a : Tm d n} :
        TyEqFrag f3 S Φ Γ (.pi A1 B1) (.pi A2 B2) →
        HasTypeFrag f3 S Φ Γ a A1 →
        TyEqFrag f3 S Φ Γ (B1.tsubst1 a) (B2.tsubst1 a)
    | sigma_inj_dom (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} :
        TyEqFrag f3 S Φ Γ (.sigma A1 B1) (.sigma A2 B2) → TyEqFrag f3 S Φ Γ A1 A2
    | sigma_inj_cod (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} {a : Tm d n} :
        TyEqFrag f3 S Φ Γ (.sigma A1 B1) (.sigma A2 B2) →
        HasTypeFrag f3 S Φ Γ a A1 →
        TyEqFrag f3 S Φ Γ (B1.tsubst1 a) (B2.tsubst1 a)
    | pathP_inj_ty (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty (d + 1) n} {a0 a1 b0 b1 : Tm d n} (r : Dim d) :
        TyEqFrag f3 S Φ Γ (.pathP A1 a0 a1) (.pathP A2 b0 b1) →
        TyEqFrag f3 S Φ Γ (A1.dsubst1 r) (A2.dsubst1 r)
    | u_pred_inj (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Nat} :
        TyEqFrag f3 S Φ Γ (.u (l1 + 1)) (.u (l2 + 1)) → TyEqFrag f3 S Φ Γ (.u l1) (.u l2)
    | u_succ_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Nat} :
        TyEqFrag f3 S Φ Γ (.u l1) (.u l2) → TyEqFrag f3 S Φ Γ (.u (l1 + 1)) (.u (l2 + 1))

  /-- Judgmental term equality `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t ≡ u : A`. -/
  inductive TmEqFrag (f3 : Bool) (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → Prop where
    -- Equivalence, conversion, & face reasoning
    | refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        HasTypeFrag f3 S Φ Γ t A → TmEqFrag f3 S Φ Γ t t A
    | sym {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} :
        TmEqFrag f3 S Φ Γ t u A → TmEqFrag f3 S Φ Γ u t A
    | trans {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u w : Tm d n} {A : Ty d n} :
        TmEqFrag f3 S Φ Γ t u A → TmEqFrag f3 S Φ Γ u w A → TmEqFrag f3 S Φ Γ t w A
    | conv {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A B : Ty d n} :
        TmEqFrag f3 S Φ Γ t u A → TyEqFrag f3 S Φ Γ A B → TmEqFrag f3 S Φ Γ t u B
    | absurd {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ .cbot → HasTypeFrag f3 S Φ Γ t A → HasTypeFrag f3 S Φ Γ u A → TmEqFrag f3 S Φ Γ t u A
    | split {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        HasTypeFrag f3 S Φ Γ t A → HasTypeFrag f3 S Φ Γ u A →
        TmEqFrag f3 S (φ :: Φ) Γ t u A →
        TmEqFrag f3 S (ψ :: Φ) Γ t u A →
        TmEqFrag f3 S Φ Γ t u A
    -- Transparent δ-unfolding (opaque and axiom have no δ-rule)
    | const_delta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
        CtxWfFrag f3 S Φ Γ → S.lookup c = some ⟨A, .defDecl body⟩ →
        TmEqFrag f3 S Φ Γ (.const c) body.closedShift A.closedShift
    -- Annotation computation
    | ann_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        TyWfFrag f3 S Φ Γ A → HasTypeFrag f3 S Φ Γ t A → TmEqFrag f3 S Φ Γ (.ann t A) t A
    -- Unit typed η
    | unit_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} :
        HasTypeFrag f3 S Φ Γ t .unit → HasTypeFrag f3 S Φ Γ u .unit → TmEqFrag f3 S Φ Γ t u .unit
    -- Bool β
    | boolRec_true {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .bool) C →
        HasTypeFrag f3 S Φ Γ u0 (C.tsubst1 .true) →
        HasTypeFrag f3 S Φ Γ u1 (C.tsubst1 .false) →
        TmEqFrag f3 S Φ Γ (.boolRec C .true u0 u1) u0 (C.tsubst1 .true)
    | boolRec_false {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .bool) C →
        HasTypeFrag f3 S Φ Γ u0 (C.tsubst1 .true) →
        HasTypeFrag f3 S Φ Γ u1 (C.tsubst1 .false) →
        TmEqFrag f3 S Φ Γ (.boolRec C .false u0 u1) u1 (C.tsubst1 .false)
    -- Nat β
    | natRec_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} :
        TyWfFrag f3 S Φ (.snoc Γ .nat) C →
        HasTypeFrag f3 S Φ Γ z (C.tsubst1 .zero) →
        HasTypeFrag f3 S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        TmEqFrag f3 S Φ Γ (.natRec C z s .zero) z (C.tsubst1 .zero)
    | natRec_succ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n}
        {s : Tm d (n + 2)} {t : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .nat) C →
        HasTypeFrag f3 S Φ Γ z (C.tsubst1 .zero) →
        HasTypeFrag f3 S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasTypeFrag f3 S Φ Γ t .nat →
        TmEqFrag f3 S Φ Γ (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t)) (C.tsubst1 (.succ t))
    -- Sum β
    | sumRec_inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {a : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        TyWfFrag f3 S Φ (.snoc Γ (.sum A B)) C →
        HasTypeFrag f3 S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasTypeFrag f3 S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasTypeFrag f3 S Φ Γ a A →
        TmEqFrag f3 S Φ Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) (C.tsubst1 (.inl a))
    | sumRec_inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {b : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        TyWfFrag f3 S Φ (.snoc Γ (.sum A B)) C →
        HasTypeFrag f3 S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasTypeFrag f3 S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasTypeFrag f3 S Φ Γ b B →
        TmEqFrag f3 S Φ Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) (C.tsubst1 (.inr b))
    -- Π β & typed η
    | pi_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
        {t : Tm d (n + 1)} {u : Tm d n} :
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S Φ (.snoc Γ A) t B →
        HasTypeFrag f3 S Φ Γ u A →
        TmEqFrag f3 S Φ Γ (.app (.lam A t) u) (t.tsubst1 u) (B.tsubst1 u)
    | pi_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f g : Tm d n} :
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S Φ Γ f (.pi A B) →
        HasTypeFrag f3 S Φ Γ g (.pi A B) →
        TmEqFrag f3 S Φ (.snoc Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) B →
        TmEqFrag f3 S Φ Γ f g (.pi A B)
    -- Σ β & typed η
    | sigma_fst_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWfFrag f3 S Φ Γ A →
        TyWfFrag f3 S Φ (.snoc Γ A) B →
        HasTypeFrag f3 S Φ Γ t A →
        HasTypeFrag f3 S Φ Γ u (B.tsubst1 t) →
        TmEqFrag f3 S Φ Γ (.fst (.pair t u)) t A
    | sigma_snd_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWfFrag f3 S Φ Γ A →
        TyWfFrag f3 S Φ (.snoc Γ A) B →
        HasTypeFrag f3 S Φ Γ t A →
        HasTypeFrag f3 S Φ Γ u (B.tsubst1 t) →
        TmEqFrag f3 S Φ Γ (.snd (.pair t u)) u (B.tsubst1 t)
    | sigma_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p q : Tm d n} :
        HasTypeFrag f3 S Φ Γ p (.sigma A B) →
        HasTypeFrag f3 S Φ Γ q (.sigma A B) →
        TmEqFrag f3 S Φ Γ (.fst p) (.fst q) A →
        TmEqFrag f3 S Φ Γ (.snd p) (.snd q) (B.tsubst1 (.fst p)) →
        TmEqFrag f3 S Φ Γ p q (.sigma A B)
    -- PathP β, endpoint equations, & typed η
    | papp_plam {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {t : Tm (d + 1) n}
        {a0 a1 : Tm d n} (r : Dim d) :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        HasTypeFrag f3 S Φ.dshift Γ.dshift t A →
        TmEqFrag f3 S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEqFrag f3 S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        TmEqFrag f3 S Φ Γ (.papp (.plam t) r) (t.dsubst1 r) (A.dsubst1 r)
    | papp_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasTypeFrag f3 S Φ Γ p (.pathP A a0 a1) →
        TmEqFrag f3 S Φ Γ (.papp p .zero) a0 (A.dsubst1 .zero)
    | papp_one {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasTypeFrag f3 S Φ Γ p (.pathP A a0 a1) →
        TmEqFrag f3 S Φ Γ (.papp p .one) a1 (A.dsubst1 .one)
    | pathP_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p q : Tm d n} :
        HasTypeFrag f3 S Φ Γ p (.pathP A a0 a1) →
        HasTypeFrag f3 S Φ Γ q (.pathP A a0 a1) →
        TmEqFrag f3 S Φ.dshift Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) A →
        TmEqFrag f3 S Φ Γ p q (.pathP A a0 a1)
    -- Partial system face reductions
    | split_l {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ φ →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S (φ :: Φ) Γ t A →
        HasTypeFrag f3 S (ψ :: Φ) Γ u A →
        TmEqFrag f3 S (φ :: ψ :: Φ) Γ t u A →
        TmEqFrag f3 S Φ Γ (.split φ t ψ u) t A
    | split_r {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ ψ →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S (φ :: Φ) Γ t A →
        HasTypeFrag f3 S (ψ :: Φ) Γ u A →
        TmEqFrag f3 S (φ :: ψ :: Φ) Γ t u A →
        TmEqFrag f3 S Φ Γ (.split φ t ψ u) u A
    -- Dependent Kan composition (`com`) structural & type-directed equations
    | com_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        CofEntails Φ (.ceq r r') →
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        HasTypeFrag f3 S Φ Γ b (A.dsubst1 r) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) →
        TmEqFrag f3 S Φ Γ (.com A r r' φ t b) b (A.dsubst1 r')
    | com_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        CofEntails Φ φ →
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        HasTypeFrag f3 S Φ Γ b (A.dsubst1 r) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) →
        TmEqFrag f3 S Φ Γ (.com A r r' φ t b) (t.dsubst1 r') (A.dsubst1 r')
    | com_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasTypeFrag f3 S Φ Γ b A →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b A →
        TmEqFrag f3 S Φ Γ (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b) A
    | com_pi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        TyWfFrag f3 S Φ.dshift (.snoc Γ.dshift A) B →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.pi A B) →
        HasTypeFrag f3 S Φ Γ b (.pi (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (.pi (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S Φ Γ (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
          (.pi (A.dsubst1 r') (B.dsubst1 r'))
    | com_sigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        TyWfFrag f3 S Φ.dshift (.snoc Γ.dshift A) B →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.sigma A B) →
        HasTypeFrag f3 S Φ Γ b (.sigma (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (.sigma (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S Φ Γ (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
          (.sigma (A.dsubst1 r') (B.dsubst1 r'))
    | com_pathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S Φ.dshift.dshift Γ.dshift.dshift A →
        HasTypeFrag f3 S Φ.dshift Γ.dshift a0 (A.dsubst1 .zero) →
        HasTypeFrag f3 S Φ.dshift Γ.dshift a1 (A.dsubst1 .one) →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.pathP A a0 a1) →
        HasTypeFrag f3 S Φ Γ b ((Ty.pathP A a0 a1).dsubst1 r) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.pathP A a0 a1).dsubst1 r) →
        TmEqFrag f3 S Φ Γ (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
          ((Ty.pathP A a0 a1).dsubst1 r')
    | com_sum_inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        TyWfFrag f3 S Φ.dshift Γ.dshift B →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A B) →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t0 A →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.inl t0) (.sum A B) →
        HasTypeFrag f3 S Φ Γ b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        HasTypeFrag f3 S Φ Γ b0 (A.dsubst1 r) →
        TmEqFrag f3 S Φ Γ b (.inl b0) (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S (φ :: Φ) Γ (t0.dsubst1 r) b0 (A.dsubst1 r) →
        TmEqFrag f3 S Φ Γ (.com (.sum A B) r r' φ t b) (.inl (.com A r r' φ t0 b0))
          (.sum (A.dsubst1 r') (B.dsubst1 r'))
    | com_sum_inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        TyWfFrag f3 S Φ.dshift Γ.dshift B →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A B) →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t0 B →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.inr t0) (.sum A B) →
        HasTypeFrag f3 S Φ Γ b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        HasTypeFrag f3 S Φ Γ b0 (B.dsubst1 r) →
        TmEqFrag f3 S Φ Γ b (.inr b0) (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEqFrag f3 S (φ :: Φ) Γ (t0.dsubst1 r) b0 (B.dsubst1 r) →
        TmEqFrag f3 S Φ Γ (.com (.sum A B) r r' φ t b) (.inr (.com B r r' φ t0 b0))
          (.sum (A.dsubst1 r') (B.dsubst1 r'))
    -- F3: Kan composition in Glue (§2.11) and U l (§2.12)
    | com_glue (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S (α :: Φ.dshift) Γ.dshift T →
        TyWfFrag f3 S Φ.dshift Γ.dshift B →
        HasTypeFrag f3 S (α :: Φ.dshift) Γ.dshift e (equivTy T B) →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.glue α T e B) →
        HasTypeFrag f3 S Φ Γ b ((Ty.glue α T e B).dsubst1 r) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.glue α T e B).dsubst1 r) →
        TmEqFrag f3 S Φ Γ (.com (.glue α T e B) r r' φ t b)
          (comGlueReduct α T e B r r' φ t b) ((Ty.glue α T e B).dsubst1 r')
    | com_u (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        CtxWfFrag f3 S Φ Γ →
        HasTypeFrag f3 S (α.dshift :: Φ.dshift) Γ.dshift t (.u l) →
        HasTypeFrag f3 S Φ Γ b (.u l) →
        TmEqFrag f3 S (α :: Φ) Γ (t.dsubst1 r) b (.u l) →
        TmEqFrag f3 S Φ Γ (.com (.u l) r r' α t b) (comUReduct r r' α t b) (.u l)
    -- F3: Lift commutation equations
    | lift_cEmpty (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TmEqFrag f3 S Φ Γ (.lift (.cEmpty l)) (.cEmpty (l + 1)) (.u (l + 1))
    | lift_cUnit (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TmEqFrag f3 S Φ Γ (.lift (.cUnit l)) (.cUnit (l + 1)) (.u (l + 1))
    | lift_cBool (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TmEqFrag f3 S Φ Γ (.lift (.cBool l)) (.cBool (l + 1)) (.u (l + 1))
    | lift_cNat (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Nat) :
        CtxWfFrag f3 S Φ Γ → TmEqFrag f3 S Φ Γ (.lift (.cNat l)) (.cNat (l + 1)) (.u (l + 1))
    | lift_cU (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Nat} :
        j < l → CtxWfFrag f3 S Φ Γ →
        TmEqFrag f3 S Φ Γ (.lift (.cU l j)) (.cU (l + 1) j) (.u (l + 1))
    | lift_cSum (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a b : Tm d n} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ Γ b (.u l) →
        TmEqFrag f3 S Φ Γ (.lift (.cSum a b)) (.cSum (.lift a) (.lift b)) (.u (l + 1))
    | lift_cPi (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ (.snoc Γ (.el a)) b (.u l) →
        TmEqFrag f3 S Φ Γ (.lift (.cPi a b)) (.cPi (.lift a) (.lift b)) (.u (l + 1))
    | lift_cSigma (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) → HasTypeFrag f3 S Φ (.snoc Γ (.el a)) b (.u l) →
        TmEqFrag f3 S Φ Γ (.lift (.cSigma a b)) (.cSigma (.lift a) (.lift b)) (.u (l + 1))
    | lift_cPathP (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        HasTypeFrag f3 S Φ.dshift Γ.dshift a (.u l) →
        HasTypeFrag f3 S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        HasTypeFrag f3 S Φ Γ a1 (.el (a.dsubst1 .one)) →
        TmEqFrag f3 S Φ Γ (.lift (.cPathP a a0 a1)) (.cPathP (.lift a) a0 a1) (.u (l + 1))
    | lift_cGlue (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {φ : Cof d} {t e b : Tm d n} :
        HasTypeFrag f3 S (φ :: Φ) Γ t (.u l) →
        HasTypeFrag f3 S Φ Γ b (.u l) →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        TmEqFrag f3 S Φ Γ (.lift (.cGlue φ t e b)) (.cGlue φ (.lift t) e (.lift b)) (.u (l + 1))
    -- F3: cGlue / glueTm / unglue face, β, and typed η equations
    | cGlue_face (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {φ : Cof d} {t e b : Tm d n} :
        CofEntails Φ φ →
        HasTypeFrag f3 S (φ :: Φ) Γ t (.u l) →
        HasTypeFrag f3 S Φ Γ b (.u l) →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        TmEqFrag f3 S Φ Γ (.cGlue φ t e b) t (.u l)
    | glueTm_face (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e t a : Tm d n} :
        CofEntails Φ φ →
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        HasTypeFrag f3 S (φ :: Φ) Γ t T →
        HasTypeFrag f3 S Φ Γ a B →
        TmEqFrag f3 S (φ :: Φ) Γ (.app (.fst e) t) a B →
        TmEqFrag f3 S Φ Γ (.glueTm φ T e B t a) t (.glue φ T e B)
    | unglue_face (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e g : Tm d n} :
        CofEntails Φ φ →
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        HasTypeFrag f3 S Φ Γ g (.glue φ T e B) →
        TmEqFrag f3 S Φ Γ (.unglue φ e B g) (.app (.fst e) g) B
    | unglue_beta (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e t a : Tm d n} :
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        HasTypeFrag f3 S (φ :: Φ) Γ t T →
        HasTypeFrag f3 S Φ Γ a B →
        TmEqFrag f3 S (φ :: Φ) Γ (.app (.fst e) t) a B →
        TmEqFrag f3 S Φ Γ (.unglue φ e B (.glueTm φ T e B t a)) a B
    | glue_eta (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e g1 g2 : Tm d n} :
        TyWfFrag f3 S (φ :: Φ) Γ T →
        TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ :: Φ) Γ e (equivTy T B) →
        HasTypeFrag f3 S Φ Γ g1 (.glue φ T e B) →
        HasTypeFrag f3 S Φ Γ g2 (.glue φ T e B) →
        TmEqFrag f3 S (φ :: Φ) Γ g1 g2 T →
        TmEqFrag f3 S Φ Γ (.unglue φ e B g1) (.unglue φ e B g2) B →
        TmEqFrag f3 S Φ Γ g1 g2 (.glue φ T e B)
    -- Formal homogeneous composition (`fhcom`) equations & eliminator rules
    | fhcom_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        CofEntails Φ (.ceq r r') →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasTypeFrag f3 S Φ Γ b A →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b A →
        TmEqFrag f3 S Φ Γ (.fhcom A r r' φ t b) b A
    | fhcom_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        CofEntails Φ φ →
        TyWfFrag f3 S Φ Γ A →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasTypeFrag f3 S Φ Γ b A →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b A →
        TmEqFrag f3 S Φ Γ (.fhcom A r r' φ t b) (t.dsubst1 r') A
    | fhcom_true {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .bool →
        HasTypeFrag f3 S Φ Γ b .bool →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .true .bool →
        TmEqFrag f3 S Φ Γ b .true .bool →
        TmEqFrag f3 S Φ Γ (.fhcom .bool r r' φ t b) .true .bool
    | fhcom_false {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .bool →
        HasTypeFrag f3 S Φ Γ b .bool →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .false .bool →
        TmEqFrag f3 S Φ Γ b .false .bool →
        TmEqFrag f3 S Φ Γ (.fhcom .bool r r' φ t b) .false .bool
    | fhcom_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .nat →
        HasTypeFrag f3 S Φ Γ b .nat →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .zero .nat →
        TmEqFrag f3 S Φ Γ b .zero .nat →
        TmEqFrag f3 S Φ Γ (.fhcom .nat r r' φ t b) .zero .nat
    | fhcom_succ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .nat →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t0 .nat →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.succ t0) .nat →
        HasTypeFrag f3 S Φ Γ b .nat →
        HasTypeFrag f3 S Φ Γ b0 .nat →
        TmEqFrag f3 S Φ Γ b (.succ b0) .nat →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b .nat →
        TmEqFrag f3 S (φ :: Φ) Γ (t0.dsubst1 r) b0 .nat →
        TmEqFrag f3 S Φ Γ (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ t0 b0)) .nat
    | fhcom_inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t0 A.dshift →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.inl t0) (Ty.sum A B).dshift →
        HasTypeFrag f3 S Φ Γ b (.sum A B) →
        HasTypeFrag f3 S Φ Γ b0 A →
        TmEqFrag f3 S Φ Γ b (.inl b0) (.sum A B) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B) →
        TmEqFrag f3 S (φ :: Φ) Γ (t0.dsubst1 r) b0 A →
        TmEqFrag f3 S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.inl (.com A.dshift r r' φ t0 b0)) (.sum A B)
    | fhcom_inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t0 B.dshift →
        TmEqFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (.inr t0) (Ty.sum A B).dshift →
        HasTypeFrag f3 S Φ Γ b (.sum A B) →
        HasTypeFrag f3 S Φ Γ b0 B →
        TmEqFrag f3 S Φ Γ b (.inr b0) (.sum A B) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B) →
        TmEqFrag f3 S (φ :: Φ) Γ (t0.dsubst1 r) b0 B →
        TmEqFrag f3 S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.inr (.com B.dshift r r' φ t0 b0)) (.sum A B)
    | emptyRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .empty) C →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .empty →
        HasTypeFrag f3 S Φ Γ b .empty →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b .empty →
        TmEqFrag f3 S Φ Γ
          (.emptyRec C (.fhcom .empty r r' φ t b))
          (.com (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) r r' φ
            (.emptyRec C.dshift t)
            (.emptyRec C b))
          (C.tsubst1 (.fhcom .empty r r' φ t b))
    | boolRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b u0 u1 : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .bool) C →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .bool →
        HasTypeFrag f3 S Φ Γ b .bool →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b .bool →
        HasTypeFrag f3 S Φ Γ u0 (C.tsubst1 .true) →
        HasTypeFrag f3 S Φ Γ u1 (C.tsubst1 .false) →
        TmEqFrag f3 S Φ Γ
          (.boolRec C (.fhcom .bool r r' φ t b) u0 u1)
          (.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
            (.boolRec C.dshift t u0.dshift u1.dshift)
            (.boolRec C b u0 u1))
          (C.tsubst1 (.fhcom .bool r r' φ t b))
    | natRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {z : Tm d n} {s : Tm d (n + 2)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .nat) C →
        HasTypeFrag f3 S Φ Γ z (C.tsubst1 .zero) →
        HasTypeFrag f3 S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t .nat →
        HasTypeFrag f3 S Φ Γ b .nat →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b .nat →
        TmEqFrag f3 S Φ Γ
          (.natRec C z s (.fhcom .nat r r' φ t b))
          (.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
            (.natRec C.dshift z.dshift s.dshift t)
            (.natRec C z s b))
          (C.tsubst1 (.fhcom .nat r r' φ t b))
    | sumRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
        {C : Ty d (n + 1)} {u v : Tm d (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        TyWfFrag f3 S Φ (.snoc Γ (.sum A B)) C →
        HasTypeFrag f3 S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasTypeFrag f3 S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasTypeFrag f3 S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift →
        HasTypeFrag f3 S Φ Γ b (.sum A B) →
        TmEqFrag f3 S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B) →
        TmEqFrag f3 S Φ Γ
          (.sumRec C u v (.fhcom (.sum A B) r r' φ t b))
          (.com (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) r r' φ
            (.sumRec C.dshift u.dshift v.dshift t)
            (.sumRec C u v b))
          (C.tsubst1 (.fhcom (.sum A B) r r' φ t b))
    -- Congruences
    | emptyRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C C' : Ty d (n + 1)} {t t' : Tm d n} :
        TyEqFrag f3 S Φ (.snoc Γ .empty) C C' →
        TmEqFrag f3 S Φ Γ t t' .empty →
        TmEqFrag f3 S Φ Γ (.emptyRec C t) (.emptyRec C' t') (C.tsubst1 t)
    | boolRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C C' : Ty d (n + 1)}
        {t t' u0 u0' u1 u1' : Tm d n} :
        TyEqFrag f3 S Φ (.snoc Γ .bool) C C' →
        TmEqFrag f3 S Φ Γ t t' .bool →
        TmEqFrag f3 S Φ Γ u0 u0' (C.tsubst1 .true) →
        TmEqFrag f3 S Φ Γ u1 u1' (C.tsubst1 .false) →
        TmEqFrag f3 S Φ Γ (.boolRec C t u0 u1) (.boolRec C' t' u0' u1') (C.tsubst1 t)
    | succ_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n} :
        TmEqFrag f3 S Φ Γ t t' .nat → TmEqFrag f3 S Φ Γ (.succ t) (.succ t') .nat
    | natRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C C' : Ty d (n + 1)} {z z' : Tm d n}
        {s s' : Tm d (n + 2)} {t t' : Tm d n} :
        TyWfFrag f3 S Φ (.snoc Γ .nat) C →
        TyEqFrag f3 S Φ (.snoc Γ .nat) C C' →
        TmEqFrag f3 S Φ Γ z z' (C.tsubst1 .zero) →
        TmEqFrag f3 S Φ (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep) →
        TmEqFrag f3 S Φ Γ t t' .nat →
        TmEqFrag f3 S Φ Γ (.natRec C z s t) (.natRec C' z' s' t') (C.tsubst1 t)
    | inl_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t t' : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B → TmEqFrag f3 S Φ Γ t t' A →
        TmEqFrag f3 S Φ Γ (.inl t) (.inl t') (.sum A B)
    | inr_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {u u' : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B → TmEqFrag f3 S Φ Γ u u' B →
        TmEqFrag f3 S Φ Γ (.inr u) (.inr u') (.sum A B)
    | sumRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C C' : Ty d (n + 1)}
        {u u' v v' : Tm d (n + 1)} {t t' : Tm d n} :
        TyWfFrag f3 S Φ Γ A → TyWfFrag f3 S Φ Γ B →
        TyEqFrag f3 S Φ (.snoc Γ (.sum A B)) C C' →
        TmEqFrag f3 S Φ (.snoc Γ A) u u' (C.tsubst TSub.inlSub) →
        TmEqFrag f3 S Φ (.snoc Γ B) v v' (C.tsubst TSub.inrSub) →
        TmEqFrag f3 S Φ Γ t t' (.sum A B) →
        TmEqFrag f3 S Φ Γ (.sumRec C u v t) (.sumRec C' u' v' t') (C.tsubst1 t)
    | lam_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {B : Ty d (n + 1)}
        {t t' : Tm d (n + 1)} :
        TyWfFrag f3 S Φ Γ A →
        TyEqFrag f3 S Φ Γ A A' →
        TmEqFrag f3 S Φ (.snoc Γ A) t t' B →
        TmEqFrag f3 S Φ Γ (.lam A t) (.lam A' t') (.pi A B)
    | app_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
        {f f' u u' : Tm d n} :
        TmEqFrag f3 S Φ Γ f f' (.pi A B) →
        TmEqFrag f3 S Φ Γ u u' A →
        TmEqFrag f3 S Φ Γ (.app f u) (.app f' u') (B.tsubst1 u)
    | pair_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
        {t t' u u' : Tm d n} :
        TyWfFrag f3 S Φ Γ A →
        TyWfFrag f3 S Φ (.snoc Γ A) B →
        TmEqFrag f3 S Φ Γ t t' A →
        TmEqFrag f3 S Φ Γ u u' (B.tsubst1 t) →
        TmEqFrag f3 S Φ Γ (.pair t u) (.pair t' u') (.sigma A B)
    | fst_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n} :
        TmEqFrag f3 S Φ Γ p p' (.sigma A B) → TmEqFrag f3 S Φ Γ (.fst p) (.fst p') A
    | snd_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n} :
        TmEqFrag f3 S Φ Γ p p' (.sigma A B) → TmEqFrag f3 S Φ Γ (.snd p) (.snd p') (B.tsubst1 (.fst p))
    | plam_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {t t' : Tm (d + 1) n}
        {a0 a1 : Tm d n} :
        TyWfFrag f3 S Φ.dshift Γ.dshift A →
        TmEqFrag f3 S Φ.dshift Γ.dshift t t' A →
        TmEqFrag f3 S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEqFrag f3 S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        TmEqFrag f3 S Φ Γ (.plam t) (.plam t') (.pathP A a0 a1)
    | papp_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {a0 a1 p p' : Tm d n} {r r' : Dim d} :
        TmEqFrag f3 S Φ Γ p p' (.pathP A a0 a1) →
        CofEntails Φ (.ceq r r') →
        TmEqFrag f3 S Φ Γ (.papp p r) (.papp p' r') (A.dsubst1 r)
    | split_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 ψ1 ψ2 : Cof d} {t1 t2 u1 u2 : Tm d n} {A : Ty d n} :
        CofEntails Φ (.cor φ1 ψ1) →
        TyWfFrag f3 S Φ Γ A →
        CofEq Φ φ1 φ2 →
        CofEq Φ ψ1 ψ2 →
        TmEqFrag f3 S (φ1 :: Φ) Γ t1 t2 A →
        TmEqFrag f3 S (ψ1 :: Φ) Γ u1 u2 A →
        TmEqFrag f3 S (φ1 :: ψ1 :: Φ) Γ t1 u1 A →
        TmEqFrag f3 S Φ Γ (.split φ1 t1 ψ1 u1) (.split φ2 t2 ψ2 u2) A
    | com_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
        {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n} :
        TyEqFrag f3 S Φ.dshift Γ.dshift A A' →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        CofEq Φ φ1 φ2 →
        TmEqFrag f3 S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A →
        TmEqFrag f3 S Φ Γ b1 b2 (A.dsubst1 r1) →
        TmEqFrag f3 S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 (A.dsubst1 r1) →
        TmEqFrag f3 S Φ Γ (.com A r1 r1' φ1 t1 b1) (.com A' r2 r2' φ2 t2 b2) (A.dsubst1 r1')
    | fhcom_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
        {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n} :
        A.isDiscreteHead = true →
        A'.isDiscreteHead = true →
        TyEqFrag f3 S Φ Γ A A' →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        CofEq Φ φ1 φ2 →
        TmEqFrag f3 S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A.dshift →
        TmEqFrag f3 S Φ Γ b1 b2 A →
        TmEqFrag f3 S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 A →
        TmEqFrag f3 S Φ Γ (.fhcom A r1 r1' φ1 t1 b1) (.fhcom A' r2 r2' φ2 t2 b2) A
    | ann_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n} {A A' : Ty d n} :
        TyEqFrag f3 S Φ Γ A A' →
        TmEqFrag f3 S Φ Γ t t' A →
        TmEqFrag f3 S Φ Γ (.ann t A) (.ann t' A') A
    -- F3 congruences
    | cSum_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a a' b b' : Tm d n} :
        TmEqFrag f3 S Φ Γ a a' (.u l) → TmEqFrag f3 S Φ Γ b b' (.u l) →
        TmEqFrag f3 S Φ Γ (.cSum a b) (.cSum a' b') (.u l)
    | cPi_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a a' : Tm d n} {b b' : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) →
        TmEqFrag f3 S Φ Γ a a' (.u l) →
        TmEqFrag f3 S Φ (.snoc Γ (.el a)) b b' (.u l) →
        TmEqFrag f3 S Φ Γ (.cPi a b) (.cPi a' b') (.u l)
    | cSigma_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a a' : Tm d n} {b b' : Tm d (n + 1)} :
        HasTypeFrag f3 S Φ Γ a (.u l) →
        TmEqFrag f3 S Φ Γ a a' (.u l) →
        TmEqFrag f3 S Φ (.snoc Γ (.el a)) b b' (.u l) →
        TmEqFrag f3 S Φ Γ (.cSigma a b) (.cSigma a' b') (.u l)
    | cPathP_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {a a' : Tm (d + 1) n} {a0 a0' a1 a1' : Tm d n} :
        TmEqFrag f3 S Φ.dshift Γ.dshift a a' (.u l) →
        TmEqFrag f3 S Φ Γ a0 a0' (.el (a.dsubst1 .zero)) →
        TmEqFrag f3 S Φ Γ a1 a1' (.el (a.dsubst1 .one)) →
        TmEqFrag f3 S Φ Γ (.cPathP a a0 a1) (.cPathP a' a0' a1') (.u l)
    | cGlue_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat}
        {φ1 φ2 : Cof d} {t1 t2 e1 e2 b1 b2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TmEqFrag f3 S (φ1 :: Φ) Γ t1 t2 (.u l) →
        TmEqFrag f3 S Φ Γ b1 b2 (.u l) →
        TmEqFrag f3 S (φ1 :: Φ) Γ e1 e2 (equivTy (.el t1) (.el b1)) →
        TmEqFrag f3 S Φ Γ (.cGlue φ1 t1 e1 b1) (.cGlue φ2 t2 e2 b2) (.u l)
    | lift_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Nat} {a a' : Tm d n} :
        TmEqFrag f3 S Φ Γ a a' (.u l) → TmEqFrag f3 S Φ Γ (.lift a) (.lift a') (.u (l + 1))
    | glueTm_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 : Cof d} {T1 T2 B1 B2 : Ty d n} {e1 e2 t1 t2 a1 a2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TyEqFrag f3 S (φ1 :: Φ) Γ T1 T2 →
        TyEqFrag f3 S Φ Γ B1 B2 →
        TmEqFrag f3 S (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1) →
        TmEqFrag f3 S (φ1 :: Φ) Γ t1 t2 T1 →
        TmEqFrag f3 S Φ Γ a1 a2 B1 →
        TmEqFrag f3 S (φ1 :: Φ) Γ (.app (.fst e1) t1) a1 B1 →
        TmEqFrag f3 S Φ Γ (.glueTm φ1 T1 e1 B1 t1 a1) (.glueTm φ2 T2 e2 B2 t2 a2) (.glue φ1 T1 e1 B1)
    | unglue_cong (hf3 : f3 = true) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 : Cof d} {T B1 B2 : Ty d n} {e1 e2 g1 g2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TyWfFrag f3 S (φ1 :: Φ) Γ T →
        TyEqFrag f3 S Φ Γ B1 B2 →
        TmEqFrag f3 S (φ1 :: Φ) Γ e1 e2 (equivTy T B1) →
        TmEqFrag f3 S Φ Γ g1 g2 (.glue φ1 T e1 B1) →
        TmEqFrag f3 S Φ Γ (.unglue φ1 e1 B1 g1) (.unglue φ2 e2 B2 g2) B1
end

/-! ## Global Signature Well-Formedness (`SigWfFrag`) & Fragment Aliases -/

/-- Well-formed global signature `⊢ S sig` (`rule-sheet.md` §1.3).
    Every declaration is checked in empty `(Ψ = 0, Φ = [], Γ = 0)` over strictly earlier declarations. -/
inductive SigWfFrag (f3 : Bool) : Sig → Prop where
  | nil : SigWfFrag f3 .nil
  | defDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} :
      SigWfFrag f3 S →
      TyWfFrag f3 S [] .nil A →
      HasTypeFrag f3 S [] .nil body A →
      SigWfFrag f3 (S.snoc ⟨A, .defDecl body⟩)
  | opaqueDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} :
      SigWfFrag f3 S →
      TyWfFrag f3 S [] .nil A →
      HasTypeFrag f3 S [] .nil body A →
      SigWfFrag f3 (S.snoc ⟨A, .opaqueDecl body⟩)
  | axiomDecl {S : Sig} {A : Ty 0 0} :
      SigWfFrag f3 S →
      TyWfFrag f3 S [] .nil A →
      SigWfFrag f3 (S.snoc ⟨A, .axiomDecl⟩)

/-- Full `F3` declarative judgments (`f3 = true`). -/
abbrev CtxWf := CtxWfFrag true
abbrev TyWf := TyWfFrag true
abbrev HasType := HasTypeFrag true
abbrev TyEq := TyEqFrag true
abbrev TmEq := TmEqFrag true
abbrev SigWf := SigWfFrag true

/-- Strict `F2` declarative judgments (`f3 = false`; all `F3` rules disabled). -/
abbrev CtxWfF2 := CtxWfFrag false
abbrev TyWfF2 := TyWfFrag false
abbrev HasTypeF2 := HasTypeFrag false
abbrev TyEqF2 := TyEqFrag false
abbrev TmEqF2 := TmEqFrag false
abbrev SigWfF2 := SigWfFrag false

end Feijoa.Rules
