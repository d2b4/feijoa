import Feijoa.Syntax
import Feijoa.Rules.Cof

/-!
# Fragment `F2` Declarative Typing & Equality Judgments (`Feijoa.Rules.Judgments`)

Authoritative declarative specification of Fragment `F2` matching
`docs/design/rule-sheet.md` §§1–2:
- Global signatures `SigWf`, prefix monotonicity `SigPrefix`, and `AssumptionFree`.
- Face-indexed local contexts `CtxWf`, type formation `TyWf`, term typing `HasType`,
  judgmental type equality `TyEq`, and judgmental term equality `TmEq`, all parameterized
  by a Cartesian cofibration face context `Φ : FaceCtx d`.
- Partial systems (`abort`, `split`), dependent Kan composition (`com`), and formal
  homogeneous composition (`fhcom`) with constructor-matching reductions and eliminator
  computation on `fhcom` (ADR-08, ADR-09).

All rules include explicit well-formedness premises so signature weakening, face
weakening/cut, dimension substitution (including diagonals), term renaming, and
parallel term substitution hold directly by induction on derivations without prior
injectivity.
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

/-! ## Declarative Judgments (`CtxWf`, `TyWf`, `HasType`, `TyEq`, `TmEq`) -/

mutual
  /-- Local telescope well-formedness `S ∣ Ψ ∣ Φ ⊢ Γ ctx`. -/
  inductive CtxWf (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Prop where
    | nil {d : Nat} {Φ : FaceCtx d} : CtxWf S Φ (d := d) .nil
    | snoc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CtxWf S Φ Γ → TyWf S Φ Γ A → CtxWf S Φ (.snoc Γ A)

  /-- Type formation `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A type`. -/
  inductive TyWf (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Prop where
    | empty {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → TyWf S Φ Γ .empty
    | unit {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → TyWf S Φ Γ .unit
    | bool {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → TyWf S Φ Γ .bool
    | nat {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → TyWf S Φ Γ .nat
    | sum {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ (.sum A B)
    | pi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        TyWf S Φ Γ A → TyWf S Φ (.snoc Γ A) B → TyWf S Φ Γ (.pi A B)
    | sigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        TyWf S Φ Γ A → TyWf S Φ (.snoc Γ A) B → TyWf S Φ Γ (.sigma A B)
    | pathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ a0 (A.dsubst1 .zero) →
        HasType S Φ Γ a1 (A.dsubst1 .one) →
        TyWf S Φ Γ (.pathP A a0 a1)

  /-- Term typing `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t : A`. -/
  inductive HasType (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Ty d n → Prop where
    | var {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWf S Φ Γ → (x : Fin n) → HasType S Φ Γ (.var x) (Γ.lookup x)
    | const {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {decl : Decl} :
        CtxWf S Φ Γ → S.lookup c = some decl →
        HasType S Φ Γ (.const c) decl.ty.closedShift
    | emptyRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t : Tm d n} :
        TyWf S Φ (.snoc Γ .empty) C →
        HasType S Φ Γ t .empty →
        HasType S Φ Γ (.emptyRec C t) (C.tsubst1 t)
    | tt {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → HasType S Φ Γ .tt .unit
    | true {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → HasType S Φ Γ .true .bool
    | false {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → HasType S Φ Γ .false .bool
    | boolRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {t u0 u1 : Tm d n} :
        TyWf S Φ (.snoc Γ .bool) C →
        HasType S Φ Γ t .bool →
        HasType S Φ Γ u0 (C.tsubst1 .true) →
        HasType S Φ Γ u1 (C.tsubst1 .false) →
        HasType S Φ Γ (.boolRec C t u0 u1) (C.tsubst1 t)
    | zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} : CtxWf S Φ Γ → HasType S Φ Γ .zero .nat
    | succ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} :
        HasType S Φ Γ t .nat → HasType S Φ Γ (.succ t) .nat
    | natRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n}
        {s : Tm d (n + 2)} {t : Tm d n} :
        TyWf S Φ (.snoc Γ .nat) C →
        HasType S Φ Γ z (C.tsubst1 .zero) →
        HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasType S Φ Γ t .nat →
        HasType S Φ Γ (.natRec C z s t) (C.tsubst1 t)
    | inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → HasType S Φ Γ t A →
        HasType S Φ Γ (.inl t) (.sum A B)
    | inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {u : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → HasType S Φ Γ u B →
        HasType S Φ Γ (.inr u) (.sum A B)
    | sumRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {t : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        TyWf S Φ (.snoc Γ (.sum A B)) C →
        HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasType S Φ Γ t (.sum A B) →
        HasType S Φ Γ (.sumRec C u v t) (C.tsubst1 t)
    | lam {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} :
        TyWf S Φ Γ A → HasType S Φ (.snoc Γ A) t B →
        HasType S Φ Γ (.lam A t) (.pi A B)
    | app {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f u : Tm d n} :
        HasType S Φ Γ f (.pi A B) → HasType S Φ Γ u A →
        HasType S Φ Γ (.app f u) (B.tsubst1 u)
    | pair {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ A) B →
        HasType S Φ Γ t A →
        HasType S Φ Γ u (B.tsubst1 t) →
        HasType S Φ Γ (.pair t u) (.sigma A B)
    | fst {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p : Tm d n} :
        HasType S Φ Γ p (.sigma A B) → HasType S Φ Γ (.fst p) A
    | snd {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p : Tm d n} :
        HasType S Φ Γ p (.sigma A B) → HasType S Φ Γ (.snd p) (B.tsubst1 (.fst p))
    | plam {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {t : Tm (d + 1) n} {a0 a1 : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ.dshift Γ.dshift t A →
        TmEq S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEq S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        HasType S Φ Γ (.plam t) (.pathP A a0 a1)
    | papp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasType S Φ Γ p (.pathP A a0 a1) → (r : Dim d) →
        HasType S Φ Γ (.papp p r) (A.dsubst1 r)
    | abort {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        CofEntails Φ .cbot →
        TyWf S Φ Γ A →
        HasType S Φ Γ .abort A
    | split {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        TyWf S Φ Γ A →
        HasType S (φ :: Φ) Γ t A →
        HasType S (ψ :: Φ) Γ u A →
        TmEq S (φ :: ψ :: Φ) Γ t u A →
        HasType S Φ Γ (.split φ t ψ u) A
    | com {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        HasType S Φ Γ b (A.dsubst1 r) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) →
        HasType S Φ Γ (.com A r r' φ t b) (A.dsubst1 r')
    | fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasType S Φ Γ b A →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A →
        HasType S Φ Γ (.fhcom A r r' φ t b) A
    | ann {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        TyWf S Φ Γ A → HasType S Φ Γ t A → HasType S Φ Γ (.ann t A) A
    | conv {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A B : Ty d n} :
        HasType S Φ Γ t A → TyEq S Φ Γ A B → HasType S Φ Γ t B

  /-- Judgmental type equality `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A ≡ B`. -/
  inductive TyEq (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → Prop where
    | refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWf S Φ Γ A → TyEq S Φ Γ A A
    | sym {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        TyEq S Φ Γ A B → TyEq S Φ Γ B A
    | trans {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} :
        TyEq S Φ Γ A B → TyEq S Φ Γ B C → TyEq S Φ Γ A C
    | absurd {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} :
        CofEntails Φ .cbot → TyWf S Φ Γ A → TyWf S Φ Γ B → TyEq S Φ Γ A B
    | split {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {A B : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        TyEq S (φ :: Φ) Γ A B →
        TyEq S (ψ :: Φ) Γ A B →
        TyEq S Φ Γ A B
    | sum {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' B B' : Ty d n} :
        TyEq S Φ Γ A A' → TyEq S Φ Γ B B' → TyEq S Φ Γ (.sum A B) (.sum A' B')
    | pi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyWf S Φ Γ A → TyEq S Φ Γ A A' → TyEq S Φ (.snoc Γ A) B B' →
        TyEq S Φ Γ (.pi A B) (.pi A' B')
    | sigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyWf S Φ Γ A → TyEq S Φ Γ A A' → TyEq S Φ (.snoc Γ A) B B' →
        TyEq S Φ Γ (.sigma A B) (.sigma A' B')
    | pathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm d n} :
        TyEq S Φ.dshift Γ.dshift A A' →
        TmEq S Φ Γ a0 a0' (A.dsubst1 .zero) →
        TmEq S Φ Γ a1 a1' (A.dsubst1 .one) →
        TyEq S Φ Γ (.pathP A a0 a1) (.pathP A' a0' a1')

  /-- Judgmental term equality `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t ≡ u : A`. -/
  inductive TmEq (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → Prop where
    -- Equivalence, conversion, & face reasoning
    | refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        HasType S Φ Γ t A → TmEq S Φ Γ t t A
    | sym {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} :
        TmEq S Φ Γ t u A → TmEq S Φ Γ u t A
    | trans {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u w : Tm d n} {A : Ty d n} :
        TmEq S Φ Γ t u A → TmEq S Φ Γ u w A → TmEq S Φ Γ t w A
    | conv {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A B : Ty d n} :
        TmEq S Φ Γ t u A → TyEq S Φ Γ A B → TmEq S Φ Γ t u B
    | absurd {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ .cbot → HasType S Φ Γ t A → HasType S Φ Γ u A → TmEq S Φ Γ t u A
    | split {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ (.cor φ ψ) →
        HasType S Φ Γ t A → HasType S Φ Γ u A →
        TmEq S (φ :: Φ) Γ t u A →
        TmEq S (ψ :: Φ) Γ t u A →
        TmEq S Φ Γ t u A
    -- Transparent δ-unfolding (opaque and axiom have no δ-rule)
    | const_delta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
        CtxWf S Φ Γ → S.lookup c = some ⟨A, .defDecl body⟩ →
        TmEq S Φ Γ (.const c) body.closedShift A.closedShift
    -- Annotation computation
    | ann_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        TyWf S Φ Γ A → HasType S Φ Γ t A → TmEq S Φ Γ (.ann t A) t A
    -- Unit typed η
    | unit_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t u : Tm d n} :
        HasType S Φ Γ t .unit → HasType S Φ Γ u .unit → TmEq S Φ Γ t u .unit
    -- Bool β
    | boolRec_true {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TyWf S Φ (.snoc Γ .bool) C →
        HasType S Φ Γ u0 (C.tsubst1 .true) →
        HasType S Φ Γ u1 (C.tsubst1 .false) →
        TmEq S Φ Γ (.boolRec C .true u0 u1) u0 (C.tsubst1 .true)
    | boolRec_false {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TyWf S Φ (.snoc Γ .bool) C →
        HasType S Φ Γ u0 (C.tsubst1 .true) →
        HasType S Φ Γ u1 (C.tsubst1 .false) →
        TmEq S Φ Γ (.boolRec C .false u0 u1) u1 (C.tsubst1 .false)
    -- Nat β
    | natRec_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} :
        TyWf S Φ (.snoc Γ .nat) C →
        HasType S Φ Γ z (C.tsubst1 .zero) →
        HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        TmEq S Φ Γ (.natRec C z s .zero) z (C.tsubst1 .zero)
    | natRec_succ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n}
        {s : Tm d (n + 2)} {t : Tm d n} :
        TyWf S Φ (.snoc Γ .nat) C →
        HasType S Φ Γ z (C.tsubst1 .zero) →
        HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasType S Φ Γ t .nat →
        TmEq S Φ Γ (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t)) (C.tsubst1 (.succ t))
    -- Sum β
    | sumRec_inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {a : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        TyWf S Φ (.snoc Γ (.sum A B)) C →
        HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasType S Φ Γ a A →
        TmEq S Φ Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) (C.tsubst1 (.inl a))
    | sumRec_inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {b : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        TyWf S Φ (.snoc Γ (.sum A B)) C →
        HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasType S Φ Γ b B →
        TmEq S Φ Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) (C.tsubst1 (.inr b))
    -- Π β & typed η
    | pi_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
        {t : Tm d (n + 1)} {u : Tm d n} :
        TyWf S Φ Γ A →
        HasType S Φ (.snoc Γ A) t B →
        HasType S Φ Γ u A →
        TmEq S Φ Γ (.app (.lam A t) u) (t.tsubst1 u) (B.tsubst1 u)
    | pi_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f g : Tm d n} :
        TyWf S Φ Γ A →
        HasType S Φ Γ f (.pi A B) →
        HasType S Φ Γ g (.pi A B) →
        TmEq S Φ (.snoc Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) B →
        TmEq S Φ Γ f g (.pi A B)
    -- Σ β & typed η
    | sigma_fst_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ A) B →
        HasType S Φ Γ t A →
        HasType S Φ Γ u (B.tsubst1 t) →
        TmEq S Φ Γ (.fst (.pair t u)) t A
    | sigma_snd_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ A) B →
        HasType S Φ Γ t A →
        HasType S Φ Γ u (B.tsubst1 t) →
        TmEq S Φ Γ (.snd (.pair t u)) u (B.tsubst1 t)
    | sigma_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p q : Tm d n} :
        HasType S Φ Γ p (.sigma A B) →
        HasType S Φ Γ q (.sigma A B) →
        TmEq S Φ Γ (.fst p) (.fst q) A →
        TmEq S Φ Γ (.snd p) (.snd q) (B.tsubst1 (.fst p)) →
        TmEq S Φ Γ p q (.sigma A B)
    -- PathP β, endpoint equations, & typed η
    | papp_plam {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {t : Tm (d + 1) n}
        {a0 a1 : Tm d n} (r : Dim d) :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ.dshift Γ.dshift t A →
        TmEq S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEq S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        TmEq S Φ Γ (.papp (.plam t) r) (t.dsubst1 r) (A.dsubst1 r)
    | papp_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasType S Φ Γ p (.pathP A a0 a1) →
        TmEq S Φ Γ (.papp p .zero) a0 (A.dsubst1 .zero)
    | papp_one {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasType S Φ Γ p (.pathP A a0 a1) →
        TmEq S Φ Γ (.papp p .one) a1 (A.dsubst1 .one)
    | pathP_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p q : Tm d n} :
        HasType S Φ Γ p (.pathP A a0 a1) →
        HasType S Φ Γ q (.pathP A a0 a1) →
        TmEq S Φ.dshift Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) A →
        TmEq S Φ Γ p q (.pathP A a0 a1)
    -- Partial system face reductions
    | split_l {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ φ →
        TyWf S Φ Γ A →
        HasType S (φ :: Φ) Γ t A →
        HasType S (ψ :: Φ) Γ u A →
        TmEq S (φ :: ψ :: Φ) Γ t u A →
        TmEq S Φ Γ (.split φ t ψ u) t A
    | split_r {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ ψ : Cof d} {t u : Tm d n} {A : Ty d n} :
        CofEntails Φ ψ →
        TyWf S Φ Γ A →
        HasType S (φ :: Φ) Γ t A →
        HasType S (ψ :: Φ) Γ u A →
        TmEq S (φ :: ψ :: Φ) Γ t u A →
        TmEq S Φ Γ (.split φ t ψ u) u A
    -- Dependent Kan composition (`com`) structural & type-directed equations
    | com_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        CofEntails Φ (.ceq r r') →
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        HasType S Φ Γ b (A.dsubst1 r) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) →
        TmEq S Φ Γ (.com A r r' φ t b) b (A.dsubst1 r')
    | com_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        CofEntails Φ φ →
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A →
        HasType S Φ Γ b (A.dsubst1 r) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (A.dsubst1 r) →
        TmEq S Φ Γ (.com A r r' φ t b) (t.dsubst1 r') (A.dsubst1 r')
    | com_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasType S Φ Γ b A →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A →
        TmEq S Φ Γ (.com A.dshift r r' φ t b) (.fhcom A r r' φ t b) A
    | com_pi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc Γ.dshift A) B →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pi A B) →
        HasType S Φ Γ b (.pi (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.pi (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S Φ Γ (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
          (.pi (A.dsubst1 r') (B.dsubst1 r'))
    | com_sigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc Γ.dshift A) B →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.sigma A B) →
        HasType S Φ Γ b (.sigma (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sigma (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S Φ Γ (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b)
          (.sigma (A.dsubst1 r') (B.dsubst1 r'))
    | com_pathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 2) n} {a0 a1 : Tm (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift.dshift Γ.dshift.dshift A →
        HasType S Φ.dshift Γ.dshift a0 (A.dsubst1 .zero) →
        HasType S Φ.dshift Γ.dshift a1 (A.dsubst1 .one) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pathP A a0 a1) →
        HasType S Φ Γ b ((Ty.pathP A a0 a1).dsubst1 r) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.pathP A a0 a1).dsubst1 r) →
        TmEq S Φ Γ (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
          ((Ty.pathP A a0 a1).dsubst1 r')
    | com_sum_inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A B) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t0 A →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t (.inl t0) (.sum A B) →
        HasType S Φ Γ b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        HasType S Φ Γ b0 (A.dsubst1 r) →
        TmEq S Φ Γ b (.inl b0) (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (t0.dsubst1 r) b0 (A.dsubst1 r) →
        TmEq S Φ Γ (.com (.sum A B) r r' φ t b) (.inl (.com A r r' φ t0 b0))
          (.sum (A.dsubst1 r') (B.dsubst1 r'))
    | com_sum_inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.sum A B) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t0 B →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t (.inr t0) (.sum A B) →
        HasType S Φ Γ b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        HasType S Φ Γ b0 (B.dsubst1 r) →
        TmEq S Φ Γ b (.inr b0) (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sum (A.dsubst1 r) (B.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (t0.dsubst1 r) b0 (B.dsubst1 r) →
        TmEq S Φ Γ (.com (.sum A B) r r' φ t b) (.inr (.com B r r' φ t0 b0))
          (.sum (A.dsubst1 r') (B.dsubst1 r'))
    -- Formal homogeneous composition (`fhcom`) equations & eliminator rules
    | fhcom_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        CofEntails Φ (.ceq r r') →
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasType S Φ Γ b A →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A →
        TmEq S Φ Γ (.fhcom A r r' φ t b) b A
    | fhcom_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.isDiscreteHead = true →
        CofEntails Φ φ →
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasType S Φ Γ b A →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A →
        TmEq S Φ Γ (.fhcom A r r' φ t b) (t.dsubst1 r') A
    | fhcom_true {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .bool →
        HasType S Φ Γ b .bool →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t .true .bool →
        TmEq S Φ Γ b .true .bool →
        TmEq S Φ Γ (.fhcom .bool r r' φ t b) .true .bool
    | fhcom_false {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .bool →
        HasType S Φ Γ b .bool →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t .false .bool →
        TmEq S Φ Γ b .false .bool →
        TmEq S Φ Γ (.fhcom .bool r r' φ t b) .false .bool
    | fhcom_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .nat →
        HasType S Φ Γ b .nat →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t .zero .nat →
        TmEq S Φ Γ b .zero .nat →
        TmEq S Φ Γ (.fhcom .nat r r' φ t b) .zero .nat
    | fhcom_succ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {r r' : Dim d} {φ : Cof d} {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .nat →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t0 .nat →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t (.succ t0) .nat →
        HasType S Φ Γ b .nat →
        HasType S Φ Γ b0 .nat →
        TmEq S Φ Γ b (.succ b0) .nat →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .nat →
        TmEq S (φ :: Φ) Γ (t0.dsubst1 r) b0 .nat →
        TmEq S Φ Γ (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ t0 b0)) .nat
    | fhcom_inl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t0 A.dshift →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t (.inl t0) (Ty.sum A B).dshift →
        HasType S Φ Γ b (.sum A B) →
        HasType S Φ Γ b0 A →
        TmEq S Φ Γ b (.inl b0) (.sum A B) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B) →
        TmEq S (φ :: Φ) Γ (t0.dsubst1 r) b0 A →
        TmEq S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.inl (.com A.dshift r r' φ t0 b0)) (.sum A B)
    | fhcom_inr {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B : Ty d n} {r r' : Dim d} {φ : Cof d}
        {t t0 : Tm (d + 1) n} {b b0 : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t0 B.dshift →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t (.inr t0) (Ty.sum A B).dshift →
        HasType S Φ Γ b (.sum A B) →
        HasType S Φ Γ b0 B →
        TmEq S Φ Γ b (.inr b0) (.sum A B) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B) →
        TmEq S (φ :: Φ) Γ (t0.dsubst1 r) b0 B →
        TmEq S Φ Γ (.fhcom (.sum A B) r r' φ t b) (.inr (.com B.dshift r r' φ t0 b0)) (.sum A B)
    | emptyRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ (.snoc Γ .empty) C →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .empty →
        HasType S Φ Γ b .empty →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .empty →
        TmEq S Φ Γ
          (.emptyRec C (.fhcom .empty r r' φ t b))
          (.com (C.dshift.tsubst1 (fhcomFill .empty r φ t b)) r r' φ
            (.emptyRec C.dshift t)
            (.emptyRec C b))
          (C.tsubst1 (.fhcom .empty r r' φ t b))
    | boolRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b u0 u1 : Tm d n} :
        TyWf S Φ (.snoc Γ .bool) C →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .bool →
        HasType S Φ Γ b .bool →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .bool →
        HasType S Φ Γ u0 (C.tsubst1 .true) →
        HasType S Φ Γ u1 (C.tsubst1 .false) →
        TmEq S Φ Γ
          (.boolRec C (.fhcom .bool r r' φ t b) u0 u1)
          (.com (C.dshift.tsubst1 (fhcomFill .bool r φ t b)) r r' φ
            (.boolRec C.dshift t u0.dshift u1.dshift)
            (.boolRec C b u0 u1))
          (C.tsubst1 (.fhcom .bool r r' φ t b))
    | natRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C : Ty d (n + 1)}
        {z : Tm d n} {s : Tm d (n + 2)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ (.snoc Γ .nat) C →
        HasType S Φ Γ z (C.tsubst1 .zero) →
        HasType S Φ (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .nat →
        HasType S Φ Γ b .nat →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b .nat →
        TmEq S Φ Γ
          (.natRec C z s (.fhcom .nat r r' φ t b))
          (.com (C.dshift.tsubst1 (fhcomFill .nat r φ t b)) r r' φ
            (.natRec C.dshift z.dshift s.dshift t)
            (.natRec C z s b))
          (C.tsubst1 (.fhcom .nat r r' φ t b))
    | sumRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n}
        {C : Ty d (n + 1)} {u v : Tm d (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        TyWf S Φ (.snoc Γ (.sum A B)) C →
        HasType S Φ (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasType S Φ (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.sum A B).dshift →
        HasType S Φ Γ b (.sum A B) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.sum A B) →
        TmEq S Φ Γ
          (.sumRec C u v (.fhcom (.sum A B) r r' φ t b))
          (.com (C.dshift.tsubst1 (fhcomFill (.sum A B) r φ t b)) r r' φ
            (.sumRec C.dshift u.dshift v.dshift t)
            (.sumRec C u v b))
          (C.tsubst1 (.fhcom (.sum A B) r r' φ t b))
    -- Congruences
    | emptyRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C C' : Ty d (n + 1)} {t t' : Tm d n} :
        TyEq S Φ (.snoc Γ .empty) C C' →
        TmEq S Φ Γ t t' .empty →
        TmEq S Φ Γ (.emptyRec C t) (.emptyRec C' t') (C.tsubst1 t)
    | boolRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C C' : Ty d (n + 1)}
        {t t' u0 u0' u1 u1' : Tm d n} :
        TyEq S Φ (.snoc Γ .bool) C C' →
        TmEq S Φ Γ t t' .bool →
        TmEq S Φ Γ u0 u0' (C.tsubst1 .true) →
        TmEq S Φ Γ u1 u1' (C.tsubst1 .false) →
        TmEq S Φ Γ (.boolRec C t u0 u1) (.boolRec C' t' u0' u1') (C.tsubst1 t)
    | succ_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n} :
        TmEq S Φ Γ t t' .nat → TmEq S Φ Γ (.succ t) (.succ t') .nat
    | natRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {C C' : Ty d (n + 1)} {z z' : Tm d n}
        {s s' : Tm d (n + 2)} {t t' : Tm d n} :
        TyWf S Φ (.snoc Γ .nat) C →
        TyEq S Φ (.snoc Γ .nat) C C' →
        TmEq S Φ Γ z z' (C.tsubst1 .zero) →
        TmEq S Φ (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep) →
        TmEq S Φ Γ t t' .nat →
        TmEq S Φ Γ (.natRec C z s t) (.natRec C' z' s' t') (C.tsubst1 t)
    | inl_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {t t' : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TmEq S Φ Γ t t' A →
        TmEq S Φ Γ (.inl t) (.inl t') (.sum A B)
    | inr_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {u u' : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TmEq S Φ Γ u u' B →
        TmEq S Φ Γ (.inr u) (.inr u') (.sum A B)
    | sumRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B : Ty d n} {C C' : Ty d (n + 1)}
        {u u' v v' : Tm d (n + 1)} {t t' : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B →
        TyEq S Φ (.snoc Γ (.sum A B)) C C' →
        TmEq S Φ (.snoc Γ A) u u' (C.tsubst TSub.inlSub) →
        TmEq S Φ (.snoc Γ B) v v' (C.tsubst TSub.inrSub) →
        TmEq S Φ Γ t t' (.sum A B) →
        TmEq S Φ Γ (.sumRec C u v t) (.sumRec C' u' v' t') (C.tsubst1 t)
    | lam_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {B : Ty d (n + 1)}
        {t t' : Tm d (n + 1)} :
        TyWf S Φ Γ A →
        TyEq S Φ Γ A A' →
        TmEq S Φ (.snoc Γ A) t t' B →
        TmEq S Φ Γ (.lam A t) (.lam A' t') (.pi A B)
    | app_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
        {f f' u u' : Tm d n} :
        TmEq S Φ Γ f f' (.pi A B) →
        TmEq S Φ Γ u u' A →
        TmEq S Φ Γ (.app f u) (.app f' u') (B.tsubst1 u)
    | pair_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
        {t t' u u' : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ A) B →
        TmEq S Φ Γ t t' A →
        TmEq S Φ Γ u u' (B.tsubst1 t) →
        TmEq S Φ Γ (.pair t u) (.pair t' u') (.sigma A B)
    | fst_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n} :
        TmEq S Φ Γ p p' (.sigma A B) → TmEq S Φ Γ (.fst p) (.fst p') A
    | snd_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n} :
        TmEq S Φ Γ p p' (.sigma A B) → TmEq S Φ Γ (.snd p) (.snd p') (B.tsubst1 (.fst p))
    | plam_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n} {t t' : Tm (d + 1) n}
        {a0 a1 : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TmEq S Φ.dshift Γ.dshift t t' A →
        TmEq S Φ Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEq S Φ Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        TmEq S Φ Γ (.plam t) (.plam t') (.pathP A a0 a1)
    | papp_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {a0 a1 p p' : Tm d n} {r r' : Dim d} :
        TmEq S Φ Γ p p' (.pathP A a0 a1) →
        CofEntails Φ (.ceq r r') →
        TmEq S Φ Γ (.papp p r) (.papp p' r') (A.dsubst1 r)
    | split_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 ψ1 ψ2 : Cof d} {t1 t2 u1 u2 : Tm d n} {A : Ty d n} :
        CofEntails Φ (.cor φ1 ψ1) →
        TyWf S Φ Γ A →
        CofEq Φ φ1 φ2 →
        CofEq Φ ψ1 ψ2 →
        TmEq S (φ1 :: Φ) Γ t1 t2 A →
        TmEq S (ψ1 :: Φ) Γ u1 u2 A →
        TmEq S (φ1 :: ψ1 :: Φ) Γ t1 u1 A →
        TmEq S Φ Γ (.split φ1 t1 ψ1 u1) (.split φ2 t2 ψ2 u2) A
    | com_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' : Ty (d + 1) n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
        {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n} :
        TyEq S Φ.dshift Γ.dshift A A' →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        CofEq Φ φ1 φ2 →
        TmEq S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A →
        TmEq S Φ Γ b1 b2 (A.dsubst1 r1) →
        TmEq S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 (A.dsubst1 r1) →
        TmEq S Φ Γ (.com A r1 r1' φ1 t1 b1) (.com A' r2 r2' φ2 t2 b2) (A.dsubst1 r1')
    | fhcom_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' : Ty d n} {r1 r2 r1' r2' : Dim d} {φ1 φ2 : Cof d}
        {t1 t2 : Tm (d + 1) n} {b1 b2 : Tm d n} :
        A.isDiscreteHead = true →
        A'.isDiscreteHead = true →
        TyEq S Φ Γ A A' →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        CofEq Φ φ1 φ2 →
        TmEq S (φ1.dshift :: Φ.dshift) Γ.dshift t1 t2 A.dshift →
        TmEq S Φ Γ b1 b2 A →
        TmEq S (φ1 :: Φ) Γ (t1.dsubst1 r1) b1 A →
        TmEq S Φ Γ (.fhcom A r1 r1' φ1 t1 b1) (.fhcom A' r2 r2' φ2 t2 b2) A
    | ann_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n} {A A' : Ty d n} :
        TyEq S Φ Γ A A' →
        TmEq S Φ Γ t t' A →
        TmEq S Φ Γ (.ann t A) (.ann t' A') A
end

/-! ## Global Signature Well-Formedness (`SigWf`) -/

/-- Well-formed global signature `⊢ S sig` (`rule-sheet.md` §1.3).
    Every declaration is checked in empty `(Ψ = 0, Φ = [], Γ = 0)` over strictly earlier declarations. -/
inductive SigWf : Sig → Prop where
  | nil : SigWf .nil
  | defDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} :
      SigWf S →
      TyWf S [] .nil A →
      HasType S [] .nil body A →
      SigWf (S.snoc ⟨A, .defDecl body⟩)
  | opaqueDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} :
      SigWf S →
      TyWf S [] .nil A →
      HasType S [] .nil body A →
      SigWf (S.snoc ⟨A, .opaqueDecl body⟩)
  | axiomDecl {S : Sig} {A : Ty 0 0} :
      SigWf S →
      TyWf S [] .nil A →
      SigWf (S.snoc ⟨A, .axiomDecl⟩)

end Feijoa.Rules
