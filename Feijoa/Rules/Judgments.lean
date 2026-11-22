import Feijoa.Syntax

/-!
# Fragment `F1` Declarative Typing & Equality Judgments (`Feijoa.Rules.Judgments`)

Authoritative declarative specification of Fragment `F1` matching
`docs/design/rule-sheet.md` §1.3–1.7:
- Global signatures `SigWf`, prefix monotonicity `SigPrefix`, and `AssumptionFree`.
- Local contexts `CtxWf`, type formation `TyWf`, term typing `HasType`,
  judgmental type equality `TyEq`, and judgmental term equality `TmEq`.

All rules include explicit well-formedness premises so signature weakening,
dimension substitution (including diagonals), term renaming, and parallel term
substitution hold directly by induction on derivations without prior injectivity.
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
  /-- Local telescope well-formedness `S ∣ Ψ ⊢ Γ ctx`. -/
  inductive CtxWf (S : Sig) : {d n : Nat} → Ctx d n → Prop where
    | nil {d : Nat} : CtxWf S (d := d) .nil
    | snoc {d n : Nat} {Γ : Ctx d n} {A : Ty d n} :
        CtxWf S Γ → TyWf S Γ A → CtxWf S (.snoc Γ A)

  /-- Type formation `S ∣ Ψ ∣ Γ ⊢ A type`. -/
  inductive TyWf (S : Sig) : {d n : Nat} → Ctx d n → Ty d n → Prop where
    | empty {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → TyWf S Γ .empty
    | unit {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → TyWf S Γ .unit
    | bool {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → TyWf S Γ .bool
    | nat {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → TyWf S Γ .nat
    | sum {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} :
        TyWf S Γ A → TyWf S Γ B → TyWf S Γ (.sum A B)
    | pi {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        TyWf S Γ A → TyWf S (.snoc Γ A) B → TyWf S Γ (.pi A B)
    | sigma {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} :
        TyWf S Γ A → TyWf S (.snoc Γ A) B → TyWf S Γ (.sigma A B)
    | pathP {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} :
        TyWf S Γ.dshift A →
        HasType S Γ a0 (A.dsubst1 .zero) →
        HasType S Γ a1 (A.dsubst1 .one) →
        TyWf S Γ (.pathP A a0 a1)

  /-- Term typing `S ∣ Ψ ∣ Γ ⊢ t : A`. -/
  inductive HasType (S : Sig) : {d n : Nat} → Ctx d n → Tm d n → Ty d n → Prop where
    | var {d n : Nat} {Γ : Ctx d n} :
        CtxWf S Γ → (x : Fin n) → HasType S Γ (.var x) (Γ.lookup x)
    | const {d n : Nat} {Γ : Ctx d n} {c : DeclId} {decl : Decl} :
        CtxWf S Γ → S.lookup c = some decl →
        HasType S Γ (.const c) decl.ty.closedShift
    | emptyRec {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)} {t : Tm d n} :
        TyWf S (.snoc Γ .empty) C →
        HasType S Γ t .empty →
        HasType S Γ (.emptyRec C t) (C.tsubst1 t)
    | tt {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → HasType S Γ .tt .unit
    | true {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → HasType S Γ .true .bool
    | false {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → HasType S Γ .false .bool
    | boolRec {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)} {t u0 u1 : Tm d n} :
        TyWf S (.snoc Γ .bool) C →
        HasType S Γ t .bool →
        HasType S Γ u0 (C.tsubst1 .true) →
        HasType S Γ u1 (C.tsubst1 .false) →
        HasType S Γ (.boolRec C t u0 u1) (C.tsubst1 t)
    | zero {d n : Nat} {Γ : Ctx d n} : CtxWf S Γ → HasType S Γ .zero .nat
    | succ {d n : Nat} {Γ : Ctx d n} {t : Tm d n} :
        HasType S Γ t .nat → HasType S Γ (.succ t) .nat
    | natRec {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n}
        {s : Tm d (n + 2)} {t : Tm d n} :
        TyWf S (.snoc Γ .nat) C →
        HasType S Γ z (C.tsubst1 .zero) →
        HasType S (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasType S Γ t .nat →
        HasType S Γ (.natRec C z s t) (C.tsubst1 t)
    | inl {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {t : Tm d n} :
        TyWf S Γ A → TyWf S Γ B → HasType S Γ t A →
        HasType S Γ (.inl t) (.sum A B)
    | inr {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {u : Tm d n} :
        TyWf S Γ A → TyWf S Γ B → HasType S Γ u B →
        HasType S Γ (.inr u) (.sum A B)
    | sumRec {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {t : Tm d n} :
        TyWf S Γ A → TyWf S Γ B →
        TyWf S (.snoc Γ (.sum A B)) C →
        HasType S (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasType S (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasType S Γ t (.sum A B) →
        HasType S Γ (.sumRec C u v t) (C.tsubst1 t)
    | lam {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} :
        TyWf S Γ A → HasType S (.snoc Γ A) t B →
        HasType S Γ (.lam A t) (.pi A B)
    | app {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f u : Tm d n} :
        HasType S Γ f (.pi A B) → HasType S Γ u A →
        HasType S Γ (.app f u) (B.tsubst1 u)
    | pair {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWf S Γ A →
        TyWf S (.snoc Γ A) B →
        HasType S Γ t A →
        HasType S Γ u (B.tsubst1 t) →
        HasType S Γ (.pair t u) (.sigma A B)
    | fst {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p : Tm d n} :
        HasType S Γ p (.sigma A B) → HasType S Γ (.fst p) A
    | snd {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p : Tm d n} :
        HasType S Γ p (.sigma A B) → HasType S Γ (.snd p) (B.tsubst1 (.fst p))
    | plam {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {t : Tm (d + 1) n} {a0 a1 : Tm d n} :
        TyWf S Γ.dshift A →
        HasType S Γ.dshift t A →
        TmEq S Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEq S Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        HasType S Γ (.plam t) (.pathP A a0 a1)
    | papp {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasType S Γ p (.pathP A a0 a1) → (r : Dim d) →
        HasType S Γ (.papp p r) (A.dsubst1 r)
    | ann {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        TyWf S Γ A → HasType S Γ t A → HasType S Γ (.ann t A) A
    | conv {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A B : Ty d n} :
        HasType S Γ t A → TyEq S Γ A B → HasType S Γ t B

  /-- Judgmental type equality `S ∣ Ψ ∣ Γ ⊢ A ≡ B`. -/
  inductive TyEq (S : Sig) : {d n : Nat} → Ctx d n → Ty d n → Ty d n → Prop where
    | refl {d n : Nat} {Γ : Ctx d n} {A : Ty d n} : TyWf S Γ A → TyEq S Γ A A
    | sym {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} : TyEq S Γ A B → TyEq S Γ B A
    | trans {d n : Nat} {Γ : Ctx d n} {A B C : Ty d n} :
        TyEq S Γ A B → TyEq S Γ B C → TyEq S Γ A C
    | sum {d n : Nat} {Γ : Ctx d n} {A A' B B' : Ty d n} :
        TyEq S Γ A A' → TyEq S Γ B B' → TyEq S Γ (.sum A B) (.sum A' B')
    | pi {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyWf S Γ A → TyEq S Γ A A' → TyEq S (.snoc Γ A) B B' → TyEq S Γ (.pi A B) (.pi A' B')
    | sigma {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n} {B B' : Ty d (n + 1)} :
        TyWf S Γ A → TyEq S Γ A A' → TyEq S (.snoc Γ A) B B' → TyEq S Γ (.sigma A B) (.sigma A' B')
    | pathP {d n : Nat} {Γ : Ctx d n} {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm d n} :
        TyEq S Γ.dshift A A' →
        TmEq S Γ a0 a0' (A.dsubst1 .zero) →
        TmEq S Γ a1 a1' (A.dsubst1 .one) →
        TyEq S Γ (.pathP A a0 a1) (.pathP A' a0' a1')

  /-- Judgmental term equality `S ∣ Ψ ∣ Γ ⊢ t ≡ u : A`. -/
  inductive TmEq (S : Sig) : {d n : Nat} → Ctx d n → Tm d n → Tm d n → Ty d n → Prop where
    -- Equivalence & conversion
    | refl {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        HasType S Γ t A → TmEq S Γ t t A
    | sym {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A : Ty d n} :
        TmEq S Γ t u A → TmEq S Γ u t A
    | trans {d n : Nat} {Γ : Ctx d n} {t u w : Tm d n} {A : Ty d n} :
        TmEq S Γ t u A → TmEq S Γ u w A → TmEq S Γ t w A
    | conv {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} {A B : Ty d n} :
        TmEq S Γ t u A → TyEq S Γ A B → TmEq S Γ t u B
    -- Transparent δ-unfolding (opaque and axiom have no δ-rule)
    | const_delta {d n : Nat} {Γ : Ctx d n} {c : DeclId} {A : Ty 0 0} {body : Tm 0 0} :
        CtxWf S Γ → S.lookup c = some ⟨A, .defDecl body⟩ →
        TmEq S Γ (.const c) body.closedShift A.closedShift
    -- Annotation computation
    | ann_beta {d n : Nat} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        TyWf S Γ A → HasType S Γ t A → TmEq S Γ (.ann t A) t A
    -- Unit typed η
    | unit_eta {d n : Nat} {Γ : Ctx d n} {t u : Tm d n} :
        HasType S Γ t .unit → HasType S Γ u .unit → TmEq S Γ t u .unit
    -- Bool β
    | boolRec_true {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TyWf S (.snoc Γ .bool) C →
        HasType S Γ u0 (C.tsubst1 .true) →
        HasType S Γ u1 (C.tsubst1 .false) →
        TmEq S Γ (.boolRec C .true u0 u1) u0 (C.tsubst1 .true)
    | boolRec_false {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)} {u0 u1 : Tm d n} :
        TyWf S (.snoc Γ .bool) C →
        HasType S Γ u0 (C.tsubst1 .true) →
        HasType S Γ u1 (C.tsubst1 .false) →
        TmEq S Γ (.boolRec C .false u0 u1) u1 (C.tsubst1 .false)
    -- Nat β
    | natRec_zero {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n} {s : Tm d (n + 2)} :
        TyWf S (.snoc Γ .nat) C →
        HasType S Γ z (C.tsubst1 .zero) →
        HasType S (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        TmEq S Γ (.natRec C z s .zero) z (C.tsubst1 .zero)
    | natRec_succ {d n : Nat} {Γ : Ctx d n} {C : Ty d (n + 1)} {z : Tm d n}
        {s : Tm d (n + 2)} {t : Tm d n} :
        TyWf S (.snoc Γ .nat) C →
        HasType S Γ z (C.tsubst1 .zero) →
        HasType S (.snoc (.snoc Γ .nat) C) s (C.tsubst TSub.natStep) →
        HasType S Γ t .nat →
        TmEq S Γ (.natRec C z s (.succ t)) (s.tsubst2 t (.natRec C z s t)) (C.tsubst1 (.succ t))
    -- Sum β
    | sumRec_inl {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {a : Tm d n} :
        TyWf S Γ A → TyWf S Γ B →
        TyWf S (.snoc Γ (.sum A B)) C →
        HasType S (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasType S (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasType S Γ a A →
        TmEq S Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) (C.tsubst1 (.inl a))
    | sumRec_inr {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {C : Ty d (n + 1)}
        {u v : Tm d (n + 1)} {b : Tm d n} :
        TyWf S Γ A → TyWf S Γ B →
        TyWf S (.snoc Γ (.sum A B)) C →
        HasType S (.snoc Γ A) u (C.tsubst TSub.inlSub) →
        HasType S (.snoc Γ B) v (C.tsubst TSub.inrSub) →
        HasType S Γ b B →
        TmEq S Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) (C.tsubst1 (.inr b))
    -- Π β & typed η
    | pi_beta {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)}
        {t : Tm d (n + 1)} {u : Tm d n} :
        TyWf S Γ A →
        HasType S (.snoc Γ A) t B →
        HasType S Γ u A →
        TmEq S Γ (.app (.lam A t) u) (t.tsubst1 u) (B.tsubst1 u)
    | pi_eta {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f g : Tm d n} :
        TyWf S Γ A →
        HasType S Γ f (.pi A B) →
        HasType S Γ g (.pi A B) →
        TmEq S (.snoc Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) B →
        TmEq S Γ f g (.pi A B)
    -- Σ β & typed η
    | sigma_fst_beta {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWf S Γ A →
        TyWf S (.snoc Γ A) B →
        HasType S Γ t A →
        HasType S Γ u (B.tsubst1 t) →
        TmEq S Γ (.fst (.pair t u)) t A
    | sigma_snd_beta {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t u : Tm d n} :
        TyWf S Γ A →
        TyWf S (.snoc Γ A) B →
        HasType S Γ t A →
        HasType S Γ u (B.tsubst1 t) →
        TmEq S Γ (.snd (.pair t u)) u (B.tsubst1 t)
    | sigma_eta {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p q : Tm d n} :
        HasType S Γ p (.sigma A B) →
        HasType S Γ q (.sigma A B) →
        TmEq S Γ (.fst p) (.fst q) A →
        TmEq S Γ (.snd p) (.snd q) (B.tsubst1 (.fst p)) →
        TmEq S Γ p q (.sigma A B)
    -- PathP β, endpoint equations, & typed η
    | papp_plam {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {t : Tm (d + 1) n}
        {a0 a1 : Tm d n} (r : Dim d) :
        TyWf S Γ.dshift A →
        HasType S Γ.dshift t A →
        TmEq S Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEq S Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        TmEq S Γ (.papp (.plam t) r) (t.dsubst1 r) (A.dsubst1 r)
    | papp_zero {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasType S Γ p (.pathP A a0 a1) →
        TmEq S Γ (.papp p .zero) a0 (A.dsubst1 .zero)
    | papp_one {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p : Tm d n} :
        HasType S Γ p (.pathP A a0 a1) →
        TmEq S Γ (.papp p .one) a1 (A.dsubst1 .one)
    | pathP_eta {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p q : Tm d n} :
        HasType S Γ p (.pathP A a0 a1) →
        HasType S Γ q (.pathP A a0 a1) →
        TmEq S Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) A →
        TmEq S Γ p q (.pathP A a0 a1)
    -- Congruences
    | emptyRec_cong {d n : Nat} {Γ : Ctx d n} {C C' : Ty d (n + 1)} {t t' : Tm d n} :
        TyEq S (.snoc Γ .empty) C C' →
        TmEq S Γ t t' .empty →
        TmEq S Γ (.emptyRec C t) (.emptyRec C' t') (C.tsubst1 t)
    | boolRec_cong {d n : Nat} {Γ : Ctx d n} {C C' : Ty d (n + 1)} {t t' u0 u0' u1 u1' : Tm d n} :
        TyEq S (.snoc Γ .bool) C C' →
        TmEq S Γ t t' .bool →
        TmEq S Γ u0 u0' (C.tsubst1 .true) →
        TmEq S Γ u1 u1' (C.tsubst1 .false) →
        TmEq S Γ (.boolRec C t u0 u1) (.boolRec C' t' u0' u1') (C.tsubst1 t)
    | succ_cong {d n : Nat} {Γ : Ctx d n} {t t' : Tm d n} :
        TmEq S Γ t t' .nat → TmEq S Γ (.succ t) (.succ t') .nat
    | natRec_cong {d n : Nat} {Γ : Ctx d n} {C C' : Ty d (n + 1)} {z z' : Tm d n}
        {s s' : Tm d (n + 2)} {t t' : Tm d n} :
        TyWf S (.snoc Γ .nat) C →
        TyEq S (.snoc Γ .nat) C C' →
        TmEq S Γ z z' (C.tsubst1 .zero) →
        TmEq S (.snoc (.snoc Γ .nat) C) s s' (C.tsubst TSub.natStep) →
        TmEq S Γ t t' .nat →
        TmEq S Γ (.natRec C z s t) (.natRec C' z' s' t') (C.tsubst1 t)
    | inl_cong {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {t t' : Tm d n} :
        TyWf S Γ A → TyWf S Γ B → TmEq S Γ t t' A →
        TmEq S Γ (.inl t) (.inl t') (.sum A B)
    | inr_cong {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {u u' : Tm d n} :
        TyWf S Γ A → TyWf S Γ B → TmEq S Γ u u' B →
        TmEq S Γ (.inr u) (.inr u') (.sum A B)
    | sumRec_cong {d n : Nat} {Γ : Ctx d n} {A B : Ty d n} {C C' : Ty d (n + 1)}
        {u u' v v' : Tm d (n + 1)} {t t' : Tm d n} :
        TyWf S Γ A → TyWf S Γ B →
        TyEq S (.snoc Γ (.sum A B)) C C' →
        TmEq S (.snoc Γ A) u u' (C.tsubst TSub.inlSub) →
        TmEq S (.snoc Γ B) v v' (C.tsubst TSub.inrSub) →
        TmEq S Γ t t' (.sum A B) →
        TmEq S Γ (.sumRec C u v t) (.sumRec C' u' v' t') (C.tsubst1 t)
    | lam_cong {d n : Nat} {Γ : Ctx d n} {A A' : Ty d n} {B : Ty d (n + 1)} {t t' : Tm d (n + 1)} :
        TyWf S Γ A →
        TyEq S Γ A A' →
        TmEq S (.snoc Γ A) t t' B →
        TmEq S Γ (.lam A t) (.lam A' t') (.pi A B)
    | app_cong {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f f' u u' : Tm d n} :
        TmEq S Γ f f' (.pi A B) →
        TmEq S Γ u u' A →
        TmEq S Γ (.app f u) (.app f' u') (B.tsubst1 u)
    | pair_cong {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t t' u u' : Tm d n} :
        TyWf S Γ A →
        TyWf S (.snoc Γ A) B →
        TmEq S Γ t t' A →
        TmEq S Γ u u' (B.tsubst1 t) →
        TmEq S Γ (.pair t u) (.pair t' u') (.sigma A B)
    | fst_cong {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n} :
        TmEq S Γ p p' (.sigma A B) → TmEq S Γ (.fst p) (.fst p') A
    | snd_cong {d n : Nat} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {p p' : Tm d n} :
        TmEq S Γ p p' (.sigma A B) → TmEq S Γ (.snd p) (.snd p') (B.tsubst1 (.fst p))
    | plam_cong {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {t t' : Tm (d + 1) n} {a0 a1 : Tm d n} :
        TyWf S Γ.dshift A →
        TmEq S Γ.dshift t t' A →
        TmEq S Γ (t.dsubst1 .zero) a0 (A.dsubst1 .zero) →
        TmEq S Γ (t.dsubst1 .one) a1 (A.dsubst1 .one) →
        TmEq S Γ (.plam t) (.plam t') (.pathP A a0 a1)
    | papp_cong {d n : Nat} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 p p' : Tm d n} (r : Dim d) :
        TmEq S Γ p p' (.pathP A a0 a1) →
        TmEq S Γ (.papp p r) (.papp p' r) (A.dsubst1 r)
    | ann_cong {d n : Nat} {Γ : Ctx d n} {t t' : Tm d n} {A A' : Ty d n} :
        TyEq S Γ A A' →
        TmEq S Γ t t' A →
        TmEq S Γ (.ann t A) (.ann t' A') A
end

/-! ## Global Signature Well-Formedness (`SigWf`) -/

/-- Well-formed global signature `⊢ S sig` (`rule-sheet.md` §1.3).
    Every declaration is checked in empty `(Ψ = 0, Γ = 0)` over strictly earlier declarations. -/
inductive SigWf : Sig → Prop where
  | nil : SigWf .nil
  | defDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} :
      SigWf S →
      TyWf S .nil A →
      HasType S .nil body A →
      SigWf (S.snoc ⟨A, .defDecl body⟩)
  | opaqueDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} :
      SigWf S →
      TyWf S .nil A →
      HasType S .nil body A →
      SigWf (S.snoc ⟨A, .opaqueDecl body⟩)
  | axiomDecl {S : Sig} {A : Ty 0 0} :
      SigWf S →
      TyWf S .nil A →
      SigWf (S.snoc ⟨A, .axiomDecl⟩)

end Feijoa.Rules
