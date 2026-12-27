module

public import Feijoa.Syntax
public import Feijoa.Rules.Cof

@[expose] public section

/-!
# Fragment `F1`–`F5c` Declarative Typing & Equality Judgments (`Feijoa.Rules.Judgments`)

Authoritative declarative specification of Fragments `F1`–`F5c` matching
`docs/design/rule-sheet.md` §§1–7: dependent path core, Cartesian cofibrations
and dependent Kan `com`/`fhcom`, predicative Tarski universes `U l`/`El`/`lift`
with declaration-level universe polymorphism (`Lvl`), `Glue`/`glueTm`/`unglue`,
Angiuli et al. §§2.11–2.12 `com` in `Glue` and `U l`, structural type-former
injectivity rules, built-in polymorphic `List A`, Circle HIT `S¹`, parameterized
HITs (`Susp A`, `Trunc A`), and Swan's Martin-Löf identity type `Id` with strict `J`.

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
def AssumptionFree (S : Sig) : Prop :=
  ∀ c d, S.lookup c = some d → d.kind ≠ .axiomDecl

theorem AssumptionFree.nil : AssumptionFree .nil :=
  fun _ _ h => by simp [Sig.lookup_nil] at h

theorem AssumptionFree.snoc {S : Sig} {d : Decl}
    (hS : AssumptionFree S) (hd : d.kind ≠ .axiomDecl) : AssumptionFree (S.snoc d) := by
  intro c d' hlook
  by_cases hc : c = S.len
  · subst hc
    rw [Sig.lookup_snoc_eq] at hlook
    cases hlook
    exact hd
  · rw [Sig.lookup_snoc_of_ne hc] at hlook
    exact hS c d' hlook

theorem AssumptionFree.of_snoc {S : Sig} {d : Decl}
    (h : AssumptionFree (S.snoc d)) : AssumptionFree S ∧ d.kind ≠ .axiomDecl :=
  ⟨fun c d' hlook => h c d' (Sig.lookup_snoc_of_some hlook),
   h S.len d (Sig.lookup_snoc_eq S d)⟩

@[simp] theorem AssumptionFree.nil_iff : AssumptionFree .nil ↔ True :=
  ⟨fun _ => trivial, fun _ => AssumptionFree.nil⟩

@[simp] theorem AssumptionFree.snoc_iff {S : Sig} {d : Decl} :
    AssumptionFree (S.snoc d) ↔ AssumptionFree S ∧ d.kind ≠ .axiomDecl :=
  ⟨AssumptionFree.of_snoc, fun ⟨hS, hd⟩ => hS.snoc hd⟩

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
    -- F3/F5b: Predicative Tarski universes, decoding, and Glue types
    | u {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TyWf S Φ Γ (.u l)
    | el {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → TyWf S Φ Γ (.el a)
    | glue {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        TyWf S Φ Γ (.glue φ T e B)
    -- F4: Built-in polymorphic List and Circle HIT S1
    | list {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ (.list A)
    | s1 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWf S Φ Γ → TyWf S Φ Γ .s1
    | susp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ (.susp A)
    | trunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ (.trunc A)
    -- F5c: Swan's Identity Type Id A a0 a1
    | id {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a0 a1 : Tm d n} :
        TyWf S Φ Γ A → HasType S Φ Γ a0 A → HasType S Φ Γ a1 A →
        TyWf S Φ Γ (.id A a0 a1)
    -- F6a: Set Quotient HIT Quot A R
    | quot {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)} :
        TyWf S Φ Γ A → TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyWf S Φ Γ (.quot A R)
    -- F6b: Homotopy Pushout HIT Pushout A B C f g
    | pushout {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TyWf S Φ Γ (.pushout A B C f g)

  /-- Term typing `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t : A`. -/
  inductive HasType (S : Sig) : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Ty d n → Prop where
    | var {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWf S Φ Γ → (x : Fin n) → HasType S Φ Γ (.var x) (Γ.lookup x)
    | const {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls : List Lvl} {decl : Decl} :
        CtxWf S Φ Γ → S.lookup c = some decl → ls.length = decl.levelParams →
        HasType S Φ Γ (.const c ls) (decl.ty.lsubst ls).closedShift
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
    | natLit {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (k : Nat) :
        CtxWf S Φ Γ → HasType S Φ Γ (.natLit k) .nat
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
        A.hasFhcom = true →
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasType S Φ Γ b A →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A →
        HasType S Φ Γ (.fhcom A r r' φ t b) A
    | ann {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n} {A : Ty d n} :
        TyWf S Φ Γ A → HasType S Φ Γ t A → HasType S Φ Γ (.ann t A) A
    -- F3/F5b: Universe codes, cumulative lifts, and Glue introduction/elimination
    | cEmpty {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → HasType S Φ Γ (.cEmpty l) (.u l)
    | cUnit {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → HasType S Φ Γ (.cUnit l) (.u l)
    | cBool {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → HasType S Φ Γ (.cBool l) (.u l)
    | cNat {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → HasType S Φ Γ (.cNat l) (.u l)
    | cU {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Lvl} :
        Lvl.Lt j l → CtxWf S Φ Γ → HasType S Φ Γ (.cU l j) (.u l)
    | cSum {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} {a b : Tm d n} :
        HasType S Φ Γ a (.u l1) → HasType S Φ Γ b (.u l2) →
        HasType S Φ Γ (.cSum a b) (.u (.lmax l1 l2))
    | cPi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) → HasType S Φ (.snoc Γ (.el a)) b (.u l2) →
        HasType S Φ Γ (.cPi a b) (.u (.lmax l1 l2))
    | cSigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) → HasType S Φ (.snoc Γ (.el a)) b (.u l2) →
        HasType S Φ Γ (.cSigma a b) (.u (.lmax l1 l2))
    | cPathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        HasType S Φ.dshift Γ.dshift a (.u l) →
        HasType S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        HasType S Φ Γ a1 (.el (a.dsubst1 .one)) →
        HasType S Φ Γ (.cPathP a a0 a1) (.u l)
    | cGlue {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {φ : Cof d} {t e b : Tm d n} :
        HasType S (φ :: Φ) Γ t (.u l) →
        HasType S Φ Γ b (.u l) →
        HasType S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        HasType S Φ Γ (.cGlue φ t e b) (.u l)
    | lift {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → HasType S Φ Γ (.lift a) (.u (.succ l))
    | glueTm {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e t a : Tm d n} :
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        HasType S (φ :: Φ) Γ t T →
        HasType S Φ Γ a B →
        TmEq S (φ :: Φ) Γ (.app (.fst e) t) a B →
        HasType S Φ Γ (.glueTm φ T e B t a) (.glue φ T e B)
    | unglue {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e g : Tm d n} :
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        HasType S Φ Γ g (.glue φ T e B) →
        HasType S Φ Γ (.unglue φ e B g) B
    -- F4: Built-in polymorphic List
    | nil {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWf S Φ Γ A → HasType S Φ Γ .nil (.list A)
    | cons {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {h t : Tm d n} :
        HasType S Φ Γ h A → HasType S Φ Γ t (.list A) → HasType S Φ Γ (.cons h t) (.list A)
    | listRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {C : Ty d (n + 1)}
        {z : Tm d n} {c : Tm d (n + 3)} {xs : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.list A)) C →
        HasType S Φ Γ z (C.tsubst1 .nil) →
        HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
          c (C.tsubst TSub.listStep) →
        HasType S Φ Γ xs (.list A) →
        HasType S Φ Γ (.listRec C z c xs) (C.tsubst1 xs)
    | cList {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → HasType S Φ Γ (.cList a) (.u l)
    -- F4: Circle HIT S1
    | base {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWf S Φ Γ → HasType S Φ Γ .base .s1
    | loop {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (r : Dim d) :
        CtxWf S Φ Γ → HasType S Φ Γ (.loop r) .s1
    | s1Rec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} {x : Tm d n} :
        TyWf S Φ (.snoc Γ .s1) C →
        HasType S Φ Γ b (C.tsubst1 .base) →
        HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) →
        TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) →
        TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) →
        HasType S Φ Γ x .s1 →
        HasType S Φ Γ (.s1Rec C b l x) (C.tsubst1 x)
    | cS1 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → HasType S Φ Γ (.cS1 l) (.u l)
    -- F5: Suspension HIT Susp A
    | north {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWf S Φ Γ A → HasType S Φ Γ .north (.susp A)
    | south {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} :
        TyWf S Φ Γ A → HasType S Φ Γ .south (.susp A)
    | merid {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a : Tm d n} (r : Dim d) :
        HasType S Φ Γ a A → HasType S Φ Γ (.merid a r) (.susp A)
    | suspRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)} {x : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.susp A)) C →
        HasType S Φ Γ nTerm (C.tsubst1 .north) →
        HasType S Φ Γ sTerm (C.tsubst1 .south) →
        HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift →
        HasType S Φ Γ x (.susp A) →
        HasType S Φ Γ (.suspRec C nTerm sTerm m x) (C.tsubst1 x)
    | coeSusp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ b (.susp (A.dsubst1 r)) →
        HasType S Φ Γ (.coeSusp A r r' b) (.susp (A.dsubst1 r'))
    | cSusp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → HasType S Φ Γ (.cSusp a) (.u l)
    -- F5: Propositional Truncation HIT Trunc A
    | inTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a : Tm d n} :
        HasType S Φ Γ a A → HasType S Φ Γ (.inTrunc a) (.trunc A)
    | squash {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {x y : Tm d n} (r : Dim d) :
        HasType S Φ Γ x (.trunc A) →
        HasType S Φ Γ y (.trunc A) →
        HasType S Φ Γ (.squash x y r) (.trunc A)
    | truncRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq x : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.trunc A)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) →
        HasType S Φ Γ sq (truncSqTy A C) →
        HasType S Φ Γ x (.trunc A) →
        HasType S Φ Γ (.truncRec C f sq x) (C.tsubst1 x)
    | coeTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ b (.trunc (A.dsubst1 r)) →
        HasType S Φ Γ (.coeTrunc A r r' b) (.trunc (A.dsubst1 r'))
    | cTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → HasType S Φ Γ (.cTrunc a) (.u l)
    -- F5c: Swan's Identity Type Id A a0 a1
    | idIn {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a0 a1 p : Tm d n}
        {φ : Cof d} :
        TyWf S Φ Γ A →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        HasType S Φ Γ p (.pathP A.dshift a0 a1) →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift →
        HasType S Φ Γ (.idIn φ p) (.id A a0 a1)
    | idRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm e : Tm d n} :
        TyWf S Φ Γ A →
        HasType S Φ Γ a0 A →
        TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C →
        HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)) →
        HasType S Φ Γ e (.id A a0 a1) →
        HasType S Φ Γ (.idRec A a0 C dTerm e) (C.tsubst2 a1 e)
    | coeId {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ.dshift Γ.dshift a0 A →
        HasType S Φ.dshift Γ.dshift a1 A →
        HasType S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        HasType S Φ Γ (.coeId A a0 a1 r r' b) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r'))
    | cId {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a0 a1 : Tm d n} :
        HasType S Φ Γ a (.u l) →
        HasType S Φ Γ a0 (.el a) →
        HasType S Φ Γ a1 (.el a) →
        HasType S Φ Γ (.cId a a0 a1) (.u l)
    -- F6a: Set Quotient HIT Quot A R
    | quotIn {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)} {a : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        HasType S Φ Γ a A →
        HasType S Φ Γ (.quotIn a) (.quot A R)
    | quotEq {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {a0 a1 rel : Tm d n} (r : Dim d) :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        HasType S Φ Γ rel (R.tsubst2 a0 a1) →
        HasType S Φ Γ (.quotEq a0 a1 rel r) (.quot A R)
    | quotTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {x y p q : Tm d n} (r s : Dim d) :
        HasType S Φ Γ x (.quot A R) →
        HasType S Φ Γ y (.quot A R) →
        HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        HasType S Φ Γ (.quotTrunc x y p q r s) (.quot A R)
    | quotRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr x : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyWf S Φ (.snoc Γ (.quot A R)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) →
        HasType S Φ Γ eq (quotEqTy A R C f) →
        HasType S Φ Γ tr (quotSetTy A R C) →
        HasType S Φ Γ x (.quot A R) →
        HasType S Φ Γ (.quotRec C f eq tr x) (C.tsubst1 x)
    | coeQuot {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        HasType S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        HasType S Φ Γ (.coeQuot A R r r' b) (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | cQuot {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {r : Tm d (n + 2)} :
        HasType S Φ Γ a (.u l1) →
        HasType S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2) →
        HasType S Φ Γ (.cQuot a r) (.u (.lmax l1 l2))
    -- F6b: Homotopy Pushout HIT Pushout A B C f g
    | inlP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g a : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        HasType S Φ Γ a A →
        HasType S Φ Γ (.inlP a) (.pushout A B C f g)
    | inrP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g b : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        HasType S Φ Γ b B →
        HasType S Φ Γ (.inrP b) (.pushout A B C f g)
    | glueP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g c : Tm d n} (r : Dim d) :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        HasType S Φ Γ c C →
        HasType S Φ Γ (.glueP f g c r) (.pushout A B C f g)
    | pushoutRec {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
        {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {x : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TyWf S Φ (.snoc Γ (.pushout A B C f g)) M →
        HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) →
        HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) →
        HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        HasType S Φ Γ x (.pushout A B C f g) →
        HasType S Φ Γ (.pushoutRec M fl fr fg x) (M.tsubst1 x)
    | coePushout {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        TyWf S Φ.dshift Γ.dshift C →
        HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        HasType S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        HasType S Φ Γ (.coePushout A B C f g r r' b)
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | cPushout {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 l3 : Lvl}
        {a b c f g : Tm d n} :
        HasType S Φ Γ a (.u l1) →
        HasType S Φ Γ b (.u l2) →
        HasType S Φ Γ c (.u l3) →
        HasType S Φ Γ f (.pi (.el c) (Ty.el a).tshift) →
        HasType S Φ Γ g (.pi (.el c) (Ty.el b).tshift) →
        HasType S Φ Γ (.cPushout a b c f g) (.u (.lmax l1 (.lmax l2 l3)))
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
    -- F3/F5b: Universe level congruence, Tarski El decoding, Glue face/congruence, and injectivity
    | u_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        CtxWf S Φ Γ → Lvl.Eqv l1 l2 → TyEq S Φ Γ (.u l1) (.u l2)
    | el_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a' : Tm d n} :
        TmEq S Φ Γ a a' (.u l) → TyEq S Φ Γ (.el a) (.el a')
    | el_cEmpty {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TyEq S Φ Γ (.el (.cEmpty l)) .empty
    | el_cUnit {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TyEq S Φ Γ (.el (.cUnit l)) .unit
    | el_cBool {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TyEq S Φ Γ (.el (.cBool l)) .bool
    | el_cNat {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TyEq S Φ Γ (.el (.cNat l)) .nat
    | el_cU {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Lvl} :
        Lvl.Lt j l → CtxWf S Φ Γ → TyEq S Φ Γ (.el (.cU l j)) (.u j)
    | el_cSum {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} {a b : Tm d n} :
        HasType S Φ Γ a (.u l1) → HasType S Φ Γ b (.u l2) →
        TyEq S Φ Γ (.el (.cSum a b)) (.sum (.el a) (.el b))
    | el_cPi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) → HasType S Φ (.snoc Γ (.el a)) b (.u l2) →
        TyEq S Φ Γ (.el (.cPi a b)) (.pi (.el a) (.el b))
    | el_cSigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) → HasType S Φ (.snoc Γ (.el a)) b (.u l2) →
        TyEq S Φ Γ (.el (.cSigma a b)) (.sigma (.el a) (.el b))
    | el_cPathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        HasType S Φ.dshift Γ.dshift a (.u l) →
        HasType S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        HasType S Φ Γ a1 (.el (a.dsubst1 .one)) →
        TyEq S Φ Γ (.el (.cPathP a a0 a1)) (.pathP (.el a) a0 a1)
    | el_cGlue {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {φ : Cof d} {t e b : Tm d n} :
        HasType S (φ :: Φ) Γ t (.u l) →
        HasType S Φ Γ b (.u l) →
        HasType S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        TyEq S Φ Γ (.el (.cGlue φ t e b)) (.glue φ (.el t) e (.el b))
    | el_lift {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → TyEq S Φ Γ (.el (.lift a)) (.el a)
    | glue_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e : Tm d n} :
        CofEntails Φ φ →
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        TyEq S Φ Γ (.glue φ T e B) T
    | glue_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 : Cof d} {T1 T2 B1 B2 : Ty d n} {e1 e2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TyEq S (φ1 :: Φ) Γ T1 T2 →
        TyEq S Φ Γ B1 B2 →
        TmEq S (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1) →
        TyEq S Φ Γ (.glue φ1 T1 e1 B1) (.glue φ2 T2 e2 B2)
    -- Structural type-former injectivity rules. The model satisfies them (`semTyAt_*_inj`).
    -- Sterling–Angiuli 2021 proves only the `Π` rules admissible, for a smaller theory.
    | sum_inj_l {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 B1 A2 B2 : Ty d n} :
        TyEq S Φ Γ (.sum A1 B1) (.sum A2 B2) → TyEq S Φ Γ A1 A2
    | sum_inj_r {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 B1 A2 B2 : Ty d n} :
        TyEq S Φ Γ (.sum A1 B1) (.sum A2 B2) → TyEq S Φ Γ B1 B2
    | pi_inj_dom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} :
        TyEq S Φ Γ (.pi A1 B1) (.pi A2 B2) → TyEq S Φ Γ A1 A2
    | pi_inj_cod {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} {a : Tm d n} :
        TyEq S Φ Γ (.pi A1 B1) (.pi A2 B2) →
        HasType S Φ Γ a A1 →
        TyEq S Φ Γ (B1.tsubst1 a) (B2.tsubst1 a)
    | sigma_inj_dom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} :
        TyEq S Φ Γ (.sigma A1 B1) (.sigma A2 B2) → TyEq S Φ Γ A1 A2
    | sigma_inj_cod {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {B1 B2 : Ty d (n + 1)} {a : Tm d n} :
        TyEq S Φ Γ (.sigma A1 B1) (.sigma A2 B2) →
        HasType S Φ Γ a A1 →
        TyEq S Φ Γ (B1.tsubst1 a) (B2.tsubst1 a)
    | pathP_inj_ty {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty (d + 1) n} {a0 a1 b0 b1 : Tm d n} (r : Dim d) :
        TyEq S Φ Γ (.pathP A1 a0 a1) (.pathP A2 b0 b1) →
        TyEq S Φ Γ (A1.dsubst1 r) (A2.dsubst1 r)
    | u_pred_inj {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        TyEq S Φ Γ (.u (.succ l1)) (.u (.succ l2)) → TyEq S Φ Γ (.u l1) (.u l2)
    | u_succ_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        TyEq S Φ Γ (.u l1) (.u l2) → TyEq S Φ Γ (.u (.succ l1)) (.u (.succ l2))
    | u_lmax_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l1' l2 l2' : Lvl} :
        TyEq S Φ Γ (.u l1) (.u l1') → TyEq S Φ Γ (.u l2) (.u l2') →
        TyEq S Φ Γ (.u (.lmax l1 l2)) (.u (.lmax l1' l2'))
    -- F4: List congruence, Tarski decoding, and injectivity
    | list {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} :
        TyEq S Φ Γ A A' → TyEq S Φ Γ (.list A) (.list A')
    | el_cList {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → TyEq S Φ Γ (.el (.cList a)) (.list (.el a))
    | list_inj {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n} :
        TyEq S Φ Γ (.list A1) (.list A2) → TyEq S Φ Γ A1 A2
    -- F4: Circle HIT S1 Tarski decoding
    | el_cS1 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TyEq S Φ Γ (.el (.cS1 l)) .s1
    -- F5: Suspension HIT Susp congruence, Tarski decoding, and injectivity
    | susp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} :
        TyEq S Φ Γ A A' → TyEq S Φ Γ (.susp A) (.susp A')
    | el_cSusp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → TyEq S Φ Γ (.el (.cSusp a)) (.susp (.el a))
    | susp_inj {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n} :
        TyEq S Φ Γ (.susp A1) (.susp A2) → TyEq S Φ Γ A1 A2
    -- F5: Propositional Truncation HIT Trunc congruence, Tarski decoding, and injectivity
    | trunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} :
        TyEq S Φ Γ A A' → TyEq S Φ Γ (.trunc A) (.trunc A')
    | el_cTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) → TyEq S Φ Γ (.el (.cTrunc a)) (.trunc (.el a))
    | trunc_inj {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A1 A2 : Ty d n} :
        TyEq S Φ Γ (.trunc A1) (.trunc A2) → TyEq S Φ Γ A1 A2
    -- F5c: Swan's Identity Type Id congruence, Tarski decoding, and injectivity
    | id {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {a0 a0' a1 a1' : Tm d n} :
        TyEq S Φ Γ A A' →
        TmEq S Φ Γ a0 a0' A →
        TmEq S Φ Γ a1 a1' A →
        TyEq S Φ Γ (.id A a0 a1) (.id A' a0' a1')
    | el_cId {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a0 a1 : Tm d n} :
        HasType S Φ Γ a (.u l) →
        HasType S Φ Γ a0 (.el a) →
        HasType S Φ Γ a1 (.el a) →
        TyEq S Φ Γ (.el (.cId a a0 a1)) (.id (.el a) a0 a1)
    | id_inj_ty {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {a0 a1 b0 b1 : Tm d n} :
        TyEq S Φ Γ (.id A1 a0 a1) (.id A2 b0 b1) → TyEq S Φ Γ A1 A2
    -- F6a: Set Quotient HIT Quot congruence, Tarski decoding, and injectivity
    | quot {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n} {R R' : Ty d (n + 2)} :
        TyWf S Φ Γ A →
        TyEq S Φ Γ A A' →
        TyEq S Φ (.snoc (.snoc Γ A) A.tshift) R R' →
        TyEq S Φ Γ (.quot A R) (.quot A' R')
    | el_cQuot {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {r : Tm d (n + 2)} :
        HasType S Φ Γ a (.u l1) →
        HasType S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2) →
        TyEq S Φ Γ (.el (.cQuot a r)) (.quot (.el a) (.el r))
    | quot_inj_A {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {R1 R2 : Ty d (n + 2)} :
        TyEq S Φ Γ (.quot A1 R1) (.quot A2 R2) → TyEq S Φ Γ A1 A2
    | quot_inj_R {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {R1 R2 : Ty d (n + 2)} {a0 a1 : Tm d n} :
        TyEq S Φ Γ (.quot A1 R1) (.quot A2 R2) →
        HasType S Φ Γ a0 A1 →
        HasType S Φ Γ a1 A1 →
        TyEq S Φ Γ (R1.tsubst2 a0 a1) (R2.tsubst2 a0 a1)
    -- F6b: Homotopy Pushout HIT Pushout congruence, Tarski decoding, and injectivity
    | pushout {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' B B' C C' : Ty d n} {f f' g g' : Tm d n} :
        TyEq S Φ Γ A A' →
        TyEq S Φ Γ B B' →
        TyEq S Φ Γ C C' →
        TmEq S Φ Γ f f' (.pi C A.tshift) →
        TmEq S Φ Γ g g' (.pi C B.tshift) →
        TyEq S Φ Γ (.pushout A B C f g) (.pushout A' B' C' f' g')
    | el_cPushout {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 l3 : Lvl}
        {a b c f g : Tm d n} :
        HasType S Φ Γ a (.u l1) →
        HasType S Φ Γ b (.u l2) →
        HasType S Φ Γ c (.u l3) →
        HasType S Φ Γ f (.pi (.el c) (Ty.el a).tshift) →
        HasType S Φ Γ g (.pi (.el c) (Ty.el b).tshift) →
        TyEq S Φ Γ (.el (.cPushout a b c f g)) (.pushout (.el a) (.el b) (.el c) f g)
    | pushout_inj_A {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n} :
        TyEq S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) → TyEq S Φ Γ A1 A2
    | pushout_inj_B {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n} :
        TyEq S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) → TyEq S Φ Γ B1 B2
    | pushout_inj_C {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n} :
        TyEq S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) → TyEq S Φ Γ C1 C2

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
    -- Transparent δ-unfolding (opaque and axiom have no δ-rule) & level-argument congruence
    | const_delta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls : List Lvl}
        {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
        CtxWf S Φ Γ → S.lookup c = some ⟨A, .defDecl body, u⟩ → ls.length = u →
        TmEq S Φ Γ (.const c ls) (body.lsubst ls).closedShift (A.lsubst ls).closedShift
    | const_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {c : DeclId} {ls1 ls2 : List Lvl}
        {decl : Decl} :
        CtxWf S Φ Γ → S.lookup c = some decl → ls1.length = decl.levelParams →
        Lvl.ListEqv ls1 ls2 →
        TmEq S Φ Γ (.const c ls1) (.const c ls2) (decl.ty.lsubst ls1).closedShift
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
    -- Numeric literals (`M10.0n`): a literal unfolds one `succ` at a time
    | natLit_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWf S Φ Γ → TmEq S Φ Γ (.natLit 0) .zero .nat
    | natLit_succ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (k : Nat) :
        CtxWf S Φ Γ → TmEq S Φ Γ (.natLit (k + 1)) (.succ (.natLit k)) .nat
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
    -- F3: Kan composition in Glue (§2.11) and U l (§2.12)
    | com_glue {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {α : Cof (d + 1)} {T B : Ty (d + 1) n} {e : Tm (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S (α :: Φ.dshift) Γ.dshift T →
        TyWf S Φ.dshift Γ.dshift B →
        HasType S (α :: Φ.dshift) Γ.dshift e (equivTy T B) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.glue α T e B) →
        HasType S Φ Γ b ((Ty.glue α T e B).dsubst1 r) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b ((Ty.glue α T e B).dsubst1 r) →
        TmEq S Φ Γ (.com (.glue α T e B) r r' φ t b)
          (comGlueReduct α T e B r r' φ t b) ((Ty.glue α T e B).dsubst1 r')
    | com_u {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {r r' : Dim d} {α : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        CtxWf S Φ Γ →
        HasType S (α.dshift :: Φ.dshift) Γ.dshift t (.u l) →
        HasType S Φ Γ b (.u l) →
        TmEq S (α :: Φ) Γ (t.dsubst1 r) b (.u l) →
        TmEq S Φ Γ (.com (.u l) r r' α t b) (comUReduct r r' α t b) (.u l)
    -- F3/F5b: Lift commutation equations
    | lift_cEmpty {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TmEq S Φ Γ (.lift (.cEmpty l)) (.cEmpty (.succ l)) (.u (.succ l))
    | lift_cUnit {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TmEq S Φ Γ (.lift (.cUnit l)) (.cUnit (.succ l)) (.u (.succ l))
    | lift_cBool {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TmEq S Φ Γ (.lift (.cBool l)) (.cBool (.succ l)) (.u (.succ l))
    | lift_cNat {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TmEq S Φ Γ (.lift (.cNat l)) (.cNat (.succ l)) (.u (.succ l))
    | lift_cU {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l j : Lvl} :
        Lvl.Lt j l → CtxWf S Φ Γ →
        TmEq S Φ Γ (.lift (.cU l j)) (.cU (.succ l) j) (.u (.succ l))
    | lift_cSum {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} {a b : Tm d n} :
        HasType S Φ Γ a (.u l1) → HasType S Φ Γ b (.u l2) →
        TmEq S Φ Γ (.lift (.cSum a b)) (.cSum (.lift a) (.lift b)) (.u (.succ (.lmax l1 l2)))
    | lift_cPi {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) → HasType S Φ (.snoc Γ (.el a)) b (.u l2) →
        TmEq S Φ Γ (.lift (.cPi a b)) (.cPi (.lift a) (.lift b)) (.u (.succ (.lmax l1 l2)))
    | lift_cSigma {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {b : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) → HasType S Φ (.snoc Γ (.el a)) b (.u l2) →
        TmEq S Φ Γ (.lift (.cSigma a b)) (.cSigma (.lift a) (.lift b)) (.u (.succ (.lmax l1 l2)))
    | lift_cPathP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {a : Tm (d + 1) n} {a0 a1 : Tm d n} :
        HasType S Φ.dshift Γ.dshift a (.u l) →
        HasType S Φ Γ a0 (.el (a.dsubst1 .zero)) →
        HasType S Φ Γ a1 (.el (a.dsubst1 .one)) →
        TmEq S Φ Γ (.lift (.cPathP a a0 a1)) (.cPathP (.lift a) a0 a1) (.u (.succ l))
    | lift_cGlue {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {φ : Cof d} {t e b : Tm d n} :
        HasType S (φ :: Φ) Γ t (.u l) →
        HasType S Φ Γ b (.u l) →
        HasType S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        TmEq S Φ Γ (.lift (.cGlue φ t e b)) (.cGlue φ (.lift t) e (.lift b)) (.u (.succ l))
    -- F3: cGlue / glueTm / unglue face, β, and typed η equations
    | cGlue_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {φ : Cof d} {t e b : Tm d n} :
        CofEntails Φ φ →
        HasType S (φ :: Φ) Γ t (.u l) →
        HasType S Φ Γ b (.u l) →
        HasType S (φ :: Φ) Γ e (equivTy (.el t) (.el b)) →
        TmEq S Φ Γ (.cGlue φ t e b) t (.u l)
    | glueTm_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e t a : Tm d n} :
        CofEntails Φ φ →
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        HasType S (φ :: Φ) Γ t T →
        HasType S Φ Γ a B →
        TmEq S (φ :: Φ) Γ (.app (.fst e) t) a B →
        TmEq S Φ Γ (.glueTm φ T e B t a) t (.glue φ T e B)
    | unglue_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e g : Tm d n} :
        CofEntails Φ φ →
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        HasType S Φ Γ g (.glue φ T e B) →
        TmEq S Φ Γ (.unglue φ e B g) (.app (.fst e) g) B
    | unglue_beta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e t a : Tm d n} :
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        HasType S (φ :: Φ) Γ t T →
        HasType S Φ Γ a B →
        TmEq S (φ :: Φ) Γ (.app (.fst e) t) a B →
        TmEq S Φ Γ (.unglue φ e B (.glueTm φ T e B t a)) a B
    | glue_eta {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ : Cof d} {T B : Ty d n} {e g1 g2 : Tm d n} :
        TyWf S (φ :: Φ) Γ T →
        TyWf S Φ Γ B →
        HasType S (φ :: Φ) Γ e (equivTy T B) →
        HasType S Φ Γ g1 (.glue φ T e B) →
        HasType S Φ Γ g2 (.glue φ T e B) →
        TmEq S (φ :: Φ) Γ g1 g2 T →
        TmEq S Φ Γ (.unglue φ e B g1) (.unglue φ e B g2) B →
        TmEq S Φ Γ g1 g2 (.glue φ T e B)
    -- Formal homogeneous composition (`fhcom`) equations & eliminator rules
    | fhcom_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.hasFhcom = true →
        CofEntails Φ (.ceq r r') →
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t A.dshift →
        HasType S Φ Γ b A →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b A →
        TmEq S Φ Γ (.fhcom A r r' φ t b) b A
    | fhcom_face {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        A.hasFhcom = true →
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
        A.hasFhcom = true →
        A'.hasFhcom = true →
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
    -- F3/F5b congruences
    | cEmpty_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        CtxWf S Φ Γ → Lvl.Eqv l1 l2 → TmEq S Φ Γ (.cEmpty l1) (.cEmpty l2) (.u l1)
    | cUnit_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        CtxWf S Φ Γ → Lvl.Eqv l1 l2 → TmEq S Φ Γ (.cUnit l1) (.cUnit l2) (.u l1)
    | cBool_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        CtxWf S Φ Γ → Lvl.Eqv l1 l2 → TmEq S Φ Γ (.cBool l1) (.cBool l2) (.u l1)
    | cNat_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        CtxWf S Φ Γ → Lvl.Eqv l1 l2 → TmEq S Φ Γ (.cNat l1) (.cNat l2) (.u l1)
    | cU_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 j1 j2 : Lvl} :
        CtxWf S Φ Γ → Lvl.Lt j1 l1 → Lvl.Eqv l1 l2 → Lvl.Eqv j1 j2 →
        TmEq S Φ Γ (.cU l1 j1) (.cU l2 j2) (.u l1)
    | cSum_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a a' b b' : Tm d n} :
        TmEq S Φ Γ a a' (.u l1) → TmEq S Φ Γ b b' (.u l2) →
        TmEq S Φ Γ (.cSum a b) (.cSum a' b') (.u (.lmax l1 l2))
    | cPi_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a a' : Tm d n} {b b' : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) →
        TmEq S Φ Γ a a' (.u l1) →
        TmEq S Φ (.snoc Γ (.el a)) b b' (.u l2) →
        TmEq S Φ Γ (.cPi a b) (.cPi a' b') (.u (.lmax l1 l2))
    | cSigma_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a a' : Tm d n} {b b' : Tm d (n + 1)} :
        HasType S Φ Γ a (.u l1) →
        TmEq S Φ Γ a a' (.u l1) →
        TmEq S Φ (.snoc Γ (.el a)) b b' (.u l2) →
        TmEq S Φ Γ (.cSigma a b) (.cSigma a' b') (.u (.lmax l1 l2))
    | cPathP_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {a a' : Tm (d + 1) n} {a0 a0' a1 a1' : Tm d n} :
        TmEq S Φ.dshift Γ.dshift a a' (.u l) →
        TmEq S Φ Γ a0 a0' (.el (a.dsubst1 .zero)) →
        TmEq S Φ Γ a1 a1' (.el (a.dsubst1 .one)) →
        TmEq S Φ Γ (.cPathP a a0 a1) (.cPathP a' a0' a1') (.u l)
    | cGlue_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl}
        {φ1 φ2 : Cof d} {t1 t2 e1 e2 b1 b2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TmEq S (φ1 :: Φ) Γ t1 t2 (.u l) →
        TmEq S Φ Γ b1 b2 (.u l) →
        TmEq S (φ1 :: Φ) Γ e1 e2 (equivTy (.el t1) (.el b1)) →
        TmEq S Φ Γ (.cGlue φ1 t1 e1 b1) (.cGlue φ2 t2 e2 b2) (.u l)
    | lift_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a' : Tm d n} :
        TmEq S Φ Γ a a' (.u l) → TmEq S Φ Γ (.lift a) (.lift a') (.u (.succ l))
    | glueTm_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 : Cof d} {T1 T2 B1 B2 : Ty d n} {e1 e2 t1 t2 a1 a2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TyEq S (φ1 :: Φ) Γ T1 T2 →
        TyEq S Φ Γ B1 B2 →
        TmEq S (φ1 :: Φ) Γ e1 e2 (equivTy T1 B1) →
        TmEq S (φ1 :: Φ) Γ t1 t2 T1 →
        TmEq S Φ Γ a1 a2 B1 →
        TmEq S (φ1 :: Φ) Γ (.app (.fst e1) t1) a1 B1 →
        TmEq S Φ Γ (.glueTm φ1 T1 e1 B1 t1 a1) (.glueTm φ2 T2 e2 B2 t2 a2) (.glue φ1 T1 e1 B1)
    | unglue_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {φ1 φ2 : Cof d} {T B1 B2 : Ty d n} {e1 e2 g1 g2 : Tm d n} :
        CofEq Φ φ1 φ2 →
        TyWf S (φ1 :: Φ) Γ T →
        TyEq S Φ Γ B1 B2 →
        TmEq S (φ1 :: Φ) Γ e1 e2 (equivTy T B1) →
        TmEq S Φ Γ g1 g2 (.glue φ1 T e1 B1) →
        TmEq S Φ Γ (.unglue φ1 e1 B1 g1) (.unglue φ2 e2 B2 g2) B1
    -- F4: Built-in polymorphic List β, Kan com/fhcom, lift, and congruences
    | listRec_nil {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {C : Ty d (n + 1)}
        {z : Tm d n} {c : Tm d (n + 3)} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.list A)) C →
        HasType S Φ Γ z (C.tsubst1 .nil) →
        HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
          c (C.tsubst TSub.listStep) →
        TmEq S Φ Γ (.listRec C z c .nil) z (C.tsubst1 .nil)
    | listRec_cons {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {C : Ty d (n + 1)}
        {z : Tm d n} {c : Tm d (n + 3)} {h t : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.list A)) C →
        HasType S Φ Γ z (C.tsubst1 .nil) →
        HasType S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
          c (C.tsubst TSub.listStep) →
        HasType S Φ Γ h A →
        HasType S Φ Γ t (.list A) →
        TmEq S Φ Γ (.listRec C z c (.cons h t))
          (c.tsubst3 h t (.listRec C z c t)) (C.tsubst1 (.cons h t))
    | com_list_nil {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.list A) →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t .nil (.list A) →
        HasType S Φ Γ b (.list (A.dsubst1 r)) →
        TmEq S Φ Γ b .nil (.list (A.dsubst1 r)) →
        TmEq S Φ Γ (.com (.list A) r r' φ t b) .nil (.list (A.dsubst1 r'))
    | com_list_cons {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {t th tt : Tm (d + 1) n} {b bh bt : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.list A) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift th A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift tt (.list A) →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t (.cons th tt) (.list A) →
        HasType S Φ Γ b (.list (A.dsubst1 r)) →
        HasType S Φ Γ bh (A.dsubst1 r) →
        HasType S Φ Γ bt (.list (A.dsubst1 r)) →
        TmEq S Φ Γ b (.cons bh bt) (.list (A.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.list (A.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (th.dsubst1 r) bh (A.dsubst1 r) →
        TmEq S (φ :: Φ) Γ (tt.dsubst1 r) bt (.list (A.dsubst1 r)) →
        TmEq S Φ Γ (.com (.list A) r r' φ t b)
          (.cons (.com A r r' φ th bh) (.com (.list A) r r' φ tt bt))
          (.list (A.dsubst1 r'))
    | fhcom_nil {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.list A).dshift →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t .nil (Ty.list A).dshift →
        HasType S Φ Γ b (.list A) →
        TmEq S Φ Γ b .nil (.list A) →
        TmEq S Φ Γ (.fhcom (.list A) r r' φ t b) .nil (.list A)
    | fhcom_cons {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty d n} {r r' : Dim d} {φ : Cof d}
        {t th tt : Tm (d + 1) n} {b bh bt : Tm d n} :
        TyWf S Φ Γ A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (Ty.list A).dshift →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift th A.dshift →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift tt (Ty.list A).dshift →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift t (.cons th tt) (Ty.list A).dshift →
        HasType S Φ Γ b (.list A) →
        HasType S Φ Γ bh A →
        HasType S Φ Γ bt (.list A) →
        TmEq S Φ Γ b (.cons bh bt) (.list A) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) b (.list A) →
        TmEq S (φ :: Φ) Γ (th.dsubst1 r) bh A →
        TmEq S (φ :: Φ) Γ (tt.dsubst1 r) bt (.list A) →
        TmEq S Φ Γ (.fhcom (.list A) r r' φ t b)
          (.cons (.com A.dshift r r' φ th bh) (.fhcom (.list A) r r' φ tt bt)) (.list A)
    | lift_cList {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) →
        TmEq S Φ Γ (.lift (.cList a)) (.cList (.lift a)) (.u (.succ l))
    | cons_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {h h' t t' : Tm d n} :
        TmEq S Φ Γ h h' A →
        TmEq S Φ Γ t t' (.list A) →
        TmEq S Φ Γ (.cons h t) (.cons h' t') (.list A)
    | listRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C C' : Ty d (n + 1)} {z z' : Tm d n} {c c' : Tm d (n + 3)} {xs xs' : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.list A)) C →
        TyEq S Φ (.snoc Γ (.list A)) C C' →
        TmEq S Φ Γ z z' (C.tsubst1 .nil) →
        TmEq S Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C.tren TRen.listMotive))
          c c' (C.tsubst TSub.listStep) →
        TmEq S Φ Γ xs xs' (.list A) →
        TmEq S Φ Γ (.listRec C z c xs) (.listRec C' z' c' xs') (C.tsubst1 xs)
    | cList_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a' : Tm d n} :
        TmEq S Φ Γ a a' (.u l) → TmEq S Φ Γ (.cList a) (.cList a') (.u l)
    -- F4: Circle HIT S1 boundaries, β/fhcom computation, lift, and congruences
    | loop_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWf S Φ Γ → TmEq S Φ Γ (.loop .zero) .base .s1
    | loop_one {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} :
        CtxWf S Φ Γ → TmEq S Φ Γ (.loop .one) .base .s1
    | loop_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {r r' : Dim d} :
        CtxWf S Φ Γ → CofEntails Φ (.ceq r r') → TmEq S Φ Γ (.loop r) (.loop r') .s1
    | s1Rec_base {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} :
        TyWf S Φ (.snoc Γ .s1) C →
        HasType S Φ Γ b (C.tsubst1 .base) →
        HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) →
        TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) →
        TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) →
        TmEq S Φ Γ (.s1Rec C b l .base) b (C.tsubst1 .base)
    | s1Rec_loop {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n} (r : Dim d) :
        TyWf S Φ (.snoc Γ .s1) C →
        HasType S Φ Γ b (C.tsubst1 .base) →
        HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) →
        TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) →
        TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) →
        TmEq S Φ Γ (.s1Rec C b l (.loop r)) (l.dsubst1 r) (C.tsubst1 (.loop r))
    | s1Rec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {C : Ty d (n + 1)} {b : Tm d n} {l : Tm (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TyWf S Φ (.snoc Γ .s1) C →
        HasType S Φ Γ b (C.tsubst1 .base) →
        HasType S Φ.dshift Γ.dshift l (C.dshift.tsubst1 (.loop (.var 0))) →
        TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) →
        TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t .s1 →
        HasType S Φ Γ a .s1 →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) a .s1 →
        TmEq S Φ Γ (.s1Rec C b l (.fhcom .s1 r r' φ t a))
          (s1RecFhcomReduct C b l r r' φ t a) (C.tsubst1 (.fhcom .s1 r r' φ t a))
    | lift_cS1 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} (l : Lvl) :
        CtxWf S Φ Γ → TmEq S Φ Γ (.lift (.cS1 l)) (.cS1 (.succ l)) (.u (.succ l))
    | cS1_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl} :
        CtxWf S Φ Γ → Lvl.Eqv l1 l2 → TmEq S Φ Γ (.cS1 l1) (.cS1 l2) (.u l1)
    | s1Rec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {C C' : Ty d (n + 1)} {b b' : Tm d n} {l l' : Tm (d + 1) n} {x x' : Tm d n} :
        TyWf S Φ (.snoc Γ .s1) C →
        TyEq S Φ (.snoc Γ .s1) C C' →
        TmEq S Φ Γ b b' (C.tsubst1 .base) →
        TmEq S Φ.dshift Γ.dshift l l' (C.dshift.tsubst1 (.loop (.var 0))) →
        TmEq S Φ Γ (l.dsubst1 .zero) b (C.tsubst1 .base) →
        TmEq S Φ Γ (l.dsubst1 .one) b (C.tsubst1 .base) →
        TmEq S Φ Γ x x' .s1 →
        TmEq S Φ Γ (.s1Rec C b l x) (.s1Rec C' b' l' x') (C.tsubst1 x)
    -- F5: Suspension HIT Susp boundaries, β/fhcom/coeSusp/com computation, lift, and congruences
    | merid_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a : Tm d n} :
        HasType S Φ Γ a A → TmEq S Φ Γ (.merid a .zero) .north (.susp A)
    | merid_one {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a : Tm d n} :
        HasType S Φ Γ a A → TmEq S Φ Γ (.merid a .one) .south (.susp A)
    | merid_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {a a' : Tm d n} {r r' : Dim d} :
        TmEq S Φ Γ a a' A → CofEntails Φ (.ceq r r') →
        TmEq S Φ Γ (.merid a r) (.merid a' r') (.susp A)
    | suspRec_north {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.susp A)) C →
        HasType S Φ Γ nTerm (C.tsubst1 .north) →
        HasType S Φ Γ sTerm (C.tsubst1 .south) →
        HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift →
        TmEq S Φ Γ (.suspRec C nTerm sTerm m .north) nTerm (C.tsubst1 .north)
    | suspRec_south {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.susp A)) C →
        HasType S Φ Γ nTerm (C.tsubst1 .north) →
        HasType S Φ Γ sTerm (C.tsubst1 .south) →
        HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift →
        TmEq S Φ Γ (.suspRec C nTerm sTerm m .south) sTerm (C.tsubst1 .south)
    | suspRec_merid {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)}
        {a : Tm d n} (r : Dim d) :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.susp A)) C →
        HasType S Φ Γ nTerm (C.tsubst1 .north) →
        HasType S Φ Γ sTerm (C.tsubst1 .south) →
        HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift →
        HasType S Φ Γ a A →
        TmEq S Φ Γ (.suspRec C nTerm sTerm m (.merid a r)) ((m.dsubst1 r).tsubst1 a) (C.tsubst1 (.merid a r))
    | suspRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {nTerm sTerm : Tm d n} {m : Tm (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.susp A)) C →
        HasType S Φ Γ nTerm (C.tsubst1 .north) →
        HasType S Φ Γ sTerm (C.tsubst1 .south) →
        HasType S Φ.dshift (.snoc Γ.dshift A.dshift) m (C.dshift.tsubst TSub.suspMerid) →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.susp A.dshift) →
        HasType S Φ Γ a (.susp A) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.susp A) →
        TmEq S Φ Γ (.suspRec C nTerm sTerm m (.fhcom (.susp A) r r' φ t a))
          (suspRecFhcomReduct A C nTerm sTerm m r r' φ t a) (C.tsubst1 (.fhcom (.susp A) r r' φ t a))
    | suspRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C C' : Ty d (n + 1)} {nTerm nTerm' sTerm sTerm' : Tm d n}
        {m m' : Tm (d + 1) (n + 1)} {x x' : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.susp A)) C →
        TyEq S Φ (.snoc Γ (.susp A)) C C' →
        TmEq S Φ Γ nTerm nTerm' (C.tsubst1 .north) →
        TmEq S Φ Γ sTerm sTerm' (C.tsubst1 .south) →
        TmEq S Φ.dshift (.snoc Γ.dshift A.dshift) m m' (C.dshift.tsubst TSub.suspMerid) →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift →
        TmEq S Φ (.snoc Γ A) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift →
        TmEq S Φ Γ x x' (.susp A) →
        TmEq S Φ Γ (.suspRec C nTerm sTerm m x) (.suspRec C' nTerm' sTerm' m' x') (C.tsubst1 x)
    | coeSusp_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {b : Tm d n} :
        CofEntails Φ (.ceq r r') →
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ b (.susp (A.dsubst1 r)) →
        TmEq S Φ Γ (.coeSusp A r r' b) b (.susp (A.dsubst1 r'))
    | coeSusp_north {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} :
        TyWf S Φ.dshift Γ.dshift A →
        TmEq S Φ Γ (.coeSusp A r r' .north) .north (.susp (A.dsubst1 r'))
    | coeSusp_south {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} :
        TyWf S Φ.dshift Γ.dshift A →
        TmEq S Φ Γ (.coeSusp A r r' .south) .south (.susp (A.dsubst1 r'))
    | coeSusp_merid {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' s : Dim d} {a : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ a (A.dsubst1 r) →
        TmEq S Φ Γ (.coeSusp A r r' (.merid a s)) (.merid (Tm.coe A r r' a) s) (.susp (A.dsubst1 r'))
    | coeSusp_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.susp (A.dsubst1 r).dshift) →
        HasType S Φ Γ c (.susp (A.dsubst1 r)) →
        TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.susp (A.dsubst1 r)) →
        TmEq S Φ Γ (.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c))
          (coeSuspFhcomReduct A r r' s s' ψ v c) (.susp (A.dsubst1 r'))
    | coeSusp_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
        {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n} :
        TyEq S Φ.dshift Γ.dshift A A' →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        TmEq S Φ Γ b1 b2 (.susp (A.dsubst1 r1)) →
        TmEq S Φ Γ (.coeSusp A r1 r1' b1) (.coeSusp A' r2 r2' b2) (.susp (A.dsubst1 r1'))
    | com_susp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.susp A) →
        HasType S Φ Γ b (.susp (A.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.susp (A.dsubst1 r)) →
        TmEq S Φ Γ (.com (.susp A) r r' φ u b) (comSuspReduct A r r' φ u b) (.susp (A.dsubst1 r'))
    | lift_cSusp {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) →
        TmEq S Φ Γ (.lift (.cSusp a)) (.cSusp (.lift a)) (.u (.succ l))
    | cSusp_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a' : Tm d n} :
        TmEq S Φ Γ a a' (.u l) → TmEq S Φ Γ (.cSusp a) (.cSusp a') (.u l)
    -- F5: Propositional Truncation HIT Trunc boundaries, β/fhcom/coeTrunc/com computation, lift, and congruences
    | inTrunc_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a a' : Tm d n} :
        TmEq S Φ Γ a a' A → TmEq S Φ Γ (.inTrunc a) (.inTrunc a') (.trunc A)
    | squash_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {x y : Tm d n} :
        HasType S Φ Γ x (.trunc A) → HasType S Φ Γ y (.trunc A) →
        TmEq S Φ Γ (.squash x y .zero) x (.trunc A)
    | squash_one {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {x y : Tm d n} :
        HasType S Φ Γ x (.trunc A) → HasType S Φ Γ y (.trunc A) →
        TmEq S Φ Γ (.squash x y .one) y (.trunc A)
    | squash_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {x x' y y' : Tm d n} {r r' : Dim d} :
        TmEq S Φ Γ x x' (.trunc A) →
        TmEq S Φ Γ y y' (.trunc A) →
        CofEntails Φ (.ceq r r') →
        TmEq S Φ Γ (.squash x y r) (.squash x' y' r') (.trunc A)
    | truncRec_inTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq a : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.trunc A)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) →
        HasType S Φ Γ sq (truncSqTy A C) →
        HasType S Φ Γ a A →
        TmEq S Φ Γ (.truncRec C f sq (.inTrunc a)) (f.tsubst1 a) (C.tsubst1 (.inTrunc a))
    | truncRec_squash {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq x y : Tm d n} (r : Dim d) :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.trunc A)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) →
        HasType S Φ Γ sq (truncSqTy A C) →
        HasType S Φ Γ x (.trunc A) →
        HasType S Φ Γ y (.trunc A) →
        TmEq S Φ Γ (.truncRec C f sq (.squash x y r))
          (truncRecSquashReduct C f sq x y r) (C.tsubst1 (.squash x y r))
    | truncRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {sq : Tm d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.trunc A)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.inTruncSub) →
        HasType S Φ Γ sq (truncSqTy A C) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.trunc A.dshift) →
        HasType S Φ Γ a (.trunc A) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.trunc A) →
        TmEq S Φ Γ (.truncRec C f sq (.fhcom (.trunc A) r r' φ t a))
          (truncRecFhcomReduct A C f sq r r' φ t a) (C.tsubst1 (.fhcom (.trunc A) r r' φ t a))
    | truncRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n}
        {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)} {sq sq' x x' : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc Γ (.trunc A)) C →
        TyEq S Φ (.snoc Γ (.trunc A)) C C' →
        TmEq S Φ (.snoc Γ A) f f' (C.tsubst TSub.inTruncSub) →
        TmEq S Φ Γ sq sq' (truncSqTy A C) →
        TmEq S Φ Γ x x' (.trunc A) →
        TmEq S Φ Γ (.truncRec C f sq x) (.truncRec C' f' sq' x') (C.tsubst1 x)
    | coeTrunc_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {b : Tm d n} :
        CofEntails Φ (.ceq r r') →
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ b (.trunc (A.dsubst1 r)) →
        TmEq S Φ Γ (.coeTrunc A r r' b) b (.trunc (A.dsubst1 r'))
    | coeTrunc_inTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {a : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ a (A.dsubst1 r) →
        TmEq S Φ Γ (.coeTrunc A r r' (.inTrunc a)) (.inTrunc (Tm.coe A r r' a)) (.trunc (A.dsubst1 r'))
    | coeTrunc_squash {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' s : Dim d} {x y : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ Γ x (.trunc (A.dsubst1 r)) →
        HasType S Φ Γ y (.trunc (A.dsubst1 r)) →
        TmEq S Φ Γ (.coeTrunc A r r' (.squash x y s))
          (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s) (.trunc (A.dsubst1 r'))
    | coeTrunc_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' s s' : Dim d} {ψ : Cof d} {v : Tm (d + 1) n} {c : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.trunc (A.dsubst1 r).dshift) →
        HasType S Φ Γ c (.trunc (A.dsubst1 r)) →
        TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.trunc (A.dsubst1 r)) →
        TmEq S Φ Γ (.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c))
          (coeTruncFhcomReduct A r r' s s' ψ v c) (.trunc (A.dsubst1 r'))
    | coeTrunc_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty (d + 1) n}
        {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n} :
        TyEq S Φ.dshift Γ.dshift A A' →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        TmEq S Φ Γ b1 b2 (.trunc (A.dsubst1 r1)) →
        TmEq S Φ Γ (.coeTrunc A r1 r1' b1) (.coeTrunc A' r2 r2' b2) (.trunc (A.dsubst1 r1'))
    | com_trunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty (d + 1) n}
        {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.trunc A) →
        HasType S Φ Γ b (.trunc (A.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.trunc (A.dsubst1 r)) →
        TmEq S Φ Γ (.com (.trunc A) r r' φ u b) (comTruncReduct A r r' φ u b) (.trunc (A.dsubst1 r'))
    | lift_cTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a : Tm d n} :
        HasType S Φ Γ a (.u l) →
        TmEq S Φ Γ (.lift (.cTrunc a)) (.cTrunc (.lift a)) (.u (.succ l))
    | cTrunc_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a' : Tm d n} :
        TmEq S Φ Γ a a' (.u l) → TmEq S Φ Γ (.cTrunc a) (.cTrunc a') (.u l)
    -- F5c: Swan's Identity Type Id injectivity, J/fhcom/coeId/com computation, lift, and congruences
    | id_inj_left {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {a0 a1 b0 b1 : Tm d n} :
        TyEq S Φ Γ (.id A1 a0 a1) (.id A2 b0 b1) → TmEq S Φ Γ a0 b0 A1
    | id_inj_right {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 : Ty d n} {a0 a1 b0 b1 : Tm d n} :
        TyEq S Φ Γ (.id A1 a0 a1) (.id A2 b0 b1) → TmEq S Φ Γ a1 b1 A1
    | idIn_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {a0 a1 p1 p2 : Tm d n}
        {φ1 φ2 : Cof d} :
        TyWf S Φ Γ A →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        CofEq Φ φ1 φ2 →
        TmEq S Φ Γ p1 p2 (.pathP A.dshift a0 a1) →
        TmEq S (φ1.dshift :: Φ.dshift) Γ.dshift (.papp p1.dshift (.var 0)) a0.dshift A.dshift →
        TmEq S Φ Γ (.idIn φ1 p1) (.idIn φ2 p2) (.id A a0 a1)
    | idRec_idIn {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm p : Tm d n} {φ : Cof d} :
        TyWf S Φ Γ A →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C →
        HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)) →
        HasType S Φ Γ p (.pathP A.dshift a0 a1) →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift →
        TmEq S Φ Γ (.idRec A a0 C dTerm (.idIn φ p))
          (idRecIdInReduct A a0 C dTerm φ p) (C.tsubst2 a1 (.idIn φ p))
    | idRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty d n} {a0 a1 : Tm d n} {C : Ty d (n + 2)} {dTerm : Tm d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TyWf S Φ Γ A →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C →
        HasType S Φ Γ dTerm (C.tsubst2 a0 (.reflId a0)) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.id A.dshift a0.dshift a1.dshift) →
        HasType S Φ Γ a (.id A a0 a1) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.id A a0 a1) →
        TmEq S Φ Γ (.idRec A a0 C dTerm (.fhcom (.id A a0 a1) r r' φ t a))
          (idRecFhcomReduct A a0 a1 C dTerm r r' φ t a)
          (C.tsubst2 a1 (.fhcom (.id A a0 a1) r r' φ t a))
    | idRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' : Ty d n} {a0 a0' a1 : Tm d n} {C C' : Ty d (n + 2)} {dTerm dTerm' e e' : Tm d n} :
        TyWf S Φ Γ A →
        TyEq S Φ Γ A A' →
        HasType S Φ Γ a0 A →
        TmEq S Φ Γ a0 a0' A →
        TyWf S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C →
        TyEq S Φ (.snoc (.snoc Γ A) (.id A.tshift a0.tshift (.var 0))) C C' →
        TmEq S Φ Γ dTerm dTerm' (C.tsubst2 a0 (.reflId a0)) →
        TmEq S Φ Γ e e' (.id A a0 a1) →
        TmEq S Φ Γ (.idRec A a0 C dTerm e) (.idRec A' a0' C' dTerm' e') (C.tsubst2 a1 e)
    | coeId_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        CofEntails Φ (.ceq r r') →
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ.dshift Γ.dshift a0 A →
        HasType S Φ.dshift Γ.dshift a1 A →
        HasType S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        TmEq S Φ Γ (.coeId A a0 a1 r r' b) b (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r'))
    | coeId_idIn {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d} {p : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ.dshift Γ.dshift a0 A →
        HasType S Φ.dshift Γ.dshift a1 A →
        HasType S Φ Γ p (.pathP (A.dsubst1 r).dshift (a0.dsubst1 r) (a1.dsubst1 r)) →
        TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) (a0.dsubst1 r).dshift (A.dsubst1 r).dshift →
        TmEq S Φ Γ (.coeId A a0 a1 r r' (.idIn φ p))
          (coeIdIdInReduct A a0 a1 r r' φ p) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r'))
    | coeId_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
        {v : Tm (d + 1) n} {c : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ.dshift Γ.dshift a0 A →
        HasType S Φ.dshift Γ.dshift a1 A →
        HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
          (.id (A.dsubst1 r).dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift) →
        HasType S Φ Γ c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        TmEq S Φ Γ (.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c))
          (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r'))
    | coeId_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' : Ty (d + 1) n} {a0 a0' a1 a1' : Tm (d + 1) n}
        {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n} :
        TyEq S Φ.dshift Γ.dshift A A' →
        TmEq S Φ.dshift Γ.dshift a0 a0' A →
        TmEq S Φ.dshift Γ.dshift a1 a1' A →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        TmEq S Φ Γ b1 b2 (.id (A.dsubst1 r1) (a0.dsubst1 r1) (a1.dsubst1 r1)) →
        TmEq S Φ Γ (.coeId A a0 a1 r1 r1' b1) (.coeId A' a0' a1' r2 r2' b2)
          (.id (A.dsubst1 r1') (a0.dsubst1 r1') (a1.dsubst1 r1'))
    | com_id {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {a0 a1 : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {u : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        HasType S Φ.dshift Γ.dshift a0 A →
        HasType S Φ.dshift Γ.dshift a1 A →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.id A a0 a1) →
        HasType S Φ Γ b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) →
        TmEq S Φ Γ (.com (.id A a0 a1) r r' φ u b)
          (comIdReduct A a0 a1 r r' φ u b) (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r'))
    | lift_cId {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a0 a1 : Tm d n} :
        HasType S Φ Γ a (.u l) →
        HasType S Φ Γ a0 (.el a) →
        HasType S Φ Γ a1 (.el a) →
        TmEq S Φ Γ (.lift (.cId a a0 a1)) (.cId (.lift a) a0 a1) (.u (.succ l))
    | cId_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l : Lvl} {a a' a0 a0' a1 a1' : Tm d n} :
        TmEq S Φ Γ a a' (.u l) →
        TmEq S Φ Γ a0 a0' (.el a) →
        TmEq S Φ Γ a1 a1' (.el a) →
        TmEq S Φ Γ (.cId a a0 a1) (.cId a' a0' a1') (.u l)
    -- F6a: Set Quotient HIT Quot boundaries, β/fhcom/coeQuot/com computation, lift, and congruences
    | quotIn_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {a a' : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TmEq S Φ Γ a a' A →
        TmEq S Φ Γ (.quotIn a) (.quotIn a') (.quot A R)
    | quotEq_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {a0 a1 rel : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        HasType S Φ Γ rel (R.tsubst2 a0 a1) →
        TmEq S Φ Γ (.quotEq a0 a1 rel .zero) (.quotIn a0) (.quot A R)
    | quotEq_one {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {a0 a1 rel : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        HasType S Φ Γ rel (R.tsubst2 a0 a1) →
        TmEq S Φ Γ (.quotEq a0 a1 rel .one) (.quotIn a1) (.quot A R)
    | quotEq_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {a0 a0' a1 a1' rel rel' : Tm d n} {r r' : Dim d} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TmEq S Φ Γ a0 a0' A →
        TmEq S Φ Γ a1 a1' A →
        TmEq S Φ Γ rel rel' (R.tsubst2 a0 a1) →
        CofEntails Φ (.ceq r r') →
        TmEq S Φ Γ (.quotEq a0 a1 rel r) (.quotEq a0' a1' rel' r') (.quot A R)
    | quotTrunc_r0 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {x y p q : Tm d n} (s : Dim d) :
        HasType S Φ Γ x (.quot A R) →
        HasType S Φ Γ y (.quot A R) →
        HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        TmEq S Φ Γ (.quotTrunc x y p q .zero s) (.papp p s) (.quot A R)
    | quotTrunc_r1 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {x y p q : Tm d n} (s : Dim d) :
        HasType S Φ Γ x (.quot A R) →
        HasType S Φ Γ y (.quot A R) →
        HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        TmEq S Φ Γ (.quotTrunc x y p q .one s) (.papp q s) (.quot A R)
    | quotTrunc_s0 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {x y p q : Tm d n} (r : Dim d) :
        HasType S Φ Γ x (.quot A R) →
        HasType S Φ Γ y (.quot A R) →
        HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        TmEq S Φ Γ (.quotTrunc x y p q r .zero) x (.quot A R)
    | quotTrunc_s1 {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {x y p q : Tm d n} (r : Dim d) :
        HasType S Φ Γ x (.quot A R) →
        HasType S Φ Γ y (.quot A R) →
        HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        TmEq S Φ Γ (.quotTrunc x y p q r .one) y (.quot A R)
    | quotTrunc_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {x x' y y' p p' q q' : Tm d n} {r r' s s' : Dim d} :
        TmEq S Φ Γ x x' (.quot A R) →
        TmEq S Φ Γ y y' (.quot A R) →
        TmEq S Φ Γ p p' (.pathP (Ty.quot A R).dshift x y) →
        TmEq S Φ Γ q q' (.pathP (Ty.quot A R).dshift x y) →
        CofEntails Φ (.ceq r r') →
        CofEntails Φ (.ceq s s') →
        TmEq S Φ Γ (.quotTrunc x y p q r s) (.quotTrunc x' y' p' q' r' s') (.quot A R)
    | quotRec_quotIn {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr a : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyWf S Φ (.snoc Γ (.quot A R)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) →
        HasType S Φ Γ eq (quotEqTy A R C f) →
        HasType S Φ Γ tr (quotSetTy A R C) →
        HasType S Φ Γ a A →
        TmEq S Φ Γ (.quotRec C f eq tr (.quotIn a)) (f.tsubst1 a) (C.tsubst1 (.quotIn a))
    | quotRec_quotEq {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr a0 a1 rel : Tm d n} (r : Dim d) :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyWf S Φ (.snoc Γ (.quot A R)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) →
        HasType S Φ Γ eq (quotEqTy A R C f) →
        HasType S Φ Γ tr (quotSetTy A R C) →
        HasType S Φ Γ a0 A →
        HasType S Φ Γ a1 A →
        HasType S Φ Γ rel (R.tsubst2 a0 a1) →
        TmEq S Φ Γ (.quotRec C f eq tr (.quotEq a0 a1 rel r))
          (quotRecEqReduct eq a0 a1 rel r) (C.tsubst1 (.quotEq a0 a1 rel r))
    | quotRec_quotTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr x y p q : Tm d n} (r s : Dim d) :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyWf S Φ (.snoc Γ (.quot A R)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) →
        HasType S Φ Γ eq (quotEqTy A R C f) →
        HasType S Φ Γ tr (quotSetTy A R C) →
        HasType S Φ Γ x (.quot A R) →
        HasType S Φ Γ y (.quot A R) →
        HasType S Φ Γ p (.pathP (Ty.quot A R).dshift x y) →
        HasType S Φ Γ q (.pathP (Ty.quot A R).dshift x y) →
        TmEq S Φ Γ (.quotRec C f eq tr (.quotTrunc x y p q r s))
          (quotRecTruncReduct C f eq tr x y p q r s) (C.tsubst1 (.quotTrunc x y p q r s))
    | quotRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {C : Ty d (n + 1)} {f : Tm d (n + 1)} {eq tr : Tm d n}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyWf S Φ (.snoc Γ (.quot A R)) C →
        HasType S Φ (.snoc Γ A) f (C.tsubst TSub.quotInSub) →
        HasType S Φ Γ eq (quotEqTy A R C f) →
        HasType S Φ Γ tr (quotSetTy A R C) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.quot A.dshift R.dshift) →
        HasType S Φ Γ a (.quot A R) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.quot A R) →
        TmEq S Φ Γ (.quotRec C f eq tr (.fhcom (.quot A R) r r' φ t a))
          (quotRecFhcomReduct A R C f eq tr r r' φ t a) (C.tsubst1 (.fhcom (.quot A R) r r' φ t a))
    | quotRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A : Ty d n} {R : Ty d (n + 2)}
        {C C' : Ty d (n + 1)} {f f' : Tm d (n + 1)} {eq eq' tr tr' x x' : Tm d n} :
        TyWf S Φ Γ A →
        TyWf S Φ (.snoc (.snoc Γ A) A.tshift) R →
        TyWf S Φ (.snoc Γ (.quot A R)) C →
        TyEq S Φ (.snoc Γ (.quot A R)) C C' →
        TmEq S Φ (.snoc Γ A) f f' (C.tsubst TSub.quotInSub) →
        TmEq S Φ Γ eq eq' (quotEqTy A R C f) →
        TmEq S Φ Γ tr tr' (quotSetTy A R C) →
        TmEq S Φ Γ x x' (.quot A R) →
        TmEq S Φ Γ (.quotRec C f eq tr x) (.quotRec C' f' eq' tr' x') (C.tsubst1 x)
    | coeQuot_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {b : Tm d n} :
        CofEntails Φ (.ceq r r') →
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        HasType S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        TmEq S Φ Γ (.coeQuot A R r r' b) b (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | coeQuot_quotIn {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {a : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        HasType S Φ Γ a (A.dsubst1 r) →
        TmEq S Φ Γ (.coeQuot A R r r' (.quotIn a))
          (.quotIn (Tm.coe A r r' a)) (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | coeQuot_quotEq {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' s : Dim d} {a0 a1 rel : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        HasType S Φ Γ a0 (A.dsubst1 r) →
        HasType S Φ Γ a1 (A.dsubst1 r) →
        HasType S Φ Γ rel ((R.dsubst1 r).tsubst2 a0 a1) →
        TmEq S Φ Γ (.coeQuot A R r r' (.quotEq a0 a1 rel s))
          (coeQuotEqReduct A R r r' a0 a1 rel s) (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | coeQuot_quotTrunc {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {t0 t1 r s : Dim d} {x y p q : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        HasType S Φ Γ x (.quot (A.dsubst1 t0) (R.dsubst1 t0)) →
        HasType S Φ Γ y (.quot (A.dsubst1 t0) (R.dsubst1 t0)) →
        HasType S Φ Γ p (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift x y) →
        HasType S Φ Γ q (.pathP (Ty.quot (A.dsubst1 t0) (R.dsubst1 t0)).dshift x y) →
        TmEq S Φ Γ (.coeQuot A R t0 t1 (.quotTrunc x y p q r s))
          (coeQuotTruncReduct A R t0 t1 x y p q r s) (.quot (A.dsubst1 t1) (R.dsubst1 t1))
    | coeQuot_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' s s' : Dim d} {ψ : Cof d}
        {v : Tm (d + 1) n} {c : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.quot (A.dsubst1 r).dshift (R.dsubst1 r).dshift) →
        HasType S Φ Γ c (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        TmEq S Φ Γ (.coeQuot A R r r' (.fhcom (.quot (A.dsubst1 r) (R.dsubst1 r)) s s' ψ v c))
          (coeQuotFhcomReduct A R r r' s s' ψ v c) (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | coeQuot_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' : Ty (d + 1) n} {R R' : Ty (d + 1) (n + 2)}
        {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyEq S Φ.dshift Γ.dshift A A' →
        TyEq S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R R' →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        TmEq S Φ Γ b1 b2 (.quot (A.dsubst1 r1) (R.dsubst1 r1)) →
        TmEq S Φ Γ (.coeQuot A R r1 r1' b1) (.coeQuot A' R' r2 r2' b2)
          (.quot (A.dsubst1 r1') (R.dsubst1 r1'))
    | com_quot {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A : Ty (d + 1) n} {R : Ty (d + 1) (n + 2)} {r r' : Dim d} {φ : Cof d}
        {u : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift (.snoc (.snoc Γ.dshift A) A.tshift) R →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.quot A R) →
        HasType S Φ Γ b (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.quot (A.dsubst1 r) (R.dsubst1 r)) →
        TmEq S Φ Γ (.com (.quot A R) r r' φ u b)
          (comQuotReduct A R r r' φ u b) (.quot (A.dsubst1 r') (R.dsubst1 r'))
    | lift_cQuot {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a : Tm d n} {r : Tm d (n + 2)} :
        HasType S Φ Γ a (.u l1) →
        HasType S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r (.u l2) →
        TmEq S Φ Γ (.lift (.cQuot a r)) (.cQuot (.lift a) (.lift r)) (.u (.succ (.lmax l1 l2)))
    | cQuot_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 : Lvl}
        {a a' : Tm d n} {r r' : Tm d (n + 2)} :
        HasType S Φ Γ a (.u l1) →
        TmEq S Φ Γ a a' (.u l1) →
        TmEq S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshift) r r' (.u l2) →
        TmEq S Φ Γ (.cQuot a r) (.cQuot a' r') (.u (.lmax l1 l2))
    -- F6b: Homotopy Pushout HIT Pushout injectivity, boundaries, β/fhcom/coePushout/com, lift, congruences
    | pushout_inj_f {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n} :
        TyEq S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) →
        TmEq S Φ Γ f1 f2 (.pi C1 A1.tshift)
    | pushout_inj_g {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A1 A2 B1 B2 C1 C2 : Ty d n} {f1 f2 g1 g2 : Tm d n} :
        TyEq S Φ Γ (.pushout A1 B1 C1 f1 g1) (.pushout A2 B2 C2 f2 g2) →
        TmEq S Φ Γ g1 g2 (.pi C1 B1.tshift)
    | inlP_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g a a' : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TmEq S Φ Γ a a' A →
        TmEq S Φ Γ (.inlP a) (.inlP a') (.pushout A B C f g)
    | inrP_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g b b' : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TmEq S Φ Γ b b' B →
        TmEq S Φ Γ (.inrP b) (.inrP b') (.pushout A B C f g)
    | glueP_zero {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g c : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        HasType S Φ Γ c C →
        TmEq S Φ Γ (.glueP f g c .zero) (.inlP (.app f c)) (.pushout A B C f g)
    | glueP_one {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g c : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        HasType S Φ Γ c C →
        TmEq S Φ Γ (.glueP f g c .one) (.inrP (.app g c)) (.pushout A B C f g)
    | glueP_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n}
        {f f' g g' c c' : Tm d n} {r r' : Dim d} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        TmEq S Φ Γ f f' (.pi C A.tshift) →
        TmEq S Φ Γ g g' (.pi C B.tshift) →
        TmEq S Φ Γ c c' C →
        CofEntails Φ (.ceq r r') →
        TmEq S Φ Γ (.glueP f g c r) (.glueP f' g' c' r') (.pushout A B C f g)
    | pushoutRec_inlP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
        {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {a : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TyWf S Φ (.snoc Γ (.pushout A B C f g)) M →
        HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) →
        HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) →
        HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        HasType S Φ Γ a A →
        TmEq S Φ Γ (.pushoutRec M fl fr fg (.inlP a)) (fl.tsubst1 a) (M.tsubst1 (.inlP a))
    | pushoutRec_inrP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
        {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {b : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TyWf S Φ (.snoc Γ (.pushout A B C f g)) M →
        HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) →
        HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) →
        HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        HasType S Φ Γ b B →
        TmEq S Φ Γ (.pushoutRec M fl fr fg (.inrP b)) (fr.tsubst1 b) (M.tsubst1 (.inrP b))
    | pushoutRec_glueP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
        {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)} {c : Tm d n} (r : Dim d) :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TyWf S Φ (.snoc Γ (.pushout A B C f g)) M →
        HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) →
        HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) →
        HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        HasType S Φ Γ c C →
        TmEq S Φ Γ (.pushoutRec M fl fr fg (.glueP f g c r))
          ((fg.dsubst1 r).tsubst1 c) (M.tsubst1 (.glueP f g c r))
    | pushoutRec_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
        {M : Ty d (n + 1)} {fl fr : Tm d (n + 1)} {fg : Tm (d + 1) (n + 1)}
        {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {a : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TyWf S Φ (.snoc Γ (.pushout A B C f g)) M →
        HasType S Φ (.snoc Γ A) fl (M.tsubst TSub.inlPSub) →
        HasType S Φ (.snoc Γ B) fr (M.tsubst TSub.inrPSub) →
        HasType S Φ.dshift (.snoc Γ.dshift C.dshift) fg (M.dshift.tsubst (TSub.gluePSub f g)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift t (.pushout A.dshift B.dshift C.dshift f.dshift g.dshift) →
        HasType S Φ Γ a (.pushout A B C f g) →
        TmEq S (φ :: Φ) Γ (t.dsubst1 r) a (.pushout A B C f g) →
        TmEq S Φ Γ (.pushoutRec M fl fr fg (.fhcom (.pushout A B C f g) r r' φ t a))
          (pushoutRecFhcomReduct A B C f g M fl fr fg r r' φ t a)
          (M.tsubst1 (.fhcom (.pushout A B C f g) r r' φ t a))
    | pushoutRec_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A B C : Ty d n} {f g : Tm d n}
        {M M' : Ty d (n + 1)} {fl fl' fr fr' : Tm d (n + 1)}
        {fg fg' : Tm (d + 1) (n + 1)} {x x' : Tm d n} :
        TyWf S Φ Γ A → TyWf S Φ Γ B → TyWf S Φ Γ C →
        HasType S Φ Γ f (.pi C A.tshift) →
        HasType S Φ Γ g (.pi C B.tshift) →
        TyWf S Φ (.snoc Γ (.pushout A B C f g)) M →
        TyEq S Φ (.snoc Γ (.pushout A B C f g)) M M' →
        TmEq S Φ (.snoc Γ A) fl fl' (M.tsubst TSub.inlPSub) →
        TmEq S Φ (.snoc Γ B) fr fr' (M.tsubst TSub.inrPSub) →
        TmEq S Φ.dshift (.snoc Γ.dshift C.dshift) fg fg' (M.dshift.tsubst (TSub.gluePSub f g)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .zero) (fl.tsubst (TSub.appVarSub f))
          ((M.tsubst TSub.inlPSub).tsubst (TSub.appVarSub f)) →
        TmEq S Φ (.snoc Γ C) (fg.dsubst1 .one) (fr.tsubst (TSub.appVarSub g))
          ((M.tsubst TSub.inrPSub).tsubst (TSub.appVarSub g)) →
        TmEq S Φ Γ x x' (.pushout A B C f g) →
        TmEq S Φ Γ (.pushoutRec M fl fr fg x) (.pushoutRec M' fl' fr' fg' x') (M.tsubst1 x)
    | coePushout_refl {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        CofEntails Φ (.ceq r r') →
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        TyWf S Φ.dshift Γ.dshift C →
        HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        HasType S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        TmEq S Φ Γ (.coePushout A B C f g r r' b) b
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | coePushout_inlP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {a : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        TyWf S Φ.dshift Γ.dshift C →
        HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        HasType S Φ Γ a (A.dsubst1 r) →
        TmEq S Φ Γ (.coePushout A B C f g r r' (.inlP a)) (.inlP (Tm.coe A r r' a))
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | coePushout_inrP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        TyWf S Φ.dshift Γ.dshift C →
        HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        HasType S Φ Γ b (B.dsubst1 r) →
        TmEq S Φ Γ (.coePushout A B C f g r r' (.inrP b)) (.inrP (Tm.coe B r r' b))
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | coePushout_glueP {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' s : Dim d} {c : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        TyWf S Φ.dshift Γ.dshift C →
        HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        HasType S Φ Γ c (C.dsubst1 r) →
        TmEq S Φ Γ (.coePushout A B C f g r r' (.glueP (f.dsubst1 r) (g.dsubst1 r) c s))
          (coePushoutGlueReduct A B C f g r r' c s)
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | coePushout_fhcom {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' s s' : Dim d} {ψ : Cof d}
        {v : Tm (d + 1) n} {c : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        TyWf S Φ.dshift Γ.dshift C →
        HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
          (.pushout (A.dsubst1 r).dshift (B.dsubst1 r).dshift (C.dsubst1 r).dshift
            (f.dsubst1 r).dshift (g.dsubst1 r).dshift) →
        HasType S Φ Γ c (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c
          (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        TmEq S Φ Γ
          (.coePushout A B C f g r r'
            (.fhcom (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) s s' ψ v c))
          (coePushoutFhcomReduct A B C f g r r' s s' ψ v c)
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | coePushout_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A A' B B' C C' : Ty (d + 1) n} {f f' g g' : Tm (d + 1) n}
        {r1 r2 r1' r2' : Dim d} {b1 b2 : Tm d n} :
        TyEq S Φ.dshift Γ.dshift A A' →
        TyEq S Φ.dshift Γ.dshift B B' →
        TyEq S Φ.dshift Γ.dshift C C' →
        TmEq S Φ.dshift Γ.dshift f f' (.pi C A.tshift) →
        TmEq S Φ.dshift Γ.dshift g g' (.pi C B.tshift) →
        CofEntails Φ (.ceq r1 r2) →
        CofEntails Φ (.ceq r1' r2') →
        TmEq S Φ Γ b1 b2
          (.pushout (A.dsubst1 r1) (B.dsubst1 r1) (C.dsubst1 r1) (f.dsubst1 r1) (g.dsubst1 r1)) →
        TmEq S Φ Γ (.coePushout A B C f g r1 r1' b1) (.coePushout A' B' C' f' g' r2 r2' b2)
          (.pushout (A.dsubst1 r1') (B.dsubst1 r1') (C.dsubst1 r1') (f.dsubst1 r1') (g.dsubst1 r1'))
    | com_pushout {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {A B C : Ty (d + 1) n} {f g : Tm (d + 1) n} {r r' : Dim d} {φ : Cof d}
        {u : Tm (d + 1) n} {b : Tm d n} :
        TyWf S Φ.dshift Γ.dshift A →
        TyWf S Φ.dshift Γ.dshift B →
        TyWf S Φ.dshift Γ.dshift C →
        HasType S Φ.dshift Γ.dshift f (.pi C A.tshift) →
        HasType S Φ.dshift Γ.dshift g (.pi C B.tshift) →
        HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.pushout A B C f g) →
        HasType S Φ Γ b (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        TmEq S (φ :: Φ) Γ (u.dsubst1 r) b
          (.pushout (A.dsubst1 r) (B.dsubst1 r) (C.dsubst1 r) (f.dsubst1 r) (g.dsubst1 r)) →
        TmEq S Φ Γ (.com (.pushout A B C f g) r r' φ u b)
          (comPushoutReduct A B C f g r r' φ u b)
          (.pushout (A.dsubst1 r') (B.dsubst1 r') (C.dsubst1 r') (f.dsubst1 r') (g.dsubst1 r'))
    | lift_cPushout {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 l3 : Lvl}
        {a b c f g : Tm d n} :
        HasType S Φ Γ a (.u l1) →
        HasType S Φ Γ b (.u l2) →
        HasType S Φ Γ c (.u l3) →
        HasType S Φ Γ f (.pi (.el c) (Ty.el a).tshift) →
        HasType S Φ Γ g (.pi (.el c) (Ty.el b).tshift) →
        TmEq S Φ Γ (.lift (.cPushout a b c f g))
          (.cPushout (.lift a) (.lift b) (.lift c) f g)
          (.u (.succ (.lmax l1 (.lmax l2 l3))))
    | cPushout_cong {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {l1 l2 l3 : Lvl}
        {a a' b b' c c' f f' g g' : Tm d n} :
        TmEq S Φ Γ a a' (.u l1) →
        TmEq S Φ Γ b b' (.u l2) →
        TmEq S Φ Γ c c' (.u l3) →
        TmEq S Φ Γ f f' (.pi (.el c) (Ty.el a).tshift) →
        TmEq S Φ Γ g g' (.pi (.el c) (Ty.el b).tshift) →
        TmEq S Φ Γ (.cPushout a b c f g) (.cPushout a' b' c' f' g')
          (.u (.lmax l1 (.lmax l2 l3)))
end

/-! ## Global Signature Well-Formedness (`SigWf`) & Fragment Aliases -/

/-- Well-formed global signature `⊢ S sig` (`rule-sheet.md` §§1.3, 6.2).
    Every declaration is checked in empty `(Ψ = 0, Φ = [], Γ = 0)` over strictly earlier declarations,
    with universe level variables bounded by `u = decl.levelParams`. -/
inductive SigWf : Sig → Prop where
  | nil : SigWf .nil
  | defDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      SigWf S →
      A.lvlScoped u = true →
      body.lvlScoped u = true →
      TyWf S [] .nil A →
      HasType S [] .nil body A →
      SigWf (S.snoc ⟨A, .defDecl body, u⟩)
  | opaqueDecl {S : Sig} {A : Ty 0 0} {body : Tm 0 0} {u : Nat} :
      SigWf S →
      A.lvlScoped u = true →
      body.lvlScoped u = true →
      TyWf S [] .nil A →
      HasType S [] .nil body A →
      SigWf (S.snoc ⟨A, .opaqueDecl body, u⟩)
  | axiomDecl {S : Sig} {A : Ty 0 0} {u : Nat} :
      SigWf S →
      A.lvlScoped u = true →
      TyWf S [] .nil A →
      SigWf (S.snoc ⟨A, .axiomDecl, u⟩)


end Feijoa.Rules
