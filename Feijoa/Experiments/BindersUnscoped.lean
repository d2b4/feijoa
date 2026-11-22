/-
  PoC 2 — Variant B: Unscoped de Bruijn Syntax (`Nat` indices + `Scoped d n`)
  Tests ADR-06 on the exact same dual-scope dependent cubical fragment (`Bool`, `Pi`, `PathP`):
  - Dimension substitution identity & composition
  - Term substitution identity & composition
  - Commutation law `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]`
  - Bidirectional checking (`inferType` / `checkType`) for `lam` and `plam` + soundness
-/

namespace Feijoa.Experiments.BindersUnscoped

/-! ## 1. Dimensions & Dimension Substitutions -/

inductive Dim where
  | zero | one | var (i : Nat)
  deriving DecidableEq, Repr

def Dim.subst (r : Dim) (σ : Nat → Dim) : Dim :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => σ i

abbrev DSub := Nat → Dim

def DSub.id : DSub := Dim.var
def DSub.wk : DSub := fun i => .var (i + 1)
def DSub.comp (τ σ : DSub) : DSub := fun i => (σ i).subst τ
def DSub.ext (σ : DSub) (r : Dim) : DSub := fun i => match i with | 0 => r | k + 1 => σ k
def DSub.lift (σ : DSub) : DSub := fun i => match i with | 0 => .var 0 | k + 1 => (σ k).subst DSub.wk
def DSub.single (r : Dim) : DSub := DSub.ext DSub.id r

theorem Dim.subst_id (r : Dim) : r.subst DSub.id = r := by
  cases r <;> rfl

theorem Dim.subst_comp (τ σ : DSub) (r : Dim) :
    (r.subst σ).subst τ = r.subst (DSub.comp τ σ) := by
  cases r <;> rfl

theorem DSub.lift_id : DSub.lift DSub.id = DSub.id := by
  funext i; cases i <;> rfl

theorem DSub.lift_comp (τ σ : DSub) :
    DSub.comp (DSub.lift τ) (DSub.lift σ) = DSub.lift (DSub.comp τ σ) := by
  funext i; cases i with
  | zero => rfl
  | succ k => simp only [DSub.comp, DSub.lift]; cases σ k <;> rfl

/-! ## 2. Unscoped Dual-Binder Syntax + Explicit Scoping Predicates -/

mutual
  inductive Ty where
    | bool
    | pi (A : Ty) (B : Ty)
    | pathP (A : Ty) (a0 a1 : Tm)
    deriving DecidableEq

  inductive Tm where
    | var (x : Nat)
    | tt
    | ff
    | boolRec (C : Ty) (u v0 v1 : Tm)
    | lam (A : Ty) (body : Tm)
    | app (f a : Tm)
    | plam (body : Tm)
    | papp (p : Tm) (r : Dim)
    deriving DecidableEq
end

def Dim.scoped (d : Nat) : Dim → Bool
  | .zero | .one => true
  | .var i => decide (i < d)

mutual
  def Ty.scoped (d n : Nat) : Ty → Bool
    | .bool => true
    | .pi A B => A.scoped d n && B.scoped d (n + 1)
    | .pathP A a0 a1 => A.scoped (d + 1) n && a0.scoped d n && a1.scoped d n

  def Tm.scoped (d n : Nat) : Tm → Bool
    | .var x => decide (x < n)
    | .tt | .ff => true
    | .boolRec C u v0 v1 =>
        C.scoped d (n + 1) && u.scoped d n && v0.scoped d n && v1.scoped d n
    | .lam A body => A.scoped d n && body.scoped d (n + 1)
    | .app f a => f.scoped d n && a.scoped d n
    | .plam body => body.scoped (d + 1) n
    | .papp p r => p.scoped d n && r.scoped d
end

/-! ## 3. Dimension Substitution -/

mutual
  def Ty.dsubst (σ : DSub) : Ty → Ty
    | .bool => .bool
    | .pi A B => .pi (A.dsubst σ) (B.dsubst σ)
    | .pathP A a0 a1 => .pathP (A.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)

  def Tm.dsubst (σ : DSub) : Tm → Tm
    | .var x => .var x
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.dsubst σ) (u.dsubst σ) (v0.dsubst σ) (v1.dsubst σ)
    | .lam A body => .lam (A.dsubst σ) (body.dsubst σ)
    | .app f a => .app (f.dsubst σ) (a.dsubst σ)
    | .plam body => .plam (body.dsubst (DSub.lift σ))
    | .papp p r => .papp (p.dsubst σ) (r.subst σ)
end

abbrev Ty.dshift (A : Ty) : Ty := A.dsubst DSub.wk
abbrev Tm.dshift (t : Tm) : Tm := t.dsubst DSub.wk
abbrev Ty.dsubst1 (r : Dim) (A : Ty) : Ty := A.dsubst (DSub.single r)
abbrev Tm.dsubst1 (r : Dim) (t : Tm) : Tm := t.dsubst (DSub.single r)

mutual
  theorem Ty.dsubst_id : ∀ (A : Ty), A.dsubst DSub.id = A
    | .bool => rfl
    | .pi A B => by simp [Ty.dsubst, Ty.dsubst_id A, Ty.dsubst_id B]
    | .pathP A a0 a1 => by
        simp [Ty.dsubst, DSub.lift_id, Ty.dsubst_id A, Tm.dsubst_id a0, Tm.dsubst_id a1]

  theorem Tm.dsubst_id : ∀ (t : Tm), t.dsubst DSub.id = t
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp [Tm.dsubst, Ty.dsubst_id C, Tm.dsubst_id u, Tm.dsubst_id v0, Tm.dsubst_id v1]
    | .lam A body => by simp [Tm.dsubst, Ty.dsubst_id A, Tm.dsubst_id body]
    | .app f a => by simp [Tm.dsubst, Tm.dsubst_id f, Tm.dsubst_id a]
    | .plam body => by simp [Tm.dsubst, DSub.lift_id, Tm.dsubst_id body]
    | .papp p r => by simp [Tm.dsubst, Tm.dsubst_id p, Dim.subst_id r]
end

mutual
  theorem Ty.dsubst_comp (τ σ : DSub) :
      ∀ (A : Ty), (A.dsubst σ).dsubst τ = A.dsubst (DSub.comp τ σ)
    | .bool => rfl
    | .pi A B => by simp [Ty.dsubst, Ty.dsubst_comp τ σ A, Ty.dsubst_comp τ σ B]
    | .pathP A a0 a1 => by
        simp [Ty.dsubst, Ty.dsubst_comp (DSub.lift τ) (DSub.lift σ) A, DSub.lift_comp,
              Tm.dsubst_comp τ σ a0, Tm.dsubst_comp τ σ a1]

  theorem Tm.dsubst_comp (τ σ : DSub) :
      ∀ (t : Tm), (t.dsubst σ).dsubst τ = t.dsubst (DSub.comp τ σ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp [Tm.dsubst, Ty.dsubst_comp τ σ C, Tm.dsubst_comp τ σ u,
              Tm.dsubst_comp τ σ v0, Tm.dsubst_comp τ σ v1]
    | .lam A body => by simp [Tm.dsubst, Ty.dsubst_comp τ σ A, Tm.dsubst_comp τ σ body]
    | .app f a => by simp [Tm.dsubst, Tm.dsubst_comp τ σ f, Tm.dsubst_comp τ σ a]
    | .plam body => by
        simp [Tm.dsubst, Tm.dsubst_comp (DSub.lift τ) (DSub.lift σ) body, DSub.lift_comp]
    | .papp p r => by simp [Tm.dsubst, Tm.dsubst_comp τ σ p, Dim.subst_comp τ σ r]
end

/-! ## 4. Term Renaming & Parallel Term Substitution -/

abbrev TRen := Nat → Nat

def TRen.id : TRen := fun x => x
def TRen.wk : TRen := fun x => x + 1
def TRen.comp (ρ₁ ρ₂ : TRen) : TRen := fun x => ρ₁ (ρ₂ x)
def TRen.lift (ρ : TRen) : TRen := fun x => match x with | 0 => 0 | k + 1 => ρ k + 1

theorem TRen.lift_comp (ρ₁ ρ₂ : TRen) :
    TRen.comp (TRen.lift ρ₁) (TRen.lift ρ₂) = TRen.lift (TRen.comp ρ₁ ρ₂) := by
  funext x; cases x <;> rfl

mutual
  def Ty.tren (ρ : TRen) : Ty → Ty
    | .bool => .bool
    | .pi A B => .pi (A.tren ρ) (B.tren (TRen.lift ρ))
    | .pathP A a0 a1 => .pathP (A.tren ρ) (a0.tren ρ) (a1.tren ρ)

  def Tm.tren (ρ : TRen) : Tm → Tm
    | .var x => .var (ρ x)
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.tren (TRen.lift ρ)) (u.tren ρ) (v0.tren ρ) (v1.tren ρ)
    | .lam A body => .lam (A.tren ρ) (body.tren (TRen.lift ρ))
    | .app f a => .app (f.tren ρ) (a.tren ρ)
    | .plam body => .plam (body.tren ρ)
    | .papp p r => .papp (p.tren ρ) r
end

abbrev Ty.tshift (A : Ty) : Ty := A.tren TRen.wk
abbrev Tm.tshift (t : Tm) : Tm := t.tren TRen.wk

mutual
  theorem Ty.tren_comp (ρ₁ ρ₂ : TRen) :
      ∀ (A : Ty), (A.tren ρ₂).tren ρ₁ = A.tren (TRen.comp ρ₁ ρ₂)
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tren, Ty.tren_comp ρ₁ ρ₂ A, Ty.tren_comp (TRen.lift ρ₁) (TRen.lift ρ₂) B, TRen.lift_comp]
    | .pathP A a0 a1 => by
        simp [Ty.tren, Ty.tren_comp ρ₁ ρ₂ A, Tm.tren_comp ρ₁ ρ₂ a0, Tm.tren_comp ρ₁ ρ₂ a1]

  theorem Tm.tren_comp (ρ₁ ρ₂ : TRen) :
      ∀ (t : Tm), (t.tren ρ₂).tren ρ₁ = t.tren (TRen.comp ρ₁ ρ₂)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp [Tm.tren, Ty.tren_comp (TRen.lift ρ₁) (TRen.lift ρ₂) C, TRen.lift_comp,
              Tm.tren_comp ρ₁ ρ₂ u, Tm.tren_comp ρ₁ ρ₂ v0, Tm.tren_comp ρ₁ ρ₂ v1]
    | .lam A body => by
        simp [Tm.tren, Ty.tren_comp ρ₁ ρ₂ A, Tm.tren_comp (TRen.lift ρ₁) (TRen.lift ρ₂) body, TRen.lift_comp]
    | .app f a => by simp [Tm.tren, Tm.tren_comp ρ₁ ρ₂ f, Tm.tren_comp ρ₁ ρ₂ a]
    | .plam body => by simp [Tm.tren, Tm.tren_comp ρ₁ ρ₂ body]
    | .papp p r => by simp [Tm.tren, Tm.tren_comp ρ₁ ρ₂ p]
end

mutual
  theorem Ty.tren_dsubst_comm (σ : DSub) (ρ : TRen) :
      ∀ (A : Ty), (A.tren ρ).dsubst σ = (A.dsubst σ).tren ρ
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tren, Ty.dsubst, Ty.tren_dsubst_comm σ ρ A, Ty.tren_dsubst_comm σ (TRen.lift ρ) B]
    | .pathP A a0 a1 => by
        simp [Ty.tren, Ty.dsubst, Ty.tren_dsubst_comm (DSub.lift σ) ρ A,
              Tm.tren_dsubst_comm σ ρ a0, Tm.tren_dsubst_comm σ ρ a1]

  theorem Tm.tren_dsubst_comm (σ : DSub) (ρ : TRen) :
      ∀ (t : Tm), (t.tren ρ).dsubst σ = (t.dsubst σ).tren ρ
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp [Tm.tren, Tm.dsubst, Ty.tren_dsubst_comm σ (TRen.lift ρ) C,
              Tm.tren_dsubst_comm σ ρ u, Tm.tren_dsubst_comm σ ρ v0, Tm.tren_dsubst_comm σ ρ v1]
    | .lam A body => by
        simp [Tm.tren, Tm.dsubst, Ty.tren_dsubst_comm σ ρ A, Tm.tren_dsubst_comm σ (TRen.lift ρ) body]
    | .app f a => by simp [Tm.tren, Tm.dsubst, Tm.tren_dsubst_comm σ ρ f, Tm.tren_dsubst_comm σ ρ a]
    | .plam body => by simp [Tm.tren, Tm.dsubst, Tm.tren_dsubst_comm (DSub.lift σ) ρ body]
    | .papp p r => by simp [Tm.tren, Tm.dsubst, Tm.tren_dsubst_comm σ ρ p]
end

abbrev TSub := Nat → Tm

def TSub.id : TSub := Tm.var
def TSub.liftTm (γ : TSub) : TSub := fun x => match x with | 0 => .var 0 | k + 1 => (γ k).tshift
def TSub.liftDim (γ : TSub) : TSub := fun x => (γ x).dshift
def TSub.single (u : Tm) : TSub := fun x => match x with | 0 => u | k + 1 => .var k

mutual
  def Ty.tsubst (γ : TSub) : Ty → Ty
    | .bool => .bool
    | .pi A B => .pi (A.tsubst γ) (B.tsubst (TSub.liftTm γ))
    | .pathP A a0 a1 => .pathP (A.tsubst (TSub.liftDim γ)) (a0.tsubst γ) (a1.tsubst γ)

  def Tm.tsubst (γ : TSub) : Tm → Tm
    | .var x => γ x
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.tsubst (TSub.liftTm γ)) (u.tsubst γ) (v0.tsubst γ) (v1.tsubst γ)
    | .lam A body => .lam (A.tsubst γ) (body.tsubst (TSub.liftTm γ))
    | .app f a => .app (f.tsubst γ) (a.tsubst γ)
    | .plam body => .plam (body.tsubst (TSub.liftDim γ))
    | .papp p r => .papp (p.tsubst γ) r
end

abbrev Ty.tsubst1 (u : Tm) (A : Ty) : Ty := A.tsubst (TSub.single u)
abbrev Tm.tsubst1 (u : Tm) (t : Tm) : Tm := t.tsubst (TSub.single u)

def TSub.comp (δ γ : TSub) : TSub := fun x => (γ x).tsubst δ
def TSub.dsubst (σ : DSub) (γ : TSub) : TSub := fun x => (γ x).dsubst σ

theorem TSub.liftTm_id : TSub.liftTm TSub.id = TSub.id := by
  funext x; cases x <;> rfl

theorem TSub.liftDim_id : TSub.liftDim TSub.id = TSub.id := by
  funext x; rfl

mutual
  theorem Ty.tsubst_id : ∀ (A : Ty), A.tsubst TSub.id = A
    | .bool => rfl
    | .pi A B => by simp [Ty.tsubst, TSub.liftTm_id, Ty.tsubst_id A, Ty.tsubst_id B]
    | .pathP A a0 a1 => by
        simp [Ty.tsubst, TSub.liftDim_id, Ty.tsubst_id A, Tm.tsubst_id a0, Tm.tsubst_id a1]

  theorem Tm.tsubst_id : ∀ (t : Tm), t.tsubst TSub.id = t
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp [Tm.tsubst, TSub.liftTm_id, Ty.tsubst_id C, Tm.tsubst_id u, Tm.tsubst_id v0, Tm.tsubst_id v1]
    | .lam A body => by simp [Tm.tsubst, TSub.liftTm_id, Ty.tsubst_id A, Tm.tsubst_id body]
    | .app f a => by simp [Tm.tsubst, Tm.tsubst_id f, Tm.tsubst_id a]
    | .plam body => by simp [Tm.tsubst, TSub.liftDim_id, Tm.tsubst_id body]
    | .papp p r => by simp [Tm.tsubst, Tm.tsubst_id p]
end

mutual
  theorem Ty.tren_tsubst (γ : TSub) (ρ : TRen) :
      ∀ (A : Ty), (A.tren ρ).tsubst γ = A.tsubst (fun x => γ (ρ x))
    | .bool => rfl
    | .pi A B => by
        simp only [Ty.tren, Ty.tsubst, Ty.tren_tsubst γ ρ A, Ty.tren_tsubst (TSub.liftTm γ) (TRen.lift ρ) B]
        congr 1; congr 1; funext x; cases x <;> rfl
    | .pathP A a0 a1 => by
        simp [Ty.tren, Ty.tsubst, Ty.tren_tsubst (TSub.liftDim γ) ρ A,
              Tm.tren_tsubst γ ρ a0, Tm.tren_tsubst γ ρ a1]; rfl

  theorem Tm.tren_tsubst (γ : TSub) (ρ : TRen) :
      ∀ (t : Tm), (t.tren ρ).tsubst γ = t.tsubst (fun x => γ (ρ x))
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tren, Tm.tsubst, Ty.tren_tsubst (TSub.liftTm γ) (TRen.lift ρ) C,
              Tm.tren_tsubst γ ρ u, Tm.tren_tsubst γ ρ v0, Tm.tren_tsubst γ ρ v1]
        congr 1; congr 1; funext x; cases x <;> rfl
    | .lam A body => by
        simp only [Tm.tren, Tm.tsubst, Ty.tren_tsubst γ ρ A, Tm.tren_tsubst (TSub.liftTm γ) (TRen.lift ρ) body]
        congr 1; congr 1; funext x; cases x <;> rfl
    | .app f a => by simp [Tm.tren, Tm.tsubst, Tm.tren_tsubst γ ρ f, Tm.tren_tsubst γ ρ a]
    | .plam body => by simp [Tm.tren, Tm.tsubst, Tm.tren_tsubst (TSub.liftDim γ) ρ body]; rfl
    | .papp p r => by simp [Tm.tren, Tm.tsubst, Tm.tren_tsubst γ ρ p]
end

mutual
  theorem Ty.tsubst_tren (ρ : TRen) (γ : TSub) :
      ∀ (A : Ty), (A.tsubst γ).tren ρ = A.tsubst (fun x => (γ x).tren ρ)
    | .bool => rfl
    | .pi A B => by
        simp only [Ty.tsubst, Ty.tren, Ty.tsubst_tren ρ γ A, Ty.tsubst_tren (TRen.lift ρ) (TSub.liftTm γ) B]
        congr 1; congr 1; funext x; cases x with
        | zero => rfl
        | succ k => simp only [TSub.liftTm, Tm.tshift, Tm.tren_comp]; rfl
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, Ty.tren, Ty.tsubst_tren ρ (TSub.liftDim γ) A,
              Tm.tsubst_tren ρ γ a0, Tm.tsubst_tren ρ γ a1]
        congr 1; congr 1; funext x; exact (Tm.tren_dsubst_comm DSub.wk ρ (γ x)).symm

  theorem Tm.tsubst_tren (ρ : TRen) (γ : TSub) :
      ∀ (t : Tm), (t.tsubst γ).tren ρ = t.tsubst (fun x => (γ x).tren ρ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tsubst, Tm.tren, Ty.tsubst_tren (TRen.lift ρ) (TSub.liftTm γ) C,
              Tm.tsubst_tren ρ γ u, Tm.tsubst_tren ρ γ v0, Tm.tsubst_tren ρ γ v1]
        congr 1; congr 1; funext x; cases x with
        | zero => rfl
        | succ k => simp only [TSub.liftTm, Tm.tshift, Tm.tren_comp]; rfl
    | .lam A body => by
        simp only [Tm.tsubst, Tm.tren, Ty.tsubst_tren ρ γ A, Tm.tsubst_tren (TRen.lift ρ) (TSub.liftTm γ) body]
        congr 1; congr 1; funext x; cases x with
        | zero => rfl
        | succ k => simp only [TSub.liftTm, Tm.tshift, Tm.tren_comp]; rfl
    | .app f a => by simp [Tm.tsubst, Tm.tren, Tm.tsubst_tren ρ γ f, Tm.tsubst_tren ρ γ a]
    | .plam body => by
        simp only [Tm.tsubst, Tm.tren, Tm.tsubst_tren ρ (TSub.liftDim γ) body]
        congr 1; congr 1; funext x; exact (Tm.tren_dsubst_comm DSub.wk ρ (γ x)).symm
    | .papp p r => by simp [Tm.tsubst, Tm.tren, Tm.tsubst_tren ρ γ p]
end

/-! ## 5. Commutation Law: `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]` -/

theorem TSub.dsubst_liftTm (σ : DSub) (γ : TSub) :
    TSub.dsubst σ (TSub.liftTm γ) = TSub.liftTm (TSub.dsubst σ γ) := by
  funext x; cases x with
  | zero => rfl
  | succ k => simp only [TSub.dsubst, TSub.liftTm, Tm.tshift]; exact Tm.tren_dsubst_comm σ TRen.wk (γ k)

theorem TSub.dsubst_liftDim (σ : DSub) (γ : TSub) :
    TSub.dsubst (DSub.lift σ) (TSub.liftDim γ) = TSub.liftDim (TSub.dsubst σ γ) := by
  funext x
  simp only [TSub.dsubst, TSub.liftDim, Tm.dshift, Tm.dsubst_comp]
  have hsub : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by
    funext i; rfl
  rw [hsub]

mutual
  theorem Ty.tsubst_dsubst_comm (σ : DSub) (γ : TSub) :
      ∀ (A : Ty), (A.tsubst γ).dsubst σ = (A.dsubst σ).tsubst (TSub.dsubst σ γ)
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tsubst, Ty.dsubst, Ty.tsubst_dsubst_comm σ γ A,
              Ty.tsubst_dsubst_comm σ (TSub.liftTm γ) B, TSub.dsubst_liftTm]
    | .pathP A a0 a1 => by
        simp [Ty.tsubst, Ty.dsubst, Ty.tsubst_dsubst_comm (DSub.lift σ) (TSub.liftDim γ) A,
              TSub.dsubst_liftDim, Tm.tsubst_dsubst_comm σ γ a0, Tm.tsubst_dsubst_comm σ γ a1]

  theorem Tm.tsubst_dsubst_comm (σ : DSub) (γ : TSub) :
      ∀ (t : Tm), (t.tsubst γ).dsubst σ = (t.dsubst σ).tsubst (TSub.dsubst σ γ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp [Tm.tsubst, Tm.dsubst, Ty.tsubst_dsubst_comm σ (TSub.liftTm γ) C, TSub.dsubst_liftTm,
              Tm.tsubst_dsubst_comm σ γ u, Tm.tsubst_dsubst_comm σ γ v0, Tm.tsubst_dsubst_comm σ γ v1]
    | .lam A body => by
        simp [Tm.tsubst, Tm.dsubst, Ty.tsubst_dsubst_comm σ γ A,
              Tm.tsubst_dsubst_comm σ (TSub.liftTm γ) body, TSub.dsubst_liftTm]
    | .app f a => by simp [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ f, Tm.tsubst_dsubst_comm σ γ a]
    | .plam body => by
        simp [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm (DSub.lift σ) (TSub.liftDim γ) body, TSub.dsubst_liftDim]
    | .papp p r => by simp [Tm.tsubst, Tm.dsubst, Tm.tsubst_dsubst_comm σ γ p]
end

/-! ## 6. Term Substitution Composition -/

theorem TSub.liftTm_comp (δ γ : TSub) :
    TSub.comp (TSub.liftTm δ) (TSub.liftTm γ) = TSub.liftTm (TSub.comp δ γ) := by
  funext x; cases x with
  | zero => rfl
  | succ k =>
    simp only [TSub.comp, TSub.liftTm, Tm.tshift, Tm.tren_tsubst, Tm.tsubst_tren]
    rfl

theorem TSub.liftDim_comp (δ γ : TSub) :
    TSub.comp (TSub.liftDim δ) (TSub.liftDim γ) = TSub.liftDim (TSub.comp δ γ) := by
  funext x
  simp only [TSub.comp, TSub.liftDim, Tm.dshift]
  exact (Tm.tsubst_dsubst_comm DSub.wk δ (γ x)).symm

mutual
  theorem Ty.tsubst_comp (δ γ : TSub) :
      ∀ (A : Ty), (A.tsubst γ).tsubst δ = A.tsubst (TSub.comp δ γ)
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tsubst, Ty.tsubst_comp δ γ A,
              Ty.tsubst_comp (TSub.liftTm δ) (TSub.liftTm γ) B, TSub.liftTm_comp]
    | .pathP A a0 a1 => by
        simp [Ty.tsubst, Ty.tsubst_comp (TSub.liftDim δ) (TSub.liftDim γ) A,
              TSub.liftDim_comp, Tm.tsubst_comp δ γ a0, Tm.tsubst_comp δ γ a1]

  theorem Tm.tsubst_comp (δ γ : TSub) :
      ∀ (t : Tm), (t.tsubst γ).tsubst δ = t.tsubst (TSub.comp δ γ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp [Tm.tsubst, Ty.tsubst_comp (TSub.liftTm δ) (TSub.liftTm γ) C, TSub.liftTm_comp,
              Tm.tsubst_comp δ γ u, Tm.tsubst_comp δ γ v0, Tm.tsubst_comp δ γ v1]
    | .lam A body => by
        simp [Tm.tsubst, Ty.tsubst_comp δ γ A,
              Tm.tsubst_comp (TSub.liftTm δ) (TSub.liftTm γ) body, TSub.liftTm_comp]
    | .app f a => by simp [Tm.tsubst, Tm.tsubst_comp δ γ f, Tm.tsubst_comp δ γ a]
    | .plam body => by
        simp [Tm.tsubst, Tm.tsubst_comp (TSub.liftDim δ) (TSub.liftDim γ) body, TSub.liftDim_comp]
    | .papp p r => by simp [Tm.tsubst, Tm.tsubst_comp δ γ p]
end

/-! ## 6. Bidirectional Checker & Soundness (`lam` and `plam`) -/

abbrev Ctx := List Ty

def Ctx.dshift (Γ : Ctx) : Ctx := Γ.map Ty.dshift

def Ctx.lookup : Ctx → Nat → Option Ty
  | [], _ => none
  | A :: _, 0 => some A.tshift
  | _ :: Γ, k + 1 => (Ctx.lookup Γ k).map Ty.tshift

/-- Declarative typing relation (with scoping premises for unscoped terms). -/
inductive HasType : Nat → Ctx → Tm → Ty → Prop where
  | var {d Γ x A} : Ctx.lookup Γ x = some A → HasType d Γ (.var x) A
  | tt {d Γ} : HasType d Γ .tt .bool
  | ff {d Γ} : HasType d Γ .ff .bool
  | lam {d Γ A B t} :
      A.scoped d Γ.length = true →
      HasType d (A :: Γ) t B →
      HasType d Γ (.lam A t) (.pi A B)
  | app {d Γ A B f a} :
      HasType d Γ f (.pi A B) →
      HasType d Γ a A →
      HasType d Γ (.app f a) (B.tsubst1 a)
  | plam {d Γ A a0 a1 t} :
      HasType (d + 1) Γ.dshift t A →
      t.dsubst1 .zero = a0 →
      t.dsubst1 .one = a1 →
      HasType d Γ (.plam t) (.pathP A a0 a1)
  | papp {d Γ A a0 a1 p r} :
      r.scoped d = true →
      HasType d Γ p (.pathP A a0 a1) →
      HasType d Γ (.papp p r) (A.dsubst1 r)

mutual
  def inferType (d : Nat) (Γ : Ctx) (t : Tm) : Option Ty :=
    match t with
    | .var x => Ctx.lookup Γ x
    | .tt => some .bool
    | .ff => some .bool
    | .lam A body =>
        if A.scoped d Γ.length then
          (inferType d (A :: Γ) body).map (Ty.pi A)
        else none
    | .app f a =>
        match inferType d Γ f with
        | some (.pi A B) =>
            if checkType d Γ a A then some (B.tsubst1 a) else none
        | _ => none
    | .papp p r =>
        if r.scoped d then
          match inferType d Γ p with
          | some (.pathP A _ _) => some (A.dsubst1 r)
          | _ => none
        else none
    | _ => none
  termination_by (sizeOf t, 0)

  def checkType (d : Nat) (Γ : Ctx) (t : Tm) (expected : Ty) : Bool :=
    match t, expected with
    | .lam A body, .pi A' B =>
        A.scoped d Γ.length && (A == A') && checkType d (A :: Γ) body B
    | .plam body, .pathP A a0 a1 =>
        checkType (d + 1) Γ.dshift body A &&
        (body.dsubst1 .zero == a0) &&
        (body.dsubst1 .one == a1)
    | t', expected' =>
        match inferType d Γ t' with
        | some inferred => inferred == expected'
        | none => false
  termination_by (sizeOf t, 1)
end

mutual
  theorem infer_sound (d : Nat) (Γ : Ctx) (t : Tm) (A : Ty)
      (h : inferType d Γ t = some A) : HasType d Γ t A := by
    cases t with
    | var x => simp [inferType] at h; exact .var h
    | tt => simp [inferType] at h; subst h; exact .tt
    | ff => simp [inferType] at h; subst h; exact .ff
    | lam dom body =>
        simp only [inferType] at h
        split at h
        · rename_i hsc
          cases hinf : inferType d (dom :: Γ) body with
          | none => simp [hinf] at h
          | some B =>
              simp [hinf] at h; subst h
              exact .lam hsc (infer_sound d (dom :: Γ) body B hinf)
        · simp at h
    | app f a =>
        simp only [inferType] at h
        cases hinf : inferType d Γ f with
        | none => simp [hinf] at h
        | some tf =>
            simp [hinf] at h
            cases tf with
            | pi dom cod =>
                simp only at h
                split at h
                · rename_i hchk
                  simp at h; subst h
                  exact .app (infer_sound d Γ f (.pi dom cod) hinf) (check_sound d Γ a dom hchk)
                · simp at h
            | _ => simp at h
    | papp p r =>
        simp only [inferType] at h
        split at h
        · rename_i hsc
          cases hinf : inferType d Γ p with
          | none => simp [hinf] at h
          | some tp =>
              simp [hinf] at h
              cases tp with
              | pathP fam a0 a1 =>
                  simp at h; subst h
                  exact .papp hsc (infer_sound d Γ p (.pathP fam a0 a1) hinf)
              | _ => simp at h
        · simp at h
    | _ => simp [inferType] at h
  termination_by (sizeOf t, 0)

  theorem check_sound (d : Nat) (Γ : Ctx) (t : Tm) (A : Ty)
      (h : checkType d Γ t A = true) : HasType d Γ t A := by
    unfold checkType at h
    split at h
    · rename_i dom body dom' cod
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hsc, rfl⟩, hbody⟩ := h
      exact .lam hsc (check_sound d (dom :: Γ) body cod hbody)
    · rename_i body fam a0 a1
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hbody, h0⟩, h1⟩ := h
      exact .plam (check_sound (d + 1) Γ.dshift body fam hbody) h0 h1
    · rename_i _ _
      cases hinf : inferType d Γ t with
      | none => simp [hinf] at h
      | some inferred =>
          simp [hinf, beq_iff_eq] at h; subst h
          exact infer_sound d Γ t inferred hinf
  termination_by (sizeOf t, 1)
end

#print axioms Tm.tsubst_dsubst_comm
#print axioms Tm.tsubst_comp
#print axioms check_sound

end Feijoa.Experiments.BindersUnscoped
