/-
  PoC 2 — Variant A: Well-Scoped de Bruijn Syntax (`Fin d`, `Fin n`)
  Tests ADR-06 on a dual-scope dependent cubical fragment (`Bool`, `Pi`, `PathP`):
  - Dimension substitution identity & composition
  - Term substitution identity & composition
  - Commutation law `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]`
  - Bidirectional checking (`inferType` / `checkType`) for `lam` and `plam` + soundness
-/

namespace Feijoa.Experiments.BindersScoped

/-! ## 1. Dimensions & Dimension Substitutions -/

inductive Dim (d : Nat) where
  | zero | one | var (i : Fin d)
  deriving DecidableEq, Repr

def Dim.subst {k d : Nat} (r : Dim d) (σ : Fin d → Dim k) : Dim k :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => σ i

abbrev DSub (k d : Nat) := Fin d → Dim k

def DSub.id {d : Nat} : DSub d d := Dim.var
def DSub.wk {d : Nat} : DSub (d + 1) d := fun i => .var i.succ
def DSub.comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) : DSub m d := fun i => (σ i).subst τ
def DSub.ext {k d : Nat} (σ : DSub k d) (r : Dim k) : DSub k (d + 1) := Fin.cases r σ
def DSub.lift {k d : Nat} (σ : DSub k d) : DSub (k + 1) (d + 1) :=
  Fin.cases (.var 0) (fun i => (σ i).subst DSub.wk)
def DSub.single {d : Nat} (r : Dim d) : DSub d (d + 1) := DSub.ext DSub.id r

theorem Dim.subst_id {d : Nat} (r : Dim d) : r.subst DSub.id = r := by
  cases r <;> rfl

theorem Dim.subst_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) (r : Dim d) :
    (r.subst σ).subst τ = r.subst (DSub.comp τ σ) := by
  cases r <;> rfl

theorem DSub.lift_id {d : Nat} : DSub.lift (DSub.id (d := d)) = DSub.id := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem DSub.lift_comp {m k d : Nat} (τ : DSub m k) (σ : DSub k d) :
    DSub.comp (DSub.lift τ) (DSub.lift σ) = DSub.lift (DSub.comp τ σ) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [DSub.comp, DSub.lift, Fin.cases_succ]
  cases σ j <;> rfl

/-! ## 2. Dual-Scoped Syntax (`d` dimensions, `n` term variables) -/

mutual
  inductive Ty : Nat → Nat → Type where
    | bool : Ty d n
    | pi (A : Ty d n) (B : Ty d (n + 1)) : Ty d n
    | pathP (A : Ty (d + 1) n) (a0 a1 : Tm d n) : Ty d n
    deriving DecidableEq

  inductive Tm : Nat → Nat → Type where
    | var (x : Fin n) : Tm d n
    | tt : Tm d n
    | ff : Tm d n
    | boolRec (C : Ty d (n + 1)) (u v0 v1 : Tm d n) : Tm d n
    | lam (A : Ty d n) (body : Tm d (n + 1)) : Tm d n
    | app (f a : Tm d n) : Tm d n
    | plam (body : Tm (d + 1) n) : Tm d n
    | papp (p : Tm d n) (r : Dim d) : Tm d n
    deriving DecidableEq
end

/-! ## 3. Dimension Substitution on Types & Terms -/

mutual
  def Ty.dsubst {k d n : Nat} (σ : DSub k d) : Ty d n → Ty k n
    | .bool => .bool
    | .pi A B => .pi (A.dsubst σ) (B.dsubst σ)
    | .pathP A a0 a1 => .pathP (A.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)

  def Tm.dsubst {k d n : Nat} (σ : DSub k d) : Tm d n → Tm k n
    | .var x => .var x
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.dsubst σ) (u.dsubst σ) (v0.dsubst σ) (v1.dsubst σ)
    | .lam A body => .lam (A.dsubst σ) (body.dsubst σ)
    | .app f a => .app (f.dsubst σ) (a.dsubst σ)
    | .plam body => .plam (body.dsubst (DSub.lift σ))
    | .papp p r => .papp (p.dsubst σ) (r.subst σ)
end

abbrev Ty.dshift {d n : Nat} (A : Ty d n) : Ty (d + 1) n := A.dsubst DSub.wk
abbrev Tm.dshift {d n : Nat} (t : Tm d n) : Tm (d + 1) n := t.dsubst DSub.wk
abbrev Ty.dsubst1 {d n : Nat} (r : Dim d) (A : Ty (d + 1) n) : Ty d n := A.dsubst (DSub.single r)
abbrev Tm.dsubst1 {d n : Nat} (r : Dim d) (t : Tm (d + 1) n) : Tm d n := t.dsubst (DSub.single r)

mutual
  theorem Ty.dsubst_id {d n : Nat} : ∀ (A : Ty d n), A.dsubst DSub.id = A
    | .bool => rfl
    | .pi A B => by simp [Ty.dsubst, Ty.dsubst_id A, Ty.dsubst_id B]
    | .pathP A a0 a1 => by
        simp [Ty.dsubst, DSub.lift_id, Ty.dsubst_id A, Tm.dsubst_id a0, Tm.dsubst_id a1]

  theorem Tm.dsubst_id {d n : Nat} : ∀ (t : Tm d n), t.dsubst DSub.id = t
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
  theorem Ty.dsubst_comp {m k d n : Nat} (τ : DSub m k) (σ : DSub k d) :
      ∀ (A : Ty d n), (A.dsubst σ).dsubst τ = A.dsubst (DSub.comp τ σ)
    | .bool => rfl
    | .pi A B => by simp [Ty.dsubst, Ty.dsubst_comp τ σ A, Ty.dsubst_comp τ σ B]
    | .pathP A a0 a1 => by
        simp [Ty.dsubst, Ty.dsubst_comp (DSub.lift τ) (DSub.lift σ) A, DSub.lift_comp,
              Tm.dsubst_comp τ σ a0, Tm.dsubst_comp τ σ a1]

  theorem Tm.dsubst_comp {m k d n : Nat} (τ : DSub m k) (σ : DSub k d) :
      ∀ (t : Tm d n), (t.dsubst σ).dsubst τ = t.dsubst (DSub.comp τ σ)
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

abbrev TRen (m n : Nat) := Fin n → Fin m

def TRen.id {n : Nat} : TRen n n := fun x => x
def TRen.wk {n : Nat} : TRen (n + 1) n := Fin.succ
def TRen.comp {l m n : Nat} (ρ₁ : TRen l m) (ρ₂ : TRen m n) : TRen l n := fun x => ρ₁ (ρ₂ x)
def TRen.lift {m n : Nat} (ρ : TRen m n) : TRen (m + 1) (n + 1) := Fin.cases 0 (fun x => (ρ x).succ)

theorem TRen.lift_id {n : Nat} : TRen.lift (TRen.id (n := n)) = TRen.id := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TRen.lift_comp {l m n : Nat} (ρ₁ : TRen l m) (ρ₂ : TRen m n) :
    TRen.comp (TRen.lift ρ₁) (TRen.lift ρ₂) = TRen.lift (TRen.comp ρ₁ ρ₂) := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

mutual
  def Ty.tren {d m n : Nat} (ρ : TRen m n) : Ty d n → Ty d m
    | .bool => .bool
    | .pi A B => .pi (A.tren ρ) (B.tren (TRen.lift ρ))
    | .pathP A a0 a1 => .pathP (A.tren ρ) (a0.tren ρ) (a1.tren ρ)

  def Tm.tren {d m n : Nat} (ρ : TRen m n) : Tm d n → Tm d m
    | .var x => .var (ρ x)
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.tren (TRen.lift ρ)) (u.tren ρ) (v0.tren ρ) (v1.tren ρ)
    | .lam A body => .lam (A.tren ρ) (body.tren (TRen.lift ρ))
    | .app f a => .app (f.tren ρ) (a.tren ρ)
    | .plam body => .plam (body.tren ρ)
    | .papp p r => .papp (p.tren ρ) r
end

abbrev Ty.tshift {d n : Nat} (A : Ty d n) : Ty d (n + 1) := A.tren TRen.wk
abbrev Tm.tshift {d n : Nat} (t : Tm d n) : Tm d (n + 1) := t.tren TRen.wk

mutual
  theorem Ty.tren_dsubst_comm {k d m n : Nat} (σ : DSub k d) (ρ : TRen m n) :
      ∀ (A : Ty d n), (A.tren ρ).dsubst σ = (A.dsubst σ).tren ρ
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tren, Ty.dsubst, Ty.tren_dsubst_comm σ ρ A, Ty.tren_dsubst_comm σ (TRen.lift ρ) B]
    | .pathP A a0 a1 => by
        simp [Ty.tren, Ty.dsubst, Ty.tren_dsubst_comm (DSub.lift σ) ρ A,
              Tm.tren_dsubst_comm σ ρ a0, Tm.tren_dsubst_comm σ ρ a1]

  theorem Tm.tren_dsubst_comm {k d m n : Nat} (σ : DSub k d) (ρ : TRen m n) :
      ∀ (t : Tm d n), (t.tren ρ).dsubst σ = (t.dsubst σ).tren ρ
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

abbrev TSub (d m n : Nat) := Fin n → Tm d m

def TSub.id {d n : Nat} : TSub d n n := Tm.var
def TSub.liftTm {d m n : Nat} (γ : TSub d m n) : TSub d (m + 1) (n + 1) :=
  Fin.cases (.var 0) (fun x => (γ x).tshift)
def TSub.liftDim {d m n : Nat} (γ : TSub d m n) : TSub (d + 1) m n :=
  fun x => (γ x).dshift
def TSub.single {d n : Nat} (u : Tm d n) : TSub d n (n + 1) := Fin.cases u TSub.id

mutual
  def Ty.tsubst {d m n : Nat} (γ : TSub d m n) : Ty d n → Ty d m
    | .bool => .bool
    | .pi A B => .pi (A.tsubst γ) (B.tsubst (TSub.liftTm γ))
    | .pathP A a0 a1 => .pathP (A.tsubst (TSub.liftDim γ)) (a0.tsubst γ) (a1.tsubst γ)

  def Tm.tsubst {d m n : Nat} (γ : TSub d m n) : Tm d n → Tm d m
    | .var x => γ x
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.tsubst (TSub.liftTm γ)) (u.tsubst γ) (v0.tsubst γ) (v1.tsubst γ)
    | .lam A body => .lam (A.tsubst γ) (body.tsubst (TSub.liftTm γ))
    | .app f a => .app (f.tsubst γ) (a.tsubst γ)
    | .plam body => .plam (body.tsubst (TSub.liftDim γ))
    | .papp p r => .papp (p.tsubst γ) r
end

abbrev Ty.tsubst1 {d n : Nat} (u : Tm d n) (A : Ty d (n + 1)) : Ty d n := A.tsubst (TSub.single u)
abbrev Tm.tsubst1 {d n : Nat} (u : Tm d n) (t : Tm d (n + 1)) : Tm d n := t.tsubst (TSub.single u)

def TSub.comp {d l m n : Nat} (δ : TSub d l m) (γ : TSub d m n) : TSub d l n :=
  fun x => (γ x).tsubst δ

def TSub.dsubst {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) : TSub k m n :=
  fun x => (γ x).dsubst σ

theorem TSub.liftTm_id {d n : Nat} : TSub.liftTm (TSub.id (d := d) (n := n)) = TSub.id := by
  funext x; refine Fin.cases rfl (fun _ => rfl) x

theorem TSub.liftDim_id {d n : Nat} : TSub.liftDim (TSub.id (d := d) (n := n)) = TSub.id := by
  funext x; rfl

mutual
  theorem Ty.tsubst_id {d n : Nat} : ∀ (A : Ty d n), A.tsubst TSub.id = A
    | .bool => rfl
    | .pi A B => by simp [Ty.tsubst, TSub.liftTm_id, Ty.tsubst_id A, Ty.tsubst_id B]
    | .pathP A a0 a1 => by
        simp [Ty.tsubst, TSub.liftDim_id, Ty.tsubst_id A, Tm.tsubst_id a0, Tm.tsubst_id a1]

  theorem Tm.tsubst_id {d n : Nat} : ∀ (t : Tm d n), t.tsubst TSub.id = t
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

/-! ### Renaming-substitution & term substitution composition -/

mutual
  theorem Ty.tren_tsubst {d l m n : Nat} (γ : TSub d l m) (ρ : TRen m n) :
      ∀ (A : Ty d n), (A.tren ρ).tsubst γ = A.tsubst (fun x => γ (ρ x))
    | .bool => rfl
    | .pi A B => by
        simp only [Ty.tren, Ty.tsubst, Ty.tren_tsubst γ ρ A, Ty.tren_tsubst (TSub.liftTm γ) (TRen.lift ρ) B]
        congr 1; congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
    | .pathP A a0 a1 => by
        simp [Ty.tren, Ty.tsubst, Ty.tren_tsubst (TSub.liftDim γ) ρ A,
              Tm.tren_tsubst γ ρ a0, Tm.tren_tsubst γ ρ a1]; rfl

  theorem Tm.tren_tsubst {d l m n : Nat} (γ : TSub d l m) (ρ : TRen m n) :
      ∀ (t : Tm d n), (t.tren ρ).tsubst γ = t.tsubst (fun x => γ (ρ x))
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tren, Tm.tsubst, Ty.tren_tsubst (TSub.liftTm γ) (TRen.lift ρ) C,
              Tm.tren_tsubst γ ρ u, Tm.tren_tsubst γ ρ v0, Tm.tren_tsubst γ ρ v1]
        congr 1; congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
    | .lam A body => by
        simp only [Tm.tren, Tm.tsubst, Ty.tren_tsubst γ ρ A, Tm.tren_tsubst (TSub.liftTm γ) (TRen.lift ρ) body]
        congr 1; congr 1; funext x; refine Fin.cases rfl (fun _ => rfl) x
    | .app f a => by simp [Tm.tren, Tm.tsubst, Tm.tren_tsubst γ ρ f, Tm.tren_tsubst γ ρ a]
    | .plam body => by simp [Tm.tren, Tm.tsubst, Tm.tren_tsubst (TSub.liftDim γ) ρ body]; rfl
    | .papp p r => by simp [Tm.tren, Tm.tsubst, Tm.tren_tsubst γ ρ p]
end

mutual
  theorem Ty.tren_comp {d l m n : Nat} (ρ₁ : TRen l m) (ρ₂ : TRen m n) :
      ∀ (A : Ty d n), (A.tren ρ₂).tren ρ₁ = A.tren (TRen.comp ρ₁ ρ₂)
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tren, Ty.tren_comp ρ₁ ρ₂ A, Ty.tren_comp (TRen.lift ρ₁) (TRen.lift ρ₂) B, TRen.lift_comp]
    | .pathP A a0 a1 => by
        simp [Ty.tren, Ty.tren_comp ρ₁ ρ₂ A, Tm.tren_comp ρ₁ ρ₂ a0, Tm.tren_comp ρ₁ ρ₂ a1]

  theorem Tm.tren_comp {d l m n : Nat} (ρ₁ : TRen l m) (ρ₂ : TRen m n) :
      ∀ (t : Tm d n), (t.tren ρ₂).tren ρ₁ = t.tren (TRen.comp ρ₁ ρ₂)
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
  theorem Ty.tsubst_tren {d l m n : Nat} (ρ : TRen l m) (γ : TSub d m n) :
      ∀ (A : Ty d n), (A.tsubst γ).tren ρ = A.tsubst (fun x => (γ x).tren ρ)
    | .bool => rfl
    | .pi A B => by
        simp only [Ty.tsubst, Ty.tren, Ty.tsubst_tren ρ γ A, Ty.tsubst_tren (TRen.lift ρ) (TSub.liftTm γ) B]
        congr 1; congr 1; funext x; refine Fin.cases rfl (fun y => ?_) x
        simp only [TSub.liftTm, Tm.tshift, Fin.cases_succ, Tm.tren_comp]; rfl
    | .pathP A a0 a1 => by
        simp only [Ty.tsubst, Ty.tren, Ty.tsubst_tren ρ (TSub.liftDim γ) A,
              Tm.tsubst_tren ρ γ a0, Tm.tsubst_tren ρ γ a1]
        congr 1; congr 1; funext x
        exact (Tm.tren_dsubst_comm DSub.wk ρ (γ x)).symm

  theorem Tm.tsubst_tren {d l m n : Nat} (ρ : TRen l m) (γ : TSub d m n) :
      ∀ (t : Tm d n), (t.tsubst γ).tren ρ = t.tsubst (fun x => (γ x).tren ρ)
    | .var _ => rfl
    | .tt => rfl
    | .ff => rfl
    | .boolRec C u v0 v1 => by
        simp only [Tm.tsubst, Tm.tren, Ty.tsubst_tren (TRen.lift ρ) (TSub.liftTm γ) C,
              Tm.tsubst_tren ρ γ u, Tm.tsubst_tren ρ γ v0, Tm.tsubst_tren ρ γ v1]
        congr 1; congr 1; funext x; refine Fin.cases rfl (fun y => ?_) x
        simp only [TSub.liftTm, Tm.tshift, Fin.cases_succ, Tm.tren_comp]; rfl
    | .lam A body => by
        simp only [Tm.tsubst, Tm.tren, Ty.tsubst_tren ρ γ A, Tm.tsubst_tren (TRen.lift ρ) (TSub.liftTm γ) body]
        congr 1; congr 1; funext x; refine Fin.cases rfl (fun y => ?_) x
        simp only [TSub.liftTm, Tm.tshift, Fin.cases_succ, Tm.tren_comp]; rfl
    | .app f a => by simp [Tm.tsubst, Tm.tren, Tm.tsubst_tren ρ γ f, Tm.tsubst_tren ρ γ a]
    | .plam body => by
        simp only [Tm.tsubst, Tm.tren, Tm.tsubst_tren ρ (TSub.liftDim γ) body]
        congr 1; congr 1; funext x; exact (Tm.tren_dsubst_comm DSub.wk ρ (γ x)).symm
    | .papp p r => by simp [Tm.tsubst, Tm.tren, Tm.tsubst_tren ρ γ p]
end

/-! ## 5. Commutation Law: `(t[γ])⟨σ⟩ = (t⟨σ⟩)[γ⟨σ⟩]` -/

theorem TSub.dsubst_liftTm {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    TSub.dsubst σ (TSub.liftTm γ) = TSub.liftTm (TSub.dsubst σ γ) := by
  funext x; refine Fin.cases rfl (fun y => ?_) x
  simp only [TSub.dsubst, TSub.liftTm, Tm.tshift, Fin.cases_succ]
  exact Tm.tren_dsubst_comm σ TRen.wk (γ y)

theorem TSub.dsubst_liftDim {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
    TSub.dsubst (DSub.lift σ) (TSub.liftDim γ) = TSub.liftDim (TSub.dsubst σ γ) := by
  funext x
  simp only [TSub.dsubst, TSub.liftDim, Tm.dshift, Tm.dsubst_comp]
  have hsub : DSub.comp (DSub.lift σ) DSub.wk = DSub.comp DSub.wk σ := by
    funext i; rfl
  rw [hsub]

mutual
  theorem Ty.tsubst_dsubst_comm {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
      ∀ (A : Ty d n), (A.tsubst γ).dsubst σ = (A.dsubst σ).tsubst (TSub.dsubst σ γ)
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tsubst, Ty.dsubst, Ty.tsubst_dsubst_comm σ γ A,
              Ty.tsubst_dsubst_comm σ (TSub.liftTm γ) B, TSub.dsubst_liftTm]
    | .pathP A a0 a1 => by
        simp [Ty.tsubst, Ty.dsubst, Ty.tsubst_dsubst_comm (DSub.lift σ) (TSub.liftDim γ) A,
              TSub.dsubst_liftDim, Tm.tsubst_dsubst_comm σ γ a0, Tm.tsubst_dsubst_comm σ γ a1]

  theorem Tm.tsubst_dsubst_comm {k d m n : Nat} (σ : DSub k d) (γ : TSub d m n) :
      ∀ (t : Tm d n), (t.tsubst γ).dsubst σ = (t.dsubst σ).tsubst (TSub.dsubst σ γ)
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

theorem TSub.liftTm_comp {d l m n : Nat} (δ : TSub d l m) (γ : TSub d m n) :
    TSub.comp (TSub.liftTm δ) (TSub.liftTm γ) = TSub.liftTm (TSub.comp δ γ) := by
  funext x; refine Fin.cases rfl (fun y => ?_) x
  simp only [TSub.comp, TSub.liftTm, Tm.tshift, Fin.cases_succ, Tm.tren_tsubst, Tm.tsubst_tren]
  rfl

theorem TSub.liftDim_comp {d l m n : Nat} (δ : TSub d l m) (γ : TSub d m n) :
    TSub.comp (TSub.liftDim δ) (TSub.liftDim γ) = TSub.liftDim (TSub.comp δ γ) := by
  funext x
  simp only [TSub.comp, TSub.liftDim, Tm.dshift]
  exact (Tm.tsubst_dsubst_comm DSub.wk δ (γ x)).symm

mutual
  theorem Ty.tsubst_comp {d l m n : Nat} (δ : TSub d l m) (γ : TSub d m n) :
      ∀ (A : Ty d n), (A.tsubst γ).tsubst δ = A.tsubst (TSub.comp δ γ)
    | .bool => rfl
    | .pi A B => by
        simp [Ty.tsubst, Ty.tsubst_comp δ γ A,
              Ty.tsubst_comp (TSub.liftTm δ) (TSub.liftTm γ) B, TSub.liftTm_comp]
    | .pathP A a0 a1 => by
        simp [Ty.tsubst, Ty.tsubst_comp (TSub.liftDim δ) (TSub.liftDim γ) A,
              TSub.liftDim_comp, Tm.tsubst_comp δ γ a0, Tm.tsubst_comp δ γ a1]

  theorem Tm.tsubst_comp {d l m n : Nat} (δ : TSub d l m) (γ : TSub d m n) :
      ∀ (t : Tm d n), (t.tsubst γ).tsubst δ = t.tsubst (TSub.comp δ γ)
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

/-! ## 7. Bidirectional Checker & Soundness (`lam` and `plam`) -/

inductive Ctx : Nat → Nat → Type where
  | nil : Ctx d 0
  | cons (Γ : Ctx d n) (A : Ty d n) : Ctx d (n + 1)

def Ctx.dshift {d n : Nat} : Ctx d n → Ctx (d + 1) n
  | .nil => .nil
  | .cons Γ A => .cons Γ.dshift A.dshift

def Ctx.lookup {d n : Nat} : Ctx d n → Fin n → Ty d n
  | .cons _ A, ⟨0, _⟩ => A.tshift
  | .cons Γ _, ⟨k + 1, hk⟩ => (Γ.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩).tshift

/-- Declarative typing relation: ZERO scoping side conditions! -/
inductive HasType : ∀ {d n}, Ctx d n → Tm d n → Ty d n → Prop where
  | var {d n} {Γ : Ctx d n} (x : Fin n) : HasType Γ (.var x) (Γ.lookup x)
  | tt {d n} {Γ : Ctx d n} : HasType Γ .tt .bool
  | ff {d n} {Γ : Ctx d n} : HasType Γ .ff .bool
  | lam {d n} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {t : Tm d (n + 1)} :
      HasType (.cons Γ A) t B →
      HasType Γ (.lam A t) (.pi A B)
  | app {d n} {Γ : Ctx d n} {A : Ty d n} {B : Ty d (n + 1)} {f a : Tm d n} :
      HasType Γ f (.pi A B) →
      HasType Γ a A →
      HasType Γ (.app f a) (B.tsubst1 a)
  | plam {d n} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} {t : Tm (d + 1) n} :
      HasType Γ.dshift t A →
      t.dsubst1 .zero = a0 →
      t.dsubst1 .one = a1 →
      HasType Γ (.plam t) (.pathP A a0 a1)
  | papp {d n} {Γ : Ctx d n} {A : Ty (d + 1) n} {a0 a1 : Tm d n} {p : Tm d n} (r : Dim d) :
      HasType Γ p (.pathP A a0 a1) →
      HasType Γ (.papp p r) (A.dsubst1 r)

mutual
  def inferType {d n : Nat} (Γ : Ctx d n) (t : Tm d n) : Option (Ty d n) :=
    match t with
    | .var x => some (Γ.lookup x)
    | .tt => some .bool
    | .ff => some .bool
    | .lam A body => (inferType (.cons Γ A) body).map (Ty.pi A)
    | .app f a =>
        match inferType Γ f with
        | some (.pi A B) =>
            if checkType Γ a A then some (B.tsubst1 a) else none
        | _ => none
    | .papp p r =>
        match inferType Γ p with
        | some (.pathP A _ _) => some (A.dsubst1 r)
        | _ => none
    | _ => none
  termination_by (sizeOf t, 0)

  def checkType {d n : Nat} (Γ : Ctx d n) (t : Tm d n) (expected : Ty d n) : Bool :=
    match t, expected with
    | .lam A body, .pi A' B =>
        (A == A') && checkType (.cons Γ A) body B
    | .plam body, .pathP A a0 a1 =>
        checkType Γ.dshift body A &&
        (body.dsubst1 .zero == a0) &&
        (body.dsubst1 .one == a1)
    | t', expected' =>
        match inferType Γ t' with
        | some inferred => inferred == expected'
        | none => false
  termination_by (sizeOf t, 1)
end

mutual
  theorem infer_sound {d n : Nat} (Γ : Ctx d n) (t : Tm d n) (A : Ty d n)
      (h : inferType Γ t = some A) : HasType Γ t A := by
    cases t with
    | var x => simp [inferType] at h; subst h; exact .var x
    | tt => simp [inferType] at h; subst h; exact .tt
    | ff => simp [inferType] at h; subst h; exact .ff
    | lam dom body =>
        simp only [inferType] at h
        cases hinf : inferType (.cons Γ dom) body with
        | none => simp [hinf] at h
        | some B =>
            simp [hinf] at h; subst h
            exact .lam (infer_sound (.cons Γ dom) body B hinf)
    | app f a =>
        simp only [inferType] at h
        cases hinf : inferType Γ f with
        | none => simp [hinf] at h
        | some tf =>
            simp [hinf] at h
            cases tf with
            | pi dom cod =>
                simp only at h
                split at h
                · rename_i hchk
                  simp at h; subst h
                  exact .app (infer_sound Γ f (.pi dom cod) hinf) (check_sound Γ a dom hchk)
                · simp at h
            | _ => simp at h
    | papp p r =>
        simp only [inferType] at h
        cases hinf : inferType Γ p with
        | none => simp [hinf] at h
        | some tp =>
            simp [hinf] at h
            cases tp with
            | pathP fam a0 a1 =>
                simp at h; subst h
                exact .papp r (infer_sound Γ p (.pathP fam a0 a1) hinf)
            | _ => simp at h
    | _ => simp [inferType] at h
  termination_by (sizeOf t, 0)

  theorem check_sound {d n : Nat} (Γ : Ctx d n) (t : Tm d n) (A : Ty d n)
      (h : checkType Γ t A = true) : HasType Γ t A := by
    unfold checkType at h
    split at h
    · rename_i dom body dom' cod
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hbody⟩ := h
      exact .lam (check_sound (.cons Γ dom) body cod hbody)
    · rename_i body fam a0 a1
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hbody, h0⟩, h1⟩ := h
      exact .plam (check_sound Γ.dshift body fam hbody) h0 h1
    · rename_i _ _
      cases hinf : inferType Γ t with
      | none => simp [hinf] at h
      | some inferred =>
          simp [hinf, beq_iff_eq] at h; subst h
          exact infer_sound Γ t inferred hinf
  termination_by (sizeOf t, 1)
end

#print axioms Tm.tsubst_dsubst_comm
#print axioms Tm.tsubst_comp
#print axioms check_sound

end Feijoa.Experiments.BindersScoped
