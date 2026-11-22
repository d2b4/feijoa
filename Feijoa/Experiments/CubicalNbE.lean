import Feijoa.Experiments.CubicalCof

/-!
# PoC 5B — `F2` Cubical Kernel: Cofibrations, Systems, Dependent `com`, Fuel-Bounded Face-Aware Conversion, Soundness & Benchmarks

Tests both:
1. **`Q5` (`F2` entry gate):** Can fuel-bounded face-aware cubical conversion and
   bidirectional checking over Cartesian cofibrations (`=, ∨, ∧, ∀`), `abort`/`split`,
   and dependent `com` (`Bool` `fhcom`, `Π`, `PathP`) prove **`check_sound` ahead of
   normalization/completeness** while running fast (< 50 ms) in compiled Lean on
   diagonals, `sym`, `trans`, nested `com`, and disjunctive faces?
2. **`ADR-06` stress test:** Does well-scoped dual-indexed syntax (`Fin d`, `Fin n`)
   stay cast-free (`0` uses of `▸`/`cast`) and compile fast once `Cof d`, `split`,
   `com`, and `fhcom` enter the mutual inductive?
-/

namespace Feijoa.Experiments.CubicalNbE

open Feijoa.Experiments.CubicalCof

/-! ## 1. Structured Outcomes (ADR-04) & Well-Scoped `F2` Syntax (ADR-06) -/

inductive FuelStage where
  | norm
  | conv
  | check
  deriving DecidableEq, Repr

inductive KernelErr where
  | expectedPi
  | expectedPathP
  | expectedBool
  | typeMismatch
  | badEndpoint
  | badCap
  | badOverlap
  | coverNotEntailed
  | notInconsistent
  | cannotInfer
  deriving DecidableEq, Repr

inductive CheckOutcome (α : Type) where
  | ok (val : α)
  | error (err : KernelErr)
  | outOfFuel (stage : FuelStage)
  deriving DecidableEq, Repr

def CheckOutcome.bind {α β : Type} : CheckOutcome α → (α → CheckOutcome β) → CheckOutcome β
  | .ok a, f => f a
  | .error e, _ => .error e
  | .outOfFuel s, _ => .outOfFuel s

theorem CheckOutcome.bind_eq_ok {α β : Type} {x : CheckOutcome α} {f : α → CheckOutcome β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error _ => cases h
  | outOfFuel _ => cases h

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
    | abort : Tm d n
    | split (φ : Cof d) (t : Tm d n) (ψ : Cof d) (u : Tm d n) : Tm d n
    | com (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n
    | fhcom (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n
    | ann (t : Tm d n) (A : Ty d n) : Tm d n
    deriving DecidableEq
end

/-! ## 2. Dual-Scope Substitutions (Zero Casts!) -/

/-- Insert an unused dimension at index 1 (`0 ↦ 0, k+1 ↦ k+2`). -/
def DSub.insert1 {d : Nat} : DSub (d + 2) (d + 1) :=
  Fin.cases (.var 0) (fun k => .var k.succ.succ)

/-- Swap the two innermost dimensions `0` and `1`. -/
def DSub.swap01 {d : Nat} : DSub (d + 2) (d + 2) :=
  Fin.cases (.var 1) (Fin.cases (.var 0) (fun k => .var k.succ.succ))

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
    | .abort => .abort
    | .split φ t ψ u => .split (φ.dsubst σ) (t.dsubst σ) (ψ.dsubst σ) (u.dsubst σ)
    | .com A r r' φ t b =>
        .com (A.dsubst (DSub.lift σ)) (r.subst σ) (r'.subst σ)
          (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ)
    | .fhcom r r' φ t b =>
        .fhcom (r.subst σ) (r'.subst σ) (φ.dsubst σ) (t.dsubst (DSub.lift σ)) (b.dsubst σ)
    | .ann t A => .ann (t.dsubst σ) (A.dsubst σ)
end

abbrev Ty.dshift {d n : Nat} (A : Ty d n) : Ty (d + 1) n := A.dsubst DSub.wk
abbrev Tm.dshift {d n : Nat} (t : Tm d n) : Tm (d + 1) n := t.dsubst DSub.wk
abbrev Ty.dsubst1 {d n : Nat} (A : Ty (d + 1) n) (r : Dim d) : Ty d n := A.dsubst (DSub.single r)
abbrev Tm.dsubst1 {d n : Nat} (t : Tm (d + 1) n) (r : Dim d) : Tm d n := t.dsubst (DSub.single r)

abbrev TRen (m n : Nat) := Fin n → Fin m
def TRen.wk {n : Nat} : TRen (n + 1) n := Fin.succ
def TRen.lift {m n : Nat} (ρ : TRen m n) : TRen (m + 1) (n + 1) :=
  Fin.cases 0 (fun x => (ρ x).succ)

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
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tren ρ) ψ (u.tren ρ)
    | .com A r r' φ t b => .com (A.tren ρ) r r' φ (t.tren ρ) (b.tren ρ)
    | .fhcom r r' φ t b => .fhcom r r' φ (t.tren ρ) (b.tren ρ)
    | .ann t A => .ann (t.tren ρ) (A.tren ρ)
end

abbrev Ty.tshift {d n : Nat} (A : Ty d n) : Ty d (n + 1) := A.tren TRen.wk
abbrev Tm.tshift {d n : Nat} (t : Tm d n) : Tm d (n + 1) := t.tren TRen.wk

abbrev TSub (d m n : Nat) := Fin n → Tm d m
def TSub.single {d n : Nat} (u : Tm d n) : TSub d n (n + 1) := Fin.cases u Tm.var
def TSub.replace0 {d n : Nat} (u : Tm d (n + 1)) : TSub d (n + 1) (n + 1) :=
  Fin.cases u (fun x => .var x.succ)
def TSub.lift {d m n : Nat} (γ : TSub d m n) : TSub d (m + 1) (n + 1) :=
  Fin.cases (.var 0) (fun x => (γ x).tshift)
def TSub.liftDim {d m n : Nat} (γ : TSub d m n) : TSub (d + 1) m n :=
  fun x => (γ x).dshift

mutual
  def Ty.tsubst {d m n : Nat} (γ : TSub d m n) : Ty d n → Ty d m
    | .bool => .bool
    | .pi A B => .pi (A.tsubst γ) (B.tsubst (TSub.lift γ))
    | .pathP A a0 a1 => .pathP (A.tsubst (TSub.liftDim γ)) (a0.tsubst γ) (a1.tsubst γ)

  def Tm.tsubst {d m n : Nat} (γ : TSub d m n) : Tm d n → Tm d m
    | .var x => γ x
    | .tt => .tt
    | .ff => .ff
    | .boolRec C u v0 v1 => .boolRec (C.tsubst (TSub.lift γ)) (u.tsubst γ) (v0.tsubst γ) (v1.tsubst γ)
    | .lam A body => .lam (A.tsubst γ) (body.tsubst (TSub.lift γ))
    | .app f a => .app (f.tsubst γ) (a.tsubst γ)
    | .plam body => .plam (body.tsubst (TSub.liftDim γ))
    | .papp p r => .papp (p.tsubst γ) r
    | .abort => .abort
    | .split φ t ψ u => .split φ (t.tsubst γ) ψ (u.tsubst γ)
    | .com A r r' φ t b => .com (A.tsubst (TSub.liftDim γ)) r r' φ (t.tsubst (TSub.liftDim γ)) (b.tsubst γ)
    | .fhcom r r' φ t b => .fhcom r r' φ (t.tsubst (TSub.liftDim γ)) (b.tsubst γ)
    | .ann t A => .ann (t.tsubst γ) (A.tsubst γ)
end

abbrev Ty.tsubst1 {d n : Nat} (A : Ty d (n + 1)) (u : Tm d n) : Ty d n := A.tsubst (TSub.single u)
abbrev Tm.tsubst1 {d n : Nat} (t : Tm d (n + 1)) (u : Tm d n) : Tm d n := t.tsubst (TSub.single u)

/-! ### Derived Cubical Reducts for `coe`, `com` in `Π`, and `com` in `PathP` -/

def Tm.coe {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .com A r r' .cbot .abort b

/-- Angiuli et al. §2.8: `com (i . Π (x : A) B) r r' φ (i . t) b`. -/
def comPiReduct {d n : Nat} (A : Ty (d + 1) n) (B : Ty (d + 1) (n + 1))
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let back : Tm (d + 1) (n + 1) :=
    Tm.coe ((A.tshift).dsubst DSub.insert1) r'.dshift (.var 0) (.var 0)
  let backAtR : Tm d (n + 1) :=
    Tm.coe A.tshift r' r (.var 0)
  let B' : Ty (d + 1) (n + 1) := B.tsubst (TSub.replace0 back)
  let tube : Tm (d + 1) (n + 1) := .app t.tshift back
  let cap : Tm d (n + 1) := .app b.tshift backAtR
  .lam (A.dsubst1 r') (.com B' r r' φ tube cap)

/-- Angiuli et al. §2.10: `com (i . PathP (j . A) a0 a1) r r' φ (i . t) b`. -/
def comPathPReduct {d n : Nat} (A : Ty (d + 2) n) (a0 a1 : Tm (d + 1) n)
    (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n :=
  let φ_ext : Cof (d + 1) := .cor φ.dshift (.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one))
  let tube : Tm (d + 2) n :=
    .split φ.dshift.dshift (.papp (t.dsubst DSub.insert1) (.var 1))
      (.cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one))
      (.split (.ceq (.var 1) .zero) (a0.dsubst DSub.insert1)
              (.ceq (.var 1) .one) (a1.dsubst DSub.insert1))
  let cap : Tm (d + 1) n := .papp b.dshift (.var 0)
  .plam (.com (A.dsubst DSub.swap01) r.dshift r'.dshift φ_ext tube cap)

/-! ## 3. Contexts, Declarative `F2` Conversion (`TyEq`, `TmEq`), and Typing (`HasType`) -/

inductive Ctx (d : Nat) : Nat → Type where
  | nil : Ctx d 0
  | cons {n : Nat} (Γ : Ctx d n) (A : Ty d n) : Ctx d (n + 1)

def Ctx.lookup {d n : Nat} : Ctx d n → Fin n → Ty d n
  | .cons _ A, ⟨0, _⟩ => A.tshift
  | .cons Γ _, ⟨k + 1, hk⟩ => (Γ.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩).tshift

def Ctx.dsubst {k d n : Nat} (σ : DSub k d) : Ctx d n → Ctx k n
  | .nil => .nil
  | .cons Γ A => .cons (Γ.dsubst σ) (A.dsubst σ)

abbrev Ctx.dshift {d n : Nat} (Γ : Ctx d n) : Ctx (d + 1) n := Γ.dsubst DSub.wk
abbrev FaceShift {d : Nat} (Φ : List (Cof d)) : List (Cof (d + 1)) := Φ.map Cof.dshift

mutual
  inductive TyEq : {d n : Nat} → List (Cof d) → Ctx d n → Ty d n → Ty d n → Prop where
    | refl : TyEq Φ Γ A A
    | symm : TyEq Φ Γ A B → TyEq Φ Γ B A
    | trans : TyEq Φ Γ A B → TyEq Φ Γ B C → TyEq Φ Γ A C
    | weaken : (∀ x ∈ Φ, x ∈ Ψ) → TyEq Φ Γ A B → TyEq Ψ Γ A B
    | cut : (∀ x ∈ Φ, Entails Ψ x) → TyEq Φ Γ A B → TyEq Ψ Γ A B
    | absurd : Entails Φ .cbot → TyEq Φ Γ A B
    | split : Entails Φ (.cor φ ψ) → TyEq (φ :: Φ) Γ A B → TyEq (ψ :: Φ) Γ A B → TyEq Φ Γ A B
    | unify {d n : Nat} {Φ : List (Cof d)} {Γ : Ctx d n} (θ : DSub d d) {A B : Ty d n} :
        EntailsUnifier Φ θ → TyEq Φ (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ) → TyEq Φ Γ A B
    | pi : TyEq Φ Γ A A' → TyEq Φ (.cons Γ A) B B' → TyEq Φ Γ (.pi A B) (.pi A' B')
    | pathP : TyEq (FaceShift Φ) Γ.dshift A A' → TmEq Φ Γ a0 a0' → TmEq Φ Γ a1 a1' →
        TyEq Φ Γ (.pathP A a0 a1) (.pathP A' a0' a1')

  inductive TmEq : {d n : Nat} → List (Cof d) → Ctx d n → Tm d n → Tm d n → Prop where
    | refl : TmEq Φ Γ t t
    | symm : TmEq Φ Γ t u → TmEq Φ Γ u t
    | trans : TmEq Φ Γ t u → TmEq Φ Γ u v → TmEq Φ Γ t v
    | weaken : (∀ x ∈ Φ, x ∈ Ψ) → TmEq Φ Γ t u → TmEq Ψ Γ t u
    | cut : (∀ x ∈ Φ, Entails Ψ x) → TmEq Φ Γ t u → TmEq Ψ Γ t u
    | absurd : Entails Φ .cbot → TmEq Φ Γ t u
    | split : Entails Φ (.cor φ ψ) → TmEq (φ :: Φ) Γ t u → TmEq (ψ :: Φ) Γ t u → TmEq Φ Γ t u
    | unify {d n : Nat} {Φ : List (Cof d)} {Γ : Ctx d n} (θ : DSub d d) {t u : Tm d n} :
        EntailsUnifier Φ θ → TmEq Φ (Γ.dsubst θ) (t.dsubst θ) (u.dsubst θ) → TmEq Φ Γ t u
    | boolRec : TyEq Φ (.cons Γ .bool) C C' → TmEq Φ Γ u u' → TmEq Φ Γ v0 v0' → TmEq Φ Γ v1 v1' →
        TmEq Φ Γ (.boolRec C u v0 v1) (.boolRec C' u' v0' v1')
    | lam : TyEq Φ Γ A A' → TmEq Φ (.cons Γ A) b b' → TmEq Φ Γ (.lam A b) (.lam A' b')
    | app : TmEq Φ Γ f f' → TmEq Φ Γ a a' → TmEq Φ Γ (.app f a) (.app f' a')
    | plam : TmEq (FaceShift Φ) Γ.dshift b b' → TmEq Φ Γ (.plam b) (.plam b')
    | papp : TmEq Φ Γ p p' → Entails Φ (.ceq r r') → TmEq Φ Γ (.papp p r) (.papp p' r')
    | split_cong : CofEq Φ φ φ' → TmEq (φ :: Φ) Γ t t' →
        CofEq Φ ψ ψ' → TmEq (ψ :: Φ) Γ u u' →
        TmEq Φ Γ (.split φ t ψ u) (.split φ' t' ψ' u')
    | com_cong : TyEq (FaceShift Φ) Γ.dshift A A' → Entails Φ (.ceq r1 r2) → Entails Φ (.ceq r1' r2') →
        CofEq Φ φ φ' → TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t t' → TmEq Φ Γ b b' →
        TmEq Φ Γ (.com A r1 r1' φ t b) (.com A' r2 r2' φ' t' b')
    | fhcom_cong : Entails Φ (.ceq r1 r2) → Entails Φ (.ceq r1' r2') →
        CofEq Φ φ φ' → TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t t' → TmEq Φ Γ b b' →
        TmEq Φ Γ (.fhcom r1 r1' φ t b) (.fhcom r2 r2' φ' t' b')
    | boolRec_tt : TmEq Φ Γ (.boolRec C .tt v0 v1) v0
    | boolRec_ff : TmEq Φ Γ (.boolRec C .ff v0 v1) v1
    | beta_pi : TmEq Φ Γ (.app (.lam A body) a) (body.tsubst1 a)
    | beta_pathP : TmEq Φ Γ (.papp (.plam body) r) (body.dsubst1 r)
    | papp_var_zero {d n : Nat} {Φ : List (Cof d)} {Γ : Ctx d n} {x : Fin n} {A : Ty (d + 1) n}
        {a0 a1 : Tm d n} {r : Dim d} :
        Γ.lookup x = .pathP A a0 a1 → Entails Φ (.ceq r .zero) → TmEq Φ Γ (.papp (.var x) r) a0
    | papp_var_one {d n : Nat} {Φ : List (Cof d)} {Γ : Ctx d n} {x : Fin n} {A : Ty (d + 1) n}
        {a0 a1 : Tm d n} {r : Dim d} :
        Γ.lookup x = .pathP A a0 a1 → Entails Φ (.ceq r .one) → TmEq Φ Γ (.papp (.var x) r) a1
    | eta_pi (A : Ty d n) :
        TmEq Φ (.cons Γ A) (.app f.tshift (.var 0)) (.app g.tshift (.var 0)) → TmEq Φ Γ f g
    | eta_pathP :
        TmEq (FaceShift Φ) Γ.dshift (.papp p.dshift (.var 0)) (.papp q.dshift (.var 0)) → TmEq Φ Γ p q
    | split_l : Entails Φ φ → TmEq Φ Γ (.split φ t ψ u) t
    | split_r : Entails Φ ψ → TmEq Φ Γ (.split φ t ψ u) u
    | com_refl : Entails Φ (.ceq r r') → TmEq Φ Γ (.com A r r' φ t b) b
    | com_tube : Entails Φ φ → TmEq Φ Γ (.com A r r' φ t b) (t.dsubst1 r')
    | com_bool_tt : TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t .tt → TmEq Φ Γ b .tt →
        TmEq Φ Γ (.com .bool r r' φ t b) .tt
    | com_bool_ff : TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t .ff → TmEq Φ Γ b .ff →
        TmEq Φ Γ (.com .bool r r' φ t b) .ff
    | com_bool_fhcom : TmEq Φ Γ (.com .bool r r' φ t b) (.fhcom r r' φ t b)
    | fhcom_refl : Entails Φ (.ceq r r') → TmEq Φ Γ (.fhcom r r' φ t b) b
    | fhcom_tube : Entails Φ φ → TmEq Φ Γ (.fhcom r r' φ t b) (t.dsubst1 r')
    | fhcom_tt : TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t .tt → TmEq Φ Γ b .tt →
        TmEq Φ Γ (.fhcom r r' φ t b) .tt
    | fhcom_ff : TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t .ff → TmEq Φ Γ b .ff →
        TmEq Φ Γ (.fhcom r r' φ t b) .ff
    | com_pi : TmEq Φ Γ (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b)
    | com_pathP : TmEq Φ Γ (.com (.pathP A a0 a1) r r' φ t b) (comPathPReduct A a0 a1 r r' φ t b)
    | ann : TmEq Φ Γ (.ann t A) t
end

inductive HasType : {d n : Nat} → List (Cof d) → Ctx d n → Tm d n → Ty d n → Prop where
  | var (x : Fin n) : HasType Φ Γ (.var x) (Γ.lookup x)
  | tt : HasType Φ Γ .tt .bool
  | ff : HasType Φ Γ .ff .bool
  | boolRec :
      HasType Φ Γ u .bool →
      HasType Φ Γ v0 (C.tsubst1 .tt) →
      HasType Φ Γ v1 (C.tsubst1 .ff) →
      HasType Φ Γ (.boolRec C u v0 v1) (C.tsubst1 u)
  | lam :
      HasType Φ (.cons Γ A) body B →
      HasType Φ Γ (.lam A body) (.pi A B)
  | app :
      HasType Φ Γ f (.pi A B) →
      HasType Φ Γ a A →
      HasType Φ Γ (.app f a) (B.tsubst1 a)
  | plam :
      HasType (FaceShift Φ) Γ.dshift body A →
      TmEq Φ Γ (body.dsubst1 .zero) a0 →
      TmEq Φ Γ (body.dsubst1 .one) a1 →
      HasType Φ Γ (.plam body) (.pathP A a0 a1)
  | papp (r : Dim d) :
      HasType Φ Γ p (.pathP A a0 a1) →
      HasType Φ Γ (.papp p r) (A.dsubst1 r)
  | abort :
      Entails Φ .cbot →
      HasType Φ Γ .abort A
  | split :
      Entails Φ (.cor φ ψ) →
      HasType (φ :: Φ) Γ t A →
      HasType (ψ :: Φ) Γ u A →
      TmEq (φ :: ψ :: Φ) Γ t u →
      HasType Φ Γ (.split φ t ψ u) A
  | com :
      HasType (φ.dshift :: FaceShift Φ) Γ.dshift t A →
      HasType Φ Γ b (A.dsubst1 r) →
      TmEq (φ :: Φ) Γ (t.dsubst1 r) b →
      HasType Φ Γ (.com A r r' φ t b) (A.dsubst1 r')
  | fhcom :
      HasType (φ.dshift :: FaceShift Φ) Γ.dshift t .bool →
      HasType Φ Γ b .bool →
      TmEq (φ :: Φ) Γ (t.dsubst1 r) b →
      HasType Φ Γ (.fhcom r r' φ t b) .bool
  | ann :
      HasType Φ Γ t A →
      HasType Φ Γ (.ann t A) A
  | conv :
      HasType Φ Γ t A → TyEq Φ Γ A B → HasType Φ Γ t B

/-! ### Face-Splitting Helpers -/

theorem TyEq.dnf_elim {d n : Nat} {Φ : List (Cof d)} {Γ : Ctx d n}
    {Ds : List (List (Eqn d))} {A B : Ty d n}
    (h : Entails Φ (dnf Ds))
    (hC : ∀ C ∈ Ds, TyEq (conj C :: Φ) Γ A B) : TyEq Φ Γ A B := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h
  | cons C Ds ih =>
      refine .split h (hC C List.mem_cons_self) ?_
      refine ih (.head _ _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).weaken fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

theorem TmEq.dnf_elim {d n : Nat} {Φ : List (Cof d)} {Γ : Ctx d n}
    {Ds : List (List (Eqn d))} {t u : Tm d n}
    (h : Entails Φ (dnf Ds))
    (hC : ∀ C ∈ Ds, TmEq (conj C :: Φ) Γ t u) : TmEq Φ Γ t u := by
  induction Ds generalizing Φ with
  | nil => exact .absurd h
  | cons C Ds ih =>
      refine .split h (hC C List.mem_cons_self) ?_
      refine ih (.head _ _) fun C' hC' => ?_
      exact (hC C' (List.mem_cons_of_mem _ hC')).weaken fun x hx => by
        cases hx with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

theorem TyEq.split_choices {d n : Nat} (Ds : List (List (List (Eqn d))))
    (Γ : Ctx d n) (A B : Ty d n) :
    ∀ (Ψ : List (Cof d)),
      (∀ D ∈ Ds, Entails Ψ (dnf D)) →
      (∀ C ∈ choices Ds, TyEq (C.map eqc ++ Ψ) Γ A B) →
      TyEq Ψ Γ A B := by
  induction Ds with
  | nil => intro Ψ _ hC; exact hC [] List.mem_cons_self
  | cons D Ds ih =>
      intro Ψ hD hC
      refine TyEq.dnf_elim (hD D List.mem_cons_self) fun C0 hC0 => ?_
      refine ih (conj C0 :: Ψ) (fun D' hD' => ?_) (fun C' hC' => ?_)
      · exact (hD D' (List.mem_cons_of_mem _ hD')).weaken fun _ hx => List.mem_cons_of_mem _ hx
      · have hmem : C0 ++ C' ∈ choices (D :: Ds) :=
          List.mem_flatMap.mpr ⟨C0, hC0, List.mem_map_of_mem hC'⟩
        refine (hC (C0 ++ C') hmem).cut fun x hx => ?_
        rw [List.map_append, List.append_assoc] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          exact conj_proj he (.hyp (List.mem_append_right _ List.mem_cons_self))
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact .hyp (List.mem_append_left _ h21)
          · exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ h22))

theorem TmEq.split_choices {d n : Nat} (Ds : List (List (List (Eqn d))))
    (Γ : Ctx d n) (t u : Tm d n) :
    ∀ (Ψ : List (Cof d)),
      (∀ D ∈ Ds, Entails Ψ (dnf D)) →
      (∀ C ∈ choices Ds, TmEq (C.map eqc ++ Ψ) Γ t u) →
      TmEq Ψ Γ t u := by
  induction Ds with
  | nil => intro Ψ _ hC; exact hC [] List.mem_cons_self
  | cons D Ds ih =>
      intro Ψ hD hC
      refine TmEq.dnf_elim (hD D List.mem_cons_self) fun C0 hC0 => ?_
      refine ih (conj C0 :: Ψ) (fun D' hD' => ?_) (fun C' hC' => ?_)
      · exact (hD D' (List.mem_cons_of_mem _ hD')).weaken fun _ hx => List.mem_cons_of_mem _ hx
      · have hmem : C0 ++ C' ∈ choices (D :: Ds) :=
          List.mem_flatMap.mpr ⟨C0, hC0, List.mem_map_of_mem hC'⟩
        refine (hC (C0 ++ C') hmem).cut fun x hx => ?_
        rw [List.map_append, List.append_assoc] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨e, he, rfl⟩
          exact conj_proj he (.hyp (List.mem_append_right _ List.mem_cons_self))
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact .hyp (List.mem_append_left _ h21)
          · exact .hyp (List.mem_append_right _ (List.mem_cons_of_mem _ h22))

/-! ## 4. Structural Fuel-Bounded Weak-Head Evaluator (`whnfTm`) & Soundness (L2) -/

def whnfTm {d n : Nat} : Nat → List (Cof d) → Ctx d n → Tm d n → CheckOutcome (Tm d n × Nat)
  | 0, _, _, _ => .outOfFuel .norm
  | fuel + 1, Φ, Γ, t =>
      match t with
      | .var x => .ok (.var x, 1)
      | .tt => .ok (.tt, 1)
      | .ff => .ok (.ff, 1)
      | .abort => .ok (.abort, 1)
      | .lam A body => .ok (.lam A body, 1)
      | .plam body => .ok (.plam body, 1)
      | .boolRec C u v0 v1 =>
          (whnfTm fuel Φ Γ u).bind fun (u', s1) =>
            match u' with
            | .tt => (whnfTm fuel Φ Γ v0).bind fun (r, s2) => .ok (r, s1 + s2 + 1)
            | .ff => (whnfTm fuel Φ Γ v1).bind fun (r, s2) => .ok (r, s1 + s2 + 1)
            | _ => .ok (.boolRec C u' v0 v1, s1 + 1)
      | .app f a =>
          (whnfTm fuel Φ Γ f).bind fun (f', s1) =>
            match f' with
            | .lam _ body => (whnfTm fuel Φ Γ (body.tsubst1 a)).bind fun (r, s2) => .ok (r, s1 + s2 + 1)
            | _ => .ok (.app f' a, s1 + 1)
      | .papp p r =>
          (whnfTm fuel Φ Γ p).bind fun (p', s1) =>
            match p' with
            | .plam body => (whnfTm fuel Φ Γ (body.dsubst1 r)).bind fun (res, s2) => .ok (res, s1 + s2 + 1)
            | .var x =>
                match Γ.lookup x with
                | .pathP _ a0 a1 =>
                    if entailsDec d Φ (.ceq r .zero) then
                      (whnfTm fuel Φ Γ a0).bind fun (res, s2) => .ok (res, s1 + s2 + 1)
                    else if entailsDec d Φ (.ceq r .one) then
                      (whnfTm fuel Φ Γ a1).bind fun (res, s2) => .ok (res, s1 + s2 + 1)
                    else .ok (.papp (.var x) r, s1 + 1)
                | _ => .ok (.papp (.var x) r, s1 + 1)
            | _ => .ok (.papp p' r, s1 + 1)
      | .split φ t1 ψ u1 =>
          if entailsDec d Φ φ then
            (whnfTm fuel Φ Γ t1).bind fun (res, s) => .ok (res, s + 1)
          else if entailsDec d Φ ψ then
            (whnfTm fuel Φ Γ u1).bind fun (res, s) => .ok (res, s + 1)
          else
            .ok (.split φ t1 ψ u1, 1)
      | .com A r r' φ t1 b1 =>
          if entailsDec d Φ (.ceq r r') then
            (whnfTm fuel Φ Γ b1).bind fun (res, s) => .ok (res, s + 1)
          else if entailsDec d Φ φ then
            (whnfTm fuel Φ Γ (t1.dsubst1 r')).bind fun (res, s) => .ok (res, s + 1)
          else
            match A with
            | .bool =>
                (whnfTm fuel Φ Γ b1).bind fun (b', s1) =>
                  if entailsDec (d + 1) (φ.dshift :: FaceShift Φ) .cbot then
                    match b' with
                    | .tt => .ok (.tt, s1 + 1)
                    | .ff => .ok (.ff, s1 + 1)
                    | _ => .ok (.fhcom r r' φ t1 b1, s1 + 1)
                  else
                    (whnfTm fuel (φ.dshift :: FaceShift Φ) Γ.dshift t1).bind fun (t', s2) =>
                      match b', t' with
                      | .tt, .tt => .ok (.tt, s1 + s2 + 1)
                      | .ff, .ff => .ok (.ff, s1 + s2 + 1)
                      | _, _ => .ok (.fhcom r r' φ t1 b1, s1 + s2 + 1)
            | .pi dom cod =>
                (whnfTm fuel Φ Γ (comPiReduct dom cod r r' φ t1 b1)).bind fun (res, s) => .ok (res, s + 1)
            | .pathP fam a0 a1 =>
                (whnfTm fuel Φ Γ (comPathPReduct fam a0 a1 r r' φ t1 b1)).bind fun (res, s) => .ok (res, s + 1)
      | .fhcom r r' φ t1 b1 =>
          if entailsDec d Φ (.ceq r r') then
            (whnfTm fuel Φ Γ b1).bind fun (res, s) => .ok (res, s + 1)
          else if entailsDec d Φ φ then
            (whnfTm fuel Φ Γ (t1.dsubst1 r')).bind fun (res, s) => .ok (res, s + 1)
          else
            (whnfTm fuel Φ Γ b1).bind fun (b', s1) =>
              if entailsDec (d + 1) (φ.dshift :: FaceShift Φ) .cbot then
                match b' with
                | .tt => .ok (.tt, s1 + 1)
                | .ff => .ok (.ff, s1 + 1)
                | _ => .ok (.fhcom r r' φ t1 b1, s1 + 1)
              else
                (whnfTm fuel (φ.dshift :: FaceShift Φ) Γ.dshift t1).bind fun (t', s2) =>
                  match b', t' with
                  | .tt, .tt => .ok (.tt, s1 + s2 + 1)
                  | .ff, .ff => .ok (.ff, s1 + s2 + 1)
                  | _, _ => .ok (.fhcom r r' φ t1 b1, s1 + s2 + 1)
      | .ann t1 _ =>
          (whnfTm fuel Φ Γ t1).bind fun (res, s) => .ok (res, s + 1)

/-- **Evaluator Soundness (L2):** Pure structural induction on `fuel`. -/
theorem whnfTm_sound : ∀ (fuel : Nat) {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n)
    (t t' : Tm d n) (s : Nat),
    whnfTm fuel Φ Γ t = .ok (t', s) → TmEq Φ Γ t t'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, _, Φ, Γ, t, t', s, h => by
      cases t with
      | var _ | tt | ff | abort | lam _ _ | plam _ =>
          simp only [whnfTm, CheckOutcome.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h; exact .refl
      | boolRec C u v0 v1 =>
          simp only [whnfTm] at h
          obtain ⟨⟨u', s1⟩, hu, h2⟩ := CheckOutcome.bind_eq_ok h
          have ihu := whnfTm_sound fuel Φ Γ u u' s1 hu
          cases u' with
          | tt =>
              obtain ⟨⟨r, s2⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h2
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
              exact .trans (.boolRec .refl ihu .refl .refl) (.trans .boolRec_tt (whnfTm_sound fuel Φ Γ v0 r s2 hr))
          | ff =>
              obtain ⟨⟨r, s2⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h2
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
              exact .trans (.boolRec .refl ihu .refl .refl) (.trans .boolRec_ff (whnfTm_sound fuel Φ Γ v1 r s2 hr))
          | _ =>
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
              exact .boolRec .refl ihu .refl .refl
      | app f a =>
          simp only [whnfTm] at h
          obtain ⟨⟨f', s1⟩, hf, h2⟩ := CheckOutcome.bind_eq_ok h
          have ihf := whnfTm_sound fuel Φ Γ f f' s1 hf
          cases f' with
          | lam dom body =>
              obtain ⟨⟨r, s2⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h2
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
              exact .trans (.app ihf .refl) (.trans .beta_pi (whnfTm_sound fuel Φ Γ (body.tsubst1 a) r s2 hr))
          | _ =>
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
              exact .app ihf .refl
      | papp p r =>
          simp only [whnfTm] at h
          obtain ⟨⟨p', s1⟩, hp, h2⟩ := CheckOutcome.bind_eq_ok h
          have ihp := whnfTm_sound fuel Φ Γ p p' s1 hp
          cases p' with
          | plam body =>
              obtain ⟨⟨res, s2⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h2
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
              exact .trans (.papp ihp (.refl r)) (.trans .beta_pathP (whnfTm_sound fuel Φ Γ (body.dsubst1 r) res s2 hr))
          | var x =>
              simp only at h2
              cases hlu : Γ.lookup x with
              | pathP fam a0 a1 =>
                  simp only [hlu] at h2
                  split at h2
                  · rename_i hr0
                    obtain ⟨⟨res, s2⟩, ha0, h3⟩ := CheckOutcome.bind_eq_ok h2
                    simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
                    exact .trans (.papp ihp (.refl r))
                      (.trans (.papp_var_zero hlu (entailsDec_sound Φ _ hr0)) (whnfTm_sound fuel Φ Γ a0 res s2 ha0))
                  · split at h2
                    · rename_i hr1
                      obtain ⟨⟨res, s2⟩, ha1, h3⟩ := CheckOutcome.bind_eq_ok h2
                      simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
                      exact .trans (.papp ihp (.refl r))
                        (.trans (.papp_var_one hlu (entailsDec_sound Φ _ hr1)) (whnfTm_sound fuel Φ Γ a1 res s2 ha1))
                    · simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
                      exact .papp ihp (.refl r)
              | bool | pi _ _ =>
                  simp only [hlu, CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
                  exact .papp ihp (.refl r)
          | _ =>
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
              exact .papp ihp (.refl r)
      | split φ t1 ψ u1 =>
          simp only [whnfTm] at h
          split at h
          · rename_i hφ
            obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
            exact .trans (.split_l (entailsDec_sound Φ φ hφ)) (whnfTm_sound fuel Φ Γ t1 res s1 hr)
          · split at h
            · rename_i hψ
              obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
              exact .trans (.split_r (entailsDec_sound Φ ψ hψ)) (whnfTm_sound fuel Φ Γ u1 res s1 hr)
            · simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact .refl
      | com A r r' φ t1 b1 =>
          simp only [whnfTm] at h
          split at h
          · rename_i hrr
            obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
            exact .trans (.com_refl (entailsDec_sound Φ (.ceq r r') hrr)) (whnfTm_sound fuel Φ Γ b1 res s1 hr)
          · split at h
            · rename_i hφ
              obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
              exact .trans (.com_tube (entailsDec_sound Φ φ hφ)) (whnfTm_sound fuel Φ Γ (t1.dsubst1 r') res s1 hr)
            · cases A with
              | bool =>
                  obtain ⟨⟨b', s1⟩, hb, h2⟩ := CheckOutcome.bind_eq_ok h
                  have ihb := whnfTm_sound fuel Φ Γ b1 b' s1 hb
                  simp only at h2
                  split at h2
                  · rename_i hbot
                    have habs : ∀ u, TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t1 u :=
                      fun _ => .absurd (entailsDec_sound _ .cbot hbot)
                    cases b' <;>
                      (simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2;
                       obtain ⟨rfl, _⟩ := h2;
                       first
                       | exact .com_bool_tt (habs .tt) ihb
                       | exact .com_bool_ff (habs .ff) ihb
                       | exact .com_bool_fhcom)
                  · obtain ⟨⟨t'', s2⟩, ht, h3⟩ := CheckOutcome.bind_eq_ok h2
                    have iht := whnfTm_sound fuel _ Γ.dshift t1 t'' s2 ht
                    cases b' <;> cases t'' <;>
                      (simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3;
                       obtain ⟨rfl, _⟩ := h3;
                       first
                       | exact .com_bool_tt iht ihb
                       | exact .com_bool_ff iht ihb
                       | exact .com_bool_fhcom)
              | pi dom cod =>
                  obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
                  simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
                  exact .trans .com_pi (whnfTm_sound fuel Φ Γ _ res s1 hr)
              | pathP fam a0 a1 =>
                  obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
                  simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
                  exact .trans .com_pathP (whnfTm_sound fuel Φ Γ _ res s1 hr)
      | fhcom r r' φ t1 b1 =>
          simp only [whnfTm] at h
          split at h
          · rename_i hrr
            obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
            exact .trans (.fhcom_refl (entailsDec_sound Φ (.ceq r r') hrr)) (whnfTm_sound fuel Φ Γ b1 res s1 hr)
          · split at h
            · rename_i hφ
              obtain ⟨⟨res, s1⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
              exact .trans (.fhcom_tube (entailsDec_sound Φ φ hφ)) (whnfTm_sound fuel Φ Γ (t1.dsubst1 r') res s1 hr)
            · obtain ⟨⟨b', s1⟩, hb, h2⟩ := CheckOutcome.bind_eq_ok h
              have ihb := whnfTm_sound fuel Φ Γ b1 b' s1 hb
              simp only at h2
              split at h2
              · rename_i hbot
                have habs : ∀ u, TmEq (φ.dshift :: FaceShift Φ) Γ.dshift t1 u :=
                  fun _ => .absurd (entailsDec_sound _ .cbot hbot)
                cases b' <;>
                  (simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2;
                   obtain ⟨rfl, _⟩ := h2;
                   first
                   | exact .fhcom_tt (habs .tt) ihb
                   | exact .fhcom_ff (habs .ff) ihb
                   | exact .refl)
              · obtain ⟨⟨t'', s2⟩, ht, h3⟩ := CheckOutcome.bind_eq_ok h2
                have iht := whnfTm_sound fuel _ Γ.dshift t1 t'' s2 ht
                cases b' <;> cases t'' <;>
                  (simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3;
                   obtain ⟨rfl, _⟩ := h3;
                   first
                   | exact .fhcom_tt iht ihb
                   | exact .fhcom_ff iht ihb
                   | exact .refl)
      | ann t1 _ =>
          simp only [whnfTm] at h
          obtain ⟨⟨res, s1⟩, ht, h2⟩ := CheckOutcome.bind_eq_ok h
          simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
          exact .trans .ann (whnfTm_sound fuel Φ Γ t1 res s1 ht)

/-! ## 5. Face-Aware Fuel-Bounded Conversion (`convTy`, `convTm`) & Soundness (L3) -/

def checkAllFaces {d : Nat} (cb : List (Eqn d) → CheckOutcome (Bool × Nat)) :
    List (List (Eqn d)) → CheckOutcome (Bool × Nat)
  | [] => .ok (true, 0)
  | C :: rest =>
      (cb C).bind fun (ok, s1) =>
        if ok then
          (checkAllFaces cb rest).bind fun (ok2, s2) => .ok (ok2, s1 + s2)
        else .ok (false, s1)

theorem checkAllFaces_true {d : Nat}
    (cb : List (Eqn d) → CheckOutcome (Bool × Nat))
    (Cs : List (List (Eqn d))) (s : Nat)
    (h : checkAllFaces cb Cs = .ok (true, s)) :
    ∀ C ∈ Cs, ∃ s', cb C = .ok (true, s') := by
  induction Cs generalizing s with
  | nil => intro _ hm; cases hm
  | cons C rest ih =>
      simp only [checkAllFaces] at h
      obtain ⟨⟨ok1, s1⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
      cases ok1 with
      | false => simp at h2
      | true =>
          simp only [↓reduceIte] at h2
          obtain ⟨⟨ok2, s2⟩, hr, h3⟩ := CheckOutcome.bind_eq_ok h2
          simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3
          obtain ⟨rfl, _⟩ := h3
          intro C' hC'
          cases hC' with
          | head => exact ⟨s1, h1⟩
          | tail _ ht => exact ih s2 hr C' ht

abbrev ConvTyFn := ∀ {d n : Nat}, List (Cof d) → Ctx d n → Ty d n → Ty d n → CheckOutcome (Bool × Nat)
abbrev ConvTmFn := ∀ {d n : Nat}, List (Cof d) → Ctx d n → Tm d n → Tm d n → CheckOutcome (Bool × Nat)

/-- Non-recursive neutral head comparison parameterized by recursive conversion callbacks
    (avoids 5-way mutual recursor overhead in Lean 4). -/
def convTmNeutral (cTy : ConvTyFn) (cTm : ConvTmFn) {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n)
    (t' u' : Tm d n) : CheckOutcome (Bool × Nat) :=
  match t' with
  | .var x =>
      match u' with | .var y => .ok (decide (x = y), 1) | _ => .ok (false, 1)
  | .tt =>
      match u' with | .tt => .ok (true, 1) | _ => .ok (false, 1)
  | .ff =>
      match u' with | .ff => .ok (true, 1) | _ => .ok (false, 1)
  | .abort =>
      match u' with | .abort => .ok (true, 1) | _ => .ok (false, 1)
  | .boolRec C1 a1 v1 w1 =>
      match u' with
      | .boolRec C2 a2 v2 w2 =>
          (cTy Φ (.cons Γ .bool) C1 C2).bind fun (okC, s3) =>
            if !okC then .ok (false, s3 + 1)
            else (cTm Φ Γ a1 a2).bind fun (oka, s4) =>
              if !oka then .ok (false, s3 + s4 + 1)
              else (cTm Φ Γ v1 v2).bind fun (okv, s5) =>
                if !okv then .ok (false, s3 + s4 + s5 + 1)
                else (cTm Φ Γ w1 w2).bind fun (okw, s6) =>
                  .ok (okw, s3 + s4 + s5 + s6 + 1)
      | _ => .ok (false, 1)
  | .app f1 a1 =>
      match u' with
      | .app f2 a2 =>
          (cTm Φ Γ f1 f2).bind fun (okf, s3) =>
            if !okf then .ok (false, s3 + 1)
            else (cTm Φ Γ a1 a2).bind fun (oka, s4) => .ok (oka, s3 + s4 + 1)
      | _ => .ok (false, 1)
  | .papp p1 r1 =>
      match u' with
      | .papp p2 r2 =>
          if entailsDec d Φ (.ceq r1 r2) then
            (cTm Φ Γ p1 p2).bind fun (okp, s3) => .ok (okp, s3 + 1)
          else .ok (false, 1)
      | _ => .ok (false, 1)
  | .fhcom r1 r1' φ1 tb1 b1 =>
      match u' with
      | .fhcom r2 r2' φ2 tb2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            (cTm (φ1.dshift :: FaceShift Φ) Γ.dshift tb1 tb2).bind fun (okt, s3) =>
              if !okt then .ok (false, s3 + 1)
              else (cTm Φ Γ b1 b2).bind fun (okb, s4) => .ok (okb, s3 + s4 + 1)
          else .ok (false, 1)
      | _ => .ok (false, 1)
  | .com A1 r1 r1' φ1 tb1 b1 =>
      match u' with
      | .com A2 r2 r2' φ2 tb2 b2 =>
          if entailsDec d Φ (.ceq r1 r2) && entailsDec d Φ (.ceq r1' r2') && cofEqDec d Φ φ1 φ2 then
            (cTy (FaceShift Φ) Γ.dshift A1 A2).bind fun (okA, s3) =>
              if !okA then .ok (false, s3 + 1)
              else (cTm (φ1.dshift :: FaceShift Φ) Γ.dshift tb1 tb2).bind fun (okt, s4) =>
                if !okt then .ok (false, s3 + s4 + 1)
                else (cTm Φ Γ b1 b2).bind fun (okb, s5) => .ok (okb, s3 + s4 + s5 + 1)
          else .ok (false, 1)
      | _ => .ok (false, 1)
  | _ => .ok (false, 1)

def convTmHeadR (cTy : ConvTyFn) (cTm : ConvTmFn) {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n)
    (t' u' : Tm d n) : CheckOutcome (Bool × Nat) :=
  match u' with
  | .split φ u1 ψ u2 =>
      if entailsDec d Φ (.cor φ ψ) then
        (cTm (φ :: Φ) Γ t' u1).bind fun (ok1, s3) =>
          if !ok1 then .ok (false, s3 + 1)
          else (cTm (ψ :: Φ) Γ t' u2).bind fun (ok2, s4) => .ok (ok2, s3 + s4 + 1)
      else .ok (false, 1)
  | .lam A _ =>
      (cTm Φ (.cons Γ A) (.app t'.tshift (.var 0)) (.app u'.tshift (.var 0))).bind fun (ok, s3) =>
        .ok (ok, s3 + 1)
  | .plam _ =>
      (cTm (FaceShift Φ) Γ.dshift (.papp t'.dshift (.var 0)) (.papp u'.dshift (.var 0))).bind fun (ok, s3) =>
        .ok (ok, s3 + 1)
  | _ => convTmNeutral cTy cTm Φ Γ t' u'

def convTmHead (cTy : ConvTyFn) (cTm : ConvTmFn) {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n)
    (t' u' : Tm d n) : CheckOutcome (Bool × Nat) :=
  match t' with
  | .split φ t1 ψ t2 =>
      if entailsDec d Φ (.cor φ ψ) then
        (cTm (φ :: Φ) Γ t1 u').bind fun (ok1, s3) =>
          if !ok1 then .ok (false, s3 + 1)
          else (cTm (ψ :: Φ) Γ t2 u').bind fun (ok2, s4) => .ok (ok2, s3 + s4 + 1)
      else
        match u' with
        | .split φ' u1 ψ' u2 =>
            if cofEqDec d Φ φ φ' && cofEqDec d Φ ψ ψ' then
              (cTm (φ :: Φ) Γ t1 u1).bind fun (ok1, s3) =>
                if !ok1 then .ok (false, s3 + 1)
                else (cTm (ψ :: Φ) Γ t2 u2).bind fun (ok2, s4) => .ok (ok2, s3 + s4 + 1)
            else .ok (false, 1)
        | _ => .ok (false, 1)
  | .lam A _ =>
      (cTm Φ (.cons Γ A) (.app t'.tshift (.var 0)) (.app u'.tshift (.var 0))).bind fun (ok, s3) =>
        .ok (ok, s3 + 1)
  | .plam _ =>
      (cTm (FaceShift Φ) Γ.dshift (.papp t'.dshift (.var 0)) (.papp u'.dshift (.var 0))).bind fun (ok, s3) =>
        .ok (ok, s3 + 1)
  | _ => convTmHeadR cTy cTm Φ Γ t' u'

/- Compact 2-function mutual recursion on `fuel : Nat`. -/
mutual
  def convTyFace : Nat → ConvTyFn
    | 0, _, _, _, _, _, _ => .outOfFuel .conv
    | fuel + 1, d, _, Φ, Γ, A, B =>
        if A == B then .ok (true, 1)
        else if entailsDec d Φ .cbot then .ok (true, 1)
        else
          match A with
          | .pi A1 B1 =>
              match B with
              | .pi A2 B2 =>
                  (convTyFace fuel Φ Γ A1 A2).bind fun (ok1, s1) =>
                    if !ok1 then .ok (false, s1 + 1)
                    else (convTyFace fuel Φ (.cons Γ A1) B1 B2).bind fun (ok2, s2) => .ok (ok2, s1 + s2 + 1)
              | _ => .ok (false, 1)
          | .pathP A1 a0 a1 =>
              match B with
              | .pathP A2 b0 b1 =>
                  (convTyFace fuel (FaceShift Φ) Γ.dshift A1 A2).bind fun (okA, s1) =>
                    if !okA then .ok (false, s1 + 1)
                    else (convTmFace fuel Φ Γ a0 b0).bind fun (ok0, s2) =>
                      if !ok0 then .ok (false, s1 + s2 + 1)
                      else (convTmFace fuel Φ Γ a1 b1).bind fun (ok1, s3) => .ok (ok1, s1 + s2 + s3 + 1)
              | _ => .ok (false, 1)
          | .bool => .ok (false, 1)

  def convTmFace : Nat → ConvTmFn
    | 0, _, _, _, _, _, _ => .outOfFuel .conv
    | fuel + 1, d, _, Φ, Γ, t, u =>
        if t == u then .ok (true, 1)
        else if entailsDec d Φ .cbot then .ok (true, 1)
        else
          (whnfTm (fuel + 1) Φ Γ t).bind fun (t', s1) =>
            (whnfTm (fuel + 1) Φ Γ u).bind fun (u', s2) =>
              if t' == u' then .ok (true, s1 + s2 + 1)
              else (convTmHead (convTyFace fuel) (convTmFace fuel) Φ Γ t' u').bind fun (ok, s3) =>
                .ok (ok, s1 + s2 + s3 + 1)
end

/-- Top-level face-splitting type conversion: decomposes `Φ` into DNF face branches once,
    unifies `Γ`, `A`, and `B` under each branch's `θ`, and runs `convTyFace`. -/
def convTy {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n)
    (A B : Ty d n) : CheckOutcome (Bool × Nat) :=
  checkAllFaces (fun C =>
    match solve DSub.id C with
    | none => .ok (true, 1)
    | some θ => convTyFace fuel (C.map eqc) (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ)
  ) (choices (Φ.map nf))

/-- Top-level face-splitting term conversion: decomposes `Φ` into DNF face branches once,
    unifies `Γ`, `t`, and `u` under each branch's `θ`, and runs `convTmFace` under the
    conjunction `C.map eqc` (avoiding redundant $2^k$ re-splitting of `Φ` inside `whnfTm`). -/
def convTm {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n)
    (t u : Tm d n) : CheckOutcome (Bool × Nat) :=
  checkAllFaces (fun C =>
    match solve DSub.id C with
    | none => .ok (true, 1)
    | some θ => convTmFace fuel (C.map eqc) (Γ.dsubst θ) (t.dsubst θ) (u.dsubst θ)
  ) (choices (Φ.map nf))

/-! ### Conversion Soundness Proofs (L3) -/

theorem convTmNeutral_sound (cTy : ConvTyFn) (cTm : ConvTmFn)
    (hcTy : ∀ {d n} Φ (Γ : Ctx d n) A B s, cTy Φ Γ A B = .ok (true, s) → TyEq Φ Γ A B)
    (hcTm : ∀ {d n} Φ (Γ : Ctx d n) t u s, cTm Φ Γ t u = .ok (true, s) → TmEq Φ Γ t u)
    {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n) (t' u' : Tm d n) (s : Nat)
    (h : convTmNeutral cTy cTm Φ Γ t' u' = .ok (true, s)) : TmEq Φ Γ t' u' := by
  cases t' with
  | var x =>
      cases u' with
      | var y =>
          simp only [convTmNeutral, CheckOutcome.ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
          obtain ⟨rfl, _⟩ := h; exact .refl
      | _ => cases h
  | tt => cases u' with | tt => exact .refl | _ => cases h
  | ff => cases u' with | ff => exact .refl | _ => cases h
  | abort => cases u' with | abort => exact .refl | _ => cases h
  | boolRec C1 a1 v1 w1 =>
      cases u' with
      | boolRec C2 a2 v2 w2 =>
          simp only [convTmNeutral] at h
          obtain ⟨⟨okC, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
          cases okC with
          | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              obtain ⟨⟨oka, s4⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
              cases oka with
              | false => simp only [Bool.not_false, ↓reduceIte] at h4; cases h4
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
                  obtain ⟨⟨okv, s5⟩, h5, h6⟩ := CheckOutcome.bind_eq_ok h4
                  cases okv with
                  | false => simp only [Bool.not_false, ↓reduceIte] at h6; cases h6
                  | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h6
                      obtain ⟨⟨okw, s6⟩, h7, h8⟩ := CheckOutcome.bind_eq_ok h6
                      simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h8
                      obtain ⟨rfl, _⟩ := h8
                      exact .boolRec (hcTy Φ (.cons Γ .bool) C1 C2 s3 h1)
                        (hcTm Φ Γ a1 a2 s4 h3) (hcTm Φ Γ v1 v2 s5 h5) (hcTm Φ Γ w1 w2 s6 h7)
      | _ => cases h
  | app f1 a1 =>
      cases u' with
      | app f2 a2 =>
          simp only [convTmNeutral] at h
          obtain ⟨⟨okf, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
          cases okf with
          | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              obtain ⟨⟨oka, s4⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h4
              obtain ⟨rfl, _⟩ := h4
              exact .app (hcTm Φ Γ f1 f2 s3 h1) (hcTm Φ Γ a1 a2 s4 h3)
      | _ => cases h
  | papp p1 r1 =>
      cases u' with
      | papp p2 r2 =>
          simp only [convTmNeutral] at h
          split at h
          · rename_i hr
            obtain ⟨⟨okp, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, _⟩ := h2
            exact .papp (hcTm Φ Γ p1 p2 s3 h1) (entailsDec_sound Φ _ hr)
          · cases h
      | _ => cases h
  | fhcom r1 r1' φ1 tb1 b1 =>
      cases u' with
      | fhcom r2 r2' φ2 tb2 b2 =>
          simp only [convTmNeutral] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨okt, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
            cases okt with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                obtain ⟨⟨okb, s4⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
                simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h4
                obtain ⟨rfl, _⟩ := h4
                exact .fhcom_cong (entailsDec_sound Φ _ hcond.1.1)
                  (entailsDec_sound Φ _ hcond.1.2)
                  (cofEqDec_sound Φ _ φ2 hcond.2)
                  (hcTm _ Γ.dshift tb1 tb2 s3 h1) (hcTm Φ Γ b1 b2 s4 h3)
          · cases h
      | _ => cases h
  | com A1 r1 r1' φ1 tb1 b1 =>
      cases u' with
      | com A2 r2 r2' φ2 tb2 b2 =>
          simp only [convTmNeutral] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨⟨okA, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
            cases okA with
            | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                obtain ⟨⟨okt, s4⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
                cases okt with
                | false => simp only [Bool.not_false, ↓reduceIte] at h4; cases h4
                | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
                    obtain ⟨⟨okb, s5⟩, h5, h6⟩ := CheckOutcome.bind_eq_ok h4
                    simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h6
                    obtain ⟨rfl, _⟩ := h6
                    exact .com_cong (hcTy (FaceShift Φ) Γ.dshift A1 A2 s3 h1)
                      (entailsDec_sound Φ _ hcond.1.1)
                      (entailsDec_sound Φ _ hcond.1.2)
                      (cofEqDec_sound Φ _ φ2 hcond.2)
                      (hcTm _ Γ.dshift tb1 tb2 s4 h3) (hcTm Φ Γ b1 b2 s5 h5)
          · cases h
      | _ => cases h
  | lam _ _ | plam _ | split _ _ _ _ | ann _ _ => cases h

theorem convTmHeadR_sound (cTy : ConvTyFn) (cTm : ConvTmFn)
    (hcTy : ∀ {d n} Φ (Γ : Ctx d n) A B s, cTy Φ Γ A B = .ok (true, s) → TyEq Φ Γ A B)
    (hcTm : ∀ {d n} Φ (Γ : Ctx d n) t u s, cTm Φ Γ t u = .ok (true, s) → TmEq Φ Γ t u)
    {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n) (t' u' : Tm d n) (s : Nat)
    (h : convTmHeadR cTy cTm Φ Γ t' u' = .ok (true, s)) : TmEq Φ Γ t' u' := by
  cases u' with
  | split φ u1 ψ u2 =>
      simp only [convTmHeadR] at h
      split at h
      · rename_i hcov
        obtain ⟨⟨ok1, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
        cases ok1 with
        | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨⟨ok2, s4⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, _⟩ := h4
            refine .split (entailsDec_sound Φ (.cor φ ψ) hcov) ?_ ?_
            · exact .trans (hcTm (φ :: Φ) Γ t' u1 s3 h1) (.symm (.split_l (.head Φ φ)))
            · exact .trans (hcTm (ψ :: Φ) Γ t' u2 s4 h3) (.symm (.split_r (.head Φ ψ)))
      · cases h
  | lam A body =>
      simp only [convTmHeadR] at h
      obtain ⟨⟨ok, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
      simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
      exact .eta_pi A (hcTm Φ (.cons Γ A) _ _ s3 h1)
  | plam body =>
      simp only [convTmHeadR] at h
      obtain ⟨⟨ok, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
      simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
      exact .eta_pathP (hcTm (FaceShift Φ) Γ.dshift _ _ s3 h1)
  | var _ | tt | ff | abort | boolRec _ _ _ _ | app _ _ | papp _ _ | fhcom _ _ _ _ _ | com _ _ _ _ _ _ | ann _ _ =>
      exact convTmNeutral_sound cTy cTm hcTy hcTm Φ Γ t' _ s h

theorem convTmHead_sound (cTy : ConvTyFn) (cTm : ConvTmFn)
    (hcTy : ∀ {d n} Φ (Γ : Ctx d n) A B s, cTy Φ Γ A B = .ok (true, s) → TyEq Φ Γ A B)
    (hcTm : ∀ {d n} Φ (Γ : Ctx d n) t u s, cTm Φ Γ t u = .ok (true, s) → TmEq Φ Γ t u)
    {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n) (t' u' : Tm d n) (s : Nat)
    (h : convTmHead cTy cTm Φ Γ t' u' = .ok (true, s)) : TmEq Φ Γ t' u' := by
  cases t' with
  | split φ t1 ψ t2 =>
      simp only [convTmHead] at h
      split at h
      · rename_i hcov
        obtain ⟨⟨ok1, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
        cases ok1 with
        | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨⟨ok2, s4⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, _⟩ := h4
            refine .split (entailsDec_sound Φ (.cor φ ψ) hcov) ?_ ?_
            · exact .trans (.split_l (.head Φ φ)) (hcTm (φ :: Φ) Γ t1 u' s3 h1)
            · exact .trans (.split_r (.head Φ ψ)) (hcTm (ψ :: Φ) Γ t2 u' s4 h3)
      · cases u' with
        | split φ' u1 ψ' u2 =>
            simp only at h
            split at h
            · rename_i hcof
              simp only [Bool.and_eq_true] at hcof
              obtain ⟨⟨ok1, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
              cases ok1 with
              | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
              | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                  obtain ⟨⟨ok2, s4⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
                  simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, _⟩ := h4
                  exact .split_cong (cofEqDec_sound Φ φ φ' hcof.1)
                    (hcTm (φ :: Φ) Γ t1 u1 s3 h1)
                    (cofEqDec_sound Φ ψ ψ' hcof.2)
                    (hcTm (ψ :: Φ) Γ t2 u2 s4 h3)
            · cases h
        | _ => cases h
  | lam A body =>
      simp only [convTmHead] at h
      obtain ⟨⟨ok, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
      simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
      exact .eta_pi A (hcTm Φ (.cons Γ A) _ _ s3 h1)
  | plam body =>
      simp only [convTmHead] at h
      obtain ⟨⟨ok, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
      simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
      exact .eta_pathP (hcTm (FaceShift Φ) Γ.dshift _ _ s3 h1)
  | var _ | tt | ff | abort | boolRec _ _ _ _ | app _ _ | papp _ _ | fhcom _ _ _ _ _ | com _ _ _ _ _ _ | ann _ _ =>
      exact convTmHeadR_sound cTy cTm hcTy hcTm Φ Γ _ u' s h

theorem convFace_sound : ∀ (fuel : Nat),
    (∀ {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n) (A B : Ty d n) (s : Nat),
      convTyFace fuel Φ Γ A B = .ok (true, s) → TyEq Φ Γ A B) ∧
    (∀ {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n) (t u : Tm d n) (s : Nat),
      convTmFace fuel Φ Γ t u = .ok (true, s) → TmEq Φ Γ t u)
  | 0 => And.intro (fun _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
  | fuel + 1 => by
      obtain ⟨ihTy, ihTm⟩ := convFace_sound fuel
      refine ⟨?_, ?_⟩
      · intro d n Φ Γ A B s h
        unfold convTyFace at h
        split at h
        · rename_i heq; rw [beq_iff_eq.mp heq]; exact .refl
        · split at h
          · rename_i hbot; exact .absurd (entailsDec_sound Φ .cbot hbot)
          · cases A with
            | bool => cases h
            | pi A1 B1 =>
                cases B with
                | pi A2 B2 =>
                    simp only at h
                    obtain ⟨⟨ok1, s1⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
                    cases ok1 with
                    | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                        obtain ⟨⟨ok2, s2⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
                        simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h4
                        obtain ⟨rfl, _⟩ := h4
                        exact .pi (ihTy Φ Γ A1 A2 s1 h1) (ihTy Φ (.cons Γ A1) B1 B2 s2 h3)
                | bool | pathP _ _ _ => cases h
            | pathP A1 a0 a1 =>
                cases B with
                | pathP A2 b0 b1 =>
                    simp only at h
                    obtain ⟨⟨okA, s1⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
                    cases okA with
                    | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
                    | true =>
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
                        obtain ⟨⟨ok0, s2⟩, h3, h4⟩ := CheckOutcome.bind_eq_ok h2
                        cases ok0 with
                        | false => simp only [Bool.not_false, ↓reduceIte] at h4; cases h4
                        | true =>
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
                            obtain ⟨⟨ok1, s3⟩, h5, h6⟩ := CheckOutcome.bind_eq_ok h4
                            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h6
                            obtain ⟨rfl, _⟩ := h6
                            exact .pathP (ihTy (FaceShift Φ) Γ.dshift A1 A2 s1 h1)
                              (ihTm Φ Γ a0 b0 s2 h3) (ihTm Φ Γ a1 b1 s3 h5)
                | bool | pi _ _ => cases h
      · intro d n Φ Γ t u s h
        unfold convTmFace at h
        split at h
        · rename_i heq; rw [beq_iff_eq.mp heq]; exact .refl
        · split at h
          · rename_i hbot; exact .absurd (entailsDec_sound Φ .cbot hbot)
          · obtain ⟨⟨t', s1⟩, ht, h⟩ := CheckOutcome.bind_eq_ok h
            simp only at h
            obtain ⟨⟨u', s2⟩, hu, h⟩ := CheckOutcome.bind_eq_ok h
            simp only at h
            have hwt : TmEq Φ Γ t t' := whnfTm_sound (fuel + 1) Φ Γ t t' s1 ht
            have hwu : TmEq Φ Γ u u' := whnfTm_sound (fuel + 1) Φ Γ u u' s2 hu
            suffices hmid : TmEq Φ Γ t' u' from .trans hwt (.trans hmid (.symm hwu))
            split at h
            · rename_i heq; rw [beq_iff_eq.mp heq]; exact .refl
            · obtain ⟨⟨ok, s3⟩, hh, h2⟩ := CheckOutcome.bind_eq_ok h
              simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
              exact convTmHead_sound (convTyFace fuel) (convTmFace fuel) ihTy ihTm Φ Γ t' u' s3 hh

theorem convTyFace_sound (fuel : Nat) {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n)
    (A B : Ty d n) (s : Nat) (h : convTyFace fuel Φ Γ A B = .ok (true, s)) : TyEq Φ Γ A B :=
  (convFace_sound fuel).1 Φ Γ A B s h

theorem convTmFace_sound (fuel : Nat) {d n : Nat} (Φ : List (Cof d)) (Γ : Ctx d n)
    (t u : Tm d n) (s : Nat) (h : convTmFace fuel Φ Γ t u = .ok (true, s)) : TmEq Φ Γ t u :=
  (convFace_sound fuel).2 Φ Γ t u s h

theorem convTy_sound {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n)
    (A B : Ty d n) (s : Nat)
    (h : convTy fuel Φ Γ A B = .ok (true, s)) : TyEq Φ Γ A B := by
  refine TyEq.split_choices (Φ.map nf) Γ A B Φ (fun D hD => ?_) (fun C hC => ?_)
  · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
    exact (nf_equiv c Φ).1 (.hyp hc)
  · obtain ⟨s', hbr⟩ := checkAllFaces_true _ (choices (Φ.map nf)) s h C hC
    have hCeq : ∀ e ∈ C, Entails (C.map eqc ++ Φ) (eqc e) :=
      fun e he => .hyp (List.mem_append_left _ (List.mem_map_of_mem he))
    have hsol := solve_entails (C.map eqc ++ Φ) C DSub.id hCeq (fun k => .refl (.var k))
    cases hs : solve DSub.id C with
    | none => rw [hs] at hsol; exact .absurd hsol
    | some θ =>
        rw [hs] at hsol hbr
        exact .unify θ hsol ((convTyFace_sound fuel (C.map eqc) (Γ.dsubst θ) (A.dsubst θ) (B.dsubst θ) s' hbr).weaken
          fun _ hx => List.mem_append_left Φ hx)

theorem convTm_sound {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n)
    (t u : Tm d n) (s : Nat)
    (h : convTm fuel Φ Γ t u = .ok (true, s)) : TmEq Φ Γ t u := by
  refine TmEq.split_choices (Φ.map nf) Γ t u Φ (fun D hD => ?_) (fun C hC => ?_)
  · rcases List.mem_map.mp hD with ⟨c, hc, rfl⟩
    exact (nf_equiv c Φ).1 (.hyp hc)
  · obtain ⟨s', hbr⟩ := checkAllFaces_true _ (choices (Φ.map nf)) s h C hC
    have hCeq : ∀ e ∈ C, Entails (C.map eqc ++ Φ) (eqc e) :=
      fun e he => .hyp (List.mem_append_left _ (List.mem_map_of_mem he))
    have hsol := solve_entails (C.map eqc ++ Φ) C DSub.id hCeq (fun k => .refl (.var k))
    cases hs : solve DSub.id C with
    | none => rw [hs] at hsol; exact .absurd hsol
    | some θ =>
        rw [hs] at hsol hbr
        exact .unify θ hsol ((convTmFace_sound fuel (C.map eqc) (Γ.dsubst θ) (t.dsubst θ) (u.dsubst θ) s' hbr).weaken
          fun _ hx => List.mem_append_left Φ hx)

/-! ## 6. Bidirectional `F2` Checker (Structural on `Tm`) & Soundness (L4)

Proves `check_sound` **without** proving normalization or completeness! -/

def fallbackCheck {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n)
    (res : CheckOutcome (Ty d n × Nat)) (expected : Ty d n) : CheckOutcome Nat :=
  res.bind fun (inferred, s1) =>
    (convTy fuel Φ Γ inferred expected).bind fun (ok, s2) =>
      if ok then .ok (s1 + s2) else .error .typeMismatch

private theorem fallbackCheck_sound {d n : Nat} (fuel : Nat) (Φ : List (Cof d))
    (Γ : Ctx d n) (t : Tm d n) (res : CheckOutcome (Ty d n × Nat)) (expected : Ty d n) (s : Nat)
    (h : fallbackCheck fuel Φ Γ res expected = .ok s)
    (hinf : ∀ A s1, res = .ok (A, s1) → HasType Φ Γ t A) :
    HasType Φ Γ t expected := by
  unfold fallbackCheck at h
  obtain ⟨⟨inferred, s1⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
  obtain ⟨⟨ok, s2⟩, hconv, h3⟩ := CheckOutcome.bind_eq_ok h2
  cases ok with
  | false => simp at h3
  | true => exact .conv (hinf inferred s1 h1) (convTy_sound fuel Φ Γ inferred expected s2 hconv)

/-- Single-pass structural bidirectional typechecker over `F2` terms. -/
def bidir (fuel : Nat) : ∀ {d n : Nat}, Tm d n → List (Cof d) → Ctx d n →
    CheckOutcome (Ty d n × Nat) × (Ty d n → CheckOutcome Nat)
  | _, _, .var x => fun Φ Γ =>
      let r := .ok (Γ.lookup x, 1)
      (r, fallbackCheck fuel Φ Γ r)
  | _, _, .tt => fun Φ Γ =>
      let r := .ok (.bool, 1)
      (r, fallbackCheck fuel Φ Γ r)
  | _, _, .ff => fun Φ Γ =>
      let r := .ok (.bool, 1)
      (r, fallbackCheck fuel Φ Γ r)
  | _, _, .boolRec C u v0 v1 => fun Φ Γ =>
      let r :=
        ((bidir fuel u Φ Γ).2 .bool).bind fun s1 =>
          ((bidir fuel v0 Φ Γ).2 (C.tsubst1 .tt)).bind fun s2 =>
            ((bidir fuel v1 Φ Γ).2 (C.tsubst1 .ff)).bind fun s3 =>
              .ok (C.tsubst1 u, s1 + s2 + s3 + 1)
      (r, fallbackCheck fuel Φ Γ r)
  | _, _, .lam A body => fun Φ Γ =>
      let (infB, chkB) := bidir fuel body Φ (.cons Γ A)
      let inf := infB.bind fun (B, s) => .ok (.pi A B, s + 1)
      let chk := fun expected =>
        match expected with
        | .pi A' B =>
            (convTy fuel Φ Γ A A').bind fun (okA, s1) =>
              if !okA then .error .typeMismatch
              else (chkB B).bind fun s2 => .ok (s1 + s2 + 1)
        | _ => fallbackCheck fuel Φ Γ inf expected
      (inf, chk)
  | _, _, .app f a => fun Φ Γ =>
      let r :=
        (bidir fuel f Φ Γ).1.bind fun (tf, s1) =>
          match tf with
          | .pi A B =>
              ((bidir fuel a Φ Γ).2 A).bind fun s2 => .ok (B.tsubst1 a, s1 + s2 + 1)
          | _ => .error .expectedPi
      (r, fallbackCheck fuel Φ Γ r)
  | _, _, .plam body => fun Φ Γ =>
      let chk := fun expected =>
        match expected with
        | .pathP A a0 a1 =>
            ((bidir fuel body (FaceShift Φ) Γ.dshift).2 A).bind fun s1 =>
              (convTm fuel Φ Γ (body.dsubst1 .zero) a0).bind fun (ok0, s2) =>
                if !ok0 then .error .badEndpoint
                else (convTm fuel Φ Γ (body.dsubst1 .one) a1).bind fun (ok1, s3) =>
                  if !ok1 then .error .badEndpoint
                  else .ok (s1 + s2 + s3 + 1)
        | _ => .error .expectedPathP
      (.error .cannotInfer, chk)
  | _, _, .papp p r => fun Φ Γ =>
      let res :=
        (bidir fuel p Φ Γ).1.bind fun (tp, s1) =>
          match tp with
          | .pathP A _ _ => .ok (A.dsubst1 r, s1 + 1)
          | _ => .error .expectedPathP
      (res, fallbackCheck fuel Φ Γ res)
  | d, _, .abort => fun Φ _ =>
      let chk := fun _ =>
        if entailsDec d Φ .cbot then .ok 1 else .error .notInconsistent
      (.error .cannotInfer, chk)
  | d, _, .split φ t ψ u => fun Φ Γ =>
      let chk := fun expected =>
        if !entailsDec d Φ (.cor φ ψ) then .error .coverNotEntailed
        else
          ((bidir fuel t (φ :: Φ) Γ).2 expected).bind fun s1 =>
            ((bidir fuel u (ψ :: Φ) Γ).2 expected).bind fun s2 =>
              (convTm fuel (φ :: ψ :: Φ) Γ t u).bind fun (okOv, s3) =>
                if !okOv then .error .badOverlap
                else .ok (s1 + s2 + s3 + 1)
      (.error .cannotInfer, chk)
  | _, _, .com A r r' φ t b => fun Φ Γ =>
      let res :=
        ((bidir fuel t (φ.dshift :: FaceShift Φ) Γ.dshift).2 A).bind fun s1 =>
          ((bidir fuel b Φ Γ).2 (A.dsubst1 r)).bind fun s2 =>
            (convTm fuel (φ :: Φ) Γ (t.dsubst1 r) b).bind fun (okCap, s3) =>
              if !okCap then .error .badCap
              else .ok (A.dsubst1 r', s1 + s2 + s3 + 1)
      (res, fallbackCheck fuel Φ Γ res)
  | _, _, .fhcom r _r' φ t b => fun Φ Γ =>
      let res :=
        ((bidir fuel t (φ.dshift :: FaceShift Φ) Γ.dshift).2 .bool).bind fun s1 =>
          ((bidir fuel b Φ Γ).2 .bool).bind fun s2 =>
            (convTm fuel (φ :: Φ) Γ (t.dsubst1 r) b).bind fun (okCap, s3) =>
              if !okCap then .error .badCap
              else .ok (.bool, s1 + s2 + s3 + 1)
      (res, fallbackCheck fuel Φ Γ res)
  | _, _, .ann t A => fun Φ Γ =>
      let res := ((bidir fuel t Φ Γ).2 A).bind fun s => .ok (A, s + 1)
      (res, fallbackCheck fuel Φ Γ res)

def inferType {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Ty d n × Nat) :=
  (bidir fuel t Φ Γ).1

def checkType {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n) (t : Tm d n) (expected : Ty d n) :
    CheckOutcome Nat :=
  (bidir fuel t Φ Γ).2 expected

theorem bidir_sound (fuel : Nat) :
    ∀ {d n : Nat} (t : Tm d n) (Φ : List (Cof d)) (Γ : Ctx d n),
      (∀ A s, (bidir fuel t Φ Γ).1 = .ok (A, s) → HasType Φ Γ t A) ∧
      (∀ expected s, (bidir fuel t Φ Γ).2 expected = .ok s → HasType Φ Γ t expected)
  | _, _, .var x, Φ, Γ => by
      have hinf : ∀ A s, CheckOutcome.ok (Γ.lookup x, 1) = .ok (A, s) → HasType Φ Γ (.var x) A := by
        intro A s h; simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact .var x
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ (.var x) (.ok (Γ.lookup x, 1)) exp s h hinf⟩
  | _, _, .tt, Φ, Γ => by
      have hinf : ∀ A s, CheckOutcome.ok (Ty.bool, 1) = .ok (A, s) → HasType Φ Γ .tt A := by
        intro A s h; simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact .tt
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ .tt (.ok (.bool, 1)) exp s h hinf⟩
  | _, _, .ff, Φ, Γ => by
      have hinf : ∀ A s, CheckOutcome.ok (Ty.bool, 1) = .ok (A, s) → HasType Φ Γ .ff A := by
        intro A s h; simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h; exact .ff
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ .ff (.ok (.bool, 1)) exp s h hinf⟩
  | _, _, .boolRec C u v0 v1, Φ, Γ => by
      have ihu := bidir_sound fuel u Φ Γ
      have ihv0 := bidir_sound fuel v0 Φ Γ
      have ihv1 := bidir_sound fuel v1 Φ Γ
      have hinf : ∀ A s, (bidir fuel (.boolRec C u v0 v1) Φ Γ).1 = .ok (A, s) →
          HasType Φ Γ (.boolRec C u v0 v1) A := by
        intro A s h
        simp only [bidir] at h
        obtain ⟨s1, h1, h⟩ := CheckOutcome.bind_eq_ok h
        obtain ⟨s2, h2, h⟩ := CheckOutcome.bind_eq_ok h
        obtain ⟨s3, h3, h⟩ := CheckOutcome.bind_eq_ok h
        simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _⟩ := h
        exact .boolRec (ihu.2 .bool s1 h1) (ihv0.2 _ s2 h2) (ihv1.2 _ s3 h3)
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ (.boolRec C u v0 v1) _ exp s h hinf⟩
  | _, _, .lam A body, Φ, Γ => by
      have ihb := bidir_sound fuel body Φ (.cons Γ A)
      have hinf : ∀ T s, ((bidir fuel body Φ (.cons Γ A)).1.bind fun (B, s0) =>
            CheckOutcome.ok (.pi A B, s0 + 1)) = .ok (T, s) → HasType Φ Γ (.lam A body) T := by
        intro T s h
        obtain ⟨⟨B, s0⟩, hb, h2⟩ := CheckOutcome.bind_eq_ok h
        simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
        exact .lam (ihb.1 B s0 hb)
      refine ⟨hinf, fun exp s h => ?_⟩
      simp only [bidir] at h
      cases exp with
      | pi A' B =>
          obtain ⟨⟨okA, s1⟩, hA, h2⟩ := CheckOutcome.bind_eq_ok h
          cases okA with
          | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2
              obtain ⟨s2, hb, _⟩ := CheckOutcome.bind_eq_ok h2
              exact .conv (.lam (ihb.2 B s2 hb)) (.pi (convTy_sound fuel Φ Γ A A' s1 hA) .refl)
      | bool => exact fallbackCheck_sound fuel Φ Γ (.lam A body) _ .bool s h hinf
      | pathP fam a0 a1 => exact fallbackCheck_sound fuel Φ Γ (.lam A body) _ (.pathP fam a0 a1) s h hinf
  | _, _, .app f a, Φ, Γ => by
      have ihf := bidir_sound fuel f Φ Γ
      have iha := bidir_sound fuel a Φ Γ
      have hinf : ∀ T s, (bidir fuel (.app f a) Φ Γ).1 = .ok (T, s) → HasType Φ Γ (.app f a) T := by
        intro T s h
        simp only [bidir] at h
        obtain ⟨⟨tf, s1⟩, hf, h2⟩ := CheckOutcome.bind_eq_ok h
        cases tf with
        | pi A B =>
            obtain ⟨s2, ha, h3⟩ := CheckOutcome.bind_eq_ok h2
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, _⟩ := h3
            exact .app (ihf.1 (.pi A B) s1 hf) (iha.2 A s2 ha)
        | bool | pathP _ _ _ => cases h2
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ (.app f a) _ exp s h hinf⟩
  | _, _, .plam body, Φ, Γ => by
      have ihb := bidir_sound fuel body (FaceShift Φ) Γ.dshift
      refine ⟨(fun _ _ h => by cases h), fun exp s h => ?_⟩
      simp only [bidir] at h
      cases exp with
      | pathP A a0 a1 =>
          obtain ⟨s1, hb, h⟩ := CheckOutcome.bind_eq_ok h
          obtain ⟨⟨ok0, s2⟩, h0, h⟩ := CheckOutcome.bind_eq_ok h
          cases ok0 with
          | false => simp only [Bool.not_false, ↓reduceIte] at h; cases h
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨⟨ok1, s3⟩, h1, h2⟩ := CheckOutcome.bind_eq_ok h
              cases ok1 with
              | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
              | true =>
                  exact .plam (ihb.2 A s1 hb)
                    (convTm_sound fuel Φ Γ _ a0 s2 h0) (convTm_sound fuel Φ Γ _ a1 s3 h1)
      | bool | pi _ _ => cases h
  | _, _, .papp p r, Φ, Γ => by
      have ihp := bidir_sound fuel p Φ Γ
      have hinf : ∀ T s, (bidir fuel (.papp p r) Φ Γ).1 = .ok (T, s) → HasType Φ Γ (.papp p r) T := by
        intro T s h
        simp only [bidir] at h
        obtain ⟨⟨tp, s1⟩, hp, h2⟩ := CheckOutcome.bind_eq_ok h
        cases tp with
        | pathP A a0 a1 =>
            simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
            exact .papp r (ihp.1 (.pathP A a0 a1) s1 hp)
        | bool | pi _ _ => cases h2
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ (.papp p r) _ exp s h hinf⟩
  | d, _, .abort, Φ, Γ => by
      refine ⟨(fun _ _ h => by cases h), fun exp s h => ?_⟩
      simp only [bidir] at h
      split at h
      · rename_i hbot; exact .abort (entailsDec_sound Φ .cbot hbot)
      · cases h
  | d, _, .split φ t ψ u, Φ, Γ => by
      have iht := bidir_sound fuel t (φ :: Φ) Γ
      have ihu := bidir_sound fuel u (ψ :: Φ) Γ
      refine ⟨(fun _ _ h => by cases h), fun exp s h => ?_⟩
      simp only [bidir] at h
      cases hcov : entailsDec d Φ (.cor φ ψ) with
      | false => simp [hcov] at h
      | true =>
          simp only [hcov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨s1, ht, h⟩ := CheckOutcome.bind_eq_ok h
          obtain ⟨s2, hu, h⟩ := CheckOutcome.bind_eq_ok h
          obtain ⟨⟨okOv, s3⟩, hov, h2⟩ := CheckOutcome.bind_eq_ok h
          cases okOv with
          | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
          | true =>
              exact .split (entailsDec_sound Φ (.cor φ ψ) hcov)
                (iht.2 exp s1 ht) (ihu.2 exp s2 hu) (convTm_sound fuel (φ :: ψ :: Φ) Γ t u s3 hov)
  | _, _, .com A r r' φ t b, Φ, Γ => by
      have iht := bidir_sound fuel t (φ.dshift :: FaceShift Φ) Γ.dshift
      have ihb := bidir_sound fuel b Φ Γ
      have hinf : ∀ T s, (bidir fuel (.com A r r' φ t b) Φ Γ).1 = .ok (T, s) →
          HasType Φ Γ (.com A r r' φ t b) T := by
        intro T s h
        simp only [bidir] at h
        obtain ⟨s1, ht, h⟩ := CheckOutcome.bind_eq_ok h
        obtain ⟨s2, hb, h⟩ := CheckOutcome.bind_eq_ok h
        obtain ⟨⟨okCap, s3⟩, hcap, h2⟩ := CheckOutcome.bind_eq_ok h
        cases okCap with
        | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              CheckOutcome.ok.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, _⟩ := h2
            exact .com (iht.2 A s1 ht) (ihb.2 (A.dsubst1 r) s2 hb)
              (convTm_sound fuel (φ :: Φ) Γ (t.dsubst1 r) b s3 hcap)
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ (.com A r r' φ t b) _ exp s h hinf⟩
  | _, _, .fhcom r r' φ t b, Φ, Γ => by
      have iht := bidir_sound fuel t (φ.dshift :: FaceShift Φ) Γ.dshift
      have ihb := bidir_sound fuel b Φ Γ
      have hinf : ∀ T s, (bidir fuel (.fhcom r r' φ t b) Φ Γ).1 = .ok (T, s) →
          HasType Φ Γ (.fhcom r r' φ t b) T := by
        intro T s h
        simp only [bidir] at h
        obtain ⟨s1, ht, h⟩ := CheckOutcome.bind_eq_ok h
        obtain ⟨s2, hb, h⟩ := CheckOutcome.bind_eq_ok h
        obtain ⟨⟨okCap, s3⟩, hcap, h2⟩ := CheckOutcome.bind_eq_ok h
        cases okCap with
        | false => simp only [Bool.not_false, ↓reduceIte] at h2; cases h2
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              CheckOutcome.ok.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, _⟩ := h2
            exact .fhcom (iht.2 .bool s1 ht) (ihb.2 .bool s2 hb)
              (convTm_sound fuel (φ :: Φ) Γ (t.dsubst1 r) b s3 hcap)
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ (.fhcom r r' φ t b) _ exp s h hinf⟩
  | _, _, .ann t A, Φ, Γ => by
      have iht := bidir_sound fuel t Φ Γ
      have hinf : ∀ T s, (bidir fuel (.ann t A) Φ Γ).1 = .ok (T, s) → HasType Φ Γ (.ann t A) T := by
        intro T s h
        simp only [bidir] at h
        obtain ⟨s1, ht, h2⟩ := CheckOutcome.bind_eq_ok h
        simp only [CheckOutcome.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _⟩ := h2
        exact .ann (iht.2 A s1 ht)
      exact ⟨hinf, fun exp s h => fallbackCheck_sound fuel Φ Γ (.ann t A) _ exp s h hinf⟩

/-- **Main `F2` Checker Soundness Theorem (L4 — Proved Ahead of Completeness!):** -/
theorem check_sound {d n : Nat} (fuel : Nat) (Φ : List (Cof d)) (Γ : Ctx d n)
    (t : Tm d n) (expected : Ty d n) (s : Nat)
    (h : checkType fuel Φ Γ t expected = .ok s) : HasType Φ Γ t expected :=
  (bidir_sound fuel t Φ Γ).2 expected s h

/-! ## 7. Ten `F2` Stress Tests & Four Negative Tests -/

/-- Derived path symmetry in `Bool`: given `p : PathP (_. Bool) a b`,
    `sym p := plam i. com (_. Bool) 0 1 (i=0 ∨ i=1) [i=0 ↦ j. p@j | i=1 ↦ _. a] a : PathP (_. Bool) b a`. -/
def symBool {d n : Nat} (p a : Tm d n) : Tm d n :=
  let φ : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube : Tm (d + 2) n :=
    .split (.ceq (.var 1) .zero) (.papp p.dshift.dshift (.var 0))
           (.ceq (.var 1) .one) a.dshift.dshift
  .plam (.com .bool .zero .one φ tube a.dshift)

/-- Derived path transitivity in `Bool`: given `p : PathP Bool a b`, `q : PathP Bool b c`,
    `trans p q := plam i. com (_. Bool) 0 1 (i=0 ∨ i=1) [i=0 ↦ _. a | i=1 ↦ j. q@j] (p@i) : PathP Bool a c`. -/
def transBool {d n : Nat} (p q a : Tm d n) : Tm d n :=
  let φ : Cof (d + 1) := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let tube : Tm (d + 2) n :=
    .split (.ceq (.var 1) .zero) a.dshift.dshift
           (.ceq (.var 1) .one) (.papp q.dshift.dshift (.var 0))
  .plam (.com .bool .zero .one φ tube (.papp p.dshift (.var 0)))

/-- Context with `a, b, c : Bool`, `p : PathP Bool a b`, `q : PathP Bool b c` (5 term vars).
    Indices: `0 = q`, `1 = p`, `2 = c`, `3 = b`, `4 = a`. -/
def pathCtx : Ctx 0 5 :=
  .cons (.cons (.cons (.cons (.cons .nil .bool) .bool) .bool)
    (.pathP .bool (.var 2) (.var 1)))
    (.pathP .bool (.var 2) (.var 1))

def benchDefaultFuel : Nat := 128

def stress1_openBoolComFace : CheckOutcome (Bool × Nat) :=
  let Φ : List (Cof 1) := [.cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)]
  let t1 : Tm 1 0 := .com .bool .zero (.var 0) (.ceq (.var 0) .one) .tt .tt
  convTm benchDefaultFuel Φ .nil t1 .tt

def stress2_diagonalPathCom : CheckOutcome Nat :=
  let diagPath : Tm 0 0 :=
    .plam (.com .bool .zero (.var 0) (.ceq (.var 0) .zero) .tt .tt)
  checkType benchDefaultFuel [] .nil diagPath (.pathP .bool .tt .tt)

def stress3_coePathP : CheckOutcome Nat :=
  let reflTrue : Tm 0 0 := .plam .tt
  let coerced : Tm 0 0 := .coe (.pathP .bool .tt .tt) .zero .one reflTrue
  checkType benchDefaultFuel [] .nil coerced (.pathP .bool .tt .tt)

def stress4_symAndSymSym : CheckOutcome Nat :=
  let p : Tm 0 5 := .var 1
  let b : Tm 0 5 := .var 3
  let a : Tm 0 5 := .var 4
  let s1 := symBool p a
  -- Nested `sym (sym p)` with type annotation exercises `com`-inside-`com` reduction
  let s2 := symBool (.ann s1 (.pathP .bool b a)) b
  (checkType benchDefaultFuel [] pathCtx s1 (.pathP .bool b a)).bind fun n1 =>
    (checkType benchDefaultFuel [] pathCtx s2 (.pathP .bool a b)).bind fun n2 =>
      .ok (n1 + n2)

def stress5_transPath : CheckOutcome Nat :=
  let q : Tm 0 5 := .var 0
  let p : Tm 0 5 := .var 1
  let c : Tm 0 5 := .var 2
  let a : Tm 0 5 := .var 4
  checkType benchDefaultFuel [] pathCtx (transBool p q a) (.pathP .bool a c)

def stress6_nestedPathCom : CheckOutcome Nat :=
  let q : Tm 0 5 := .var 0
  let p : Tm 0 5 := .var 1
  let c : Tm 0 5 := .var 2
  let b : Tm 0 5 := .var 3
  let a : Tm 0 5 := .var 4
  -- `trans (sym p) p : PathP Bool b b` and `sym (trans p q) : PathP Bool c a`
  let t1 := transBool (.ann (symBool p a) (.pathP .bool b a)) p b
  let t2 := symBool (.ann (transBool p q a) (.pathP .bool a c)) a
  (checkType benchDefaultFuel [] pathCtx t1 (.pathP .bool b b)).bind fun n1 =>
    (checkType benchDefaultFuel [] pathCtx t2 (.pathP .bool c a)).bind fun n2 =>
      .ok (n1 + n2)

def stress7_comPi : CheckOutcome (Bool × Nat) :=
  let idBool : Tm 0 0 := .lam .bool (.var 0)
  let piTy : Ty 1 0 := .pi .bool .bool
  let coeId : Tm 0 0 := .coe piTy .zero .one idBool
  convTm benchDefaultFuel [] .nil (.app coeId .tt) .tt

def stress8_boolFhcom : CheckOutcome (Bool × Nat) :=
  let tMatch : Tm 1 0 := .com .bool .zero .one (.ceq (.var 0) .zero) .tt .tt
  let tMismatch : Tm 1 0 := .com .bool .zero .one (.ceq (.var 0) .zero) .ff .tt
  (convTm benchDefaultFuel [] .nil tMatch .tt).bind fun (ok1, s1) =>
    (convTm benchDefaultFuel [] .nil tMismatch .tt).bind fun (ok2, s2) =>
      .ok (ok1 && !ok2, s1 + s2)

def stress9_cube3FaceSplit : CheckOutcome (Bool × Nat) :=
  let fi : Cof 3 := .cor (.ceq (.var 0) .zero) (.ceq (.var 0) .one)
  let fj : Cof 3 := .cor (.ceq (.var 1) .zero) (.ceq (.var 1) .one)
  let fk : Cof 3 := .cor (.ceq (.var 2) .zero) (.ceq (.var 2) .one)
  let Φ : List (Cof 3) := [fi, fj, fk]
  let lhs : Tm 3 0 :=
    .split (.ceq (.var 0) .zero)
      (.split (.ceq (.var 1) .zero) .tt (.ceq (.var 1) .one) .tt)
      (.ceq (.var 0) .one)
      (.split (.ceq (.var 2) .zero) .tt (.ceq (.var 2) .one) .tt)
  convTm benchDefaultFuel Φ .nil lhs .tt

def stress10_outOfFuel : CheckOutcome (Bool × Nat) :=
  let idBool : Tm 0 0 := .lam .bool (.var 0)
  let coeId : Tm 0 0 := .coe (.pi .bool .bool) .zero .one idBool
  convTm 1 [] .nil (.app coeId .tt) .tt

/-! ### Mandatory Negative Tests -/

def neg1_badSplitOverlap : CheckOutcome Nat :=
  let Φ : List (Cof 2) := [.cor (.ceq (.var 0) .zero) (.ceq (.var 1) .zero)]
  checkType benchDefaultFuel Φ .nil
    (.split (.ceq (.var 0) .zero) .tt (.ceq (.var 1) .zero) .ff) .bool

def neg2_badComCap : CheckOutcome (Ty 1 0 × Nat) :=
  inferType benchDefaultFuel [] .nil
    (.com .bool .zero .one (.ceq (.var 0) .zero) .ff .tt)

def neg3_invalidDimCover : CheckOutcome Nat :=
  let φ : Cof 1 := .ceq (.var 0) .zero
  let ψ : Cof 1 := .ceq (.var 0) .one
  checkType benchDefaultFuel ([] : List (Cof 1)) .nil (.split φ .tt ψ .tt) .bool

def neg4_falsePathEndpoint : CheckOutcome Nat :=
  let p : Tm 0 5 := .var 1
  let a : Tm 0 5 := .var 4
  checkType benchDefaultFuel [] pathCtx (symBool p a) (.pathP .bool a a)

/-! ### Regression Guards -/

#guard match stress1_openBoolComFace with | .ok (true, _) => true | _ => false
#guard match stress2_diagonalPathCom with | .ok _ => true | _ => false
#guard match stress3_coePathP with | .ok _ => true | _ => false
#guard match stress4_symAndSymSym with | .ok _ => true | _ => false
#guard match stress5_transPath with | .ok _ => true | _ => false
#guard match stress6_nestedPathCom with | .ok _ => true | _ => false
#guard match stress7_comPi with | .ok (true, _) => true | _ => false
#guard match stress8_boolFhcom with | .ok (true, _) => true | _ => false
#guard match stress9_cube3FaceSplit with | .ok (true, _) => true | _ => false
#guard match stress10_outOfFuel with | .outOfFuel _ => true | _ => false

#guard neg1_badSplitOverlap == .error .badOverlap
#guard neg2_badComCap == .error .badCap
#guard neg3_invalidDimCover == .error .coverNotEntailed
#guard neg4_falsePathEndpoint == .error .badEndpoint

#print axioms whnfTm_sound
#print axioms convTy_sound
#print axioms convTm_sound
#print axioms check_sound

end Feijoa.Experiments.CubicalNbE
