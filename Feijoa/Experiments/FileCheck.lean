/-!
# PoC 3 — End-to-End Verified File Checking (`V1` Subset)

Tests `Q2` / `ADR-07`: what does a **total** (no `partial`, no `sorry`, no
`Classical.choice`) front-end look like in Lean 4 when we connect raw `.fj`
source strings through lexing, parsing, 2-file import resolution, elaboration,
and kernel typechecking with an end-to-end soundness theorem `checkFiles_sound`?

Key design choices tested:
1. Total fuel-bounded lexer and LL(1) recursive-descent parser with `Span`
   diagnostics and single-token dispatch (`expectTok`, `expectIdent`).
2. Independent inductive grammar (`ParseModule`, `ParseDecl`, `ParseTy`,
   `ParseTm`) proved sound with respect to the executable parser (not a
   tautological spec).
3. Multi-file topological loading (`module`, `import`) with lexical resolution
   for term variables, dimension variables, and global definitions/axioms.
4. Core calculus with `Bool`, `Nat`, `Pi`, `PathP`, beta/delta/path-beta
   conversion, an explicit assumption ledger (`AxiomsOf`), and `EnvValid`
   covering every declaration including the last one.
5. Concrete positive and negative regression tests proved by `decide`,
   including syntax error with span, unknown identifier, false path boundary,
   ill-typed last declaration, and statement tampering.
-/

namespace Feijoa.Experiments.FileCheck

/-! ## 0. Monadic Bind Inversion Helper -/

theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-! ## 1. Core Calculus (Unscoped de Bruijn Locals + Named Globals) -/

inductive Dim where
  | zero
  | one
  | var (i : Nat)
  deriving DecidableEq, Repr

abbrev DSub := Nat → Dim

def DSub.id : DSub := Dim.var
def DSub.wk : DSub := fun i => Dim.var (i + 1)
def DSub.single (r : Dim) : DSub
  | 0 => r
  | i + 1 => Dim.var i
def DSub.lift (σ : DSub) : DSub
  | 0 => Dim.var 0
  | i + 1 =>
      match σ i with
      | .zero => .zero
      | .one => .one
      | .var j => .var (j + 1)

def Dim.subst (σ : DSub) : Dim → Dim
  | .zero => .zero
  | .one => .one
  | .var i => σ i

def Dim.scoped (d : Nat) : Dim → Bool
  | .zero | .one => true
  | .var i => decide (i < d)

mutual
  inductive Ty where
    | bool
    | nat
    | pi (A : Ty) (B : Ty)
    | pathP (A : Ty) (a0 a1 : Tm)
    deriving DecidableEq, Repr

  inductive Tm where
    | var (x : Nat)
    | const (name : String)
    | tt
    | ff
    | zero
    | succ (n : Tm)
    | lam (A : Ty) (body : Tm)
    | app (f a : Tm)
    | plam (body : Tm)
    | papp (p : Tm) (r : Dim)
    deriving DecidableEq, Repr
end

mutual
  def Ty.scoped (g : List String) (d n : Nat) : Ty → Bool
    | .bool | .nat => true
    | .pi A B => A.scoped g d n && B.scoped g d (n + 1)
    | .pathP A a0 a1 => A.scoped g (d + 1) n && a0.scoped g d n && a1.scoped g d n

  def Tm.scoped (g : List String) (d n : Nat) : Tm → Bool
    | .var x => decide (x < n)
    | .const name => g.contains name
    | .tt | .ff | .zero => true
    | .succ k => k.scoped g d n
    | .lam A body => A.scoped g d n && body.scoped g d (n + 1)
    | .app f a => f.scoped g d n && a.scoped g d n
    | .plam body => body.scoped g (d + 1) n
    | .papp p r => p.scoped g d n && r.scoped d
end

mutual
  def Ty.dsubst (σ : DSub) : Ty → Ty
    | .bool => .bool
    | .nat => .nat
    | .pi A B => .pi (A.dsubst σ) (B.dsubst σ)
    | .pathP A a0 a1 => .pathP (A.dsubst (DSub.lift σ)) (a0.dsubst σ) (a1.dsubst σ)

  def Tm.dsubst (σ : DSub) : Tm → Tm
    | .var x => .var x
    | .const name => .const name
    | .tt => .tt
    | .ff => .ff
    | .zero => .zero
    | .succ k => .succ (k.dsubst σ)
    | .lam A body => .lam (A.dsubst σ) (body.dsubst σ)
    | .app f a => .app (f.dsubst σ) (a.dsubst σ)
    | .plam body => .plam (body.dsubst (DSub.lift σ))
    | .papp p r => .papp (p.dsubst σ) (r.subst σ)
end

abbrev Ty.dshift (A : Ty) : Ty := A.dsubst DSub.wk
abbrev Tm.dshift (t : Tm) : Tm := t.dsubst DSub.wk
abbrev Ty.dsubst1 (r : Dim) (A : Ty) : Ty := A.dsubst (DSub.single r)
abbrev Tm.dsubst1 (r : Dim) (t : Tm) : Tm := t.dsubst (DSub.single r)

abbrev TRen := Nat → Nat
def TRen.wk : TRen := fun x => x + 1
def TRen.lift (ρ : TRen) : TRen
  | 0 => 0
  | x + 1 => ρ x + 1

mutual
  def Ty.tren (ρ : TRen) : Ty → Ty
    | .bool => .bool
    | .nat => .nat
    | .pi A B => .pi (A.tren ρ) (B.tren (TRen.lift ρ))
    | .pathP A a0 a1 => .pathP (A.tren ρ) (a0.tren ρ) (a1.tren ρ)

  def Tm.tren (ρ : TRen) : Tm → Tm
    | .var x => .var (ρ x)
    | .const name => .const name
    | .tt => .tt
    | .ff => .ff
    | .zero => .zero
    | .succ k => .succ (k.tren ρ)
    | .lam A body => .lam (A.tren ρ) (body.tren (TRen.lift ρ))
    | .app f a => .app (f.tren ρ) (a.tren ρ)
    | .plam body => .plam (body.tren ρ)
    | .papp p r => .papp (p.tren ρ) r
end

abbrev Ty.tshift (A : Ty) : Ty := A.tren TRen.wk
abbrev Tm.tshift (t : Tm) : Tm := t.tren TRen.wk

abbrev TSub := Nat → Tm
def TSub.single (u : Tm) : TSub
  | 0 => u
  | x + 1 => Tm.var x
def TSub.lift (γ : TSub) : TSub
  | 0 => Tm.var 0
  | x + 1 => (γ x).tshift
def TSub.liftDim (γ : TSub) : TSub := fun x => (γ x).dshift

mutual
  def Ty.tsubst (γ : TSub) : Ty → Ty
    | .bool => .bool
    | .nat => .nat
    | .pi A B => .pi (A.tsubst γ) (B.tsubst (TSub.lift γ))
    | .pathP A a0 a1 => .pathP (A.tsubst (TSub.liftDim γ)) (a0.tsubst γ) (a1.tsubst γ)

  def Tm.tsubst (γ : TSub) : Tm → Tm
    | .var x => γ x
    | .const name => .const name
    | .tt => .tt
    | .ff => .ff
    | .zero => .zero
    | .succ k => .succ (k.tsubst γ)
    | .lam A body => .lam (A.tsubst γ) (body.tsubst (TSub.lift γ))
    | .app f a => .app (f.tsubst γ) (a.tsubst γ)
    | .plam body => .plam (body.tsubst (TSub.liftDim γ))
    | .papp p r => .papp (p.tsubst γ) r
end

abbrev Ty.tsubst1 (u : Tm) (A : Ty) : Ty := A.tsubst (TSub.single u)
abbrev Tm.tsubst1 (u : Tm) (t : Tm) : Tm := t.tsubst (TSub.single u)

/-! ## 2. Environment, Conversion, and Kernel Typing -/

inductive DeclKind where
  | defDecl (ty : Ty) (body : Tm)
  | thmDecl (ty : Ty) (proof : Tm)
  | axiomDecl (ty : Ty)
  deriving DecidableEq, Repr

def DeclKind.type : DeclKind → Ty
  | .defDecl ty _ | .thmDecl ty _ | .axiomDecl ty => ty

abbrev Env := List (String × DeclKind)

def envNames (env : Env) : List String := env.map Prod.fst

def envGetDecl : Env → String → Option DeclKind
  | [], _ => none
  | (n, k) :: rest, name => if n == name then some k else envGetDecl rest name

def envGetDef (env : Env) (name : String) : Option Tm :=
  match envGetDecl env name with
  | some (.defDecl _ body) => some body
  | _ => none

/-- Assumption ledger: every `axiom` in the environment. -/
def AxiomsOf (env : Env) : List (String × Ty) :=
  env.filterMap fun
    | (n, .axiomDecl ty) => some (n, ty)
    | _ => none

/-! ### Declarative Conversion & Verified Fuel-Bounded Normalizer -/

mutual
  inductive TyConv (env : Env) : Ty → Ty → Prop where
    | refl (A : Ty) : TyConv env A A
    | symm : TyConv env A B → TyConv env B A
    | trans : TyConv env A B → TyConv env B C → TyConv env A C
    | pi : TyConv env A A' → TyConv env B B' → TyConv env (.pi A B) (.pi A' B')
    | pathP : TyConv env A A' → TmConv env a0 a0' → TmConv env a1 a1' →
        TyConv env (.pathP A a0 a1) (.pathP A' a0' a1')

  inductive TmConv (env : Env) : Tm → Tm → Prop where
    | refl (t : Tm) : TmConv env t t
    | symm : TmConv env t u → TmConv env u t
    | trans : TmConv env t u → TmConv env u v → TmConv env t v
    | succ : TmConv env n n' → TmConv env (.succ n) (.succ n')
    | lam : TyConv env A A' → TmConv env b b' → TmConv env (.lam A b) (.lam A' b')
    | app : TmConv env f f' → TmConv env a a' → TmConv env (.app f a) (.app f' a')
    | plam : TmConv env b b' → TmConv env (.plam b) (.plam b')
    | papp : TmConv env p p' → TmConv env (.papp p r) (.papp p' r)
    | beta (A : Ty) (b a : Tm) : TmConv env (.app (.lam A b) a) (b.tsubst1 a)
    | pbeta (b : Tm) (r : Dim) : TmConv env (.papp (.plam b) r) (b.dsubst1 r)
    | delta (name : String) (body : Tm) :
        envGetDef env name = some body → TmConv env (.const name) body
end

/- Fuel-bounded structural normalizer (beta + delta + path-beta). -/
mutual
  def normTy (env : Env) : Nat → Ty → Ty
    | 0, A => A
    | _ + 1, .bool => .bool
    | _ + 1, .nat => .nat
    | k + 1, .pi A B => .pi (normTy env k A) (normTy env k B)
    | k + 1, .pathP A a0 a1 => .pathP (normTy env k A) (normTm env k a0) (normTm env k a1)

  def normTm (env : Env) : Nat → Tm → Tm
    | 0, t => t
    | _ + 1, .var x => .var x
    | k + 1, .const name =>
        match envGetDef env name with
        | some body => normTm env k body
        | none => .const name
    | _ + 1, .tt => .tt
    | _ + 1, .ff => .ff
    | _ + 1, .zero => .zero
    | k + 1, .succ n => .succ (normTm env k n)
    | k + 1, .lam A body => .lam (normTy env k A) (normTm env k body)
    | k + 1, .app f a =>
        let f' := normTm env k f
        let a' := normTm env k a
        match f' with
        | .lam _ body => normTm env k (body.tsubst1 a')
        | _ => .app f' a'
    | k + 1, .plam body => .plam (normTm env k body)
    | k + 1, .papp p r =>
        let p' := normTm env k p
        match p' with
        | .plam body => normTm env k (body.dsubst1 r)
        | _ => .papp p' r
end

mutual
  theorem normTy_conv (env : Env) : ∀ (k : Nat) (A : Ty), TyConv env A (normTy env k A)
    | 0, A => .refl A
    | _ + 1, .bool => .refl .bool
    | _ + 1, .nat => .refl .nat
    | k + 1, .pi A B => .pi (normTy_conv env k A) (normTy_conv env k B)
    | k + 1, .pathP A a0 a1 =>
        .pathP (normTy_conv env k A) (normTm_conv env k a0) (normTm_conv env k a1)

  theorem normTm_conv (env : Env) : ∀ (k : Nat) (t : Tm), TmConv env t (normTm env k t)
    | 0, t => .refl t
    | _ + 1, .var x => .refl (.var x)
    | k + 1, .const name => by
        simp only [normTm]
        cases h : envGetDef env name with
        | none => exact .refl (.const name)
        | some body => exact .trans (.delta name body h) (normTm_conv env k body)
    | _ + 1, .tt => .refl .tt
    | _ + 1, .ff => .refl .ff
    | _ + 1, .zero => .refl .zero
    | k + 1, .succ n => .succ (normTm_conv env k n)
    | k + 1, .lam A body => .lam (normTy_conv env k A) (normTm_conv env k body)
    | k + 1, .app f a => by
        simp only [normTm]
        have hf := normTm_conv env k f
        have ha := normTm_conv env k a
        cases hfn : normTm env k f with
        | lam dom body =>
            rw [hfn] at hf
            exact .trans (.app hf ha)
              (.trans (.beta dom body (normTm env k a))
                (normTm_conv env k (body.tsubst1 (normTm env k a))))
        | var _ | const _ | tt | ff | zero | succ _ | app _ _ | plam _ | papp _ _ =>
            rw [hfn] at hf
            exact .app hf ha
    | k + 1, .plam body => .plam (normTm_conv env k body)
    | k + 1, .papp p r => by
        simp only [normTm]
        have hp := normTm_conv env k p
        cases hpn : normTm env k p with
        | plam body =>
            rw [hpn] at hp
            exact .trans (.papp hp) (.trans (.pbeta body r) (normTm_conv env k (body.dsubst1 r)))
        | var _ | const _ | tt | ff | zero | succ _ | lam _ _ | app _ _ | papp _ _ =>
            rw [hpn] at hp
            exact .papp hp
end

def convFuel : Nat := 32

def convTy (env : Env) (A B : Ty) : Bool :=
  normTy env convFuel A == normTy env convFuel B

def convTm (env : Env) (t u : Tm) : Bool :=
  normTm env convFuel t == normTm env convFuel u

theorem convTy_sound (env : Env) (A B : Ty) (h : convTy env A B = true) : TyConv env A B := by
  simp only [convTy, beq_iff_eq] at h
  have hA := normTy_conv env convFuel A
  have hB := normTy_conv env convFuel B
  rw [h] at hA
  exact .trans hA (.symm hB)

theorem convTm_sound (env : Env) (t u : Tm) (h : convTm env t u = true) : TmConv env t u := by
  simp only [convTm, beq_iff_eq] at h
  have ht := normTm_conv env convFuel t
  have hu := normTm_conv env convFuel u
  rw [h] at ht
  exact .trans ht (.symm hu)

/-! ### Declarative Typing & Environment Validity -/

abbrev Ctx := List Ty

def ctxGetTy : Ctx → Nat → Option Ty
  | [], _ => none
  | A :: _, 0 => some A.tshift
  | _ :: Γ, x + 1 => (ctxGetTy Γ x).map Ty.tshift

def ctxDShift (Γ : Ctx) : Ctx := Γ.map Ty.dshift

inductive HasType (env : Env) : Nat → Ctx → Tm → Ty → Prop where
  | var : ctxGetTy Γ x = some A → HasType env d Γ (.var x) A
  | const : envGetDecl env name = some k → HasType env d Γ (.const name) k.type
  | tt : HasType env d Γ .tt .bool
  | ff : HasType env d Γ .ff .bool
  | zero : HasType env d Γ .zero .nat
  | succ : HasType env d Γ n .nat → HasType env d Γ (.succ n) .nat
  | lam : A.scoped (envNames env) d Γ.length = true →
      HasType env d (A :: Γ) body B →
      HasType env d Γ (.lam A body) (.pi A B)
  | app : HasType env d Γ f (.pi A B) →
      HasType env d Γ a A →
      HasType env d Γ (.app f a) (B.tsubst1 a)
  | plam : HasType env (d + 1) (ctxDShift Γ) body A →
      TmConv env (body.dsubst1 .zero) a0 →
      TmConv env (body.dsubst1 .one) a1 →
      HasType env d Γ (.plam body) (.pathP A a0 a1)
  | papp : r.scoped d = true →
      HasType env d Γ p (.pathP A a0 a1) →
      HasType env d Γ (.papp p r) (A.dsubst1 r)
  | conv : HasType env d Γ t A → TyConv env A B → HasType env d Γ t B

inductive EnvValid : Env → Prop where
  | nil : EnvValid []
  | defDecl : EnvValid env →
      envGetDecl env name = none →
      ty.scoped (envNames env) 0 0 = true →
      HasType env 0 [] body ty →
      EnvValid ((name, .defDecl ty body) :: env)
  | thmDecl : EnvValid env →
      envGetDecl env name = none →
      ty.scoped (envNames env) 0 0 = true →
      HasType env 0 [] proof ty →
      EnvValid ((name, .thmDecl ty proof) :: env)
  | axiomDecl : EnvValid env →
      envGetDecl env name = none →
      ty.scoped (envNames env) 0 0 = true →
      EnvValid ((name, .axiomDecl ty) :: env)

/-! ### Executable Bidirectional Typechecker & Soundness (Structural, Zero WF) -/

def fallbackCheck (env : Env) (r : Option Ty) (expected : Ty) : Bool :=
  match r with
  | some inf => convTy env inf expected
  | none => false

private theorem fallbackCheck_sound (env : Env) (d : Nat) (Γ : Ctx) (t : Tm) (r : Option Ty)
    (expected : Ty)
    (h : fallbackCheck env r expected = true)
    (hinf : ∀ A, r = some A → HasType env d Γ t A) :
    HasType env d Γ t expected := by
  cases r with
  | none => simp [fallbackCheck] at h
  | some inf =>
      simp only [fallbackCheck] at h
      exact .conv (hinf inf rfl) (convTy_sound env inf expected h)

/-- Structural bidirectional checker returning `(inferred?, checkFn)` by pure
    structural recursion on `t` (no `termination_by` / `WellFounded.fix`). -/
def bidir (env : Env) : Tm → Nat → Ctx → Option Ty × (Ty → Bool)
  | .var x => fun _ Γ =>
      let r := ctxGetTy Γ x
      (r, fallbackCheck env r)
  | .const name => fun _ _ =>
      let r := (envGetDecl env name).map DeclKind.type
      (r, fallbackCheck env r)
  | .tt => fun _ _ => (some .bool, fun exp => convTy env .bool exp)
  | .ff => fun _ _ => (some .bool, fun exp => convTy env .bool exp)
  | .zero => fun _ _ => (some .nat, fun exp => convTy env .nat exp)
  | .succ n => fun d Γ =>
      let r := if (bidir env n d Γ).2 .nat then some .nat else none
      (r, fallbackCheck env r)
  | .lam A body => fun d Γ =>
      let (infB, chkB) := bidir env body d (A :: Γ)
      let inf := if A.scoped (envNames env) d Γ.length then infB.map (Ty.pi A) else none
      let chk := fun exp =>
        match normTy env convFuel exp with
        | .pi A' B => A.scoped (envNames env) d Γ.length && convTy env A A' && chkB B
        | _ => fallbackCheck env inf exp
      (inf, chk)
  | .app f a => fun d Γ =>
      let r :=
        match (bidir env f d Γ).1 with
        | some tf =>
            match normTy env convFuel tf with
            | .pi A B => if (bidir env a d Γ).2 A then some (B.tsubst1 a) else none
            | _ => none
        | none => none
      (r, fallbackCheck env r)
  | .plam body => fun d Γ =>
      let chk := fun exp =>
        match normTy env convFuel exp with
        | .pathP A a0 a1 =>
            (bidir env body (d + 1) (ctxDShift Γ)).2 A &&
            convTm env (body.dsubst1 .zero) a0 &&
            convTm env (body.dsubst1 .one) a1
        | _ => false
      (none, chk)
  | .papp p r => fun d Γ =>
      let res :=
        if r.scoped d then
          match (bidir env p d Γ).1 with
          | some tp =>
              match normTy env convFuel tp with
              | .pathP A _ _ => some (A.dsubst1 r)
              | _ => none
          | none => none
        else none
      (res, fallbackCheck env res)

def inferType (env : Env) (d : Nat) (Γ : Ctx) (t : Tm) : Option Ty := (bidir env t d Γ).1
def checkType (env : Env) (d : Nat) (Γ : Ctx) (t : Tm) (expected : Ty) : Bool :=
  (bidir env t d Γ).2 expected

theorem bidir_sound (env : Env) :
    ∀ (t : Tm) (d : Nat) (Γ : Ctx),
      (∀ A, (bidir env t d Γ).1 = some A → HasType env d Γ t A) ∧
      (∀ expected, (bidir env t d Γ).2 expected = true → HasType env d Γ t expected)
  | .var x, d, Γ => by
      have hinf : ∀ A, ctxGetTy Γ x = some A → HasType env d Γ (.var x) A := fun _ h => .var h
      exact ⟨hinf, fun exp h => fallbackCheck_sound env d Γ (.var x) (ctxGetTy Γ x) exp h hinf⟩
  | .const name, d, Γ => by
      have hinf : ∀ A, (envGetDecl env name).map DeclKind.type = some A →
          HasType env d Γ (.const name) A := by
        intro A h
        cases hlu : envGetDecl env name with
        | none => simp [hlu] at h
        | some k => simp [hlu] at h; subst h; exact .const hlu
      exact ⟨hinf, fun exp h => fallbackCheck_sound env d Γ (.const name) _ exp h hinf⟩
  | .tt, d, Γ => by
      refine ⟨?_, ?_⟩
      · intro A h; simp [bidir] at h; subst h; exact .tt
      · intro exp h; exact .conv .tt (convTy_sound env .bool exp h)
  | .ff, d, Γ => by
      refine ⟨?_, ?_⟩
      · intro A h; simp [bidir] at h; subst h; exact .ff
      · intro exp h; exact .conv .ff (convTy_sound env .bool exp h)
  | .zero, d, Γ => by
      refine ⟨?_, ?_⟩
      · intro A h; simp [bidir] at h; subst h; exact .zero
      · intro exp h; exact .conv .zero (convTy_sound env .nat exp h)
  | .succ n, d, Γ => by
      have ihn := bidir_sound env n d Γ
      have hinf : ∀ A, (if (bidir env n d Γ).2 .nat then some .nat else none) = some A →
          HasType env d Γ (.succ n) A := by
        intro A h
        split at h
        · rename_i hchk; simp at h; subst h; exact .succ (ihn.2 .nat hchk)
        · simp at h
      exact ⟨hinf, fun exp h => fallbackCheck_sound env d Γ (.succ n) _ exp h hinf⟩
  | .lam dom body, d, Γ => by
      obtain ⟨hinfB, hchkB⟩ := bidir_sound env body d (dom :: Γ)
      have hinf : ∀ A, (if dom.scoped (envNames env) d Γ.length then
            (bidir env body d (dom :: Γ)).1.map (Ty.pi dom) else none) = some A →
          HasType env d Γ (.lam dom body) A := by
        intro A h
        split at h
        · rename_i hsc
          cases hb : (bidir env body d (dom :: Γ)).1 with
          | none => simp [hb] at h
          | some B => simp [hb] at h; subst h; exact .lam hsc (hinfB B hb)
        · simp at h
      refine ⟨hinf, ?_⟩
      intro exp h
      simp only [bidir] at h
      have hne := normTy_conv env convFuel exp
      cases hnt : normTy env convFuel exp with
      | pi dom' cod =>
          rw [hnt] at h hne
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hsc, hdom⟩, hbody⟩ := h
          have hlam : HasType env d Γ (.lam dom body) (.pi dom cod) :=
            .lam hsc (hchkB cod hbody)
          have hpi : TyConv env (.pi dom cod) (.pi dom' cod) :=
            .pi (convTy_sound env dom dom' hdom) (.refl cod)
          exact .conv (.conv hlam hpi) (.symm hne)
      | bool | nat | pathP _ _ _ =>
          rw [hnt] at h
          exact fallbackCheck_sound env d Γ (.lam dom body) _ exp h hinf
  | .app f a, d, Γ => by
      have ihf := bidir_sound env f d Γ
      have iha := bidir_sound env a d Γ
      have hinf : ∀ A, (match (bidir env f d Γ).1 with
          | some tf =>
              match normTy env convFuel tf with
              | .pi dom cod => if (bidir env a d Γ).2 dom then some (cod.tsubst1 a) else none
              | _ => none
          | none => none) = some A → HasType env d Γ (.app f a) A := by
        intro A h
        cases hf : (bidir env f d Γ).1 with
        | none => simp [hf] at h
        | some tf =>
            simp only [hf] at h
            have htf := ihf.1 tf hf
            have hnorm := normTy_conv env convFuel tf
            cases hnt : normTy env convFuel tf with
            | pi dom cod =>
                rw [hnt] at h hnorm
                cases hchk : (bidir env a d Γ).2 dom with
                | false => simp [hchk] at h
                | true =>
                    simp only [hchk, ↓reduceIte, Option.some.injEq] at h
                    subst h
                    exact .app (.conv htf hnorm) (iha.2 dom hchk)
            | bool | nat | pathP _ _ _ => rw [hnt] at h; simp at h
      exact ⟨hinf, fun exp h => fallbackCheck_sound env d Γ (.app f a) _ exp h hinf⟩
  | .plam body, d, Γ => by
      have ihb := bidir_sound env body (d + 1) (ctxDShift Γ)
      refine ⟨fun A h => by simp [bidir] at h, ?_⟩
      intro exp h
      simp only [bidir] at h
      have hne := normTy_conv env convFuel exp
      cases hnt : normTy env convFuel exp with
      | pathP fam a0 a1 =>
          rw [hnt] at h hne
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hbody, h0⟩, h1⟩ := h
          have hplam : HasType env d Γ (.plam body) (.pathP fam a0 a1) :=
            .plam (ihb.2 fam hbody)
              (convTm_sound env _ _ h0) (convTm_sound env _ _ h1)
          exact .conv hplam (.symm hne)
      | bool | nat | pi _ _ => rw [hnt] at h; simp at h
  | .papp p r, d, Γ => by
      have ihp := bidir_sound env p d Γ
      have hinf : ∀ A, (if r.scoped d then
            match (bidir env p d Γ).1 with
            | some tp =>
                match normTy env convFuel tp with
                | .pathP fam _ _ => some (fam.dsubst1 r)
                | _ => none
            | none => none
          else none) = some A → HasType env d Γ (.papp p r) A := by
        intro A h
        split at h
        · rename_i hsc
          cases hp : (bidir env p d Γ).1 with
          | none => simp [hp] at h
          | some tp =>
              simp only [hp] at h
              have htp := ihp.1 tp hp
              have hnorm := normTy_conv env convFuel tp
              cases hnt : normTy env convFuel tp with
              | pathP fam a0 a1 =>
                  rw [hnt] at h hnorm
                  simp at h; subst h
                  exact .papp hsc (.conv htp hnorm)
              | bool | nat | pi _ _ => rw [hnt] at h; simp at h
        · simp at h
      exact ⟨hinf, fun exp h => fallbackCheck_sound env d Γ (.papp p r) _ exp h hinf⟩

theorem infer_sound (env : Env) (d : Nat) (Γ : Ctx) (t : Tm) (A : Ty)
    (h : inferType env d Γ t = some A) : HasType env d Γ t A :=
  (bidir_sound env t d Γ).1 A h

theorem check_sound (env : Env) (d : Nat) (Γ : Ctx) (t : Tm) (expected : Ty)
    (h : checkType env d Γ t expected = true) : HasType env d Γ t expected :=
  (bidir_sound env t d Γ).2 expected h

/-- Kernel check for one new declaration on top of an already-checked environment. -/
def checkDecl (env : Env) (name : String) (kind : DeclKind) : Except String Env :=
  match envGetDecl env name with
  | some _ => .error s!"duplicate declaration '{name}'"
  | none =>
      if !kind.type.scoped (envNames env) 0 0 then
        .error s!"ill-scoped type in declaration '{name}'"
      else
        match kind with
        | .defDecl ty body =>
            if checkType env 0 [] body ty then
              .ok ((name, .defDecl ty body) :: env)
            else
              .error s!"type mismatch in def '{name}'"
        | .thmDecl ty proof =>
            if checkType env 0 [] proof ty then
              .ok ((name, .thmDecl ty proof) :: env)
            else
              .error s!"type mismatch in theorem '{name}'"
        | .axiomDecl ty =>
            .ok ((name, .axiomDecl ty) :: env)

theorem checkDecl_sound (env env' : Env) (name : String) (kind : DeclKind)
    (henv : EnvValid env) (h : checkDecl env name kind = .ok env') :
    env' = (name, kind) :: env ∧ EnvValid env' := by
  unfold checkDecl at h
  cases hlu : envGetDecl env name with
  | some _ => simp [hlu] at h
  | none =>
      simp only [hlu] at h
      cases hsc : kind.type.scoped (envNames env) 0 0 with
      | false => simp [hsc] at h
      | true =>
          simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases kind with
          | defDecl ty body =>
              simp only at h
              cases hchk : checkType env 0 [] body ty with
              | false => simp [hchk] at h
              | true =>
                  simp only [hchk, ↓reduceIte, Except.ok.injEq] at h
                  subst h
                  exact ⟨rfl, .defDecl henv hlu hsc (check_sound env 0 [] body ty hchk)⟩
          | thmDecl ty proof =>
              simp only at h
              cases hchk : checkType env 0 [] proof ty with
              | false => simp [hchk] at h
              | true =>
                  simp only [hchk, ↓reduceIte, Except.ok.injEq] at h
                  subst h
                  exact ⟨rfl, .thmDecl henv hlu hsc (check_sound env 0 [] proof ty hchk)⟩
          | axiomDecl ty =>
              simp only [Except.ok.injEq] at h
              subst h
              exact ⟨rfl, .axiomDecl henv hlu hsc⟩

/-- Check a list of declarations in source order (oldest first). -/
def checkDecls (env : Env) : List (String × DeclKind) → Except String Env
  | [] => .ok env
  | (name, kind) :: rest => do
      let env1 ← checkDecl env name kind
      checkDecls env1 rest

theorem checkDecls_sound (env env' : Env) (ds : List (String × DeclKind))
    (henv : EnvValid env) (h : checkDecls env ds = .ok env') :
    env' = ds.reverse ++ env ∧ EnvValid env' := by
  induction ds generalizing env with
  | nil =>
      simp only [checkDecls, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, henv⟩
  | cons d rest ih =>
      rcases d with ⟨name, kind⟩
      obtain ⟨env1, h1, hrest⟩ := except_bind_ok h
      obtain ⟨rfl, henv1⟩ := checkDecl_sound env env1 name kind henv h1
      obtain ⟨hEq, hVal⟩ := ih ((name, kind) :: env) henv1 hrest
      refine ⟨?_, hVal⟩
      simpa [List.reverse_cons, List.append_assoc] using hEq

/-! ## 3. Surface AST, Span Diagnostics, and Total Lexer -/

structure Span where
  line : Nat
  col : Nat
  deriving DecidableEq, Repr

inductive TokKind where
  | kwModule | kwImport | kwDef | kwTheorem | kwAxiom
  | kwBool | kwNat | kwPathP | kwFun | kwTrue | kwFalse | kwZero | kwSucc
  | ident (s : String)
  | dimZero | dimOne
  | lparen | rparen | colon | colonEq | arrow | fatArrow | lt | gt | atSign
  deriving DecidableEq, Repr

structure Tok where
  kind : TokKind
  span : Span
  deriving DecidableEq, Repr

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentCont (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.'

def keywordOrIdent (s : String) : TokKind :=
  match s with
  | "module" => .kwModule
  | "import" => .kwImport
  | "def" => .kwDef
  | "theorem" => .kwTheorem
  | "axiom" => .kwAxiom
  | "Bool" => .kwBool
  | "Nat" => .kwNat
  | "PathP" => .kwPathP
  | "fun" => .kwFun
  | "true" => .kwTrue
  | "false" => .kwFalse
  | "zero" => .kwZero
  | "succ" => .kwSucc
  | _ => .ident s

def takeIdentChars : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
      if isIdentCont c then
        let (acc, rest) := takeIdentChars cs
        (c :: acc, rest)
      else ([], c :: cs)

def dropLineComment : List Char → List Char
  | [] => []
  | '\n' :: cs => '\n' :: cs
  | _ :: cs => dropLineComment cs

/-- Total fuel-bounded lexer over `List Char`. -/
def lexLoop : Nat → Nat → Nat → List Char → List Tok → Except String (List Tok)
  | 0, line, col, _ :: _, _ => .error s!"{line}:{col}: lexer fuel exhausted"
  | _, _, _, [], acc => .ok acc.reverse
  | fuel + 1, line, col, c :: cs, acc =>
      match c with
      | '\n' => lexLoop fuel (line + 1) 1 cs acc
      | ' ' | '\t' | '\r' => lexLoop fuel line (col + 1) cs acc
      | '-' =>
          match cs with
          | '-' :: rest => lexLoop fuel line (col + 2) (dropLineComment rest) acc
          | '>' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .arrow, span := ⟨line, col⟩ } :: acc)
          | _ => .error s!"{line}:{col}: unexpected '-'"
      | ':' =>
          match cs with
          | '=' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .colonEq, span := ⟨line, col⟩ } :: acc)
          | _ =>
              lexLoop fuel line (col + 1) cs ({ kind := .colon, span := ⟨line, col⟩ } :: acc)
      | '=' =>
          match cs with
          | '>' :: rest =>
              lexLoop fuel line (col + 2) rest ({ kind := .fatArrow, span := ⟨line, col⟩ } :: acc)
          | _ => .error s!"{line}:{col}: expected '=>' after '='"
      | '(' => lexLoop fuel line (col + 1) cs ({ kind := .lparen, span := ⟨line, col⟩ } :: acc)
      | ')' => lexLoop fuel line (col + 1) cs ({ kind := .rparen, span := ⟨line, col⟩ } :: acc)
      | '<' => lexLoop fuel line (col + 1) cs ({ kind := .lt, span := ⟨line, col⟩ } :: acc)
      | '>' => lexLoop fuel line (col + 1) cs ({ kind := .gt, span := ⟨line, col⟩ } :: acc)
      | '@' => lexLoop fuel line (col + 1) cs ({ kind := .atSign, span := ⟨line, col⟩ } :: acc)
      | '0' => lexLoop fuel line (col + 1) cs ({ kind := .dimZero, span := ⟨line, col⟩ } :: acc)
      | '1' => lexLoop fuel line (col + 1) cs ({ kind := .dimOne, span := ⟨line, col⟩ } :: acc)
      | _ =>
          if isIdentStart c then
            let (tail, rest) := takeIdentChars cs
            let word := String.ofList (c :: tail)
            let tok : Tok := { kind := keywordOrIdent word, span := ⟨line, col⟩ }
            lexLoop fuel line (col + 1 + tail.length) rest (tok :: acc)
          else
            .error s!"{line}:{col}: unexpected character '{c}'"

def lex (src : String) : Except String (List Tok) :=
  let cs := src.toList
  lexLoop (cs.length + 1) 1 1 cs []

/-! ## 4. Surface AST & Independent Declarative Grammar Specification -/

inductive SDim where
  | zero
  | one
  | var (name : String)
  deriving DecidableEq, Repr

mutual
  inductive STy where
    | bool
    | nat
    | pi (x : String) (A : STy) (B : STy)
    | pathP (i : String) (A : STy) (a0 a1 : STm)
    deriving DecidableEq, Repr

  inductive STm where
    | var (name : String)
    | tt
    | ff
    | zero
    | succ (n : STm)
    | lam (x : String) (A : STy) (body : STm)
    | app (f a : STm)
    | plam (i : String) (body : STm)
    | papp (p : STm) (r : SDim)
    deriving DecidableEq, Repr
end

inductive SDecl where
  | defDecl (name : String) (ty : STy) (body : STm)
  | thmDecl (name : String) (ty : STy) (proof : STm)
  | axiomDecl (name : String) (ty : STy)
  deriving DecidableEq, Repr

structure SModule where
  name : String
  imports : List String
  decls : List SDecl
  deriving DecidableEq, Repr

abbrev KStream := List TokKind
def eraseSpans (ts : List Tok) : KStream := ts.map Tok.kind

inductive ParseDim : KStream → SDim → KStream → Prop where
  | zero : ParseDim (.dimZero :: r) .zero r
  | one : ParseDim (.dimOne :: r) .one r
  | var : ParseDim (.ident s :: r) (.var s) r

mutual
  inductive ParseTy : KStream → STy → KStream → Prop where
    | bool : ParseTy (.kwBool :: r) .bool r
    | nat : ParseTy (.kwNat :: r) .nat r
    | pi :
        ParseTy r1 A (.rparen :: .arrow :: r2) →
        ParseTy r2 B r3 →
        ParseTy (.lparen :: .ident x :: .colon :: r1) (.pi x A B) r3
    | pathP :
        ParseTy r1 A (.rparen :: r2) →
        ParseAtom r2 a0 r3 →
        ParseAtom r3 a1 r4 →
        ParseTy (.kwPathP :: .lparen :: .ident i :: .fatArrow :: r1) (.pathP i A a0 a1) r4

  inductive ParseAtom : KStream → STm → KStream → Prop where
    | var : ParseAtom (.ident s :: r) (.var s) r
    | tt : ParseAtom (.kwTrue :: r) .tt r
    | ff : ParseAtom (.kwFalse :: r) .ff r
    | zero : ParseAtom (.kwZero :: r) .zero r
    | succ : ParseAtom r1 n r2 → ParseAtom (.kwSucc :: r1) (.succ n) r2
    | paren : ParseTm r1 e (.rparen :: r2) → ParseAtom (.lparen :: r1) e r2

  inductive ParseAppChain : STm → KStream → STm → KStream → Prop where
    | stop : ParseAppChain acc ts acc ts
    | papp :
        ParseDim r1 d r2 →
        ParseAppChain (.papp acc d) r2 out r3 →
        ParseAppChain acc (.atSign :: r1) out r3
    | app :
        ParseAtom ts arg r1 →
        ParseAppChain (.app acc arg) r1 out r2 →
        ParseAppChain acc ts out r2

  inductive ParseTm : KStream → STm → KStream → Prop where
    | lam :
        ParseTy r1 A (.rparen :: .fatArrow :: r2) →
        ParseTm r2 body r3 →
        ParseTm (.kwFun :: .lparen :: .ident x :: .colon :: r1) (.lam x A body) r3
    | plam :
        ParseTm r1 body r2 →
        ParseTm (.lt :: .ident i :: .gt :: r1) (.plam i body) r2
    | apps :
        ParseAtom ts hd r1 →
        ParseAppChain hd r1 out r2 →
        ParseTm ts out r2
end

inductive ParseDecl : KStream → SDecl → KStream → Prop where
  | defDecl :
      ParseTy r1 ty (.colonEq :: r2) →
      ParseTm r2 body r3 →
      ParseDecl (.kwDef :: .ident name :: .colon :: r1) (.defDecl name ty body) r3
  | thmDecl :
      ParseTy r1 ty (.colonEq :: r2) →
      ParseTm r2 proof r3 →
      ParseDecl (.kwTheorem :: .ident name :: .colon :: r1) (.thmDecl name ty proof) r3
  | axiomDecl :
      ParseTy r1 ty r2 →
      ParseDecl (.kwAxiom :: .ident name :: .colon :: r1) (.axiomDecl name ty) r2

inductive ParseImports : KStream → List String → KStream → Prop where
  | nil : ParseImports ts [] ts
  | cons : ParseImports r imps r' → ParseImports (.kwImport :: .ident m :: r) (m :: imps) r'

inductive ParseDecls : KStream → List SDecl → KStream → Prop where
  | nil : ParseDecls ts [] ts
  | cons : ParseDecl ts d r1 → ParseDecls r1 ds r2 → ParseDecls ts (d :: ds) r2

inductive ParseModule : KStream → SModule → Prop where
  | mk :
      ParseImports r1 imps r2 →
      ParseDecls r2 decls [] →
      ParseModule (.kwModule :: .ident name :: r1) { name := name, imports := imps, decls := decls }

/-! ## 5. Executable Total LL(1) Parser & Soundness Proof -/

def expectTok (k : TokKind) (msg : String) : List Tok → Except String (List Tok)
  | [] => .error s!"unexpected EOF: expected {msg}"
  | t :: ts =>
      if t.kind == k then .ok ts
      else .error s!"{t.span.line}:{t.span.col}: expected {msg}"

def expectIdent (msg : String) : List Tok → Except String (String × List Tok)
  | [] => .error s!"unexpected EOF: expected {msg}"
  | { kind := .ident s, .. } :: ts => .ok (s, ts)
  | t :: _ => .error s!"{t.span.line}:{t.span.col}: expected {msg}"

theorem expectTok_sound (k : TokKind) (msg : String) (ts rest : List Tok)
    (h : expectTok k msg ts = .ok rest) :
    eraseSpans ts = k :: eraseSpans rest := by
  cases ts with
  | nil => simp [expectTok] at h
  | cons t ts' =>
      simp only [expectTok] at h
      cases hk : (t.kind == k) with
      | false => simp [hk] at h
      | true =>
          simp only [hk, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have heq : t.kind = k := beq_iff_eq.mp hk
          simp [eraseSpans, heq]

theorem expectIdent_sound (msg : String) (ts rest : List Tok) (s : String)
    (h : expectIdent msg ts = .ok (s, rest)) :
    eraseSpans ts = .ident s :: eraseSpans rest := by
  cases ts with
  | nil => simp [expectIdent] at h
  | cons t ts' =>
      rcases t with ⟨k, sp⟩
      cases k <;> simp [expectIdent] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

def parseDim : List Tok → Except String (SDim × List Tok)
  | [] => .error "unexpected EOF: expected dimension"
  | { kind := .dimZero, .. } :: ts => .ok (.zero, ts)
  | { kind := .dimOne, .. } :: ts => .ok (.one, ts)
  | { kind := .ident s, .. } :: ts => .ok (.var s, ts)
  | t :: _ => .error s!"{t.span.line}:{t.span.col}: expected dimension (0, 1, or identifier)"

theorem parseDim_sound (ts rest : List Tok) (d : SDim)
    (h : parseDim ts = .ok (d, rest)) :
    ParseDim (eraseSpans ts) d (eraseSpans rest) := by
  cases ts with
  | nil => simp [parseDim] at h
  | cons t ts' =>
      rcases t with ⟨k, sp⟩
      cases k <;> simp [parseDim] at h
      · obtain ⟨rfl, rfl⟩ := h; exact .var
      · obtain ⟨rfl, rfl⟩ := h; exact .zero
      · obtain ⟨rfl, rfl⟩ := h; exact .one

def isAtomStart : TokKind → Bool
  | .ident _ | .kwTrue | .kwFalse | .kwZero | .kwSucc | .lparen => true
  | _ => false

mutual
  def parseTy : Nat → List Tok → Except String (STy × List Tok)
    | 0, _ => .error "parser fuel exhausted in type"
    | _ + 1, [] => .error "unexpected EOF: expected type"
    | _ + 1, { kind := .kwBool, .. } :: ts => .ok (.bool, ts)
    | _ + 1, { kind := .kwNat, .. } :: ts => .ok (.nat, ts)
    | fuel + 1, { kind := .lparen, .. } :: ts => do
        let (x, ts1) ← expectIdent "binder name" ts
        let ts2 ← expectTok .colon "':'" ts1
        let (A, ts3) ← parseTy fuel ts2
        let ts4 ← expectTok .rparen "')'" ts3
        let ts5 ← expectTok .arrow "'->'" ts4
        let (B, ts6) ← parseTy fuel ts5
        .ok (.pi x A B, ts6)
    | fuel + 1, { kind := .kwPathP, .. } :: ts => do
        let ts1 ← expectTok .lparen "'('" ts
        let (i, ts2) ← expectIdent "dimension binder" ts1
        let ts3 ← expectTok .fatArrow "'=>'" ts2
        let (A, ts4) ← parseTy fuel ts3
        let ts5 ← expectTok .rparen "')'" ts4
        let (a0, ts6) ← parseAtom fuel ts5
        let (a1, ts7) ← parseAtom fuel ts6
        .ok (.pathP i A a0 a1, ts7)
    | _ + 1, t :: _ => .error s!"{t.span.line}:{t.span.col}: expected type"

  def parseAtom : Nat → List Tok → Except String (STm × List Tok)
    | 0, _ => .error "parser fuel exhausted in atom"
    | _ + 1, [] => .error "unexpected EOF: expected term"
    | _ + 1, { kind := .ident s, .. } :: ts => .ok (.var s, ts)
    | _ + 1, { kind := .kwTrue, .. } :: ts => .ok (.tt, ts)
    | _ + 1, { kind := .kwFalse, .. } :: ts => .ok (.ff, ts)
    | _ + 1, { kind := .kwZero, .. } :: ts => .ok (.zero, ts)
    | fuel + 1, { kind := .kwSucc, .. } :: ts => do
        let (n, ts1) ← parseAtom fuel ts
        .ok (.succ n, ts1)
    | fuel + 1, { kind := .lparen, .. } :: ts => do
        let (e, ts1) ← parseTm fuel ts
        let ts2 ← expectTok .rparen "')'" ts1
        .ok (e, ts2)
    | _ + 1, t :: _ => .error s!"{t.span.line}:{t.span.col}: expected atomic term"

  def parseAppChain : Nat → STm → List Tok → Except String (STm × List Tok)
    | 0, acc, ts => .ok (acc, ts)
    | fuel + 1, acc, { kind := .atSign, .. } :: ts => do
        let (d, ts1) ← parseDim ts
        parseAppChain fuel (.papp acc d) ts1
    | fuel + 1, acc, t :: ts =>
        if isAtomStart t.kind then do
          let (arg, ts1) ← parseAtom fuel (t :: ts)
          parseAppChain fuel (.app acc arg) ts1
        else .ok (acc, t :: ts)
    | _ + 1, acc, [] => .ok (acc, [])

  def parseTm : Nat → List Tok → Except String (STm × List Tok)
    | 0, _ => .error "parser fuel exhausted in term"
    | _ + 1, [] => .error "unexpected EOF: expected term"
    | fuel + 1, { kind := .kwFun, .. } :: ts => do
        let ts1 ← expectTok .lparen "'('" ts
        let (x, ts2) ← expectIdent "binder name" ts1
        let ts3 ← expectTok .colon "':'" ts2
        let (A, ts4) ← parseTy fuel ts3
        let ts5 ← expectTok .rparen "')'" ts4
        let ts6 ← expectTok .fatArrow "'=>'" ts5
        let (body, ts7) ← parseTm fuel ts6
        .ok (.lam x A body, ts7)
    | fuel + 1, { kind := .lt, .. } :: ts => do
        let (i, ts1) ← expectIdent "dimension binder" ts
        let ts2 ← expectTok .gt "'>'" ts1
        let (body, ts3) ← parseTm fuel ts2
        .ok (.plam i body, ts3)
    | fuel + 1, t :: ts => do
        let (hd, ts1) ← parseAtom fuel (t :: ts)
        parseAppChain fuel hd ts1
end

mutual
  theorem parseTy_sound : ∀ (fuel : Nat) (ts rest : List Tok) (A : STy),
      parseTy fuel ts = .ok (A, rest) → ParseTy (eraseSpans ts) A (eraseSpans rest)
    | 0, _, _, _, h => by simp [parseTy] at h
    | _ + 1, [], _, _, h => by simp [parseTy] at h
    | fuel + 1, t :: ts, rest, A, h => by
        rcases t with ⟨k, sp⟩
        cases k with
        | kwBool => simp [parseTy] at h; obtain ⟨rfl, rfl⟩ := h; exact .bool
        | kwNat => simp [parseTy] at h; obtain ⟨rfl, rfl⟩ := h; exact .nat
        | lparen =>
            simp only [parseTy] at h
            obtain ⟨⟨x, ts1⟩, h1, h⟩ := except_bind_ok h
            obtain ⟨ts2, h2, h⟩ := except_bind_ok h
            obtain ⟨⟨A0, ts3⟩, h3, h⟩ := except_bind_ok h
            obtain ⟨ts4, h4, h⟩ := except_bind_ok h
            obtain ⟨ts5, h5, h⟩ := except_bind_ok h
            obtain ⟨⟨B0, ts6⟩, h6, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := expectIdent_sound "binder name" ts ts1 x h1
            have e2 := expectTok_sound .colon "':'" ts1 ts2 h2
            have pA := parseTy_sound fuel ts2 ts3 A0 h3
            have e4 := expectTok_sound .rparen "')'" ts3 ts4 h4
            have e5 := expectTok_sound .arrow "'->'" ts4 ts5 h5
            have pB := parseTy_sound fuel ts5 ts6 B0 h6
            simp only [eraseSpans, List.map_cons]
            rw [show ts.map Tok.kind = eraseSpans ts from rfl, e1, e2]
            rw [e4, e5] at pA
            exact .pi pA pB
        | kwPathP =>
            simp only [parseTy] at h
            obtain ⟨ts1, h1, h⟩ := except_bind_ok h
            obtain ⟨⟨i, ts2⟩, h2, h⟩ := except_bind_ok h
            obtain ⟨ts3, h3, h⟩ := except_bind_ok h
            obtain ⟨⟨A0, ts4⟩, h4, h⟩ := except_bind_ok h
            obtain ⟨ts5, h5, h⟩ := except_bind_ok h
            obtain ⟨⟨a0, ts6⟩, h6, h⟩ := except_bind_ok h
            obtain ⟨⟨a1, ts7⟩, h7, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := expectTok_sound .lparen "'('" ts ts1 h1
            have e2 := expectIdent_sound "dimension binder" ts1 ts2 i h2
            have e3 := expectTok_sound .fatArrow "'=>'" ts2 ts3 h3
            have pA := parseTy_sound fuel ts3 ts4 A0 h4
            have e5 := expectTok_sound .rparen "')'" ts4 ts5 h5
            have pa0 := parseAtom_sound fuel ts5 ts6 a0 h6
            have pa1 := parseAtom_sound fuel ts6 ts7 a1 h7
            simp only [eraseSpans, List.map_cons]
            rw [show ts.map Tok.kind = eraseSpans ts from rfl, e1, e2, e3]
            rw [e5] at pA
            exact .pathP pA pa0 pa1
        | _ => simp [parseTy] at h

  theorem parseAtom_sound : ∀ (fuel : Nat) (ts rest : List Tok) (e : STm),
      parseAtom fuel ts = .ok (e, rest) → ParseAtom (eraseSpans ts) e (eraseSpans rest)
    | 0, _, _, _, h => by simp [parseAtom] at h
    | _ + 1, [], _, _, h => by simp [parseAtom] at h
    | fuel + 1, t :: ts, rest, e, h => by
        rcases t with ⟨k, sp⟩
        cases k with
        | ident s => simp [parseAtom] at h; obtain ⟨rfl, rfl⟩ := h; exact .var
        | kwTrue => simp [parseAtom] at h; obtain ⟨rfl, rfl⟩ := h; exact .tt
        | kwFalse => simp [parseAtom] at h; obtain ⟨rfl, rfl⟩ := h; exact .ff
        | kwZero => simp [parseAtom] at h; obtain ⟨rfl, rfl⟩ := h; exact .zero
        | kwSucc =>
            simp only [parseAtom] at h
            obtain ⟨⟨n, ts1⟩, h1, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .succ (parseAtom_sound fuel ts ts1 n h1)
        | lparen =>
            simp only [parseAtom] at h
            obtain ⟨⟨e0, ts1⟩, h1, h⟩ := except_bind_ok h
            obtain ⟨ts2, h2, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have pe := parseTm_sound fuel ts ts1 e0 h1
            have e2 := expectTok_sound .rparen "')'" ts1 ts2 h2
            rw [e2] at pe
            exact .paren pe
        | _ => simp [parseAtom] at h

  theorem parseAppChain_sound : ∀ (fuel : Nat) (acc : STm) (ts rest : List Tok) (out : STm),
      parseAppChain fuel acc ts = .ok (out, rest) →
      ParseAppChain acc (eraseSpans ts) out (eraseSpans rest)
    | 0, acc, ts, rest, out, h => by
        simp [parseAppChain] at h; obtain ⟨rfl, rfl⟩ := h; exact .stop
    | _ + 1, acc, [], rest, out, h => by
        simp [parseAppChain] at h; obtain ⟨rfl, rfl⟩ := h; exact .stop
    | fuel + 1, acc, t :: ts, rest, out, h => by
        rcases t with ⟨k, sp⟩
        cases k with
        | atSign =>
            simp only [parseAppChain] at h
            obtain ⟨⟨d, ts1⟩, h1, h2⟩ := except_bind_ok h
            exact .papp (parseDim_sound ts ts1 d h1)
              (parseAppChain_sound fuel (.papp acc d) ts1 rest out h2)
        | ident _ | kwTrue | kwFalse | kwZero | kwSucc | lparen =>
            simp only [parseAppChain, isAtomStart, ↓reduceIte] at h
            obtain ⟨⟨arg, ts1⟩, h1, h2⟩ := except_bind_ok h
            exact .app (parseAtom_sound fuel _ ts1 arg h1)
              (parseAppChain_sound fuel (.app acc arg) ts1 rest out h2)
        | _ =>
            simp only [parseAppChain, isAtomStart, Bool.false_eq_true, ↓reduceIte,
              Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact .stop

  theorem parseTm_sound : ∀ (fuel : Nat) (ts rest : List Tok) (e : STm),
      parseTm fuel ts = .ok (e, rest) → ParseTm (eraseSpans ts) e (eraseSpans rest)
    | 0, _, _, _, h => by simp [parseTm] at h
    | _ + 1, [], _, _, h => by simp [parseTm] at h
    | fuel + 1, t :: ts, rest, e, h => by
        rcases t with ⟨k, sp⟩
        cases k with
        | kwFun =>
            simp only [parseTm] at h
            obtain ⟨ts1, h1, h⟩ := except_bind_ok h
            obtain ⟨⟨x, ts2⟩, h2, h⟩ := except_bind_ok h
            obtain ⟨ts3, h3, h⟩ := except_bind_ok h
            obtain ⟨⟨A0, ts4⟩, h4, h⟩ := except_bind_ok h
            obtain ⟨ts5, h5, h⟩ := except_bind_ok h
            obtain ⟨ts6, h6, h⟩ := except_bind_ok h
            obtain ⟨⟨body, ts7⟩, h7, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := expectTok_sound .lparen "'('" ts ts1 h1
            have e2 := expectIdent_sound "binder name" ts1 ts2 x h2
            have e3 := expectTok_sound .colon "':'" ts2 ts3 h3
            have pA := parseTy_sound fuel ts3 ts4 A0 h4
            have e5 := expectTok_sound .rparen "')'" ts4 ts5 h5
            have e6 := expectTok_sound .fatArrow "'=>'" ts5 ts6 h6
            have pb := parseTm_sound fuel ts6 ts7 body h7
            simp only [eraseSpans, List.map_cons]
            rw [show ts.map Tok.kind = eraseSpans ts from rfl, e1, e2, e3]
            rw [e5, e6] at pA
            exact .lam pA pb
        | lt =>
            simp only [parseTm] at h
            obtain ⟨⟨i, ts1⟩, h1, h⟩ := except_bind_ok h
            obtain ⟨ts2, h2, h⟩ := except_bind_ok h
            obtain ⟨⟨body, ts3⟩, h3, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := expectIdent_sound "dimension binder" ts ts1 i h1
            have e2 := expectTok_sound .gt "'>'" ts1 ts2 h2
            have pb := parseTm_sound fuel ts2 ts3 body h3
            simp only [eraseSpans, List.map_cons]
            rw [show ts.map Tok.kind = eraseSpans ts from rfl, e1, e2]
            exact .plam pb
        | _ =>
            simp only [parseTm] at h
            obtain ⟨⟨hd, ts1⟩, h1, h2⟩ := except_bind_ok h
            exact .apps (parseAtom_sound fuel _ ts1 hd h1)
              (parseAppChain_sound fuel hd ts1 rest e h2)
end

def parseDecl (fuel : Nat) : List Tok → Except String (SDecl × List Tok)
  | { kind := .kwDef, .. } :: ts => do
      let (name, ts1) ← expectIdent "definition name" ts
      let ts2 ← expectTok .colon "':'" ts1
      let (ty, ts3) ← parseTy fuel ts2
      let ts4 ← expectTok .colonEq "':='" ts3
      let (body, ts5) ← parseTm fuel ts4
      .ok (.defDecl name ty body, ts5)
  | { kind := .kwTheorem, .. } :: ts => do
      let (name, ts1) ← expectIdent "theorem name" ts
      let ts2 ← expectTok .colon "':'" ts1
      let (ty, ts3) ← parseTy fuel ts2
      let ts4 ← expectTok .colonEq "':='" ts3
      let (proof, ts5) ← parseTm fuel ts4
      .ok (.thmDecl name ty proof, ts5)
  | { kind := .kwAxiom, .. } :: ts => do
      let (name, ts1) ← expectIdent "axiom name" ts
      let ts2 ← expectTok .colon "':'" ts1
      let (ty, ts3) ← parseTy fuel ts2
      .ok (.axiomDecl name ty, ts3)
  | t :: _ => .error s!"{t.span.line}:{t.span.col}: expected 'def', 'theorem', or 'axiom'"
  | [] => .error "unexpected EOF: expected declaration"

theorem parseDecl_sound (fuel : Nat) (ts rest : List Tok) (d : SDecl)
    (h : parseDecl fuel ts = .ok (d, rest)) :
    ParseDecl (eraseSpans ts) d (eraseSpans rest) := by
  cases ts with
  | nil => simp [parseDecl] at h
  | cons t ts0 =>
      rcases t with ⟨k, sp⟩
      cases k with
      | kwDef =>
          simp only [parseDecl] at h
          obtain ⟨⟨name, ts1⟩, h1, h⟩ := except_bind_ok h
          obtain ⟨ts2, h2, h⟩ := except_bind_ok h
          obtain ⟨⟨ty, ts3⟩, h3, h⟩ := except_bind_ok h
          obtain ⟨ts4, h4, h⟩ := except_bind_ok h
          obtain ⟨⟨body, ts5⟩, h5, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have e1 := expectIdent_sound "definition name" ts0 ts1 name h1
          have e2 := expectTok_sound .colon "':'" ts1 ts2 h2
          have pty := parseTy_sound fuel ts2 ts3 ty h3
          have e4 := expectTok_sound .colonEq "':='" ts3 ts4 h4
          have pb := parseTm_sound fuel ts4 ts5 body h5
          simp only [eraseSpans, List.map_cons]
          rw [show ts0.map Tok.kind = eraseSpans ts0 from rfl, e1, e2]
          rw [e4] at pty
          exact .defDecl pty pb
      | kwTheorem =>
          simp only [parseDecl] at h
          obtain ⟨⟨name, ts1⟩, h1, h⟩ := except_bind_ok h
          obtain ⟨ts2, h2, h⟩ := except_bind_ok h
          obtain ⟨⟨ty, ts3⟩, h3, h⟩ := except_bind_ok h
          obtain ⟨ts4, h4, h⟩ := except_bind_ok h
          obtain ⟨⟨proof, ts5⟩, h5, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have e1 := expectIdent_sound "theorem name" ts0 ts1 name h1
          have e2 := expectTok_sound .colon "':'" ts1 ts2 h2
          have pty := parseTy_sound fuel ts2 ts3 ty h3
          have e4 := expectTok_sound .colonEq "':='" ts3 ts4 h4
          have pb := parseTm_sound fuel ts4 ts5 proof h5
          simp only [eraseSpans, List.map_cons]
          rw [show ts0.map Tok.kind = eraseSpans ts0 from rfl, e1, e2]
          rw [e4] at pty
          exact .thmDecl pty pb
      | kwAxiom =>
          simp only [parseDecl] at h
          obtain ⟨⟨name, ts1⟩, h1, h⟩ := except_bind_ok h
          obtain ⟨ts2, h2, h⟩ := except_bind_ok h
          obtain ⟨⟨ty, ts3⟩, h3, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have e1 := expectIdent_sound "axiom name" ts0 ts1 name h1
          have e2 := expectTok_sound .colon "':'" ts1 ts2 h2
          have pty := parseTy_sound fuel ts2 ts3 ty h3
          simp only [eraseSpans, List.map_cons]
          rw [show ts0.map Tok.kind = eraseSpans ts0 from rfl, e1, e2]
          exact .axiomDecl pty
      | _ => simp [parseDecl] at h

def parseImports : Nat → List Tok → Except String (List String × List Tok)
  | 0, _ => .error "parser fuel exhausted in imports"
  | fuel + 1, { kind := .kwImport, .. } :: ts => do
      let (m, ts1) ← expectIdent "module name" ts
      let (ms, rest) ← parseImports fuel ts1
      .ok (m :: ms, rest)
  | _ + 1, ts => .ok ([], ts)

theorem parseImports_sound : ∀ (fuel : Nat) (ts rest : List Tok) (ms : List String),
    parseImports fuel ts = .ok (ms, rest) →
    ParseImports (eraseSpans ts) ms (eraseSpans rest)
  | 0, _, _, _, h => by simp [parseImports] at h
  | fuel + 1, ts, rest, ms, h => by
      cases ts with
      | nil => simp [parseImports] at h; obtain ⟨rfl, rfl⟩ := h; exact .nil
      | cons t ts0 =>
        rcases t with ⟨k, sp⟩
        cases k with
        | kwImport =>
            simp only [parseImports] at h
            obtain ⟨⟨m, ts1⟩, h1, h⟩ := except_bind_ok h
            obtain ⟨⟨ms', r'⟩, h2, h⟩ := except_bind_ok h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := expectIdent_sound "module name" ts0 ts1 m h1
            simp only [eraseSpans, List.map_cons]
            rw [show ts0.map Tok.kind = eraseSpans ts0 from rfl, e1]
            exact .cons (parseImports_sound fuel ts1 r' ms' h2)
        | _ => simp [parseImports] at h; obtain ⟨rfl, rfl⟩ := h; exact .nil

def parseDecls (exprFuel : Nat) : Nat → List Tok → Except String (List SDecl)
  | _, [] => .ok []
  | 0, t :: _ => .error s!"{t.span.line}:{t.span.col}: parser fuel exhausted in declarations"
  | fuel + 1, ts => do
      let (d, rest) ← parseDecl exprFuel ts
      let ds ← parseDecls exprFuel fuel rest
      .ok (d :: ds)

theorem parseDecls_sound (exprFuel : Nat) : ∀ (fuel : Nat) (ts : List Tok) (ds : List SDecl),
    parseDecls exprFuel fuel ts = .ok ds →
    ParseDecls (eraseSpans ts) ds []
  | _, [], ds, h => by simp [parseDecls] at h; subst h; exact .nil
  | 0, t :: _, _, h => by simp [parseDecls] at h
  | fuel + 1, t :: ts, ds, h => by
      simp only [parseDecls] at h
      obtain ⟨⟨d, r1⟩, h1, h⟩ := except_bind_ok h
      obtain ⟨ds', h2, h⟩ := except_bind_ok h
      simp only [Except.ok.injEq] at h
      subst h
      exact .cons (parseDecl_sound exprFuel (t :: ts) r1 d h1)
        (parseDecls_sound exprFuel fuel r1 ds' h2)

def parseModuleTokens (ts : List Tok) : Except String SModule :=
  let fuel := ts.length + 1
  match ts with
  | { kind := .kwModule, .. } :: rest => do
      let (name, rest1) ← expectIdent "module name" rest
      let (imps, rest2) ← parseImports fuel rest1
      let decls ← parseDecls fuel fuel rest2
      .ok { name := name, imports := imps, decls := decls }
  | t :: _ => .error s!"{t.span.line}:{t.span.col}: expected 'module <Name>'"
  | [] => .error "empty file: expected 'module <Name>'"

theorem parseModuleTokens_sound (ts : List Tok) (m : SModule)
    (h : parseModuleTokens ts = .ok m) :
    ParseModule (eraseSpans ts) m := by
  cases ts with
  | nil => simp [parseModuleTokens] at h
  | cons t ts0 =>
      rcases t with ⟨k, sp⟩
      cases k with
      | kwModule =>
          simp only [parseModuleTokens] at h
          obtain ⟨⟨name, r1⟩, h1, h⟩ := except_bind_ok h
          obtain ⟨⟨imps, r2⟩, h2, h⟩ := except_bind_ok h
          obtain ⟨decls, h3, h⟩ := except_bind_ok h
          simp only [Except.ok.injEq] at h
          subst h
          have e1 := expectIdent_sound "module name" ts0 r1 name h1
          simp only [eraseSpans, List.map_cons]
          rw [show ts0.map Tok.kind = eraseSpans ts0 from rfl, e1]
          exact .mk
            (parseImports_sound _ r1 r2 imps h2)
            (parseDecls_sound _ _ r2 decls h3)
      | _ => simp [parseModuleTokens] at h

def parseModule (src : String) : Except String SModule := do
  let ts ← lex src
  parseModuleTokens ts

/-- Source string `src` lexes to tokens whose erased stream parses as `m`. -/
def ParsesTo (src : String) (m : SModule) : Prop :=
  ∃ ts, lex src = .ok ts ∧ ParseModule (eraseSpans ts) m

theorem parseModule_sound (src : String) (m : SModule)
    (h : parseModule src = .ok m) : ParsesTo src m := by
  obtain ⟨ts, hl, hp⟩ := except_bind_ok h
  exact ⟨ts, hl, parseModuleTokens_sound ts m hp⟩

/-! ## 6. Multi-File Resolution, Elaboration, and `checkFiles_sound` -/

def indexOfName (name : String) : List String → Option Nat
  | [] => none
  | x :: xs => if x == name then some 0 else (indexOfName name xs).map (· + 1)

def resolveDim (dctx : List String) : SDim → Except String Dim
  | .zero => .ok .zero
  | .one => .ok .one
  | .var i =>
      match indexOfName i dctx with
      | some idx => .ok (.var idx)
      | none => .error s!"unbound dimension variable '{i}'"

def resolveGlobal (modName : String) (imports : List String)
    (globals : List String) (name : String) : Option String :=
  if globals.contains name then
    some name
  else if globals.contains s!"{modName}.{name}" then
    some s!"{modName}.{name}"
  else
    imports.findSome? fun imp =>
      let q := s!"{imp}.{name}"
      if globals.contains q then some q else none

mutual
  def resolveTy (modName : String) (imports globals dctx tctx : List String) :
      STy → Except String Ty
    | .bool => .ok .bool
    | .nat => .ok .nat
    | .pi x A B => do
        let A' ← resolveTy modName imports globals dctx tctx A
        let B' ← resolveTy modName imports globals dctx (x :: tctx) B
        .ok (.pi A' B')
    | .pathP i A a0 a1 => do
        let A' ← resolveTy modName imports globals (i :: dctx) tctx A
        let a0' ← resolveTm modName imports globals dctx tctx a0
        let a1' ← resolveTm modName imports globals dctx tctx a1
        .ok (.pathP A' a0' a1')

  def resolveTm (modName : String) (imports globals dctx tctx : List String) :
      STm → Except String Tm
    | .var x =>
        match indexOfName x tctx with
        | some idx => .ok (.var idx)
        | none =>
            match resolveGlobal modName imports globals x with
            | some q => .ok (.const q)
            | none => .error s!"unbound identifier '{x}' in module '{modName}'"
    | .tt => .ok .tt
    | .ff => .ok .ff
    | .zero => .ok .zero
    | .succ n => do
        let n' ← resolveTm modName imports globals dctx tctx n
        .ok (.succ n')
    | .lam x A body => do
        let A' ← resolveTy modName imports globals dctx tctx A
        let body' ← resolveTm modName imports globals dctx (x :: tctx) body
        .ok (.lam A' body')
    | .app f a => do
        let f' ← resolveTm modName imports globals dctx tctx f
        let a' ← resolveTm modName imports globals dctx tctx a
        .ok (.app f' a')
    | .plam i body => do
        let body' ← resolveTm modName imports globals (i :: dctx) tctx body
        .ok (.plam body')
    | .papp p r => do
        let p' ← resolveTm modName imports globals dctx tctx p
        let r' ← resolveDim dctx r
        .ok (.papp p' r')
end

def elabDecl (modName : String) (imports globals : List String) :
    SDecl → Except String (String × DeclKind)
  | .defDecl name ty body => do
      let ty' ← resolveTy modName imports globals [] [] ty
      let body' ← resolveTm modName imports globals [] [] body
      .ok (s!"{modName}.{name}", .defDecl ty' body')
  | .thmDecl name ty proof => do
      let ty' ← resolveTy modName imports globals [] [] ty
      let proof' ← resolveTm modName imports globals [] [] proof
      .ok (s!"{modName}.{name}", .thmDecl ty' proof')
  | .axiomDecl name ty => do
      let ty' ← resolveTy modName imports globals [] [] ty
      .ok (s!"{modName}.{name}", .axiomDecl ty')

def elabModuleDecls (modName : String) (imports : List String) :
    List String → List SDecl → Except String (List (String × DeclKind) × List String)
  | globals, [] => .ok ([], globals)
  | globals, d :: ds => do
      let (qname, kind) ← elabDecl modName imports globals d
      let (rest, globals') ← elabModuleDecls modName imports (qname :: globals) ds
      .ok ((qname, kind) :: rest, globals')

def checkImportsLoaded (loaded : List String) : List String → Except String Unit
  | [] => .ok ()
  | imp :: imps =>
      if loaded.contains imp then checkImportsLoaded loaded imps
      else .error s!"unknown or unloaded import '{imp}'"

structure CheckReport where
  checkedDecls : List String
  axioms : List (String × Ty)
  deriving DecidableEq, Repr

/-- Declarative multi-file elaboration relation: every surface declaration is
    elaborated in scope order and preserved verbatim in the core environment. -/
inductive ModuleDeclsElab (modName : String) (imports : List String) :
    List String → List SDecl → List (String × DeclKind) → List String → Prop where
  | nil : ModuleDeclsElab modName imports globals [] [] globals
  | cons :
      elabDecl modName imports globals d = .ok (qname, kind) →
      ModuleDeclsElab modName imports (qname :: globals) ds rest globals' →
      ModuleDeclsElab modName imports globals (d :: ds) ((qname, kind) :: rest) globals'

theorem elabModuleDecls_sound (modName : String) (imports : List String)
    (globals : List String) (ds : List SDecl)
    (out : List (String × DeclKind)) (globals' : List String)
    (h : elabModuleDecls modName imports globals ds = .ok (out, globals')) :
    ModuleDeclsElab modName imports globals ds out globals' := by
  induction ds generalizing globals out globals' with
  | nil =>
      simp [elabModuleDecls] at h; obtain ⟨rfl, rfl⟩ := h; exact .nil
  | cons d rest ih =>
      simp only [elabModuleDecls] at h
      obtain ⟨⟨qname, kind⟩, h1, h⟩ := except_bind_ok h
      obtain ⟨⟨outRest, g'⟩, h2, h⟩ := except_bind_ok h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .cons h1 (ih (qname :: globals) outRest g' h2)

inductive FilesElab : List (String × String) → List String → Env → List SModule → Env → Prop where
  | nil : FilesElab [] loaded env [] env
  | cons :
      ParsesTo src m →
      m.name = fileName →
      (∀ imp ∈ m.imports, imp ∈ loaded) →
      ModuleDeclsElab m.name m.imports (envNames env) m.decls coreDecls globals' →
      FilesElab rest (fileName :: loaded) (coreDecls.reverse ++ env) mods envFinal →
      FilesElab ((fileName, src) :: rest) loaded env (m :: mods) envFinal

theorem checkImportsLoaded_sound (loaded : List String) (imps : List String)
    (h : checkImportsLoaded loaded imps = .ok ()) :
    ∀ imp ∈ imps, imp ∈ loaded := by
  induction imps with
  | nil => intro imp hmem; cases hmem
  | cons x xs ih =>
      simp only [checkImportsLoaded] at h
      split at h
      · rename_i hmemx
        intro imp hmem
        cases hmem with
        | head => exact List.contains_iff_mem.mp hmemx
        | tail _ ht => exact ih h imp ht
      · simp at h

def checkFilesAux (loaded : List String) (env : Env) :
    List (String × String) → Except String Env
  | [] => .ok env
  | (fileName, src) :: rest => do
      let m ← parseModule src
      if m.name != fileName then
        .error s!"module header '{m.name}' does not match file '{fileName}'"
      else do
        checkImportsLoaded loaded m.imports
        let (coreDecls, _) ← elabModuleDecls m.name m.imports (envNames env) m.decls
        let env' ← checkDecls env coreDecls
        checkFilesAux (fileName :: loaded) env' rest

theorem checkFilesAux_sound (loaded : List String) (env envFinal : Env)
    (files : List (String × String))
    (henv : EnvValid env) (h : checkFilesAux loaded env files = .ok envFinal) :
    ∃ mods, FilesElab files loaded env mods envFinal ∧ EnvValid envFinal := by
  induction files generalizing loaded env with
  | nil =>
      simp only [checkFilesAux, Except.ok.injEq] at h
      subst h
      exact ⟨[], .nil, henv⟩
  | cons f rest ih =>
      rcases f with ⟨fileName, src⟩
      simp only [checkFilesAux] at h
      obtain ⟨m, hp, h⟩ := except_bind_ok h
      cases hname : (m.name != fileName) with
      | true => simp [hname] at h
      | false =>
          simp only [hname, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨u, himp, h⟩ := except_bind_ok h
          cases u
          obtain ⟨⟨coreDecls, globals'⟩, hel, h⟩ := except_bind_ok h
          obtain ⟨env', hchk, hrest⟩ := except_bind_ok h
          obtain ⟨rfl, henv'⟩ := checkDecls_sound env env' coreDecls henv hchk
          obtain ⟨mods, hElabRest, hValFinal⟩ :=
            ih (fileName :: loaded) (coreDecls.reverse ++ env) henv' hrest
          have hNameEq : m.name = fileName := by
            simp only [bne_eq_false_iff_eq] at hname; exact hname
          exact ⟨m :: mods,
            .cons (parseModule_sound src m hp) hNameEq
              (checkImportsLoaded_sound loaded m.imports himp)
              (elabModuleDecls_sound m.name m.imports (envNames env) m.decls coreDecls globals' hel)
              hElabRest,
            hValFinal⟩

def checkFiles (files : List (String × String)) : Except String CheckReport := do
  let env ← checkFilesAux [] [] files
  .ok { checkedDecls := (envNames env).reverse, axioms := AxiomsOf env }

/-- **Main PoC 3 Theorem:**
    If `checkFiles files = .ok report`, then every file parses under the
    independent grammar, every import is resolved in order, every surface
    declaration (including the final one) elaborates verbatim into a valid core
    environment `env` with `EnvValid env`, and `report.axioms` equals `AxiomsOf env`. -/
theorem checkFiles_sound (files : List (String × String)) (report : CheckReport)
    (h : checkFiles files = .ok report) :
    ∃ mods env,
      FilesElab files [] [] mods env ∧
      EnvValid env ∧
      report.checkedDecls = (envNames env).reverse ∧
      report.axioms = AxiomsOf env := by
  obtain ⟨env, haux, h⟩ := except_bind_ok h
  simp only [Except.ok.injEq] at h
  subst h
  obtain ⟨mods, hElab, hVal⟩ := checkFilesAux_sound [] [] env files .nil haux
  exact ⟨mods, env, hElab, hVal, rfl, rfl⟩

/-! ## 7. Concrete Positive & Negative Verification Tests -/

def preludeSrc : String :=
"-- Prelude module
module Prelude

def idBool : (x : Bool) -> Bool := fun (x : Bool) => x
def idNat : (n : Nat) -> Nat := fun (n : Nat) => n
theorem idTrue : PathP (i => Bool) (idBool true) true := <i> true
"

def mainSrc : String :=
"-- Main module importing Prelude
module Main
import Prelude

axiom secret : Bool
theorem idSecret : PathP (i => Bool) (idBool secret) secret := <i> secret
theorem twoPath : PathP (i => Nat) (idNat (succ (succ zero))) (succ (succ zero)) := <i> succ (succ zero)
"

private def exceptEq [BEq ε] [BEq α] : Except ε α → Except ε α → Bool
  | .ok a, .ok b => a == b
  | .error e1, .error e2 => e1 == e2
  | _, _ => false

/- Positive 2-file test: passes and accurately records `Main.secret` in the axiom ledger.
   Evaluated via `#guard` because kernel `rfl` over 350-byte UTF-8 `String`s exceeds
   default `whnf` heartbeats (see PoC 3 report). -/
#guard
  exceptEq (checkFiles [("Prelude", preludeSrc), ("Main", mainSrc)])
    (.ok {
      checkedDecls := ["Prelude.idBool", "Prelude.idNat", "Prelude.idTrue",
                       "Main.secret", "Main.idSecret", "Main.twoPath"],
      axioms := [("Main.secret", .bool)]
    })

/-- Compact 2-file positive test verified purely inside the Lean kernel (`rfl`). -/
def miniA : String := "module A\ndef id : (x : Bool) -> Bool := fun (x : Bool) => x\n"
def miniB : String := "module B\nimport A\naxiom s : Bool\ntheorem p : Bool := id s\n"

set_option maxRecDepth 4096 in
theorem test_two_file_mini_ok :
    checkFiles [("A", miniA), ("B", miniB)] =
      .ok {
        checkedDecls := ["A.id", "B.s", "B.p"],
        axioms := [("B.s", .bool)]
      } := rfl

/-- Negative 1: syntax error with exact line:col span. -/
def badSyntaxSrc : String :=
"module Bad
def x : Bool := ?
"

theorem test_neg_syntax_span :
    checkFiles [("Bad", badSyntaxSrc)] = .error "2:17: unexpected character '?'" := rfl

/-- Negative 2: unbound identifier. -/
def badUnboundSrc : String :=
"module Bad
def x : Bool := nope
"

theorem test_neg_unbound :
    checkFiles [("Bad", badUnboundSrc)] = .error "unbound identifier 'nope' in module 'Bad'" := rfl

/-- Negative 3: false PathP endpoint (`true` vs `false`). -/
def badPathBoundarySrc : String :=
"module Bad
theorem oops : PathP (i => Bool) true false := <i> true
"

theorem test_neg_false_path :
    checkFiles [("Bad", badPathBoundarySrc)] = .error "type mismatch in theorem 'Bad.oops'" := rfl

/-- Negative 4: ill-typed LAST declaration (regression guard against skipping final decl). -/
def badLastDeclSrc : String :=
"module BadLast
def ok1 : Bool := true
def ok2 : Nat := succ zero
theorem badFinal : Nat := true
"

set_option maxRecDepth 4096 in
theorem test_neg_last_decl :
    checkFiles [("BadLast", badLastDeclSrc)] = .error "type mismatch in theorem 'BadLast.badFinal'" := rfl

/-- Negative 5: statement tampering (keeping proof `<i> true` while mutating claimed statement
    from `PathP (i => Bool) (idBool true) true` to `PathP (i => Bool) (idBool true) false`). -/
def tamperedMainSrc : String :=
"module Tampered
import Prelude

theorem idTrueTampered : PathP (i => Bool) (idBool true) false := <i> true
"

#guard
  exceptEq (checkFiles [("Prelude", preludeSrc), ("Tampered", tamperedMainSrc)])
    (.error "type mismatch in theorem 'Tampered.idTrueTampered'")

#print axioms lex
#print axioms parseModuleTokens_sound
#print axioms parseModule_sound
#print axioms check_sound
#print axioms checkFiles_sound
#print axioms test_two_file_mini_ok

end Feijoa.Experiments.FileCheck
