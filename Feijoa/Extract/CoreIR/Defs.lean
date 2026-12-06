import Feijoa.Extract.Runtime

namespace Feijoa.Extract

/-! ## 4. Typed `CoreIR` Expressions & Total Structural Evaluator -/

/-- Well-typed de Bruijn index into a `CoreIR` context `List IRTy`. -/
inductive IRMem : List IRTy → IRTy → Type where
  | here {Γ : List IRTy} {A : IRTy} : IRMem (A :: Γ) A
  | there {Γ : List IRTy} {A B : IRTy} : IRMem Γ A → IRMem (B :: Γ) A
  deriving DecidableEq, Repr

/-- Runtime environment for a `CoreIR` context. -/
@[reducible] def EnvIR : List IRTy → Type
  | [] => Unit
  | A :: Γ => A.denote × EnvIR Γ

def EnvIR.get {Γ : List IRTy} {A : IRTy} : IRMem Γ A → EnvIR Γ → A.denote
  | .here, (a, _) => a
  | .there m, (_, ρ) => EnvIR.get m ρ

/-- Intrinsically typed `CoreIR` expressions for Fragments `F1`–`F4`. -/
inductive IRExpr : List IRTy → IRTy → Type where
  | var {Γ : List IRTy} {A : IRTy} : IRMem Γ A → IRExpr Γ A
  | unitLit {Γ : List IRTy} : IRExpr Γ .unit
  | bLit {Γ : List IRTy} : Bool → IRExpr Γ .bool
  | nLit {Γ : List IRTy} : Nat → IRExpr Γ .nat
  | succ {Γ : List IRTy} : IRExpr Γ .nat → IRExpr Γ .nat
  | ite {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ .bool → IRExpr Γ A → IRExpr Γ A → IRExpr Γ A
  | natCase {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr (.nat :: Γ) A → IRExpr Γ .nat → IRExpr Γ A
  | natFold {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr (A :: .nat :: Γ) A → IRExpr Γ .nat → IRExpr Γ A
  | pair {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ A → IRExpr Γ B → IRExpr Γ (.pair A B)
  | fst {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ (.pair A B) → IRExpr Γ A
  | snd {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ (.pair A B) → IRExpr Γ B
  | inl {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ A → IRExpr Γ (.sum A B)
  | inr {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ B → IRExpr Γ (.sum A B)
  | sumCase {Γ : List IRTy} {A B C : IRTy} :
      IRExpr (A :: Γ) C → IRExpr (B :: Γ) C → IRExpr Γ (.sum A B) → IRExpr Γ C
  | nil {Γ : List IRTy} {A : IRTy} : IRExpr Γ (.list A)
  | cons {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr Γ (.list A) → IRExpr Γ (.list A)
  | listCase {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ B → IRExpr (.list A :: A :: Γ) B → IRExpr Γ (.list A) → IRExpr Γ B
  | listFold {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ B → IRExpr (B :: .list A :: A :: Γ) B → IRExpr Γ (.list A) → IRExpr Γ B
  | lam {Γ : List IRTy} {A B : IRTy} :
      IRExpr (A :: Γ) B → IRExpr Γ (.arr A B)
  | app {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ (.arr A B) → IRExpr Γ A → IRExpr Γ B
  | letIn {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ A → IRExpr (A :: Γ) B → IRExpr Γ B
  deriving DecidableEq, Repr

/-- Total structural evaluator for `CoreIR` expressions. -/
def IRExpr.eval {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → EnvIR Γ → A.denote
  | .var m, ρ => EnvIR.get m ρ
  | .unitLit, _ => ()
  | .bLit b, _ => b
  | .nLit n, _ => n
  | .succ e, ρ => Nat.succ (e.eval ρ)
  | .ite c t e, ρ => if c.eval ρ then t.eval ρ else e.eval ρ
  | .natCase z s n, ρ => Nat.casesOn (n.eval ρ) (z.eval ρ) (fun k => s.eval (k, ρ))
  | .natFold z s n, ρ => natFoldHost (z.eval ρ) (fun k ih => s.eval (ih, k, ρ)) (n.eval ρ)
  | .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .inl a, ρ => .inl (a.eval ρ)
  | .inr b, ρ => .inr (b.eval ρ)
  | .sumCase u v s, ρ =>
      Sum.casesOn (s.eval ρ) (fun a => u.eval (a, ρ)) (fun b => v.eval (b, ρ))
  | .nil, _ => []
  | .cons h t, ρ => h.eval ρ :: t.eval ρ
  | .listCase z c xs, ρ => List.casesOn (xs.eval ρ) (z.eval ρ) (fun h t => c.eval (t, h, ρ))
  | .listFold z c xs, ρ => listFoldHost (z.eval ρ) (fun h t ih => c.eval (ih, t, h, ρ)) (xs.eval ρ)
  | .lam body, ρ => fun x => body.eval (x, ρ)
  | .app f u, ρ => f.eval ρ (u.eval ρ)
  | .letIn e body, ρ => body.eval (e.eval ρ, ρ)

/-! ## 5. Context Weakening / Renaming for `CoreIR` -/

/-- Well-typed renaming between `CoreIR` contexts (`Γ → Δ`). -/
abbrev IRRen (Δ Γ : List IRTy) := ∀ {A : IRTy}, IRMem Γ A → IRMem Δ A

def IRRen.lift {Δ Γ : List IRTy} {B : IRTy} (r : IRRen Δ Γ) : IRRen (B :: Δ) (B :: Γ)
  | _, .here => .here
  | _, .there m => .there (r m)

def IRExpr.rename {Δ Γ : List IRTy} {A : IRTy} (r : IRRen Δ Γ) : IRExpr Γ A → IRExpr Δ A
  | .var m => .var (r m)
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ (e.rename r)
  | .ite c t e => .ite (c.rename r) (t.rename r) (e.rename r)
  | .natCase z s n => .natCase (z.rename r) (s.rename r.lift) (n.rename r)
  | .natFold z s n => .natFold (z.rename r) (s.rename (IRRen.lift (IRRen.lift r))) (n.rename r)
  | .pair a b => .pair (a.rename r) (b.rename r)
  | .fst p => .fst (p.rename r)
  | .snd p => .snd (p.rename r)
  | .inl a => .inl (a.rename r)
  | .inr b => .inr (b.rename r)
  | .sumCase u v s => .sumCase (u.rename r.lift) (v.rename r.lift) (s.rename r)
  | .nil => .nil
  | .cons h t => .cons (h.rename r) (t.rename r)
  | .listCase z c xs =>
      .listCase (z.rename r) (c.rename (IRRen.lift (IRRen.lift r))) (xs.rename r)
  | .listFold z c xs =>
      .listFold (z.rename r) (c.rename (IRRen.lift (IRRen.lift (IRRen.lift r)))) (xs.rename r)
  | .lam body => .lam (body.rename r.lift)
  | .app f u => .app (f.rename r) (u.rename r)
  | .letIn e body => .letIn (e.rename r) (body.rename r.lift)

/-- Weaken an `IRExpr` by prepending one unused binder `B`. -/
def IRExpr.weaken1 {Γ : List IRTy} {A B : IRTy} (e : IRExpr Γ A) : IRExpr (B :: Γ) A :=
  e.rename (fun m => .there m)

/-- Empty-context renaming `[] → Γ`. -/
def IRRen.ofNil {Γ : List IRTy} : IRRen Γ [] :=
  fun {_} m => by cases m

/-- Weaken a closed `IRExpr [] A` into any context `Γ`. -/
def IRExpr.weakenClosed {Γ : List IRTy} {A : IRTy} (e : IRExpr [] A) : IRExpr Γ A :=
  e.rename IRRen.ofNil

/-! ## 6. Verified `O(1)` Non-Recursive Case-Split Specialization (`optCase`) -/

/-- Partial well-typed renaming between `CoreIR` contexts (`Γ ⇀ Δ`). -/
abbrev IRPRen (Δ Γ : List IRTy) := ∀ {A : IRTy}, IRMem Γ A → Option (IRMem Δ A)

def IRPRen.lift {Δ Γ : List IRTy} {B : IRTy} (r : IRPRen Δ Γ) : IRPRen (B :: Δ) (B :: Γ)
  | _, .here => some .here
  | _, .there m => (r m).map .there

/-- Partial renaming dropping binder `0` (`X :: Γ ⇀ Γ`), failing iff binder `0` is referenced. -/
def IRPRen.drop0 {Γ : List IRTy} {X : IRTy} : IRPRen Γ (X :: Γ)
  | _, .here => none
  | _, .there m => some m

def optMap {α β : Type} (f : α → β) : Option α → Option β
  | none => none
  | some a => some (f a)

def optBind {α β : Type} (o : Option α) (f : α → Option β) : Option β :=
  match o with
  | none => none
  | some a => f a

/-- Structurally recursive partial renaming on `IRExpr` (no `WellFounded.fix`; reduces by `rfl`). -/
def IRExpr.prename {Δ Γ : List IRTy} {A : IRTy} (r : IRPRen Δ Γ) : IRExpr Γ A → Option (IRExpr Δ A)
  | .var m => optMap .var (r m)
  | .unitLit => some .unitLit
  | .bLit b => some (.bLit b)
  | .nLit n => some (.nLit n)
  | .succ e => optMap .succ (e.prename r)
  | .ite c t e =>
      optBind (c.prename r) fun c' =>
      optBind (t.prename r) fun t' =>
      optMap (IRExpr.ite c' t') (e.prename r)
  | .natCase z s n =>
      optBind (z.prename r) fun z' =>
      optBind (s.prename r.lift) fun s' =>
      optMap (IRExpr.natCase z' s') (n.prename r)
  | .natFold z s n =>
      optBind (z.prename r) fun z' =>
      optBind (s.prename (IRPRen.lift (IRPRen.lift r))) fun s' =>
      optMap (IRExpr.natFold z' s') (n.prename r)
  | .pair a b =>
      optBind (a.prename r) fun a' =>
      optMap (IRExpr.pair a') (b.prename r)
  | .fst p => optMap .fst (p.prename r)
  | .snd p => optMap .snd (p.prename r)
  | .inl a => optMap .inl (a.prename r)
  | .inr b => optMap .inr (b.prename r)
  | .sumCase u v s =>
      optBind (u.prename r.lift) fun u' =>
      optBind (v.prename r.lift) fun v' =>
      optMap (IRExpr.sumCase u' v') (s.prename r)
  | .nil => some .nil
  | .cons h t =>
      optBind (h.prename r) fun h' =>
      optMap (IRExpr.cons h') (t.prename r)
  | .listCase z c xs =>
      optBind (z.prename r) fun z' =>
      optBind (c.prename (IRPRen.lift (IRPRen.lift r))) fun c' =>
      optMap (IRExpr.listCase z' c') (xs.prename r)
  | .listFold z c xs =>
      optBind (z.prename r) fun z' =>
      optBind (c.prename (IRPRen.lift (IRPRen.lift (IRPRen.lift r)))) fun c' =>
      optMap (IRExpr.listFold z' c') (xs.prename r)
  | .lam body => optMap .lam (body.prename r.lift)
  | .app f u =>
      optBind (f.prename r) fun f' =>
      optMap (IRExpr.app f') (u.prename r)
  | .letIn e body =>
      optBind (e.prename r) fun e' =>
      optMap (IRExpr.letIn e') (body.prename r.lift)

/-- Specialize any `natFold` or `listFold` whose step branch never uses its inductive
    accumulator `ih` into an `O(1)` `natCase` or `listCase` (eliminating exponential blowup
    in simultaneous-recursion functions such as `eqNatBool` and `eqListNatBool`). -/
def IRExpr.optCase {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr Γ A
  | .var m => .var m
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ e.optCase
  | .ite c t e => .ite c.optCase t.optCase e.optCase
  | .natCase z s n => .natCase z.optCase s.optCase n.optCase
  | .natFold z s n =>
      let z' := z.optCase
      let s' := s.optCase
      let n' := n.optCase
      match s'.prename IRPRen.drop0 with
      | some s'' => .natCase z' s'' n'
      | none => .natFold z' s' n'
  | .pair a b => .pair a.optCase b.optCase
  | .fst p => .fst p.optCase
  | .snd p => .snd p.optCase
  | .inl a => .inl a.optCase
  | .inr b => .inr b.optCase
  | .sumCase u v s => .sumCase u.optCase v.optCase s.optCase
  | .nil => .nil
  | .cons h t => .cons h.optCase t.optCase
  | .listCase z c xs => .listCase z.optCase c.optCase xs.optCase
  | .listFold z c xs =>
      let z' := z.optCase
      let c' := c.optCase
      let xs' := xs.optCase
      match c'.prename IRPRen.drop0 with
      | some c'' => .listCase z' c'' xs'
      | none => .listFold z' c' xs'
  | .lam body => .lam body.optCase
  | .app f u => .app f.optCase u.optCase
  | .letIn e body => .letIn e.optCase body.optCase


end Feijoa.Extract
