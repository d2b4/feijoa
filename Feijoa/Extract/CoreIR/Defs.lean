import Feijoa.Extract.Runtime

namespace Feijoa.Extract

/-! ## 4. Typed `CoreIR` Expressions & Total Structural Evaluator -/

/-- Well-typed de Bruijn index into a `CoreIR` context `List IRTy`. -/
inductive IRMem : List IRTy → IRTy → Type where
  | here {Γ : List IRTy} {A : IRTy} : IRMem (A :: Γ) A
  | there {Γ : List IRTy} {A B : IRTy} : IRMem Γ A → IRMem (B :: Γ) A
  deriving DecidableEq, Repr

/-- Numeric de Bruijn index of a typed `IRMem Γ A` witness. -/
def IRMem.idx : {Γ : List IRTy} → {A : IRTy} → IRMem Γ A → Nat
  | _ :: _, _, .here => 0
  | _ :: _, _, .there m => m.idx + 1

/-- Runtime environment for a `CoreIR` context. -/
@[reducible] def EnvIR : List IRTy → Type
  | [] => Unit
  | A :: Γ => A.denote × EnvIR Γ

def EnvIR.get {Γ : List IRTy} {A : IRTy} : IRMem Γ A → EnvIR Γ → A.denote
  | .here, (a, _) => a
  | .there m, (_, ρ) => EnvIR.get m ρ

/-- The operations that compiled Lean runs on big integers in binary, instead of counting. -/
inductive NatOp where
  | add | sub | mul | div | mod | pow
  deriving DecidableEq, Repr

/-- What each operation computes. `sub` stops at zero, and `pow` has the base first. -/
def NatOp.eval : NatOp → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .div => Nat.div
  | .mod => Nat.mod
  | .pow => natPowHost

/-- The type of a step of a fold that can stop (`FoldStep`). -/
abbrev IRTy.step (A : IRTy) : IRTy := .sum A (.sum .unit (.arr A A))

/-- Intrinsically typed `CoreIR` expressions for Fragments `F1`–`F4`. -/
inductive IRExpr : List IRTy → IRTy → Type where
  | var {Γ : List IRTy} {A : IRTy} : IRMem Γ A → IRExpr Γ A
  | unitLit {Γ : List IRTy} : IRExpr Γ .unit
  | bLit {Γ : List IRTy} : Bool → IRExpr Γ .bool
  | nLit {Γ : List IRTy} : Nat → IRExpr Γ .nat
  | succ {Γ : List IRTy} : IRExpr Γ .nat → IRExpr Γ .nat
  | natOp {Γ : List IRTy} : NatOp → IRExpr Γ .nat → IRExpr Γ .nat → IRExpr Γ .nat
  | ite {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ .bool → IRExpr Γ A → IRExpr Γ A → IRExpr Γ A
  | natCase {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr (.nat :: Γ) A → IRExpr Γ .nat → IRExpr Γ A
  | natFold {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr (A :: .nat :: Γ) A → IRExpr Γ .nat → IRExpr Γ A
  /-- A `natFold` to functions whose step is a `lam`. The body has the argument, the recursive result and
      the counter. -/
  | natFoldFun {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ (.arr A B) → IRExpr (A :: .arr A B :: .nat :: Γ) B → IRExpr Γ .nat → IRExpr Γ (.arr A B)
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
  /-- A `listFold` to functions whose step is a `lam`. The body has the argument, the recursive result,
      the tail and the head. -/
  | listFoldFun {Γ : List IRTy} {A B C : IRTy} :
      IRExpr Γ (.arr B C) → IRExpr (B :: .arr B C :: .list A :: A :: Γ) C → IRExpr Γ (.list A) →
        IRExpr Γ (.arr B C)
  /-- A `natFold` whose step has its result, or takes over the recursive one, or computes something from it. -/
  | natFoldStop {Γ : List IRTy} {A : IRTy} :
      IRExpr Γ A → IRExpr (.nat :: Γ) A.step → IRExpr Γ .nat → IRExpr Γ A
  /-- A `listFold` with such a step. -/
  | listFoldStop {Γ : List IRTy} {A B : IRTy} :
      IRExpr Γ B → IRExpr (.list A :: A :: Γ) B.step → IRExpr Γ (.list A) → IRExpr Γ B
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
  | .natOp o a b, ρ => o.eval (a.eval ρ) (b.eval ρ)
  | .ite c t e, ρ => if c.eval ρ then t.eval ρ else e.eval ρ
  | .natCase z s n, ρ => Nat.casesOn (n.eval ρ) (z.eval ρ) (fun k => s.eval (k, ρ))
  | .natFold z s n, ρ => natFoldHost (z.eval ρ) (fun k ih => s.eval (ih, k, ρ)) (n.eval ρ)
  | .natFoldFun z s n, ρ =>
      natFoldFunHost (z.eval ρ) (fun k ih a => s.eval (a, ih, k, ρ)) (n.eval ρ)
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
  | .listFoldFun z c xs, ρ =>
      listFoldFunHost (z.eval ρ) (fun h t ih b => c.eval (b, ih, t, h, ρ)) (xs.eval ρ)
  | .natFoldStop z s n, ρ => natFoldStopHost (fun _ => z.eval ρ) (fun k => s.eval (k, ρ)) (n.eval ρ)
  | .listFoldStop z c xs, ρ =>
      listFoldStopHost (fun _ => z.eval ρ) (fun h t => c.eval (t, h, ρ)) (xs.eval ρ)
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
  | .natOp o a b => .natOp o (a.rename r) (b.rename r)
  | .ite c t e => .ite (c.rename r) (t.rename r) (e.rename r)
  | .natCase z s n => .natCase (z.rename r) (s.rename r.lift) (n.rename r)
  | .natFold z s n => .natFold (z.rename r) (s.rename (IRRen.lift (IRRen.lift r))) (n.rename r)
  | .natFoldFun z s n =>
      .natFoldFun (z.rename r) (s.rename (IRRen.lift (IRRen.lift (IRRen.lift r)))) (n.rename r)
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
  | .listFoldFun z c xs =>
      .listFoldFun (z.rename r) (c.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift r)))))
        (xs.rename r)
  | .natFoldStop z s n => .natFoldStop (z.rename r) (s.rename r.lift) (n.rename r)
  | .listFoldStop z c xs =>
      .listFoldStop (z.rename r) (c.rename (IRRen.lift (IRRen.lift r))) (xs.rename r)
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
  | .natOp o a b =>
      optBind (a.prename r) fun a' =>
      optMap (IRExpr.natOp o a') (b.prename r)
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
  | .natFoldFun z s n =>
      optBind (z.prename r) fun z' =>
      optBind (s.prename (IRPRen.lift (IRPRen.lift (IRPRen.lift r)))) fun s' =>
      optMap (IRExpr.natFoldFun z' s') (n.prename r)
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
  | .listFoldFun z c xs =>
      optBind (z.prename r) fun z' =>
      optBind (c.prename (IRPRen.lift (IRPRen.lift (IRPRen.lift (IRPRen.lift r))))) fun c' =>
      optMap (IRExpr.listFoldFun z' c') (xs.prename r)
  | .natFoldStop z s n =>
      optBind (z.prename r) fun z' =>
      optBind (s.prename r.lift) fun s' =>
      optMap (IRExpr.natFoldStop z' s') (n.prename r)
  | .listFoldStop z c xs =>
      optBind (z.prename r) fun z' =>
      optBind (c.prename (IRPRen.lift (IRPRen.lift r))) fun c' =>
      optMap (IRExpr.listFoldStop z' c') (xs.prename r)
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
  | .natOp o a b => .natOp o a.optCase b.optCase
  | .ite c t e => .ite c.optCase t.optCase e.optCase
  | .natCase z s n => .natCase z.optCase s.optCase n.optCase
  | .natFold z s n =>
      let z' := z.optCase
      let s' := s.optCase
      let n' := n.optCase
      match s'.prename IRPRen.drop0 with
      | some s'' => .natCase z' s'' n'
      | none => .natFold z' s' n'
  | .natFoldFun z s n => .natFoldFun z.optCase s.optCase n.optCase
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
  | .listFoldFun z c xs => .listFoldFun z.optCase c.optCase xs.optCase
  | .natFoldStop z s n => .natFoldStop z.optCase s.optCase n.optCase
  | .listFoldStop z c xs => .listFoldStop z.optCase c.optCase xs.optCase
  | .lam body => .lam body.optCase
  | .app f u => .app f.optCase u.optCase
  | .letIn e body => .letIn e.optCase body.optCase

/-! ## 7. Verified Specialization of Folds over `Nat` (`optNat`)

Feijoa's `Nat` has only `zero` and `succ`, so a library adds, multiplies and compares numbers by
counting, and a function of two numbers often recurses on the first with a function of the second as its
value. `optNat` makes two changes that `optCase` does not:

- Shapes of counting become a few operations on Lean's `Nat`, which is binary at run time
  (`foldNat`, `descend?`, `descendSucc?`).
- Any other fold to functions whose step is a `lam` runs from `n` down (`natFoldFunHost`).

It looks at the shape of a recursion and not at names, so it works for any definition of these shapes. -/

/-- Partial renaming that drops binders `0` and `1`, failing iff one of them is used. -/
def IRPRen.drop01 {Γ : List IRTy} {X Y : IRTy} : IRPRen Γ (X :: Y :: Γ)
  | _, .here => none
  | _, .there .here => none
  | _, .there (.there m) => some m

/-- `n * a + z`, without the sum when `z` is the literal `0`. -/
def IRExpr.mulAdd {Γ : List IRTy} (n a z : IRExpr Γ .nat) : IRExpr Γ .nat :=
  match z with
  | .nLit 0 => .natOp .mul n a
  | z => .natOp .add (.natOp .mul n a) z

/-- `a ^ n * z`, without the product when `z` is the literal `1`. A `z` that is `0` gives `0`, and the power
    is not computed then: it can be too large for the memory. -/
def IRExpr.powMul {Γ : List IRTy} (n a z : IRExpr Γ .nat) : IRExpr Γ .nat :=
  match z with
  | .nLit 0 => .nLit 0
  | .nLit 1 => .natOp .pow a n
  | .nLit k => .natOp .mul (.natOp .pow a n) (.nLit k)
  | z => .natCase (.nLit 0) (.natOp .mul (.natOp .pow a.weaken1 n.weaken1) (.succ (.var .here))) z

/-- Whether computing `e` takes a few steps, and no number much longer than those it starts from. -/
def IRExpr.cheap {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Bool
  | .var _ | .nLit _ => true
  | .succ e | .fst e | .snd e => e.cheap
  | .natOp .add a b | .natOp .sub a b => a.cheap && b.cheap
  | _ => false

/-- `op n a z`, for an `op` that is `z` when `n` is `0`. An `a` that takes work is computed only when `n` is
    not `0`, as in the fold that this replaces. -/
def IRExpr.repeated (op : ∀ {Γ : List IRTy}, IRExpr Γ .nat → IRExpr Γ .nat → IRExpr Γ .nat → IRExpr Γ .nat)
    {Γ : List IRTy} (n a z : IRExpr Γ .nat) : IRExpr Γ .nat :=
  if a.cheap then op n a z
  else
    match z with
    | .nLit k => .natCase (.nLit k) (op (.succ (.var .here)) a.weaken1 (.nLit k)) n
    | z => .letIn z (.natCase (.var .here)
        (op (.succ (.var .here)) a.weaken1.weaken1 (.var (.there .here))) n.weaken1)

/-- A fold to `Nat`, when it adds or multiplies.
    - The step `succ ih` counts up from `z`, so the fold is `n + z`.
    - The step `a + ih` or `ih + a`, for an `a` that uses neither `ih` nor the counter, adds `a` each
      time, so the fold is `n * a + z`.
    - The step `a * ih` or `ih * a`, for such an `a`, makes it `a ^ n * z`. -/
def IRExpr.foldNat {Γ : List IRTy} (z : IRExpr Γ .nat) (s : IRExpr (.nat :: .nat :: Γ) .nat)
    (n : IRExpr Γ .nat) : IRExpr Γ .nat :=
  match s with
  | .succ (.var .here) => .natOp .add n z
  | .natOp .add a (.var .here) =>
      match a.prename IRPRen.drop01 with
      | some a' => repeated mulAdd n a' z
      | none => .natFold z s n
  | .natOp .add (.var .here) a =>
      match a.prename IRPRen.drop01 with
      | some a' => repeated mulAdd n a' z
      | none => .natFold z s n
  | .natOp .mul a (.var .here) =>
      match a.prename IRPRen.drop01 with
      | some a' => repeated powMul n a' z
      | none => .natFold z s n
  | .natOp .mul (.var .here) a =>
      match a.prename IRPRen.drop01 with
      | some a' => repeated powMul n a' z
      | none => .natFold z s n
  | s => .natFold z s n

/-- The body of a `lam`. -/
def IRExpr.lamBody? {Γ : List IRTy} {A B : IRTy} : IRExpr Γ (.arr A B) → Option (IRExpr (A :: Γ) B)
  | .lam body => some body
  | _ => none

/-- The two branches and the scrutinee of a `natCase`. -/
def IRExpr.natCaseParts? {Γ : List IRTy} {A : IRTy} :
    IRExpr Γ A → Option (IRExpr Γ A × IRExpr (.nat :: Γ) A × IRExpr Γ .nat)
  | .natCase z s n => some (z, s, n)
  | _ => none

/-- A fold to `Nat → B`, when it counts its scrutinee `n` and its argument `b` down together, one from
    each at every step: `fun b => match b with | zero => u k | succ b' => ih b'`. The fold is `z` at
    `b - n` when `n ≤ b`, and `u` at `n - b - 1` otherwise. `s` is the body of the step. -/
def IRExpr.descend? {Γ : List IRTy} {B : IRTy} (z : IRExpr Γ (.arr .nat B))
    (s : IRExpr (.nat :: .arr .nat B :: .nat :: Γ) B) (n : IRExpr Γ .nat) :
    Option (IRExpr Γ (.arr .nat B)) :=
  match s.natCaseParts? with
  | none => none
  | some (u, t, m) =>
      if t = .app (.var (.there (.there .here))) (.var .here) ∧ m = .var .here then
        match u.prename IRPRen.drop01 with
        | none => none
        | some u' =>
            some (.letIn n (.letIn z.weaken1 (.lam (.natCase
              (.app (.var (.there .here)) (.natOp .sub (.var .here) (.var (.there (.there .here)))))
              (u'.rename (IRRen.lift (fun m => .there (.there (.there m)))))
              (.natOp .sub (.var (.there (.there .here))) (.var .here))))))
      else none

/-- `descend?` for a step that also adds one each time it counts down, as a minimum does:
    `fun b => match b with | zero => u k | succ b' => succ (ih b')`. The fold is `n + z (b - n)` when
    `n ≤ b`, and `b + u (n - b - 1)` otherwise. -/
def IRExpr.descendSucc? {Γ : List IRTy} (z : IRExpr Γ (.arr .nat .nat))
    (s : IRExpr (.nat :: .arr .nat .nat :: .nat :: Γ) .nat) (n : IRExpr Γ .nat) :
    Option (IRExpr Γ (.arr .nat .nat)) :=
  match s.natCaseParts? with
  | none => none
  | some (u, t, m) =>
      if t = .succ (.app (.var (.there (.there .here))) (.var .here)) ∧ m = .var .here then
        match u.prename IRPRen.drop01 with
        | none => none
        | some u' =>
            some (.letIn n (.letIn z.weaken1 (.lam (.natCase
              (.natOp .add (.var (.there (.there .here)))
                (.app (.var (.there .here)) (.natOp .sub (.var .here) (.var (.there (.there .here))))))
              (.natOp .add (.var (.there .here))
                (u'.rename (IRRen.lift (fun m => .there (.there (.there m))))))
              (.natOp .sub (.var (.there (.there .here))) (.var .here))))))
      else none

/-- The step of Rocq's `divmod`, which `nat_div` and `nat_mod` in `lib/` run, after its first `lam`:

    `fun y q u => match u with | zero => ih y (succ q) y | succ u' => ih y q u'`.

    It counts `u` down, and each time `u` runs out it adds one to `q` and starts again from `y`. -/
def IRExpr.divModStep {Γ : List IRTy} {B : IRTy} :
    IRExpr (.nat :: .arr .nat (.arr .nat (.arr .nat B)) :: .nat :: Γ) (.arr .nat (.arr .nat B)) :=
  .lam (.lam (.natCase
    (.app (.app (.app (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
      (.succ (.var (.there .here)))) (.var (.there (.there .here))))
    (.app (.app (.app (.var (.there (.there (.there (.there .here)))))
      (.var (.there (.there (.there .here))))) (.var (.there (.there .here)))) (.var .here))
    (.var .here)))

/-- What `n` steps of `divModStep` come to: `z y (q + (n + y - u) / succ y) u'`, where `u'` is `u - n`
    when `n ≤ u`, and `y - (n - u - 1) % succ y` otherwise. -/
def IRExpr.divModFold {Γ : List IRTy} {B : IRTy} (z : IRExpr Γ (.arr .nat (.arr .nat (.arr .nat B))))
    (n : IRExpr Γ .nat) : IRExpr Γ (.arr .nat (.arr .nat (.arr .nat B))) :=
  -- Inside the three `lam`s, the variables are `u`, `q`, `y`, `z` and `n`.
  .letIn n (.letIn z.weaken1 (.lam (.lam (.lam
    (.app (.app (.app (.var (.there (.there (.there .here)))) (.var (.there (.there .here))))
      (.natOp .add (.var (.there .here))
        (.natOp .div (.natOp .sub (.natOp .add (.var (.there (.there (.there (.there .here)))))
          (.var (.there (.there .here)))) (.var .here)) (.succ (.var (.there (.there .here)))))))
      (.natCase (.natOp .sub (.var .here) (.var (.there (.there (.there (.there .here))))))
        (.natOp .sub (.var (.there (.there (.there .here))))
          (.natOp .mod (.var .here) (.succ (.var (.there (.there (.there .here)))))))
        (.natOp .sub (.var (.there (.there (.there (.there .here))))) (.var .here))))))))

/-- A fold to functions whose step is a `lam` with body `s`. -/
def IRExpr.foldFun {Γ : List IRTy} : {A B : IRTy} → IRExpr Γ (.arr A B) →
    IRExpr (A :: .arr A B :: .nat :: Γ) B → IRExpr Γ .nat → IRExpr Γ (.arr A B)
  | .nat, .nat, z, s, n =>
      match descend? z s n with
      | some e => e
      | none =>
          match descendSucc? z s n with
          | some e => e
          | none => .natFoldFun z s n
  | .nat, .arr .nat (.arr .nat _), z, s, n =>
      if s = divModStep then divModFold z n
      else
        match descend? z s n with
        | some e => e
        | none => .natFoldFun z s n
  | .nat, _, z, s, n =>
      match descend? z s n with
      | some e => e
      | none => .natFoldFun z s n
  | _, _, z, s, n => .natFoldFun z s n

/-- `natFold`, or a faster expression that computes the same. -/
def IRExpr.foldOpt {Γ : List IRTy} : {A : IRTy} →
    IRExpr Γ A → IRExpr (A :: .nat :: Γ) A → IRExpr Γ .nat → IRExpr Γ A
  | .nat, z, s, n => foldNat z s n
  | .arr _ _, z, s, n =>
      match s.lamBody? with
      | some body => foldFun z body n
      | none => .natFold z s n
  | _, z, s, n => .natFold z s n

/-- The function that applies one operation to its two arguments. A library's `add` becomes
    `natOpFun .add` once its fold is gone. -/
def IRExpr.natOpFun {Γ : List IRTy} (o : NatOp) : IRExpr Γ (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.natOp o (.var (.there .here)) (.var .here)))

/-- The operation that a function applies, if it is a `natOpFun`. -/
def IRExpr.natOpFun? {Γ : List IRTy} (f : IRExpr Γ (.arr .nat (.arr .nat .nat))) : Option NatOp :=
  if f = natOpFun .add then some .add
  else if f = natOpFun .mul then some .mul
  else if f = natOpFun .sub then some .sub
  else if f = natOpFun .pow then some .pow
  else none

/-- `app f b` for an `f` from `Nat` to `Nat`, or the operation itself when `f` is a `natOpFun` with its
    first argument. -/
def IRExpr.appNat {Γ : List IRTy} (f : IRExpr Γ (.arr .nat .nat)) (b : IRExpr Γ .nat) :
    IRExpr Γ .nat :=
  match f with
  | @IRExpr.app _ .nat _ g a =>
      match g.natOpFun? with
      | some o => .natOp o a b
      | none => .app (.app g a) b
  | f => .app f b

/-- `app`, or the operation that computes the same. -/
def IRExpr.appOpt {Γ : List IRTy} : {A B : IRTy} → IRExpr Γ (.arr A B) → IRExpr Γ A → IRExpr Γ B
  | .nat, .nat, f, b => appNat f b
  | _, _, f, b => .app f b

/-- `sumCase u v s`, or `s` when the branches only put it together again. Erasing the proofs of a
    decision leaves a `Sum Unit Unit`, and a recursion that passes the decision on rebuilds it at every
    step (`nat_dec_paths` in `lib/`). Without that, its recursive call is one that `descend?` reads. -/
def IRExpr.sumCaseOpt {Γ : List IRTy} : {A B C : IRTy} →
    IRExpr (A :: Γ) C → IRExpr (B :: Γ) C → IRExpr Γ (.sum A B) → IRExpr Γ C
  | .unit, .unit, .sum .unit .unit, u, v, s =>
      if u = .inl .unitLit ∧ v = .inr .unitLit then s else .sumCase u v s
  | _, _, _, u, v, s => .sumCase u v s

/-- Specialize the folds over `Nat`, from the inside out, so that a product is found once the sum in its
    step has been. -/
def IRExpr.optNat {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr Γ A
  | .var m => .var m
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ e.optNat
  | .natOp o a b => .natOp o a.optNat b.optNat
  | .ite c t e => .ite c.optNat t.optNat e.optNat
  | .natCase z s n => .natCase z.optNat s.optNat n.optNat
  | .natFold z s n => foldOpt z.optNat s.optNat n.optNat
  | .natFoldFun z s n => .natFoldFun z.optNat s.optNat n.optNat
  | .pair a b => .pair a.optNat b.optNat
  | .fst p => .fst p.optNat
  | .snd p => .snd p.optNat
  | .inl a => .inl a.optNat
  | .inr b => .inr b.optNat
  | .sumCase u v s => sumCaseOpt u.optNat v.optNat s.optNat
  | .nil => .nil
  | .cons h t => .cons h.optNat t.optNat
  | .listCase z c xs => .listCase z.optNat c.optNat xs.optNat
  | .listFold z c xs => .listFold z.optNat c.optNat xs.optNat
  | .listFoldFun z c xs => .listFoldFun z.optNat c.optNat xs.optNat
  | .natFoldStop z s n => .natFoldStop z.optNat s.optNat n.optNat
  | .listFoldStop z c xs => .listFoldStop z.optNat c.optNat xs.optNat
  | .lam body => .lam body.optNat
  | .app f u => appOpt f.optNat u.optNat
  | .letIn e body => .letIn e.optNat body.optNat

end Feijoa.Extract
