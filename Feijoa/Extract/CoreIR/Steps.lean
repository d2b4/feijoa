import Feijoa.Extract.CoreIR.Defs

/-!
# Counting the steps of a `CoreIR` program (ADR-33)

`IRExpr.evalSteps` evaluates a program as `IRExpr.eval` does and counts its steps on the way:

- each operation that runs costs one step, and
- each turn of a loop costs one more.

Reading a variable, writing a literal, building a pair, choosing a branch and calling a function are
operations. The size of numbers is not counted. Each operation on numbers is one step, except the power,
whose result can have far more digits than its arguments together: it costs one more step for each
multiplication that it makes. `docs/design/program-cost.md` gives the reasons.

`IRExpr.evalSteps_same` (`StepsSound.lean`) proves that the value which comes with the count is the one
that `IRExpr.eval` gives.

The count so far is an argument, and a counted function takes it too. So a call in tail position stays in
tail position, and a loop whose recursive call is the last thing that a turn does runs in constant stack,
however long it is. A turn that passes on a changed argument and has work left after the call keeps a frame,
as it does in the compiled program. Each loop below counts what the loop of the same name in
`Runtime.lean`, less the `C`, does, and has to change with it.
-/

namespace Feijoa.Extract

/-- The type of the values of a counted program. A function also takes the count so far, and returns the
    count after the call. -/
@[reducible] def IRTy.counted : IRTy → IRTy
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .pair A.counted B.counted
  | .sum A B => .sum A.counted B.counted
  | .list A => .list A.counted
  | .arr A B => .arr A.counted (.arr .nat (.pair .nat B.counted))

/-- A value of a counted program. -/
abbrev IRTy.denoteC (A : IRTy) : Type := A.counted.denote

/-- The environment of a counted program. -/
@[reducible] def EnvC : List IRTy → Type
  | [] => Unit
  | A :: Γ => A.denoteC × EnvC Γ

def EnvC.get {Γ : List IRTy} {A : IRTy} : IRMem Γ A → EnvC Γ → A.denoteC
  | .here, (a, _) => a
  | .there m, (_, ρ) => EnvC.get m ρ

/-- Something that runs: from the count before it to the count after it and a result. -/
abbrev Counted (α : Type) : Type := Nat → Nat × α

/-! ## The loops of `Runtime.lean`, with a count -/

def natFoldLoopC {α : Type} (s : Nat → α → Counted α) : Nat → Nat → α → Counted α
  | 0, _, acc, c => (c, acc)
  | rem + 1, k, acc, c =>
      let (c, acc) := s k acc (c + 1)
      natFoldLoopC s rem (k + 1) acc c

/-- `body` is a turn as a function of its environment: the argument, the recursive result, the counter, and
    `ρ`. The base case is passed the number of turns left, which is `0`, and has no use for it.

    Both are for the stack. With them the recursive call is the last thing that a compiled turn does, so its
    stack is free again by then. Without the use in the base case, the turn would free the number after the
    call. A function made for each `ρ` would take more than six arguments, and the machine passes the seventh
    on the stack. -/
def natFoldFunHostC {α β ε : Type} (z : Nat → α → Counted β)
    (body : α × (α → Counted β) × Nat × ε → Counted β) (ρ : ε) (n : Nat) (a : α) : Counted β := fun c =>
  match n with
  | 0 => z n a c
  | k + 1 => body (a, natFoldFunHostC z body ρ k, k, ρ) (c + 1)

/-- One turn for each item. Turning the list around first is part of it. -/
def listFoldLoopC {α β : Type} (f : α → List α → β → Counted β) : List (α × List α) → β → Counted β
  | [], acc, c => (c, acc)
  | (h, t) :: rest, acc, c =>
      let (c, acc) := f h t acc (c + 1)
      listFoldLoopC f rest acc c

/-- `body` and `ρ` are as in `natFoldFunHostC`. -/
def listFoldFunHostC {α β γ ε : Type} (z : β → Counted γ)
    (body : β × (β → Counted γ) × List α × α × ε → Counted γ) (ρ : ε) : List α → β → Counted γ
  | [], b, c => z b c
  | h :: t, b, c => body (b, listFoldFunHostC z body ρ t, t, h, ρ) (c + 1)

/-- `FoldStep` for a counted program. -/
abbrev FoldStepC (β : Type) : Type := Sum β (Sum Unit (β → Counted β))

def unwindC {β : Type} : List (β → Counted β) → β → Counted β
  | [], v, c => (c, v)
  | k :: ks, v, c =>
      let (c, v) := k v (c + 1)
      unwindC ks v c

def resumeC {β : Type} (o : FoldStepC β) (ih : β) : Counted β :=
  match o with
  | .inl v => fun c => (c, v)
  | .inr (.inl _) => fun c => (c, ih)
  | .inr (.inr f) => f ih

def resumeLoopC {β : Type} (s : Nat → Counted (FoldStepC β)) : Nat → Nat → β → Counted β
  | 0, _, acc, c => (c, acc)
  | rem + 1, k, acc, c =>
      let (c, o) := s k (c + 1)
      let (c, acc) := resumeC o acc c
      resumeLoopC s rem (k + 1) acc c

def natFoldStopTwiceC {β : Type} (z : Counted β) (s : Nat → Counted (FoldStepC β)) :
    Nat → Nat → Counted β
  | 0, up, c =>
      let (c, v) := z c
      resumeLoopC s up 0 v c
  | k + 1, up, c =>
      let (c, o) := s k (c + 1)
      match o with
      | .inl v => resumeLoopC s up (k + 1) v c
      | .inr _ => natFoldStopTwiceC z s k (up + 1) c

/-- Both runs of a step that runs twice count. -/
def natFoldStopLoopC {β : Type} (z : Counted β) (s : Nat → Counted (FoldStepC β)) :
    Nat → Nat → List (β → Counted β) → Counted β
  | 0, _, ks, c =>
      let (c, v) := z c
      unwindC ks v c
  | k + 1, room, ks, c =>
      let (c, o) := s k (c + 1)
      match o with
      | .inl v => unwindC ks v c
      | .inr (.inl _) => natFoldStopLoopC z s k room ks c
      | .inr (.inr f) =>
          match room with
          | 0 =>
              let (c, v) := natFoldStopTwiceC z s k 1 c
              unwindC ks v c
          | room + 1 => natFoldStopLoopC z s k room (f :: ks) c

def listFoldStopLoopC {α β : Type} (z : Counted β) (f : α → List α → Counted (FoldStepC β)) :
    List α → List (β → Counted β) → Counted β
  | [], ks, c =>
      let (c, v) := z c
      unwindC ks v c
  | h :: t, ks, c =>
      let (c, o) := f h t (c + 1)
      match o with
      | .inl v => unwindC ks v c
      | .inr (.inl _) => listFoldStopLoopC z f t ks c
      | .inr (.inr g) => listFoldStopLoopC z f t (g :: ks) c

/-- One step for each multiplication. -/
def natPowLoopC : Nat → Nat → Nat → Counted Nat
  | 0, _, _, c => (c, 1)
  | fuel + 1, a, n, c =>
      if n = 0 then (c, 1)
      else
        let (c, h) := natPowLoopC fuel a (n / 2) c
        if n % 2 = 1 then (c + 2, h * h * a) else (c + 1, h * h)

def NatOp.evalSteps : NatOp → Nat → Nat → Counted Nat
  | .pow, a, n, c => natPowLoopC (n + 1) a n (c + 1)
  | o, a, b, c => (c + 1, o.eval a b)

/-! ## The program -/

/-- The function with this body in this environment. It is written apart, and takes the two as a pair, for the
    reason in `natFoldFunHostC`: in this form it takes six arguments, three of them types. -/
def closure {α β ε : Type} (f : (α × ε → Counted β) × ε) (x : α) : Counted β := fun c => f.1 (x, f.2) c

/-- Evaluate, and add the steps to the count so far. -/
def IRExpr.evalSteps {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → EnvC Γ → Counted A.denoteC
  | .var m, ρ, c => (c + 1, EnvC.get m ρ)
  | .unitLit, _, c => (c + 1, ())
  | .bLit b, _, c => (c + 1, b)
  | .nLit n, _, c => (c + 1, n)
  | .succ e, ρ, c =>
      let (c, n) := e.evalSteps ρ c
      (c + 1, Nat.succ n)
  | .natOp o a b, ρ, c =>
      let (c, a) := a.evalSteps ρ c
      let (c, b) := b.evalSteps ρ c
      o.evalSteps a b c
  | .ite b t e, ρ, c =>
      let (c, b) := b.evalSteps ρ c
      if b then t.evalSteps ρ (c + 1) else e.evalSteps ρ (c + 1)
  | .natCase z s n, ρ, c =>
      let (c, n) := n.evalSteps ρ c
      match n with
      | 0 => z.evalSteps ρ (c + 1)
      | k + 1 => s.evalSteps (k, ρ) (c + 1)
  | .natFold z s n, ρ, c =>
      let (c, z) := z.evalSteps ρ c
      let (c, n) := n.evalSteps ρ c
      natFoldLoopC (fun k ih => s.evalSteps (ih, k, ρ)) n 0 z (c + 1)
  | .natFoldFun z s n, ρ, c =>
      let (c, z) := z.evalSteps ρ c
      let (c, n) := n.evalSteps ρ c
      (c + 1, natFoldFunHostC (fun _ => z) s.evalSteps ρ n)
  | .pair a b, ρ, c =>
      let (c, a) := a.evalSteps ρ c
      let (c, b) := b.evalSteps ρ c
      (c + 1, (a, b))
  | .fst p, ρ, c =>
      let (c, p) := p.evalSteps ρ c
      (c + 1, p.1)
  | .snd p, ρ, c =>
      let (c, p) := p.evalSteps ρ c
      (c + 1, p.2)
  | .inl a, ρ, c =>
      let (c, a) := a.evalSteps ρ c
      (c + 1, .inl a)
  | .inr b, ρ, c =>
      let (c, b) := b.evalSteps ρ c
      (c + 1, .inr b)
  | .sumCase u v s, ρ, c =>
      let (c, s) := s.evalSteps ρ c
      match s with
      | .inl a => u.evalSteps (a, ρ) (c + 1)
      | .inr b => v.evalSteps (b, ρ) (c + 1)
  | .nil, _, c => (c + 1, [])
  | .cons h t, ρ, c =>
      let (c, h) := h.evalSteps ρ c
      let (c, t) := t.evalSteps ρ c
      (c + 1, h :: t)
  | .listCase z f xs, ρ, c =>
      let (c, xs) := xs.evalSteps ρ c
      match xs with
      | [] => z.evalSteps ρ (c + 1)
      | h :: t => f.evalSteps (t, h, ρ) (c + 1)
  | .listFold z f xs, ρ, c =>
      let (c, z) := z.evalSteps ρ c
      let (c, xs) := xs.evalSteps ρ c
      listFoldLoopC (fun h t ih => f.evalSteps (ih, t, h, ρ)) (revSuffixes xs []) z (c + 1)
  | .listFoldFun z f xs, ρ, c =>
      let (c, z) := z.evalSteps ρ c
      let (c, xs) := xs.evalSteps ρ c
      (c + 1, listFoldFunHostC z f.evalSteps ρ xs)
  | .natFoldStop z s n, ρ, c =>
      let (c, n) := n.evalSteps ρ c
      natFoldStopLoopC (z.evalSteps ρ) (fun k => s.evalSteps (k, ρ)) n 1000000 [] (c + 1)
  | .listFoldStop z f xs, ρ, c =>
      let (c, xs) := xs.evalSteps ρ c
      listFoldStopLoopC (z.evalSteps ρ) (fun h t => f.evalSteps (t, h, ρ)) xs [] (c + 1)
  | .lam body, ρ, c => (c + 1, closure (body.evalSteps, ρ))
  | .app f u, ρ, c =>
      let (c, f) := f.evalSteps ρ c
      let (c, u) := u.evalSteps ρ c
      f u (c + 1)
  | .letIn e body, ρ, c =>
      let (c, v) := e.evalSteps ρ c
      body.evalSteps (v, ρ) (c + 1)

/-! ## The arguments and the result of an extracted program -/

/-- A value of a data type, for a counted program. Data has no functions, so only its type changes. -/
def DataTy.toCounted : (D : DataTy) → HostTy D → D.toIR.denoteC
  | .unit, _ => ()
  | .bool, b => b
  | .nat, n => n
  | .pair A B, (a, b) => (A.toCounted a, B.toCounted b)
  | .sum A _, .inl a => .inl (A.toCounted a)
  | .sum _ B, .inr b => .inr (B.toCounted b)
  | .list A, l => l.map A.toCounted

/-- The way back. -/
def DataTy.ofCounted : (D : DataTy) → D.toIR.denoteC → HostTy D
  | .unit, _ => ()
  | .bool, b => b
  | .nat, n => n
  | .pair A B, (a, b) => (A.ofCounted a, B.ofCounted b)
  | .sum A _, .inl a => .inl (A.ofCounted a)
  | .sum _ B, .inr b => .inr (B.ofCounted b)
  | .list A, l => l.map A.ofCounted

/-- `evalArgs` for a counted program. A call for each argument costs one step. -/
def evalArgsC : ∀ (ins : List DataTy) (out : DataTy),
    IRTy.denoteC (ins.foldr (fun D acc => .arr D.toIR acc) out.toIR) → HostArgs ins → Counted (HostTy out)
  | [], out, v, (), c => (c, out.ofCounted v)
  | D :: rest, out, f, (h, hs), c =>
      let (c, g) := f (D.toCounted h) (c + 1)
      evalArgsC rest out g hs c

/-- Run a closed program on its arguments: its steps and its result. -/
def IRExpr.runSteps (es : ExportSig) (e : IRExpr [] es.toIRTy) (vals : HostArgs es.inputs) :
    Nat × HostTy es.output :=
  let (c, f) := e.evalSteps () 0
  evalArgsC es.inputs es.output f vals c

end Feijoa.Extract
