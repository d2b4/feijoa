import Feijoa.Extract.CoreIR.Steps
import Feijoa.Extract.Residualize.EntryDefs

/-!
# The function that counts (ADR-33)

`feijoa extract --steps-module` writes a Feijoa function that returns the steps of an extracted program
beside its result. This module has the language that such a function is written in, and the pass that makes
one from a `CoreIR` program.

A `StepExpr` is a *value*, or a *run*. A run returns a number of steps and a value. Only a run has steps, so
the arguments of a call, the items of a list and the parts of a pair are values, and a function takes a value
to a run. The operations that need no loop and no call are added up into one number that stands in front, and
only calls, branches and loops are run one after the other:

```text
tick 7 (bnd (f x) (fun r => bnd (g r) (fun s => ret 0 (pair r s))))
```

This is a monadic normal form of the program (Danvy 2003, docs/bibliography.md), in the monad of a number of
steps beside a value. `IRExpr.flat` makes it and visits each part of the program
once. `ExtractedProg.stepFun_sound` (`CountSound.lean`) proves that the function returns the steps that
`IRExpr.runSteps` counts, and the same result.
-/

namespace Feijoa.Extract

/-- The type of the values of a program that counts: a function returns its steps beside its result. -/
@[reducible] def IRTy.withSteps : IRTy → IRTy
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .pair A.withSteps B.withSteps
  | .sum A B => .sum A.withSteps B.withSteps
  | .list A => .list A.withSteps
  | .arr A B => .arr A.withSteps (.pair .nat B.withSteps)

/-- A value, or a run, which has steps and a value. -/
inductive StepMode where
  | value
  | run
  deriving DecidableEq, Repr

@[reducible] def StepMode.ty : StepMode → IRTy → IRTy
  | .value, A => A.withSteps
  | .run, A => .pair .nat A.withSteps

/-- A renaming, as data: for each variable of `Γ`, one of `Δ`. It says where the variables of an expression are
    now, so that a part of a program need not be written again when it moves under another binder. -/
inductive Ren : List IRTy → List IRTy → Type where
  | id {Γ : List IRTy} : Ren Γ Γ
  | skip {Δ Γ : List IRTy} {A : IRTy} : Ren Δ Γ → Ren (A :: Δ) Γ
  | lift {Δ Γ : List IRTy} {A : IRTy} : Ren Δ Γ → Ren (A :: Δ) (A :: Γ)
  /-- A new name for a variable. -/
  | inst {Γ : List IRTy} {A : IRTy} : IRMem Γ A → Ren Γ (A :: Γ)
  | comp {Δ Θ Γ : List IRTy} : Ren Δ Θ → Ren Θ Γ → Ren Δ Γ

def Ren.get {A : IRTy} : {Δ Γ : List IRTy} → Ren Δ Γ → IRMem Γ A → IRMem Δ A
  | _, _, .id, m => m
  | _, _, .skip r, m => .there (r.get m)
  | _, _, .lift _, .here => .here
  | _, _, .lift r, .there m => .there (r.get m)
  | _, _, .inst v, .here => v
  | _, _, .inst _, .there m => m
  | _, _, .comp r q, m => r.get (q.get m)

/-- `comp`, without a part that does nothing. -/
def Ren.comp' {Δ Θ Γ : List IRTy} : Ren Δ Θ → Ren Θ Γ → Ren Δ Γ
  | .id, q => q
  | r, .id => r
  | r, q => .comp r q

/-- Programs that count. The types are those of the program that they count for. -/
inductive StepExpr : StepMode → List IRTy → IRTy → Type where
  | var {Γ : List IRTy} {A : IRTy} : IRMem Γ A → StepExpr .value Γ A
  | unitLit {Γ : List IRTy} : StepExpr .value Γ .unit
  | bLit {Γ : List IRTy} : Bool → StepExpr .value Γ .bool
  | nLit {Γ : List IRTy} : Nat → StepExpr .value Γ .nat
  | succ {Γ : List IRTy} : StepExpr .value Γ .nat → StepExpr .value Γ .nat
  | natOp {Γ : List IRTy} :
      NatOp → StepExpr .value Γ .nat → StepExpr .value Γ .nat → StepExpr .value Γ .nat
  | pair {Γ : List IRTy} {A B : IRTy} :
      StepExpr .value Γ A → StepExpr .value Γ B → StepExpr .value Γ (.pair A B)
  | fst {Γ : List IRTy} {A B : IRTy} : StepExpr .value Γ (.pair A B) → StepExpr .value Γ A
  | snd {Γ : List IRTy} {A B : IRTy} : StepExpr .value Γ (.pair A B) → StepExpr .value Γ B
  | inl {Γ : List IRTy} {A B : IRTy} : StepExpr .value Γ A → StepExpr .value Γ (.sum A B)
  | inr {Γ : List IRTy} {A B : IRTy} : StepExpr .value Γ B → StepExpr .value Γ (.sum A B)
  | nil {Γ : List IRTy} {A : IRTy} : StepExpr .value Γ (.list A)
  | cons {Γ : List IRTy} {A : IRTy} :
      StepExpr .value Γ A → StepExpr .value Γ (.list A) → StepExpr .value Γ (.list A)
  | lam {Γ : List IRTy} {A B : IRTy} : StepExpr .run (A :: Γ) B → StepExpr .value Γ (.arr A B)
  /-- A recursion on a number whose value is a function. The body has the argument, the recursive result
      and the counter. -/
  | natFun {Γ : List IRTy} {A B : IRTy} :
      StepExpr .value Γ (.arr A B) → StepExpr .run (A :: .arr A B :: .nat :: Γ) B →
        StepExpr .value Γ .nat → StepExpr .value Γ (.arr A B)
  /-- The same on a list. The body has the argument, the recursive result, the tail and the head. -/
  | listFun {Γ : List IRTy} {A B C : IRTy} :
      StepExpr .value Γ (.arr B C) → StepExpr .run (B :: .arr B C :: .list A :: A :: Γ) C →
        StepExpr .value Γ (.list A) → StepExpr .value Γ (.arr B C)
  /-- A finished run: its steps and its value. -/
  | ret {Γ : List IRTy} {A : IRTy} : Nat → StepExpr .value Γ A → StepExpr .run Γ A
  /-- The run that a value is: its first part is the number of steps. -/
  | ofPair {Γ : List IRTy} {A : IRTy} : StepExpr .value Γ (.pair .nat A) → StepExpr .run Γ A
  /-- A power, with one step for each multiplication. -/
  | powRun {Γ : List IRTy} : StepExpr .value Γ .nat → StepExpr .value Γ .nat → StepExpr .run Γ .nat
  /-- Add steps to a run. -/
  | tick {Γ : List IRTy} {A : IRTy} : Nat → StepExpr .run Γ A → StepExpr .run Γ A
  /-- One run after another. The second has the value of the first. -/
  | bnd {Γ : List IRTy} {A B : IRTy} :
      StepExpr .run Γ A → StepExpr .run (A :: Γ) B → StepExpr .run Γ B
  | app {Γ : List IRTy} {A B : IRTy} :
      StepExpr .value Γ (.arr A B) → StepExpr .value Γ A → StepExpr .run Γ B
  /-- An expression from another context. -/
  | ren {m : StepMode} {Δ Γ : List IRTy} {A : IRTy} : Ren Δ Γ → StepExpr m Γ A → StepExpr m Δ A
  | ite {Γ : List IRTy} {A : IRTy} :
      StepExpr .value Γ .bool → StepExpr .run Γ A → StepExpr .run Γ A → StepExpr .run Γ A
  | natCase {Γ : List IRTy} {A : IRTy} :
      StepExpr .run Γ A → StepExpr .run (.nat :: Γ) A → StepExpr .value Γ .nat → StepExpr .run Γ A
  | sumCase {Γ : List IRTy} {A B C : IRTy} :
      StepExpr .run (A :: Γ) C → StepExpr .run (B :: Γ) C → StepExpr .value Γ (.sum A B) →
        StepExpr .run Γ C
  | listCase {Γ : List IRTy} {A B : IRTy} :
      StepExpr .run Γ B → StepExpr .run (.list A :: A :: Γ) B → StepExpr .value Γ (.list A) →
        StepExpr .run Γ B
  /-- A recursion on a number. The step has the recursive run, as a pair, and the counter. -/
  | natRec {Γ : List IRTy} {A : IRTy} :
      StepExpr .run Γ A → StepExpr .run (.pair .nat A :: .nat :: Γ) A → StepExpr .value Γ .nat →
        StepExpr .run Γ A
  /-- The same on a list. The step has the recursive run, the tail and the head. -/
  | listRec {Γ : List IRTy} {A B : IRTy} :
      StepExpr .run Γ B → StepExpr .run (.pair .nat B :: .list A :: A :: Γ) B →
        StepExpr .value Γ (.list A) → StepExpr .run Γ B

  /-- The recursion on a number whose step may stop it (`IRExpr.natFoldStop`). The parts are the start and
      the step, which has the counter. -/
  | stopFold {Γ : List IRTy} {A : IRTy} :
      StepExpr .run Γ A → StepExpr .run (.nat :: Γ) A.step → StepExpr .value Γ .nat → StepExpr .run Γ A

/-- The environment of a program that counts. -/
@[reducible] def EnvS : List IRTy → Type
  | [] => Unit
  | A :: Γ => A.withSteps.denote × EnvS Γ

def EnvS.get {Γ : List IRTy} {A : IRTy} : IRMem Γ A → EnvS Γ → A.withSteps.denote
  | .here, (a, _) => a
  | .there m, (_, ρ) => EnvS.get m ρ

/-- The values of the variables of `Γ`, where `r` says which they are. -/
def Ren.env : {Δ Γ : List IRTy} → Ren Δ Γ → EnvS Δ → EnvS Γ
  | _, _, .id, ρ => ρ
  | _, _, .skip r, (_, ρ) => r.env ρ
  | _, _, .lift r, (v, ρ) => (v, r.env ρ)
  | _, _, .inst m, ρ => (EnvS.get m ρ, ρ)
  | _, _, .comp r q, ρ => q.env (r.env ρ)

/-- The multiplications of `natPowLoop` for the exponent `n`, if `fuel` is large enough. -/
def powSteps : (fuel n : Nat) → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else powSteps fuel (n / 2) + (n % 2 + 1)

/-- `resumeC` as a run. -/
def resumeS {α : Type} (o : Sum α (Sum Unit (α → Nat × α))) (v : α) : Nat × α :=
  match o with
  | .inl w => (0, w)
  | .inr (.inl _) => (0, v)
  | .inr (.inr f) => f v

/-- One turn after the turns below it, `low`, with its step run again: `resumeLoopC`. -/
def redoS {α : Type} (low : Nat × α) (step : Nat × Sum α (Sum Unit (α → Nat × α))) : Nat × α :=
  let r := resumeS step.2 low.2
  (low.1 + (1 + (step.1 + r.1)), r.2)

/-- `natFoldStopTwiceC` as a run: down to the first number that stops, and up again. -/
def stopTwiceS {α : Type} (z : Nat × α) (s : Nat → Nat × Sum α (Sum Unit (α → Nat × α))) : Nat → Nat × α
  | 0 => z
  | k + 1 =>
      match (s k).2 with
      | .inl v => (1 + ((s k).1 + 0), v)
      | .inr _ =>
          let r := redoS (stopTwiceS z s k) (s k)
          (1 + ((s k).1 + r.1), r.2)

/-- `natFoldStopLoopC` as a run, with no list of waiting steps. `room` is how many more may wait. -/
def stopFoldS {α : Type} (z : Nat × α) (s : Nat → Nat × Sum α (Sum Unit (α → Nat × α))) :
    Nat → Nat → Nat × α
  | 0, _ => z
  | k + 1, room =>
      match (s k).2 with
      | .inl v => (1 + ((s k).1 + 0), v)
      | .inr (.inl _) =>
          let r := stopFoldS z s k room
          (1 + ((s k).1 + r.1), r.2)
      | .inr (.inr f) =>
          match room with
          | 0 =>
              let r := redoS (stopTwiceS z s k) (s k)
              (1 + ((s k).1 + r.1), r.2)
          | room + 1 =>
              let r := stopFoldS z s k room
              let q := f r.2
              (1 + ((s k).1 + (r.1 + (1 + q.1))), q.2)

/-- A recursion on a number, from the number down. -/
def natRecS {α : Type} (z : α) (s : Nat → α → α) : Nat → α
  | 0 => z
  | k + 1 => s k (natRecS z s k)

/-- The same on a list. -/
def listRecS {α β : Type} (z : β) (f : α → List α → β → β) : List α → β
  | [] => z
  | h :: t => f h t (listRecS z f t)

/-- What a program that counts returns. It is for the proofs, which say what the function written in Feijoa
    returns, and nothing runs it. -/
def StepExpr.eval {m : StepMode} {Γ : List IRTy} {A : IRTy} : StepExpr m Γ A → EnvS Γ → (m.ty A).denote
  | .var m, ρ => EnvS.get m ρ
  | .unitLit, _ => ()
  | .bLit b, _ => b
  | .nLit n, _ => n
  | .succ e, ρ => Nat.succ (e.eval ρ)
  | .natOp o a b, ρ => o.eval (a.eval ρ) (b.eval ρ)
  | .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .inl a, ρ => .inl (a.eval ρ)
  | .inr b, ρ => .inr (b.eval ρ)
  | .nil, _ => []
  | .cons h t, ρ => h.eval ρ :: t.eval ρ
  | .lam body, ρ => fun x => body.eval (x, ρ)
  | .natFun z s n, ρ => natRecS (z.eval ρ) (fun k ih a => s.eval (a, ih, k, ρ)) (n.eval ρ)
  | .listFun z f xs, ρ => listRecS (z.eval ρ) (fun h t ih b => f.eval (b, ih, t, h, ρ)) (xs.eval ρ)
  | .ret n v, ρ => (n, v.eval ρ)
  | .ofPair p, ρ => p.eval ρ
  | .powRun a n, ρ => (powSteps (Nat.succ (n.eval ρ)) (n.eval ρ), natPowHost (a.eval ρ) (n.eval ρ))
  | .tick n e, ρ => (n + (e.eval ρ).1, (e.eval ρ).2)
  | .bnd e k, ρ =>
      let r := e.eval ρ
      let q := k.eval (r.2, ρ)
      (r.1 + q.1, q.2)
  | .app f u, ρ => f.eval ρ (u.eval ρ)
  | .ren r e, ρ => e.eval (r.env ρ)
  | .ite b t e, ρ => if b.eval ρ then t.eval ρ else e.eval ρ
  | .natCase z s n, ρ => Nat.casesOn (n.eval ρ) (z.eval ρ) (fun k => s.eval (k, ρ))
  | .sumCase u v s, ρ => Sum.casesOn (s.eval ρ) (fun a => u.eval (a, ρ)) (fun b => v.eval (b, ρ))
  | .listCase z f xs, ρ => List.casesOn (xs.eval ρ) (z.eval ρ) (fun h t => f.eval (t, h, ρ))
  | .natRec z s n, ρ => natRecS (z.eval ρ) (fun k ih => s.eval (ih, k, ρ)) (n.eval ρ)
  | .listRec z f xs, ρ => listRecS (z.eval ρ) (fun h t ih => f.eval (ih, t, h, ρ)) (xs.eval ρ)
  | .stopFold z s n, ρ => stopFoldS (z.eval ρ) (fun k => s.eval (k, ρ)) (n.eval ρ) 1000000

/-! ## From a program to the run that counts it -/

/-- `tick`, added at once to the steps that `e` begins or ends with. -/
def StepExpr.tick' {Γ : List IRTy} {A : IRTy} (n : Nat) : StepExpr .run Γ A → StepExpr .run Γ A
  | .ret k v => .ret (n + k) v
  | .tick k e => .tick (n + k) e
  | e => .tick n e

/-- `ren`, after the steps that a run begins with. A finished run stays one. -/
def StepExpr.renRun {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) : StepExpr .run Γ A → StepExpr .run Δ A
  | .tick k e => .tick k (.ren r e)
  | .ret k v => .ret k (.ren r v)
  | e => .ren r e

/-- Whether a value of this type can have functions in it. -/
def IRTy.hasFun : IRTy → Bool
  | .unit | .bool | .nat => false
  | .pair A B | .sum A B => A.hasFun || B.hasFun
  | .list A => A.hasFun
  | .arr _ _ => true

/-- Whether a run has only returned a value. -/
def StepExpr.isRet {m : StepMode} {Γ : List IRTy} {A : IRTy} : StepExpr m Γ A → Bool
  | .ret _ _ => true
  | _ => false

/-- `ren` for a value, done at once for a variable. -/
def StepExpr.renValue {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) : StepExpr .value Γ A → StepExpr .value Δ A
  | .var m => .var (r.get m)
  | v => .ren r v

/-- `bnd e (ret 0 m)` for a variable `m`, which is `e` when `m` is the value of `e`. -/
def StepExpr.bndVar {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run Γ A) : IRMem (A :: Γ) B → StepExpr .run Γ B
  | .here => e
  | .there m => .bnd e (.ret 0 (.var (.there m)))

def StepExpr.bndRet {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run Γ A) :
    Nat → StepExpr .value (A :: Γ) B → StepExpr .run Γ B
  | 0, .var m => e.bndVar m
  | n, v => .bnd e (.ret n v)

/-- `bnd`, without the second part when it only returns the value of the first. -/
def StepExpr.bnd' {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run Γ A) : StepExpr .run (A :: Γ) B →
    StepExpr .run Γ B
  | .ret n v => e.bndRet n v
  | k => .bnd e k

/-- `app (lam e) u`, without the function when the argument is a variable. This keeps the text short. -/
def StepExpr.appLam {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run (A :: Γ) B) : StepExpr .value Γ A →
    StepExpr .run Γ B
  | .var m => e.renRun (.inst m)
  | u => .app (.lam e) u

def StepExpr.app' {Γ : List IRTy} {A B : IRTy} : StepExpr .value Γ (.arr A B) → StepExpr .value Γ A →
    StepExpr .run Γ B
  | .lam e, u => e.appLam u
  | .ren r (.lam e), u => (e.renRun r.lift).appLam u
  | f, u => .app f u

/-- What a fold over a list that can stop makes of a step, variable `0`, and of the recursive run. -/
def StepExpr.stopStep {Γ : List IRTy} {A : IRTy} (ih : IRMem Γ (.pair .nat A)) : StepExpr .run (A.step :: Γ) A :=
  .sumCase (.ret 0 (.var .here))
    (.sumCase (.ofPair (.var (.there (.there (.there ih)))))
      (.bnd (.ofPair (.var (.there (.there (.there ih))))) (.tick 1 (.app (.var (.there .here)) (.var .here))))
      (.var .here))
    (.var .here)

/-- The calls, branches and loops of an expression, in the order in which the program runs them. Each one is a
    run whose value is a new variable for those after it. -/
inductive Runs : List IRTy → List IRTy → Type where
  | none {Γ : List IRTy} : Runs Γ Γ
  | one {Γ : List IRTy} {A : IRTy} : StepExpr .run Γ A → Runs Γ (A :: Γ)
  | seq {Γ Δ Θ : List IRTy} : Runs Γ Δ → Runs Δ Θ → Runs Γ Θ

def Runs.seq' {Γ Δ Θ : List IRTy} : Runs Γ Δ → Runs Δ Θ → Runs Γ Θ
  | .none, q => q
  | p, .none => p
  | p, q => .seq p q

/-- Run them, and then `k`. -/
def Runs.andThen {A : IRTy} : {Γ Δ : List IRTy} → Runs Γ Δ → StepExpr .run Δ A → StepExpr .run Γ A
  | _, _, .none, k => k
  | _, _, .one e, k => e.bnd' k
  | _, _, .seq p q, k => p.andThen (q.andThen k)

/-- An expression whose calls, branches and loops are taken out. -/
structure Flat (Γ : List IRTy) (A : IRTy) where
  /-- The variables in scope once they have run. -/
  {after : List IRTy}
  /-- Where the variables from before are then. -/
  past : Ren after Γ
  runs : Runs Γ after
  /-- The steps that do not depend on the input: one for each operation that is not under a binder or in a
      branch. -/
  steps : Nat
  value : StepExpr .value after A

namespace Flat
variable {Γ : List IRTy} {A B : IRTy}

@[reducible] def pure (v : StepExpr .value Γ A) : Flat Γ A := ⟨.id, .none, 1, v⟩

/-- One more operation, on the value. -/
@[reducible] def map (p : Flat Γ A) (f : StepExpr .value p.after A → StepExpr .value p.after B) : Flat Γ B :=
  ⟨p.past, p.runs, p.steps + 1, f p.value⟩

/-- `p`, and then `q`, with the value of `q`. -/
@[reducible] def seq (p : Flat Γ A) (q : Flat p.after B) : Flat Γ B :=
  ⟨q.past.comp' p.past, p.runs.seq' q.runs, p.steps + q.steps, q.value⟩

/-- `p`, and then a call, a branch or a loop. -/
@[reducible] def call (p : Flat Γ A) (e : StepExpr .run p.after B) : Flat Γ B :=
  ⟨p.past.skip, p.runs.seq' (.one e), p.steps + 1, .var .here⟩

/-- The run that returns the steps of `p`, with `n` more, and its value. -/
def run (p : Flat Γ A) (n : Nat) : StepExpr .run Γ A := .tick' (n + p.steps) (p.runs.andThen (.ret 0 p.value))
end Flat

/-- **The calls, branches and loops of a program, and its value.** `r` says where the variables of `e` are.
    Each part of `e` is visited once. -/
def IRExpr.flat {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → {Δ : List IRTy} → Ren Δ Γ → Flat Δ A
  | .var m, _, r => .pure (.var (r.get m))
  | .unitLit, _, _ => .pure .unitLit
  | .bLit b, _, _ => .pure (.bLit b)
  | .nLit n, _, _ => .pure (.nLit n)
  | .nil, _, _ => .pure .nil
  | .succ e, _, r => let e := e.flat r; e.map .succ
  | .fst e, _, r => let e := e.flat r; e.map .fst
  | .snd e, _, r => let e := e.flat r; e.map .snd
  | .inl e, _, r => let e := e.flat r; e.map .inl
  | .inr e, _, r => let e := e.flat r; e.map .inr
  | .lam body, _, r => .pure (.lam ((body.flat r.lift).run 0))
  | .natOp o a b, _, r =>
      let a := a.flat r
      let b := b.flat (a.past.comp' r)
      let v := a.value.renValue b.past
      match o with
      | .pow => (a.seq b).call (.powRun v b.value)
      | o => (a.seq b).map fun u => .natOp o v u
  | .pair a b, _, r =>
      let a := a.flat r
      let b := b.flat (a.past.comp' r)
      (a.seq b).map fun u => .pair (a.value.renValue b.past) u
  | .cons a b, _, r =>
      let a := a.flat r
      let b := b.flat (a.past.comp' r)
      (a.seq b).map fun u => .cons (a.value.renValue b.past) u
  | .app f u, _, r =>
      let f := f.flat r
      let u := u.flat (f.past.comp' r)
      (f.seq u).call (.app' (f.value.renValue u.past) u.value)
  | .letIn e body, _, r =>
      let e := e.flat r
      e.call (.app' (.lam ((body.flat (e.past.comp' r).lift).run 0)) e.value)
  | .ite c t e, _, r =>
      let c := c.flat r
      let r := c.past.comp' r
      c.call (.ite c.value ((t.flat r).run 0) ((e.flat r).run 0))
  | .natCase z s n, _, r =>
      let n := n.flat r
      let r := n.past.comp' r
      n.call (.natCase ((z.flat r).run 0) ((s.flat r.lift).run 0) n.value)
  | .sumCase u v s, _, r =>
      let s := s.flat r
      let r := s.past.comp' r
      s.call (.sumCase ((u.flat r.lift).run 0) ((v.flat r.lift).run 0) s.value)
  | .listCase z f xs, _, r =>
      let xs := xs.flat r
      let r := xs.past.comp' r
      xs.call (.listCase ((z.flat r).run 0) ((f.flat r.lift.lift).run 0) xs.value)
  | .natFoldFun z s n, _, r =>
      let z := z.flat r
      let n := n.flat (z.past.comp' r)
      let r := n.past.comp' (z.past.comp' r)
      (z.seq n).map fun n' => .natFun (z.value.renValue n.past) ((s.flat r.lift.lift.lift).run 1) n'
  | .listFoldFun z f xs, _, r =>
      let z := z.flat r
      let xs := xs.flat (z.past.comp' r)
      let r := xs.past.comp' (z.past.comp' r)
      (z.seq xs).map fun xs' => .listFun (z.value.renValue xs.past) ((f.flat r.lift.lift.lift.lift).run 1) xs'
  | .natFold z s n, _, r =>
      let z := z.flat r
      let n := n.flat (z.past.comp' r)
      let r := n.past.comp' (z.past.comp' r)
      (z.seq n).call (.natRec (.ret 0 (z.value.renValue n.past))
        (.tick 1 (.bnd (.ofPair (.var .here)) ((s.flat r.lift.skip.lift).run 0))) n.value)
  | .listFold z f xs, _, r =>
      let z := z.flat r
      let xs := xs.flat (z.past.comp' r)
      let r := xs.past.comp' (z.past.comp' r)
      (z.seq xs).call (.listRec (.ret 0 (z.value.renValue xs.past))
        (.tick 1 (.bnd (.ofPair (.var .here)) ((f.flat r.lift.lift.skip.lift).run 0))) xs.value)
  | .natFoldStop z s n, _, r =>
      let n := n.flat r
      let r := n.past.comp' r
      n.call (.stopFold ((z.flat r).run 0) ((s.flat r.lift).run 0) n.value)
  | .listFoldStop z f xs, _, r =>
      let xs := xs.flat r
      let r := xs.past.comp' r
      xs.call (.listRec ((z.flat r).run 0)
        (.tick 1 (.bnd ((f.flat r.lift.lift.skip).run 0) (.stopStep .here))) xs.value)

/-! ## The function of an extracted program -/

/-- A function of several arguments that ends in a run. Unlike a `lam` of a `lam`, it takes the arguments
    without a step between them. -/
inductive StepFun : (Γ ins : List IRTy) → (out : IRTy) → Type where
  | body {Γ : List IRTy} {B : IRTy} : StepExpr .run Γ B → StepFun Γ [] B
  | arg {Γ ins : List IRTy} {A B : IRTy} : StepFun (A :: Γ) ins B → StepFun Γ (A :: ins) B

/-- What the function returns for these arguments. -/
def StepFun.eval {Γ ins : List IRTy} {B : IRTy} : StepFun Γ ins B → EnvS Γ → EnvS ins →
    Nat × B.withSteps.denote
  | .body e, ρ, _ => e.eval ρ
  | .arg f, ρ, (a, as) => f.eval (a, ρ) as

/-- Calls that wait for a function of type `A`, with a result of type `B`: the variables that it is applied
    to, from the first to the last. -/
inductive ArgVars (Δ : List IRTy) : IRTy → IRTy → Type where
  | nil {A : IRTy} : ArgVars Δ A A
  | snoc {A B C : IRTy} : ArgVars Δ A (.arr B C) → IRMem Δ B → ArgVars Δ A C

def ArgVars.weaken {Δ : List IRTy} {X A B : IRTy} : ArgVars Δ A B → ArgVars (X :: Δ) A B
  | .nil => .nil
  | .snoc as m => .snoc as.weaken (.there m)

/-- Run `e`, and then the calls. Each call is one step. -/
def ArgVars.run {Δ : List IRTy} {A B : IRTy} (e : StepExpr .run Δ A) : ArgVars Δ A B → StepExpr .run Δ B
  | .nil => e
  | .snoc as m => .bnd (as.run e) (.tick 1 (.app (.var .here) (.var (.there m))))

/-- The type of a program with these inputs. -/
@[reducible] def DataTy.arrows (ins : List DataTy) (out : IRTy) : IRTy :=
  ins.foldr (fun D acc => .arr D.toIR acc) out

/-- The function that counts a program with these inputs, of which `as` are already in scope. `n` is the
    steps so far. A `lam` takes the next input, with one step for the `lam` and one for the call. From the
    first expression that is not a `lam` on, the calls wait. -/
def IRExpr.countFun : (ins : List DataTy) → {Γ Δ : List IRTy} → {A out : IRTy} → (n : Nat) → IRExpr Γ A →
    Ren Δ Γ → ArgVars Δ A (DataTy.arrows ins out) → StepFun Δ (ins.map DataTy.toIR) out
  | [], _, _, _, _, n, e, r, as => .body (.tick' n (as.run ((e.flat r).run 0)))
  | _ :: ins, _, _, _, _, n, .lam b, r, .nil => .arg (b.countFun ins (n + 2) r.lift .nil)
  | _ :: ins, _, _, _, _, n, e, r, as => .arg (e.countFun ins n r.skip (.snoc as.weaken .here))

/-- **The function that counts an extracted program** (ADR-33). -/
def ExtractedProg.stepFun (p : ExtractedProg) : StepFun [] (p.sig.inputs.map DataTy.toIR) p.sig.output.toIR :=
  p.ir.countFun p.sig.inputs 0 .id .nil

/-- A value of a data type, for a program that counts. Data has no functions, so only its type changes. -/
def DataTy.toSteps : (D : DataTy) → HostTy D → D.toIR.withSteps.denote
  | .unit, _ => ()
  | .bool, b => b
  | .nat, n => n
  | .pair A B, (a, b) => (A.toSteps a, B.toSteps b)
  | .sum A _, .inl a => .inl (A.toSteps a)
  | .sum _ B, .inr b => .inr (B.toSteps b)
  | .list A, l => l.map A.toSteps

/-- The way back. -/
def DataTy.ofSteps : (D : DataTy) → D.toIR.withSteps.denote → HostTy D
  | .unit, _ => ()
  | .bool, b => b
  | .nat, n => n
  | .pair A B, (a, b) => (A.ofSteps a, B.ofSteps b)
  | .sum A _, .inl a => .inl (A.ofSteps a)
  | .sum _ B, .inr b => .inr (B.ofSteps b)
  | .list A, l => l.map A.ofSteps

def argsSteps : (ins : List DataTy) → HostArgs ins → EnvS (ins.map DataTy.toIR)
  | [], () => ()
  | D :: ins, (a, as) => (D.toSteps a, argsSteps ins as)

end Feijoa.Extract
