import Feijoa.Extract.CoreIR.SimpFast
import Feijoa.Extract.CoreIR.Steps
import Feijoa.Cost.Nodes

/-! Random programs, run with their steps counted: after the passes of Feijoa before the passes for loops (`optCase`, `optNat`,
`optDemand`), and after all passes (`IRExpr.optAll`) (#615). Two rules that are wrong show that these programs find such
mistakes. It is not proved that the passes never make a program much slower (#764).

The tests at the end run a few programs of each kind. For more, and for the numbers, write a file with lines such as

    import FeijoaTests.RandomPrograms
    open FeijoaTests.RandomPrograms Feijoa.Extract
    #eval compare (program 5) IRExpr.optAll 1000 few

and run `bash scripts/bazel.sh run //:lean_env -- lean "$PWD/FILE.lean"`. -/

namespace FeijoaTests.RandomPrograms
open Feijoa.Extract

abbrev Gen := StateM Nat

/-- A number below `n`. The state is a linear congruence modulo `2^64`, so a seed always gives the same program. -/
def below (n : Nat) : Gen Nat := do
  let next := ((← get) * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set next
  return (next >>> 33) % n

/-- The variables of type `A`, the newest first. -/
def vars : (Γ : List IRTy) → (A : IRTy) → List (IRMem Γ A)
  | [], _ => []
  | B :: Γ, A =>
    let older := (vars Γ A).map .there
    if h : B = A then (h ▸ IRMem.here) :: older else older

def constant : (Γ : List IRTy) → (A : IRTy) → IRExpr Γ A
  | _, .nat => .nLit 1
  | _, .bool => .bLit true
  | _, .unit => .unitLit
  | _, .list _ => .nil
  | Γ, .pair A B => .pair (constant Γ A) (constant Γ B)
  | Γ, .sum A _ => .inl (constant Γ A)
  | Γ, .arr A B => .lam (constant (A :: Γ) B)
instance {Γ A} : Inhabited (IRExpr Γ A) := ⟨constant Γ A⟩

/-- One of the `n` newest variables of type `A`. -/
def oneOf (Γ : List IRTy) (A : IRTy) (n : Nat) : Gen (IRExpr Γ A) := do
  let known := vars Γ A
  return match known[← below (max 1 (min known.length n))]? with
  | some x => .var x
  | none => constant Γ A

/-- A number that is equal to `e`, after a recursion that takes a few steps for each unit of it. -/
def slow {Γ} (e : IRExpr Γ .nat) : IRExpr Γ .nat :=
  .natFold (.nLit 0) (.natCase (.nLit 1) (.succ (.succ (.var .here))) (.var .here)) e

/-- A number of turns: an input, or a computed number, but at most 6. -/
def turns {Γ} (e : IRExpr Γ .nat) : Gen (IRExpr Γ .nat) := do
  let inputs := (vars Γ .nat).filter fun m => Γ.length < m.idx + 4
  match ← below 2, inputs[← below 3]? with
  | 0, some x => return .var x
  | _, _ => return .natOp .sub (.nLit 6) (.natOp .sub (.nLit 6) e)

def types : List IRTy :=
  [.nat, .nat, .nat, .pair .nat .nat, .sum .unit .nat, .arr .nat .nat, .arr .nat .nat, .arr .nat (.arr .nat .nat)]

mutual
partial def expr (size : Nat) (Γ : List IRTy) (A : IRTy) : Gen (IRExpr Γ A) := do
  if size = 0 then oneOf Γ A 4 else
  let s := size - 1
  match ← below 15 with
  | 0 | 1 | 2 =>
    let B := types.getD (← below types.length) .nat
    return .letIn (← expr (s / 2) Γ B) (← expr s (B :: Γ) A)
  | 3 | 4 | 5 => return .natCase (← expr s Γ A) (← expr s (.nat :: Γ) A) (← test Γ)
  | 6 => return .sumCase (← expr s (.unit :: Γ) A) (← expr s (.nat :: Γ) A) (← expr (s / 2) Γ (.sum .unit .nat))
  | 7 => return .natFold (← expr (s / 2) Γ A) (← expr (s / 2) (A :: .nat :: Γ) A) (← turns (← oneOf Γ .nat 4))
  | 8 => return .app (← expr s Γ (.arr .nat A)) (← expr (s / 2) Γ .nat)
  | 9 => return .fst (← expr s Γ (.pair A .nat))
  | _ => build s Γ A
/-- A number to decide on: a comparison, or a variable. -/
partial def test (Γ : List IRTy) : Gen (IRExpr Γ .nat) := do
  if (← below 3) = 0 then oneOf Γ .nat 4 else return .natOp .sub (← oneOf Γ .nat 5) (← oneOf Γ .nat 5)
/-- An expression that builds a value of the type, where there is a way to. -/
partial def build (s : Nat) : (Γ : List IRTy) → (A : IRTy) → Gen (IRExpr Γ A)
  | Γ, .nat => do
    match ← below 6 with
    | 0 => return slow (← turns (← expr s Γ .nat))
    | 1 => return .natOp .add (← expr s Γ .nat) (← expr (s / 2) Γ .nat)
    | 2 => return .succ (← expr s Γ .nat)
    | 3 | 4 => call s Γ
    | _ => return .app (← expr s Γ (.arr .nat .nat)) (← expr (s / 2) Γ .nat)
  | Γ, .pair A B => do return .pair (← expr (s / 2) Γ A) (← expr s Γ B)
  | Γ, .sum A B => do if (← below 2) = 0 then return .inl (← expr s Γ A) else return .inr (← expr s Γ B)
  | Γ, .arr .nat B => do if (← below 3) = 0 then return .lam (← expr s (.nat :: Γ) B) else recursion s Γ B
  | Γ, .arr A B => do return .lam (← expr s (A :: Γ) B)
  | Γ, A => oneOf Γ A 4
/-- A call of the newest function: in the step of a recursion that is the recursive call, mostly with the argument of the step. -/
partial def call (s : Nat) (Γ : List IRTy) : Gen (IRExpr Γ .nat) := do
  let arg : Gen (IRExpr Γ .nat) := do if (← below 5) = 0 then expr (s / 2) Γ .nat else oneOf Γ .nat 2
  match (vars Γ (.arr .nat .nat)).head?, (vars Γ (.arr .nat (.arr .nat .nat))).head? with
  | some f, none => return .app (.var f) (← arg)
  | none, some g => return .app (.app (.var g) (← arg)) (← arg)
  | some f, some g =>
    if f.idx < g.idx then return .app (.var f) (← arg) else return .app (.app (.var g) (← arg)) (← arg)
  | none, none => expr s Γ .nat
/-- A recursion to functions. The number of turns may take work, and so may the base case. -/
partial def recursion (s : Nat) (Γ : List IRTy) (B : IRTy) : Gen (IRExpr Γ (.arr .nat B)) := do
  let n ← turns (← expr (s / 2) Γ .nat)
  let z ← if (← below 2) = 0 then pure (.lam (← expr (s / 2) (.nat :: Γ) B)) else
    return .natFoldFun (.letIn (slow (← turns (← oneOf Γ .nat 4))) (.lam (← expr (s / 2) (.nat :: .nat :: Γ) B)))
      (← expr s (.nat :: .arr .nat B :: .nat :: Γ) B) n
  return .natFoldFun z (← expr s (.nat :: .arr .nat B :: .nat :: Γ) B) n
end

abbrev Program := IRExpr [] (.arr .nat (.arr .nat (.arr .nat .nat)))

def program (size seed : Nat) : Program := .lam (.lam (.lam ((expr size [.nat, .nat, .nat] .nat).run' seed)))

/-- A recursion to functions that is called at each turn of a loop. -/
def reused (size seed : Nat) : Program :=
  .lam (.lam (.lam (.letIn ((recursion size [.nat, .nat, .nat] .nat).run' seed)
    (.natFold (.nLit 0) (.natOp .add (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
      (.var (.there .here))))))

/-! ### One recursion, called at each turn of a loop

Here the numbers are larger, so that a wrong rule shows. The step has one recursive call on each way through it. -/

/-- A variable, or a sum of two. -/
def small (Γ : List IRTy) : Gen (IRExpr Γ .nat) := do
  if (← below 4) = 0 then return .natOp .add (← oneOf Γ .nat 4) (← oneOf Γ .nat 4) else oneOf Γ .nat 5

/-- Something that uses `hole`, always, in some branches or in a branch inside something else. -/
partial def frame (size : Nat) (Γ : List IRTy) (hole : IRExpr Γ .nat) : Gen (IRExpr Γ .nat) := do
  if size = 0 then return hole else
  let s := size - 1
  match ← below 10 with
  | 0 => return .succ (← frame s Γ hole)
  | 1 => return .natOp .add (← frame s Γ hole) (← small Γ)
  | 2 | 3 => return .natCase (← small Γ) (← frame s (.nat :: Γ) hole.weaken1) (← test Γ)
  | 4 | 5 => return .natCase (← frame s Γ hole) (← small (.nat :: Γ)) (← test Γ)
  | 6 => return .natCase (← frame s Γ hole) (← frame s (.nat :: Γ) hole.weaken1) (← test Γ)
  | 7 => return .letIn (← frame s Γ hole) (← frame s (.nat :: Γ) (.var .here))
  | 8 => return .fst (.pair (← frame s Γ hole) (← small Γ))
  | _ => return .letIn (← frame s Γ hole) (.natOp .add (.var .here) (.var .here))

/-- The turns are `slow`, or a number that takes work but is small, or an input. -/
def work (Γ : List IRTy) : Gen (IRExpr Γ .nat) := do
  let x ← oneOf Γ .nat 3
  match ← below 4 with
  | 0 => return slow x
  | 1 | 2 => return .natOp .sub (.nLit 3) (.natOp .sub (.nLit 3) (slow x))
  | _ => return x

def oneRecursion (size seed : Nat) : Program :=
  let Γ : List IRTy := [.nat, .nat, .nat]
  let make : Gen (IRExpr Γ .nat) := do
    let base ← small (.nat :: Γ)
    let z : IRExpr Γ (.arr .nat .nat) ← if (← below 2) = 0 then pure (.lam base) else
      pure <| .letIn (← work Γ) (.lam (.natOp .add (.var (.there .here)) (.var .here)))
    let s ← frame size (.nat :: .arr .nat .nat :: .nat :: Γ) (.app (.var (.there .here)) (.var .here))
    return .letIn (.natFoldFun z s (← work Γ)) (.natFold (.nLit 0)
      (.natOp .add (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here)) (.var (.there .here)))
  .lam (.lam (.lam (make.run' seed)))

/-! ### The comparison -/

/-- The steps and the result for three numbers, up to a limit on the steps. -/
def run (e : Program) (a b c : Nat) : Nat × Nat :=
  let (n, f) := e.evalSteps () 0
  let (n, f) := f a n
  let (n, f) := f b n
  f c n

def few : List (Nat × Nat × Nat) := [(0, 6, 6), (2, 1, 6), (6, 3, 2)]
def many : List (Nat × Nat × Nat) := [(40, 40, 40), (3, 40, 40), (40, 3, 40), (40, 40, 3), (3, 40, 3), (40, 3, 3), (3, 3, 40)]

def before (e : Program) : Program := e.optCase.optNat.optDemand

/-- What a comparison found: how many runs, all steps before and after, how many runs take more steps or give another value, and
    the run that got worst with its steps after and before. Runs of few steps count less. -/
structure Found where
  runs : Nat := 0
  before : Nat := 0
  after : Nat := 0
  slower : Nat := 0
  wrong : Nat := 0
  worst : Nat × Nat := (0, 0)
  seed : Nat := 0
  deriving Repr

def compare (make : Nat → Program) (after : Program → Program) (seeds : Nat) (inputs : List (Nat × Nat × Nat))
    (before : Program → Program := before) : Found := Id.run do
  let mut r : Found := {}
  for seed in [0:seeds] do
    let e := make (seed * 7919 + 13)
    if e.nodes > 400 then continue
    let e1 := before e; let e2 := after e
    for (a, b, c) in inputs do
      let (m, v) := run e1 a b c
      if m > 100000 then continue
      let (n, w) := run e2 a b c
      r := { r with runs := r.runs + 1, before := r.before + m, after := r.after + n,
                    slower := r.slower + if n > m then 1 else 0, wrong := r.wrong + if v = w then 0 else 1 }
      if (n + 20) * (r.worst.2 + 20) > (r.worst.1 + 20) * (m + 20) then r := { r with worst := (n, m), seed := seed }
  return r

/-- No run gives another value, and none takes more than one and a half times the steps and 50 more. -/
def Found.good (r : Found) : Bool := r.runs > 50 && r.wrong = 0 && r.worst.1 * 2 ≤ r.worst.2 * 3 + 100

/-! ### Two rules that are wrong -/

/-- `IRExpr.optIndex`, for programs without lists, with another rule for recursions to functions. -/
def optIndexWith (rule : {Γ : List IRTy} → {A B : IRTy} → IRExpr Γ (.arr A B) → IRExpr (A :: .arr A B :: .nat :: Γ) B →
    IRExpr Γ .nat → IRExpr Γ (.arr A B)) {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr Γ A
  | .succ e => .succ (optIndexWith rule e)
  | .natOp o a b => .natOp o (optIndexWith rule a) (optIndexWith rule b)
  | .natCase z s n => .natCase (optIndexWith rule z) (optIndexWith rule s) (optIndexWith rule n)
  | .natFold z s n => .foldFrom (optIndexWith rule z) (optIndexWith rule s) (optIndexWith rule n)
  | .natFoldFun z s n => rule (optIndexWith rule z) (optIndexWith rule s) (optIndexWith rule n)
  | .pair a b => .pair (optIndexWith rule a) (optIndexWith rule b)
  | .fst p => .fst (optIndexWith rule p)
  | .snd p => .snd (optIndexWith rule p)
  | .inl a => .inl (optIndexWith rule a)
  | .inr b => .inr (optIndexWith rule b)
  | .sumCase u v s => .sumCase (optIndexWith rule u) (optIndexWith rule v) (optIndexWith rule s)
  | .lam b => .lam (optIndexWith rule b)
  | .app f u => .app (optIndexWith rule f) (optIndexWith rule u)
  | .letIn e b => .letIn (optIndexWith rule e) (optIndexWith rule b)
  | e => e

/-- The number of turns and the base case are computed inside the new function. -/
def inside {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B)) (s : IRExpr (A :: .arr A B :: .nat :: Γ) B)
    (n : IRExpr Γ .nat) : IRExpr Γ (.arr A B) :=
  match s.passOn (B := B) IRExpr.isCall1 IRPRen.passed 0 .here with
  | none => .natFoldFun z s n
  | some s' => if s'.canLoop then .lam (.foldFrom (.app z.weaken1 (.var .here)) s' n.weaken1) else .natFoldFun z s n

/-- The loop runs to its end although the step does not need the recursive result on some ways. -/
def toTheEnd {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B)) (s : IRExpr (A :: .arr A B :: .nat :: Γ) B)
    (n : IRExpr Γ .nat) : IRExpr Γ (.arr A B) :=
  match s.passOn (B := B) IRExpr.isCall1 IRPRen.passed 0 .here with
  | none => .natFoldFun z s n
  | some s' => .letS n (.letS z.weaken1 (.lam (.foldFrom (.app (.var (.there .here)) (.var .here))
      (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift fun m => .there (.there m))))) (.var (.there (.there .here))))))

/-- `IRExpr.optAll` with that rule. -/
def allWith (rule : {Γ : List IRTy} → {A B : IRTy} → IRExpr Γ (.arr A B) → IRExpr (A :: .arr A B :: .nat :: Γ) B →
    IRExpr Γ .nat → IRExpr Γ (.arr A B)) (e : Program) : Program :=
  (optIndexWith rule (optIndexWith rule e.optCase.simp.simp.simp.optCase.optNat.simp).simp.simp.optNat).simp.optDemand

/-- All passes, and the simplifier and the loop pass once more. -/
def twice (e : Program) : Program :=
  e.optCase.simp.simp.simp.optCase.optNat.simp.optIndex.simp.simp.optNat.optIndex.simp.optIndex.simp.simp.optNat.optIndex.simp.optDemand

#guard (compare (program 5) IRExpr.optAll 150 few).good
#guard (compare (reused 4) IRExpr.optAll 60 few).good
#guard (compare (oneRecursion 3) IRExpr.optAll 50 many).good
#guard !(compare (oneRecursion 3) (allWith inside) 50 many).good
#guard !(compare (oneRecursion 3) (allWith toTheEnd) 50 many).good

end FeijoaTests.RandomPrograms
