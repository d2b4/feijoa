import Feijoa.Extract.Counting.Defs
import Feijoa.Syntax.Term

/-!
# The terms that a generated counting function is made of (ADR-33)

A `FjExpr` is a program with simple types that has one core term, `FjExpr.quote`, and one surface text
(`Print.lean`). `TermSound.lean` proves that the core term has the value that `FjExpr.eval` computes.
-/

namespace Feijoa.Extract

open Feijoa.Syntax

/-- The functions of `lib/` that a generated function calls. Each has a definition, `StepLib.def`. -/
inductive StepLib : IRTy → Type where
  /-- `Foundations.Naturals.add` and so on. -/
  | op : NatOp → StepLib (.arr .nat (.arr .nat .nat))
  | divMod : StepLib (.arr .nat (.arr .nat (.arr .nat (.arr .nat (.pair .nat .nat)))))
  | powRun : StepLib (.arr .nat (.arr .nat (.pair .nat .nat)))
  | tick (A : IRTy) : StepLib (.arr .nat (.arr (.pair .nat A) (.pair .nat A)))
  | bnd (A B : IRTy) :
      StepLib (.arr (.pair .nat A) (.arr (.arr A (.pair .nat B)) (.pair .nat B)))
  /-- What a step that waits, or not, makes of the result below it. -/
  | resume (A : IRTy) :
      StepLib (.arr (.sum A (.sum .unit (.arr A (.pair .nat A)))) (.arr A (.pair .nat A)))
  | stopTwice (A : IRTy) :
      StepLib (.arr (.pair .nat A) (.arr (.arr .nat (.pair .nat (.sum A (.sum .unit (.arr A (.pair .nat A))))))
        (.arr .nat (.pair .nat A))))
  | stopFold (A : IRTy) :
      StepLib (.arr (.pair .nat A) (.arr (.arr .nat (.pair .nat (.sum A (.sum .unit (.arr A (.pair .nat A))))))
        (.arr .nat (.arr .nat (.pair .nat A)))))
  deriving DecidableEq

/-- Simply typed programs, whose functions are plain functions. -/
inductive FjExpr : List IRTy → IRTy → Type where
  | var {Γ : List IRTy} {A : IRTy} : IRMem Γ A → FjExpr Γ A
  | lib {Γ : List IRTy} {A : IRTy} : StepLib A → FjExpr Γ A
  /-- A definition of the generated module, which has the number `i`. -/
  | named {Γ : List IRTy} {A : IRTy} (i : Nat) : FjExpr [] A → FjExpr Γ A
  | unitLit {Γ : List IRTy} : FjExpr Γ .unit
  | bLit {Γ : List IRTy} : Bool → FjExpr Γ .bool
  | nLit {Γ : List IRTy} : Nat → FjExpr Γ .nat
  | succ {Γ : List IRTy} : FjExpr Γ .nat → FjExpr Γ .nat
  | pair {Γ : List IRTy} {A B : IRTy} : FjExpr Γ A → FjExpr Γ B → FjExpr Γ (.pair A B)
  | fst {Γ : List IRTy} {A B : IRTy} : FjExpr Γ (.pair A B) → FjExpr Γ A
  | snd {Γ : List IRTy} {A B : IRTy} : FjExpr Γ (.pair A B) → FjExpr Γ B
  | inl {Γ : List IRTy} {A B : IRTy} : FjExpr Γ A → FjExpr Γ (.sum A B)
  | inr {Γ : List IRTy} {A B : IRTy} : FjExpr Γ B → FjExpr Γ (.sum A B)
  | nil {Γ : List IRTy} {A : IRTy} : FjExpr Γ (.list A)
  | cons {Γ : List IRTy} {A : IRTy} : FjExpr Γ A → FjExpr Γ (.list A) → FjExpr Γ (.list A)
  | lam {Γ : List IRTy} {A B : IRTy} : FjExpr (A :: Γ) B → FjExpr Γ (.arr A B)
  | app {Γ : List IRTy} {A B : IRTy} : FjExpr Γ (.arr A B) → FjExpr Γ A → FjExpr Γ B
  | ite {Γ : List IRTy} {A : IRTy} : FjExpr Γ .bool → FjExpr Γ A → FjExpr Γ A → FjExpr Γ A
  /-- The step has the recursive result and the counter. -/
  | natRec {Γ : List IRTy} {A : IRTy} :
      FjExpr Γ A → FjExpr (A :: .nat :: Γ) A → FjExpr Γ .nat → FjExpr Γ A
  | sumRec {Γ : List IRTy} {A B C : IRTy} :
      FjExpr (A :: Γ) C → FjExpr (B :: Γ) C → FjExpr Γ (.sum A B) → FjExpr Γ C
  /-- The step has the recursive result, the tail and the head. -/
  | listRec {Γ : List IRTy} {A B : IRTy} :
      FjExpr Γ B → FjExpr (B :: .list A :: A :: Γ) B → FjExpr Γ (.list A) → FjExpr Γ B
  deriving DecidableEq

/-- What a function of `lib/` computes. -/
def StepLib.eval : {A : IRTy} → StepLib A → A.denote
  | _, .op o => o.eval
  | _, .divMod => fun x y q u =>
      natRecS (fun _ q u => (q, u))
        (fun _ ih y q u => match u with | 0 => ih y (q + 1) y | u + 1 => ih y q u) x y q u
  | _, .powRun => fun a n => (powSteps (n + 1) n, natPowHost a n)
  | _, .tick _ => fun n m => (n + m.1, m.2)
  | _, .bnd _ _ => fun m k => (m.1 + (k m.2).1, (k m.2).2)
  | _, .resume _ => resumeS
  | _, .stopTwice _ => stopTwiceS
  | _, .stopFold _ => stopFoldS

namespace FjExpr

variable {Γ : List IRTy}

/-- The variables, from the last. -/
abbrev v0 {A : IRTy} : FjExpr (A :: Γ) A := .var .here
abbrev v1 {A B : IRTy} : FjExpr (B :: A :: Γ) A := .var (.there .here)
abbrev v2 {A B C : IRTy} : FjExpr (C :: B :: A :: Γ) A := .var (.there (.there .here))
abbrev v3 {A B C D : IRTy} : FjExpr (D :: C :: B :: A :: Γ) A := .var (.there (.there (.there .here)))
abbrev v4 {A B C D E : IRTy} : FjExpr (E :: D :: C :: B :: A :: Γ) A := .var (.there (.there (.there (.there .here))))
abbrev v5 {A B C D E F : IRTy} : FjExpr (F :: E :: D :: C :: B :: A :: Γ) A :=
  .var (.there (.there (.there (.there (.there .here)))))
abbrev v6 {A B C D E F G : IRTy} : FjExpr (G :: F :: E :: D :: C :: B :: A :: Γ) A :=
  .var (.there (.there (.there (.there (.there (.there .here))))))

def app2 {A B C : IRTy} (f : FjExpr Γ (.arr A (.arr B C))) (a : FjExpr Γ A) (b : FjExpr Γ B) : FjExpr Γ C :=
  .app (.app f a) b

def natOp (o : NatOp) (a b : FjExpr Γ .nat) : FjExpr Γ .nat := app2 (.lib (.op o)) a b

/-- A call of `tick`. -/
def tickOf {A : IRTy} (n : Nat) (e : FjExpr Γ (.pair .nat A)) : FjExpr Γ (.pair .nat A) :=
  app2 (.lib (.tick A)) (.nLit n) e

/-- A call of `bnd`. -/
def bndOf {A B : IRTy} (e : FjExpr Γ (.pair .nat A)) (k : FjExpr (A :: Γ) (.pair .nat B)) : FjExpr Γ (.pair .nat B) :=
  app2 (.lib (.bnd A B)) e (.lam k)

/-- The number that `e` is written as. -/
def lit? {A : IRTy} : FjExpr Γ A → Option Nat
  | .nLit n => some n
  | _ => none

/-- The steps of a finished run, and its value. -/
def finished? {A B : IRTy} : FjExpr Γ (.pair A B) → Option (Nat × FjExpr Γ B)
  | .pair n v => n.lit?.map (·, v)
  | _ => none

/-- `k` with the value of the finished run `e`, for a value with functions in it. A call of `bnd` would leave out
    the type of the value, and the elaborator would write types into the functions that are not in `core`. -/
def useValue {A B : IRTy} (e : FjExpr Γ (.pair .nat A)) (k : FjExpr (A :: Γ) (.pair .nat B)) : FjExpr Γ (.pair .nat B) :=
  match e.finished? with
  | some (n, v) => tickOf n (.app (.lam k) v)
  | none => bndOf e k

end FjExpr

open FjExpr in
/-- The definition of a function of `lib/`, which calls only functions that come before it. The kernel
    compares it with the one in `lib/`. -/
def StepLib.def : {A : IRTy} → StepLib A → FjExpr [] A
  | _, .op .add => .lam (.lam (.natRec v0 (.succ v0) v1))
  | _, .op .sub => .lam (.natRec (.lam (.nLit 0)) (.lam (.natRec (.succ v2) (.app v3 v1) v0)) v0)
  | _, .op .mul => .lam (.lam (.natRec (.nLit 0) (natOp .add v2 v0) v1))
  | _, .op .pow => .lam (.lam (.natRec (.nLit 1) (natOp .mul v3 v0) v0))
  | _, .op .div => .lam (.lam (.natRec (.nLit 0)
      (.fst (app2 (app2 (.lib .divMod) v3 v1) (.nLit 0) v1)) v0))
  | _, .op .mod => .lam (.lam (.natRec v1
      (natOp .sub v1 (.snd (app2 (app2 (.lib .divMod) v3 v1) (.nLit 0) v1))) v0))
  | _, .divMod => .lam (.natRec (.lam (.lam (.lam (.pair v1 v0))))
      (.lam (.lam (.lam (.natRec (.app (app2 v3 v2 (.succ v1)) v2) (.app (app2 v5 v4 v3) v1) v0)))) v0)
  | _, .powRun => .lam (.lam (.pair (.app (.natRec (.lam (.nLit 0))
      (.lam (.natRec (.nLit 0)
        (natOp .add (.app v3 (natOp .div (.succ v1) (.nLit 2))) (.succ (natOp .mod (.succ v1) (.nLit 2)))) v0))
      (.succ v0)) v0) (natOp .pow v1 v0)))
  | _, .tick _ => .lam (.lam (.pair (natOp .add v1 (.fst v0)) (.snd v0)))
  | _, .bnd _ _ => .lam (.lam (.app (.lam (.pair (natOp .add (.fst v2) (.fst v0)) (.snd v0))) (.app v0 (.snd v1))))
  | _, .resume _ => .lam (.lam (.sumRec (.pair (.nLit 0) v0)
      (.sumRec (.pair (.nLit 0) v2) (.app v0 v2) v0) v1))
  | _, .stopTwice A => .lam (.lam (.lam (.natRec v2
      (tickOf 1 (bndOf (.app v3 v1) (.sumRec (.pair (.nLit 0) v0)
        (bndOf v2 (tickOf 1 (bndOf (.app v6 v4) (app2 (.lib (.resume A)) v0 v1)))) v0))) v0)))
  | _, .stopFold A => .lam (.lam (.lam (.natRec (.lam v3)
      (.lam (tickOf 1 (bndOf (.app v4 v2) (.sumRec (.pair (.nLit 0) v0)
        (.sumRec (.app v4 v3)
          (.natRec
            (bndOf (.app (app2 (.lib (.stopTwice A)) (.var (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
                (.var (.there (.there (.there (.there (.there (.there (.there .here)))))))))
              v5)
              (tickOf 1 (bndOf (.app (.var (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))) v6)
                (app2 (.lib (.resume A)) v0 v1))))
            (bndOf (.app v6 v1) (tickOf 1 (.app v3 v0))) v3) v0) v0)))) v0)))

def FjExpr.eval {Γ : List IRTy} {A : IRTy} : FjExpr Γ A → EnvIR Γ → A.denote
  | .var m, ρ => EnvIR.get m ρ
  | .lib l, _ => l.eval
  | .named _ e, _ => e.eval ()
  | .unitLit, _ => ()
  | .bLit b, _ => b
  | .nLit n, _ => n
  | .succ e, ρ => Nat.succ (e.eval ρ)
  | .pair a b, ρ => (a.eval ρ, b.eval ρ)
  | .fst p, ρ => (p.eval ρ).1
  | .snd p, ρ => (p.eval ρ).2
  | .inl a, ρ => .inl (a.eval ρ)
  | .inr b, ρ => .inr (b.eval ρ)
  | .nil, _ => []
  | .cons h t, ρ => h.eval ρ :: t.eval ρ
  | .lam e, ρ => fun x => e.eval (x, ρ)
  | .app f u, ρ => f.eval ρ (u.eval ρ)
  | .ite c t e, ρ => if c.eval ρ then t.eval ρ else e.eval ρ
  | .natRec z s n, ρ => natRecS (z.eval ρ) (fun k ih => s.eval (ih, k, ρ)) (n.eval ρ)
  | .sumRec u v s, ρ => Sum.casesOn (s.eval ρ) (fun a => u.eval (a, ρ)) (fun b => v.eval (b, ρ))
  | .listRec z f xs, ρ => listRecS (z.eval ρ) (fun h t ih => f.eval (ih, t, h, ρ)) (xs.eval ρ)

/-! ## The core term -/

/-- The core type of a simple type. -/
def IRTy.toTy {d n : Nat} : IRTy → Ty d n
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .sigma A.toTy B.toTy
  | .sum A B => .sum A.toTy B.toTy
  | .list A => .list A.toTy
  | .arr A B => .pi A.toTy B.toTy

/-- Its code in `U 0`, which `tick` and `bnd` take as an argument. -/
def IRTy.toCode {d n : Nat} : IRTy → Tm d n
  | .unit => .cUnit .zero
  | .bool => .cBool .zero
  | .nat => .cNat .zero
  | .pair A B => .cSigma A.toCode B.toCode
  | .sum A B => .cSum A.toCode B.toCode
  | .list A => .cList A.toCode
  | .arr A B => .cPi A.toCode B.toCode

/-- Where the definitions are in the signature. -/
structure StepNames where
  add : DeclId
  sub : DeclId
  mul : DeclId
  div : DeclId
  mod : DeclId
  pow : DeclId
  divMod : DeclId
  powRun : DeclId
  tick : DeclId
  bnd : DeclId
  resume : DeclId
  stopTwice : DeclId
  stopFold : DeclId
  /-- The definition of the generated module that has the number 0. The others follow it. -/
  first : DeclId

def StepNames.op (N : StepNames) : NatOp → DeclId
  | .add => N.add
  | .sub => N.sub
  | .mul => N.mul
  | .div => N.div
  | .mod => N.mod
  | .pow => N.pow

/-- The definition of the generated module that has the number `i`. -/
def StepNames.named (N : StepNames) (i : Nat) : DeclId := N.first + i

def StepLib.quote (N : StepNames) {d n : Nat} : {A : IRTy} → StepLib A → Tm d n
  | _, .op o => .const (N.op o)
  | _, .divMod => .const N.divMod
  | _, .powRun => .const N.powRun
  | _, .tick A => .app (.const N.tick) A.toCode
  | _, .bnd A B => .app (.app (.const N.bnd) A.toCode) B.toCode
  | _, .resume A => .app (.const N.resume) A.toCode
  | _, .stopTwice A => .app (.const N.stopTwice) A.toCode
  | _, .stopFold A => .app (.const N.stopFold) A.toCode

def IRMem.toFin : {Γ : List IRTy} → {A : IRTy} → IRMem Γ A → Fin Γ.length
  | _ :: _, _, .here => ⟨0, Nat.succ_pos _⟩
  | _ :: _, _, .there m => m.toFin.succ

/-- Whether the type of `e` has to be written where `e` is taken apart: a pair whose part is taken, a function
    that is applied, a list that is walked. The kernel cannot infer it there. -/
def FjExpr.needsType {Γ : List IRTy} {A : IRTy} : FjExpr Γ A → Bool
  | .pair _ _ | .lam _ | .cons _ _ => true
  | _ => false

/-- `t`, with its type if `b`. -/
def _root_.Feijoa.Syntax.Tm.withType {d n : Nat} (b : Bool) (A : IRTy) (t : Tm d n) : Tm d n := if b then .ann t A.toTy else t

/-- The core term. `inl`, `inr` and `nil` carry their type, as the elaborator writes them. -/
def FjExpr.quote (N : StepNames) : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → Tm 0 Γ.length
  | _, _, .var m => .var m.toFin
  | _, _, .lib l => l.quote N
  | _, _, .named i _ => .const (N.named i)
  | _, _, .unitLit => .tt
  | _, _, .bLit true => .true
  | _, _, .bLit false => .false
  | _, _, .nLit n => .natLit n
  | _, _, .succ e => .succ (e.quote N)
  | _, _, .pair a b => .pair (a.quote N) (b.quote N)
  | _, _, .fst (A := A) (B := B) p => .fst ((p.quote N).withType p.needsType (.pair A B))
  | _, _, .snd (A := A) (B := B) p => .snd ((p.quote N).withType p.needsType (.pair A B))
  | _, .sum A B, .inl a => .ann (.inl (a.quote N)) (IRTy.sum A B).toTy
  | _, .sum A B, .inr b => .ann (.inr (b.quote N)) (IRTy.sum A B).toTy
  | _, .list A, .nil => .ann .nil (IRTy.list A).toTy
  | _, _, .cons h t => .cons (h.quote N) (t.quote N)
  | _, .arr A _, .lam e => .lam A.toTy (e.quote N)
  | _, _, .app (A := A) (B := B) f u => .app ((f.quote N).withType f.needsType (.arr A B)) (u.quote N)
  | _, A, .ite c t e => .boolRec A.toTy (c.quote N) (t.quote N) (e.quote N)
  | _, A, .natRec z s n => .natRec A.toTy (z.quote N) (s.quote N) (n.quote N)
  | _, C, .sumRec u v s => .sumRec C.toTy (u.quote N) (v.quote N) (s.quote N)
  | _, B, .listRec (A := A) z f xs =>
      .listRec B.toTy (z.quote N) (f.quote N) ((xs.quote N).withType xs.needsType (.list A))

theorem IRMem.idx_lt {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : m.idx < Γ.length := by
  induction m with
  | here => exact Nat.succ_pos _
  | there m ih => exact Nat.succ_lt_succ ih

/-- `quote`, for the program: `n` is the number of variables in scope. A term stores that number at every node, and
    `quote` would count the variables again each time. -/
def FjExpr.core (N : StepNames) : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → (n : Nat) → Γ.length = n → Tm 0 n
  | _, _, .var m, _, h => .var ⟨m.idx, h ▸ m.idx_lt⟩
  | _, _, .lib l, _, _ => l.quote N
  | _, _, .named i _, _, _ => .const (N.named i)
  | _, _, .unitLit, _, _ => .tt
  | _, _, .bLit true, _, _ => .true
  | _, _, .bLit false, _, _ => .false
  | _, _, .nLit n, _, _ => .natLit n
  | _, _, .succ e, n, h => .succ (e.core N n h)
  | _, _, .pair a b, n, h => .pair (a.core N n h) (b.core N n h)
  | _, _, .fst (A := A) (B := B) p, n, h => .fst ((p.core N n h).withType p.needsType (.pair A B))
  | _, _, .snd (A := A) (B := B) p, n, h => .snd ((p.core N n h).withType p.needsType (.pair A B))
  | _, .sum A B, .inl a, n, h => .ann (.inl (a.core N n h)) (IRTy.sum A B).toTy
  | _, .sum A B, .inr b, n, h => .ann (.inr (b.core N n h)) (IRTy.sum A B).toTy
  | _, .list A, .nil, _, _ => .ann .nil (IRTy.list A).toTy
  | _, _, .cons a b, n, h => .cons (a.core N n h) (b.core N n h)
  | _, .arr A _, .lam e, n, h => .lam A.toTy (e.core N (n + 1) (congrArg (· + 1) h))
  | _, _, .app (A := A) (B := B) f u, n, h => .app ((f.core N n h).withType f.needsType (.arr A B)) (u.core N n h)
  | _, A, .ite c t e, n, h => .boolRec A.toTy (c.core N n h) (t.core N n h) (e.core N n h)
  | _, A, .natRec z s i, n, h =>
      .natRec A.toTy (z.core N n h) (s.core N (n + 2) (congrArg (· + 2) h)) (i.core N n h)
  | _, C, .sumRec u v s, n, h =>
      .sumRec C.toTy (u.core N (n + 1) (congrArg (· + 1) h)) (v.core N (n + 1) (congrArg (· + 1) h)) (s.core N n h)
  | _, B, .listRec (A := A) z f xs, n, h =>
      .listRec B.toTy (z.core N n h) (f.core N (n + 3) (congrArg (· + 3) h)) ((xs.core N n h).withType xs.needsType (.list A))

end Feijoa.Extract
