import Feijoa.Extract.Counting.TermDefs

/-!
# From a counting program to the definitions of a module (ADR-33)

`ExtractedProg.stepTerm` turns the function that counts a program (`Defs.lean`) into a `FjExpr`. Each loop
becomes a definition of its own, so that an author can state a theorem about it. Its arguments are the
variables that the loop reads and the value that it runs over.
-/

namespace Feijoa.Extract

/-! ## Giving a loop a name -/

/-- The variables that `e` reads, as the binary digits of a number. -/
def FjExpr.reads : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → Nat
  | _, _, .var m => 1 <<< m.idx
  | _, _, .lib _ | _, _, .named _ _ | _, _, .unitLit | _, _, .bLit _ | _, _, .nLit _ | _, _, .nil => 0
  | _, _, .succ e | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e => e.reads
  | _, _, .lam e => e.reads >>> 1
  | _, _, .pair a b | _, _, .cons a b | _, _, .app a b => a.reads ||| b.reads
  | _, _, .ite a b c => a.reads ||| b.reads ||| c.reads
  | _, _, .natRec z s n => z.reads ||| s.reads >>> 2 ||| n.reads
  | _, _, .sumRec u v s => u.reads >>> 1 ||| v.reads >>> 1 ||| s.reads
  | _, _, .listRec z f xs => z.reads ||| f.reads >>> 3 ||| xs.reads

/-- Some of the variables of a context, in order. -/
inductive Keep : List IRTy → List IRTy → Type where
  | nil : Keep [] []
  | keep {Δ Γ : List IRTy} {A : IRTy} : Keep Δ Γ → Keep (A :: Δ) (A :: Γ)
  | drop {Δ Γ : List IRTy} {A : IRTy} : Keep Δ Γ → Keep Δ (A :: Γ)

/-- The variables whose binary digit in `mask` is one. -/
def Keep.of : (Γ : List IRTy) → (mask : Nat) → (Δ : List IRTy) × Keep Δ Γ
  | [], _ => ⟨[], .nil⟩
  | _ :: Γ, mask =>
      let k := Keep.of Γ (mask >>> 1)
      if mask % 2 = 1 then ⟨_, .keep k.2⟩ else ⟨_, .drop k.2⟩

/-- Where a variable is among those that are kept. -/
def Keep.find : {Δ Γ : List IRTy} → {A : IRTy} → Keep Δ Γ → IRMem Γ A → Option (IRMem Δ A)
  | _, _, _, .keep _, .here => some .here
  | _, _, _, .keep k, .there m => (k.find m).map .there
  | _, _, _, .drop _, .here => none
  | _, _, _, .drop k, .there m => k.find m

/-- A renaming that not every variable has. -/
abbrev PartRen (Δ Γ : List IRTy) := {A : IRTy} → IRMem Γ A → Option (IRMem Δ A)

def PartRen.lift {Δ Γ : List IRTy} {B : IRTy} (r : PartRen Δ Γ) : PartRen (B :: Δ) (B :: Γ)
  | _, .here => some .here
  | _, .there m => (r m).map .there

/-- `e` in a smaller context, if it reads no variable that is missing there. -/
def FjExpr.restrict : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → {Δ : List IRTy} → PartRen Δ Γ →
    Option (FjExpr Δ A)
  | _, _, .var m => fun r => (r m).map .var
  | _, _, .lib l => fun _ => some (.lib l)
  | _, _, .named i e => fun _ => some (.named i e)
  | _, _, .unitLit => fun _ => some .unitLit
  | _, _, .bLit b => fun _ => some (.bLit b)
  | _, _, .nLit n => fun _ => some (.nLit n)
  | _, _, .nil => fun _ => some .nil
  | _, _, .succ e => fun r => (e.restrict r).map .succ
  | _, _, .fst e => fun r => (e.restrict r).map .fst
  | _, _, .snd e => fun r => (e.restrict r).map .snd
  | _, _, .inl e => fun r => (e.restrict r).map .inl
  | _, _, .inr e => fun r => (e.restrict r).map .inr
  | _, _, .lam e => fun r => (e.restrict r.lift).map .lam
  | _, _, .pair a b => fun r =>
      match a.restrict r, b.restrict r with | some a, some b => some (a.pair b) | _, _ => none
  | _, _, .cons a b => fun r =>
      match a.restrict r, b.restrict r with | some a, some b => some (a.cons b) | _, _ => none
  | _, _, .app a b => fun r =>
      match a.restrict r, b.restrict r with | some a, some b => some (a.app b) | _, _ => none
  | _, _, .ite a b c => fun r =>
      match a.restrict r, b.restrict r, c.restrict r with
      | some a, some b, some c => some (a.ite b c)
      | _, _, _ => none
  | _, _, .natRec z s n => fun r =>
      match z.restrict r, s.restrict (PartRen.lift (PartRen.lift r)), n.restrict r with
      | some z, some s, some n => some (z.natRec s n)
      | _, _, _ => none
  | _, _, .sumRec u v s => fun r =>
      match u.restrict (PartRen.lift r), v.restrict (PartRen.lift r), s.restrict r with
      | some u, some v, some s => some (u.sumRec v s)
      | _, _, _ => none
  | _, _, .listRec z f xs => fun r =>
      match z.restrict r, f.restrict (PartRen.lift (PartRen.lift (PartRen.lift r))), xs.restrict r with
      | some z, some f, some xs => some (z.listRec f xs)
      | _, _, _ => none

/-- The type of a function that takes the variables of a context, the last of them last. -/
def arrows : List IRTy → IRTy → IRTy
  | [], B => B
  | A :: Δ, B => arrows Δ (.arr A B)

def FjExpr.lams : {Δ : List IRTy} → {B : IRTy} → FjExpr Δ B → FjExpr [] (arrows Δ B)
  | [], _, e => e
  | _ :: _, _, e => e.lam.lams

/-- Apply `f` to the variables that are kept. -/
def Keep.apps : {Δ Γ Θ : List IRTy} → {B : IRTy} → Keep Δ Γ → ({A : IRTy} → IRMem Γ A → IRMem Θ A) →
    FjExpr Θ (arrows Δ B) → FjExpr Θ B
  | _, _, _, _, .nil => fun _ f => f
  | _, _, _, _, .keep k => fun w f => .app (k.apps (fun m => w (.there m)) f) (.var (w .here))
  | _, _, _, _, .drop k => fun w f => k.apps (fun m => w (.there m)) f

/-- The function `fun x => body`, as the definition with the number `i`, applied to the variables that it
    reads. -/
def FjExpr.define {Γ : List IRTy} {A B : IRTy} (i : Nat) (body : FjExpr (A :: Γ) B) : FjExpr Γ (.arr A B) :=
  let k := Keep.of Γ (body.reads >>> 1)
  match body.restrict (PartRen.lift k.2.find) with
  | some b => k.2.apps (fun m => m) (.named i b.lam.lams)
  | none => .lam body

/-! ## The translation -/

/-- A place in `Δ` for each variable of a counting program. The type there is worked out once and passed in, so
    that `StepRen.there` need not do it again under every binder. -/
abbrev StepRen (Δ Γ : List IRTy) := {A : IRTy} → IRMem Γ A → (B : IRTy) → A.withSteps = B → IRMem Δ B

def StepRen.there {Δ Γ : List IRTy} {X : IRTy} (r : StepRen Δ Γ) : StepRen (X :: Δ) Γ :=
  fun m B h => .there (r m B h)

def StepRen.lift {Δ Γ : List IRTy} {X : IRTy} (r : StepRen Δ Γ) : StepRen (X.withSteps :: Δ) (X :: Γ)
  | _, .here, _, h => h ▸ .here
  | _, .there m, B, h => .there (r m B h)

open FjExpr in
/-- The term, and the number of the next definition. -/
def StepExpr.term : {m : StepMode} → {Γ : List IRTy} → {A : IRTy} → StepExpr m Γ A → {Δ : List IRTy} →
    StepRen Δ Γ → Nat → FjExpr Δ (m.ty A) × Nat
  | _, _, _, .var m => fun r i => (.var (r m _ rfl), i)
  | _, _, _, .unitLit => fun _ i => (.unitLit, i)
  | _, _, _, .bLit b => fun _ i => (.bLit b, i)
  | _, _, _, .nLit n => fun _ i => (.nLit n, i)
  | _, _, _, .nil => fun _ i => (.nil, i)
  | _, _, _, .succ e => fun r i => let a := e.term r i; (.succ a.1, a.2)
  | _, _, _, .fst e => fun r i => let a := e.term r i; (.fst a.1, a.2)
  | _, _, _, .snd e => fun r i => let a := e.term r i; (.snd a.1, a.2)
  | _, _, _, .inl e => fun r i => let a := e.term r i; (.inl a.1, a.2)
  | _, _, _, .inr e => fun r i => let a := e.term r i; (.inr a.1, a.2)
  | _, _, _, .natOp o a b => fun r i =>
      let a := a.term r i; let b := b.term r a.2; (.natOp o a.1 b.1, b.2)
  | _, _, _, .powRun a n => fun r i => let a := a.term r i; let n := n.term r a.2; (app2 (.lib .powRun) a.1 n.1, n.2)
  | _, _, _, .pair a b => fun r i => let a := a.term r i; let b := b.term r a.2; (.pair a.1 b.1, b.2)
  | _, _, _, .cons a b => fun r i => let a := a.term r i; let b := b.term r a.2; (.cons a.1 b.1, b.2)
  | _, _, _, .lam e => fun r i => let a := e.term r.lift i; (.lam a.1, a.2)
  | _, _, _, .ret n v => fun r i => let a := v.term r i; (.pair (.nLit n) a.1, a.2)
  | _, _, _, .ofPair p => fun r i => p.term r i
  | _, _, _, .tick n e => fun r i => let a := e.term r i; (tickOf n a.1, a.2)
  | _, _, _, .bnd (A := A) e k => fun r i =>
      -- The definitions get their numbers in the order in which `FjExpr.needs` finds them.
      if e.isRet && A.hasFun then let b := k.term r.lift i; let a := e.term r b.2; (useValue a.1 b.1, a.2)
      else let a := e.term r i; let b := k.term r.lift a.2; (bndOf a.1 b.1, b.2)
  | _, _, _, .ren q e => fun r i => e.term (fun m => r (q.get m)) i
  | _, _, _, .app f u => fun r i => let a := f.term r i; let b := u.term r a.2; (.app a.1 b.1, b.2)
  | _, _, _, .ite c t e => fun r i =>
      let c := c.term r i; let t := t.term r c.2; let e := e.term r t.2; (.ite c.1 t.1 e.1, e.2)
  | _, _, _, .natCase z s n => fun r i =>
      let n := n.term r i; let z := z.term r n.2
      let s := s.term (Δ := _ :: .nat :: _) (StepRen.there (StepRen.lift r)) z.2
      (.natRec z.1 s.1 n.1, s.2)
  | _, _, _, .sumCase u v s => fun r i =>
      let s := s.term r i; let u := u.term r.lift s.2; let v := v.term r.lift u.2; (.sumRec u.1 v.1 s.1, v.2)
  | _, _, _, .listCase z f xs => fun r i =>
      let xs := xs.term r i; let z := z.term r xs.2
      let f := f.term (Δ := _ :: .list _ :: _ :: _)
        (StepRen.there (StepRen.lift (X := .list _) (StepRen.lift r))) z.2
      (.listRec z.1 f.1 xs.1, f.2)
  | _, _, _, .natFun z s n => fun r i =>
      let n := n.term r i
      let z := z.term (Δ := .nat :: _) (StepRen.there r) n.2
      let s := s.term (StepRen.lift (StepRen.lift (X := .arr _ _) (StepRen.lift (X := .nat) (StepRen.there r)))) z.2
      (.app (define s.2 (.natRec z.1 (.lam s.1) v0)) n.1, s.2 + 1)
  | _, _, _, .listFun (A := A) z s xs => fun r i =>
      let xs := xs.term r i
      let z := z.term (Δ := (IRTy.list A).withSteps :: _) (StepRen.there r) xs.2
      let s := s.term (StepRen.lift (StepRen.lift (X := .arr _ _) (StepRen.lift (X := .list A)
        (StepRen.lift (X := A) (StepRen.there r))))) z.2
      (.app (define s.2 (.listRec z.1 (.lam s.1) v0)) xs.1, s.2 + 1)
  | _, _, _, .natRec z s n => fun r i =>
      let n := n.term r i
      let z := z.term (Δ := .nat :: _) (StepRen.there r) n.2
      let s := s.term (StepRen.lift (X := .pair .nat _) (StepRen.lift (X := .nat) (StepRen.there r))) z.2
      (.app (define s.2 (.natRec z.1 s.1 v0)) n.1, s.2 + 1)
  | _, _, _, .listRec (A := A) z s xs => fun r i =>
      let xs := xs.term r i
      let z := z.term (Δ := (IRTy.list A).withSteps :: _) (StepRen.there r) xs.2
      let s := s.term (StepRen.lift (X := .pair .nat _) (StepRen.lift (X := .list A)
        (StepRen.lift (X := A) (StepRen.there r)))) z.2
      (.app (define s.2 (.listRec z.1 s.1 v0)) xs.1, s.2 + 1)
  | _, _, _, .stopFold z s n => fun r i =>
      let n := n.term r i
      let z := z.term (Δ := .nat :: _) (StepRen.there r) n.2
      let s := s.term (StepRen.lift (X := .nat) (StepRen.there r)) z.2
      (.app (define s.2 (app2 (app2 (.lib (.stopFold _)) z.1 (.lam s.1)) v0 (.nLit 1000000))) n.1, s.2 + 1)

/-- The type of a function that counts. -/
def stepFunTy : List IRTy → IRTy → IRTy
  | [], B => .pair .nat B.withSteps
  | A :: ins, B => .arr A.withSteps (stepFunTy ins B)

/-- A function that counts, applied to all its arguments. -/
def runStepFun : (ins : List IRTy) → {B : IRTy} → (stepFunTy ins B).denote → EnvS ins → Nat × B.withSteps.denote
  | [], _, v, _ => v
  | _ :: ins, _, f, (a, as) => runStepFun ins (f a) as

def StepFun.term : {Γ ins : List IRTy} → {B : IRTy} → StepFun Γ ins B → {Δ : List IRTy} → StepRen Δ Γ →
    FjExpr Δ (stepFunTy ins B) × Nat
  | _, _, _, .body e => fun r => e.term r 0
  | _, _, _, .arg f => fun r => let a := f.term r.lift; (.lam a.1, a.2)

/-- **The definitions of the module that counts `p`.** The last is the function itself. -/
def ExtractedProg.stepTerm (p : ExtractedProg) :
    FjExpr [] (stepFunTy (p.sig.inputs.map DataTy.toIR) p.sig.output.toIR) × Nat :=
  p.stepFun.term (Δ := []) fun m _ _ => nomatch m

end Feijoa.Extract
