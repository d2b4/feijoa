import Feijoa.Extract.CoreIR.Loops

namespace Feijoa.Extract

/-! ## 10. Simplifying with the uses counted once (`simpFast`)

`IRExpr.simp` decides at each `let` whether its value goes in, and walks the body for it. In a chain of `n` `let`s that is `n`
walks, and each looks at every variable with an index of up to `n`. Here each step gets the uses of all variables together with the
program, and puts them together for the next one, as the occurrence analysis of GHC does. The program that comes out is the same
(`IRExpr.simpFast_eq` in `SimpFastSound.lean`). -/

/-- What a `let` has to know about its variable: how often it occurs, whether it does so at a place that is always computed, and
    whether a `succ` stands right above one of these places. -/
structure Use where
  count : Nat
  direct : Bool
  afterSucc : Bool

/-- Of a variable that does not occur. -/
notation "noUse" => Use.mk 0 false false

def Use.join (a b : Use) : Use := ⟨a.count + b.count, a.direct || b.direct, a.afterSucc || b.afterSucc⟩

/-- The uses of the variables, the newest first. Variables after the end of the list do not occur. -/
abbrev Uses := List Use

def Uses.get : Uses → Nat → Use
  | [], _ => noUse
  | u :: _, 0 => u
  | _ :: us, i + 1 => get us i

def Uses.join : Uses → Uses → Uses
  | [], vs => vs
  | us, [] => us
  | u :: us, v :: vs => u.join v :: join us vs

/-- Without the newest variable. -/
def Uses.tail : Uses → Uses
  | [] => []
  | _ :: us => us

/-- The uses in something that may not be computed, or more than once. -/
def Uses.inside : Uses → Uses
  | [] => []
  | u :: us => { u with direct := false } :: inside us

def IRMem.use (afterSucc : Bool) : {Γ : List IRTy} → {A : IRTy} → IRMem Γ A → Uses
  | _, _, .here => [⟨1, true, afterSucc⟩]
  | _, _, .there m => noUse :: m.use afterSucc

/-- The uses of all variables, as `IRExpr.uses`, `IRExpr.direct` and `IRExpr.hasRoom` find them for one. -/
def IRExpr.allUses {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Uses
  | .var m => m.use false
  | .unitLit | .bLit _ | .nLit _ | .nil => []
  | .succ e => match e with
    | .var m => m.use true
    | e => e.allUses
  | .fst e | .snd e | .inl e | .inr e => e.allUses
  | .natOp _ a b | .pair a b | .cons a b | .app a b => a.allUses.join b.allUses
  | .ite c t e => c.allUses.join (t.allUses.join e.allUses).inside
  | .natCase z s n | .natFoldStop z s n => n.allUses.join (z.allUses.join s.allUses.tail).inside
  | .natFold z s n => (z.allUses.join n.allUses).join s.allUses.tail.tail.inside
  | .natFoldFun z s n => (z.allUses.join (n.allUses.join s.allUses.tail.tail.tail)).inside
  | .sumCase u v s => s.allUses.join (u.allUses.join v.allUses).tail.inside
  | .listCase z c xs | .listFoldStop z c xs => xs.allUses.join (z.allUses.join c.allUses.tail.tail).inside
  | .listFold z c xs => (z.allUses.join xs.allUses).join c.allUses.tail.tail.tail.inside
  | .listFoldFun z c xs => (z.allUses.join (xs.allUses.join c.allUses.tail.tail.tail.tail)).inside
  | .lam b => b.allUses.tail.inside
  | .letIn e b => e.allUses.join b.allUses.tail

/-- An expression with the uses of its variables. If it is a function, `bodies` has the uses in its body, then those in the body of
    that, as long as these are functions too. So an application of it can put the argument in without another walk. -/
structure IRUsed (Γ : List IRTy) (A : IRTy) where
  expr : IRExpr Γ A
  uses : Uses
  bodies : List Uses

def IRUsed.body {Γ : List IRTy} {A X B : IRTy} (f : IRUsed Γ A) (b : IRExpr (X :: Γ) B) : IRUsed (X :: Γ) B :=
  match f.bodies with
  | [] => ⟨b, [], []⟩
  | us :: bs => ⟨b, us, bs⟩

def IRUsed.lam {Γ : List IRTy} {A B : IRTy} (b : IRUsed (A :: Γ) B) : IRUsed Γ (.arr A B) :=
  ⟨.lam b.expr, b.uses.tail.inside, b.uses :: b.bodies⟩

def IRExpr.used {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRUsed Γ A
  | .lam b => b.used.lam
  | e => ⟨e, e.allUses, []⟩

/-- `IRExpr.goesIn` for a variable with these uses. -/
def IRExpr.goesTo {Γ : List IRTy} {X : IRTy} (e : IRExpr Γ X) (u : Use) : Bool :=
  u.count = 0 || e.isAtom || (u.count = 1 && (e.isValue || u.direct)) || (e.isNext && !u.afterSucc)

namespace IRUsed

def letU {Γ : List IRTy} {X A : IRTy} (e : IRUsed Γ X) (b : IRUsed (X :: Γ) A) : IRUsed Γ A :=
  if e.expr.goesTo (b.uses.get 0) then (b.expr.subst (IRSub.one e.expr)).used
  else ⟨.letIn e.expr b.expr, e.uses.join b.uses.tail, []⟩

def etaU {Γ : List IRTy} {A B : IRTy} (b : IRUsed (A :: Γ) B) : IRUsed Γ (.arr A B) :=
  match b.expr.eta with
  | .lam _ => b.lam
  | r => r.used

def fstU {Γ : List IRTy} {A B : IRTy} (p : IRUsed Γ (.pair A B)) : IRUsed Γ A :=
  match p.expr with
  | .pair a b => if b.isValue then a.used else ⟨.fst p.expr, p.uses, []⟩
  | _ => ⟨.fst p.expr, p.uses, []⟩

def sndU {Γ : List IRTy} {A B : IRTy} (p : IRUsed Γ (.pair A B)) : IRUsed Γ B :=
  match p.expr with
  | .pair a b => if a.isValue then b.used else ⟨.snd p.expr, p.uses, []⟩
  | _ => ⟨.snd p.expr, p.uses, []⟩

def appU {Γ : List IRTy} {A B : IRTy} (f : IRUsed Γ (.arr A B)) (a : IRUsed Γ A) : IRUsed Γ B :=
  match f.expr.lamBody? with
  | some b => letU a (f.body b)
  | none => ⟨.app f.expr a.expr, f.uses.join a.uses, []⟩

def app2U {Γ : List IRTy} {A B C : IRTy} (f : IRUsed Γ (.arr A (.arr B C))) (e : IRUsed Γ A) (a : IRUsed Γ B) :
    IRUsed Γ C :=
  match f.expr.lamBody? with
  | some g => match g.lamBody? with
    | some b =>
        let us := ((f.body g).body b).uses
        if a.expr.goesTo (us.get 0) && e.expr.goesTo (us.get 1) then (b.subst (IRSub.two a.expr e.expr)).used
        else appU (letU e (f.body g)) a
    | none => appU (letU e (f.body g)) a
  | none => ⟨.app (.app f.expr e.expr) a.expr, (f.uses.join e.uses).join a.uses, []⟩

def sumU {Γ : List IRTy} {A B : IRTy} : {C : IRTy} →
    IRUsed (A :: Γ) C → IRUsed (B :: Γ) C → IRUsed Γ (.sum A B) → IRUsed Γ C
  | .sum A' B', u, v, s =>
      match A.same A', B.same B' with
      | some ⟨h⟩, some ⟨h'⟩ =>
          if IRExpr.sumS.same (h ▸ u.expr) true && IRExpr.sumS.same (h' ▸ v.expr) false then h ▸ h' ▸ s else split u v s
      | _, _ => split u v s
  | _, u, v, s => split u v s
where
  split {C : IRTy} (u : IRUsed (A :: Γ) C) (v : IRUsed (B :: Γ) C) (s : IRUsed Γ (.sum A B)) : IRUsed Γ C :=
    ⟨.sumCase u.expr v.expr s.expr, s.uses.join (u.uses.join v.uses).tail.inside, []⟩

def natU {Γ : List IRTy} {C : IRTy} (z : IRUsed Γ C) (s : IRUsed (.nat :: Γ) C) (n : IRUsed Γ .nat) : IRUsed Γ C :=
  match IRTy.nat.same C with
  | some ⟨h⟩ => if z.expr.isNatBack s.expr then h ▸ n else split
  | none => split
where
  split : IRUsed Γ C := ⟨.natCase z.expr s.expr n.expr, n.uses.join (z.uses.join s.uses.tail).inside, []⟩

def succU {Γ : List IRTy} (e : IRUsed Γ .nat) : IRUsed Γ .nat :=
  match e.expr with
  | .var m => ⟨.succ (.var m), m.use true, []⟩
  | _ => ⟨.succ e.expr, e.uses, []⟩

end IRUsed

open IRUsed in
/-- `IRExpr.simp`, with the uses of the variables in the result. -/
def IRExpr.simpU {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRUsed Γ A
  | .var m => ⟨.var m, m.use false, []⟩
  | .unitLit => ⟨.unitLit, [], []⟩
  | .bLit b => ⟨.bLit b, [], []⟩
  | .nLit n => ⟨.nLit n, [], []⟩
  | .succ e => succU e.simpU
  | .natOp o a b => match a.simpU, b.simpU with
    | ⟨a, ua, _⟩, ⟨b, ub, _⟩ => ⟨.natOp o a b, ua.join ub, []⟩
  | .ite c t e => match c.simpU, t.simpU, e.simpU with
    | ⟨c, uc, _⟩, ⟨t, ut, _⟩, ⟨e, ue, _⟩ => ⟨.ite c t e, uc.join (ut.join ue).inside, []⟩
  | .natCase z s n => natU z.simpU s.simpU n.simpU
  | .natFold z s n => match z.simpU, s.simpU, n.simpU with
    | ⟨z, uz, _⟩, ⟨s, us, _⟩, ⟨n, un, _⟩ => ⟨.natFold z s n, (uz.join un).join us.tail.tail.inside, []⟩
  | .natFoldFun z s n => match z.simpU, s.simpU, n.simpU with
    | ⟨z, uz, _⟩, ⟨s, us, _⟩, ⟨n, un, _⟩ => ⟨.natFoldFun z s n, (uz.join (un.join us.tail.tail.tail)).inside, []⟩
  | .pair a b => match a.simpU, b.simpU with
    | ⟨a, ua, _⟩, ⟨b, ub, _⟩ => ⟨.pair a b, ua.join ub, []⟩
  | .fst p => fstU p.simpU
  | .snd p => sndU p.simpU
  | .inl a => match a.simpU with
    | ⟨a, ua, _⟩ => ⟨.inl a, ua, []⟩
  | .inr b => match b.simpU with
    | ⟨b, ub, _⟩ => ⟨.inr b, ub, []⟩
  | .sumCase u v s => sumU u.simpU v.simpU s.simpU
  | .nil => ⟨.nil, [], []⟩
  | .cons h t => match h.simpU, t.simpU with
    | ⟨h, uh, _⟩, ⟨t, ut, _⟩ => ⟨.cons h t, uh.join ut, []⟩
  | .listCase z c xs => match z.simpU, c.simpU, xs.simpU with
    | ⟨z, uz, _⟩, ⟨c, uc, _⟩, ⟨xs, ux, _⟩ => ⟨.listCase z c xs, ux.join (uz.join uc.tail.tail).inside, []⟩
  | .listFold z c xs => match z.simpU, c.simpU, xs.simpU with
    | ⟨z, uz, _⟩, ⟨c, uc, _⟩, ⟨xs, ux, _⟩ => ⟨.listFold z c xs, (uz.join ux).join uc.tail.tail.tail.inside, []⟩
  | .listFoldFun z c xs => match z.simpU, c.simpU, xs.simpU with
    | ⟨z, uz, _⟩, ⟨c, uc, _⟩, ⟨xs, ux, _⟩ => ⟨.listFoldFun z c xs, (uz.join (ux.join uc.tail.tail.tail.tail)).inside, []⟩
  | .natFoldStop z s n => match z.simpU, s.simpU, n.simpU with
    | ⟨z, uz, _⟩, ⟨s, us, _⟩, ⟨n, un, _⟩ => ⟨.natFoldStop z s n, un.join (uz.join us.tail).inside, []⟩
  | .listFoldStop z c xs => match z.simpU, c.simpU, xs.simpU with
    | ⟨z, uz, _⟩, ⟨c, uc, _⟩, ⟨xs, ux, _⟩ => ⟨.listFoldStop z c xs, ux.join (uz.join uc.tail.tail).inside, []⟩
  | .lam b => etaU b.simpU
  | .app (.app f e) a => app2U f.simpU e.simpU a.simpU
  | .app f u => appU f.simpU u.simpU
  | .letIn e b => letU e.simpU b.simpU

def IRExpr.simpFast {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : IRExpr Γ A := e.simpU.expr

def IRExpr.optAll {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : IRExpr Γ A :=
  e.optCase.simpFast.simpFast.simpFast.optCase.optNat.simpFast.optIndex.simpFast.simpFast.optNat.optIndex.simpFast.optDemand

end Feijoa.Extract
