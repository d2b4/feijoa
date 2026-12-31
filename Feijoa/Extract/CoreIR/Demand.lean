import Feijoa.Extract.CoreIR.Defs

namespace Feijoa.Extract

/-! ## 8. Values only where they are used (`optDemand`, #592, #599)

`listFold` and `natFold` compute the recursive result before their step, and `letIn` its value before its
body, also for the branches that do not use it. When the value is a recursion of its own, that can take
exponential time. `optDemand` goes from the inside out and

- moves the value of a `letIn` into the branches that use it (`letAt`),
- takes a part of a pair in the branches that build the pair, so that the other part is not computed (`part1`),
- runs a fold over a list to functions from the front (`listFoldFun`), as `optNat` does for `Nat`,
- lets any other fold stop where its step does not use the recursive result (`stopOpt`). -/

/-- The same variable, with one more binder behind the first. -/
def IRMem.under {Δ : List IRTy} {B X : IRTy} : {A : IRTy} → IRMem (B :: Δ) A → IRMem (B :: X :: Δ) A
  | _, .here => .here
  | _, .there m => .there (.there m)

/-- Under one more binder, when `r` puts a variable of type `B` in front: that variable stays in front. -/
def IRRen.liftUnder {Δ Γ : List IRTy} {B X : IRTy} (r : IRRen (B :: Δ) Γ) :
    IRRen (B :: X :: Δ) (X :: Γ)
  | _, .here => .there .here
  | _, .there m => (r m).under

/-! ### Moving a value to its use -/

/-- Compute the delayed value `sup` here, and then `e`, which uses it. -/
def IRExpr.force {Γ Δ : List IRTy} {T A : IRTy} (full : IRRen (T :: Δ) Γ) (sup : IRExpr Δ T)
    (e : IRExpr Γ A) : IRExpr Δ A :=
  .letIn sup (e.rename full)

/-- Move the delayed value `sup` into the branches that use it. `r` drops it from the context and `full`
    keeps it as binder `0`. It never moves into a `lam` or the step of a fold, which may run many times. -/
def IRExpr.sink {T : IRTy} {Γ Δ : List IRTy} {A : IRTy} (r : IRPRen Δ Γ) (full : IRRen (T :: Δ) Γ) :
    IRExpr Γ A → IRExpr Δ T → IRExpr Δ A
  | .succ e, sup => .succ (e.sink r full sup)
  | .fst e, sup => .fst (e.sink r full sup)
  | .snd e, sup => .snd (e.sink r full sup)
  | .inl e, sup => .inl (e.sink r full sup)
  | .inr e, sup => .inr (e.sink r full sup)
  | .natOp o a b, sup => match a.prename r, b.prename r with
    | some a', _ => .natOp o a' (b.sink r full sup)
    | none, some b' => .natOp o (a.sink r full sup) b'
    | none, none => force full sup (.natOp o a b)
  | .pair a b, sup => match a.prename r, b.prename r with
    | some a', _ => .pair a' (b.sink r full sup)
    | none, some b' => .pair (a.sink r full sup) b'
    | none, none => force full sup (.pair a b)
  | .cons a b, sup => match a.prename r, b.prename r with
    | some a', _ => .cons a' (b.sink r full sup)
    | none, some b' => .cons (a.sink r full sup) b'
    | none, none => force full sup (.cons a b)
  | .app a b, sup => match a.prename r, b.prename r with
    | some a', _ => .app a' (b.sink r full sup)
    | none, some b' => .app (a.sink r full sup) b'
    | none, none => force full sup (.app a b)
  | .ite c t e, sup => match c.prename r with
    | some c' => .ite c' (t.sink r full sup) (e.sink r full sup)
    | none => match t.prename r, e.prename r with
      | some t', some e' => .ite (c.sink r full sup) t' e'
      | _, _ => force full sup (.ite c t e)
  | .natCase z s n, sup => match n.prename r with
    | some n' => .natCase (z.sink r full sup) (s.sink r.lift full.liftUnder sup.weaken1) n'
    | none => force full sup (.natCase z s n)
  | .sumCase u v s, sup => match s.prename r with
    | some s' => .sumCase (u.sink r.lift full.liftUnder sup.weaken1) (v.sink r.lift full.liftUnder sup.weaken1) s'
    | none => force full sup (.sumCase u v s)
  | .listCase z c xs, sup => match xs.prename r with
    | some xs' => .listCase (z.sink r full sup)
        (c.sink (IRPRen.lift r.lift) (IRRen.liftUnder full.liftUnder) sup.weaken1.weaken1) xs'
    | none => force full sup (.listCase z c xs)
  | .letIn e b, sup => match e.prename r with
    | some e' => .letIn e' (b.sink r.lift full.liftUnder sup.weaken1)
    | none => force full sup (.letIn e b)
  | e, sup => match e.prename r with
    | some e' => e'
    | none => force full sup e

/-- In how many places `sink` puts the delayed value, and whether some branch goes without it. -/
def IRExpr.asks {Γ Δ : List IRTy} {A : IRTy} (r : IRPRen Δ Γ) : IRExpr Γ A → Nat × Bool
  | .succ e | .fst e | .snd e | .inl e | .inr e => e.asks r
  | .natOp _ a b | .pair a b | .cons a b | .app a b =>
      either (a.prename r).isSome (b.prename r).isSome (a.asks r) (b.asks r)
  | .ite c t e =>
      if (c.prename r).isSome then or2 (t.asks r) (e.asks r)
      else if (t.prename r).isSome && (e.prename r).isSome then c.asks r else (1, false)
  | .natCase z s n => if (n.prename r).isSome then or2 (z.asks r) (s.asks r.lift) else (1, false)
  | .sumCase u v s => if (s.prename r).isSome then or2 (u.asks r.lift) (v.asks r.lift) else (1, false)
  | .listCase z c xs =>
      if (xs.prename r).isSome then or2 (z.asks r) (c.asks (IRPRen.lift r.lift)) else (1, false)
  | .letIn e b => if (e.prename r).isSome then b.asks r.lift else (1, false)
  | e => if (e.prename r).isSome then (0, true) else (1, false)
where
  or2 (x y : Nat × Bool) : Nat × Bool := (x.1 + y.1, x.2 || y.2)
  either (a b : Bool) (x y : Nat × Bool) : Nat × Bool :=
    if a then y else if b then x else (1, false)

/-- A few constructors, projections and binary operations on variables and literals. Computing such an
    expression again costs little, and `n` bounds its depth, so copying it adds little code. -/
def IRExpr.small {Γ : List IRTy} {A : IRTy} : Nat → IRExpr Γ A → Bool
  | _, .var _ | _, .unitLit | _, .bLit _ | _, .nLit _ | _, .nil => true
  | n + 1, .succ e | n + 1, .fst e | n + 1, .snd e | n + 1, .inl e | n + 1, .inr e => e.small n
  | n + 1, .natOp _ a b | n + 1, .pair a b | n + 1, .cons a b => a.small n && b.small n
  | _, _ => false

/-- The context of a `letIn`, with a function that computes the value in place of the value. -/
def IRPRen.delay {Γ : List IRTy} {X : IRTy} : IRPRen (.arr .unit X :: Γ) (X :: Γ)
  | _, .here => none
  | _, .there m => some (.there m)

def IRRen.delay {Γ : List IRTy} {X : IRTy} : IRRen (X :: .arr .unit X :: Γ) (X :: Γ)
  | _, .here => .here
  | _, .there m => .there (.there m)

/-- `let e in b`, with `e` computed only in the branches that use it, if some branch goes without it. For one
    such place, or a small `e`, it stands there. For several, they call a function that computes it, so a
    large `e` is never copied. A variable is put where it is used. -/
def IRExpr.letAt {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A) : IRExpr Γ A :=
  match b.asks IRPRen.drop0 with
  | (_, false) => .letIn e b
  | (n, true) =>
      if n ≤ 1 || e.small 2 then b.sink IRPRen.drop0 (fun m => m) e
      else .letIn (.lam e.weaken1) (b.sink IRPRen.delay IRRen.delay (.app (.var .here) .unitLit))

/-- `f a`, where a written function takes its argument by `letAt`. A small function such as `orb` then
    computes an argument only where it uses it. -/
def IRExpr.betaAt {Γ : List IRTy} {C : IRTy} :
    IRExpr Γ C → {A B : IRTy} → C = .arr A B → IRExpr Γ A → IRExpr Γ B
  | .lam b, _, _, rfl, a => letAt a b
  | .letIn e f, _, _, h, a => letAt e (f.betaAt h a.weaken1)
  | f, _, _, rfl, a => .app f a

def IRExpr.beta {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) : IRExpr Γ B :=
  f.betaAt rfl a

/-- `k e`, with `k` applied where the branches of `e` end. A `let` that `k` leaves without a use goes. -/
def IRExpr.atEnds {A C : IRTy} (k : {Γ : List IRTy} → IRExpr Γ A → IRExpr Γ C) :
    {Γ : List IRTy} → IRExpr Γ A → IRExpr Γ C
  | _, .letIn e b => letAt e (b.atEnds k)
  | _, .ite c t e => .ite c (t.atEnds k) (e.atEnds k)
  | _, .natCase z s n => .natCase (z.atEnds k) (s.atEnds k) n
  | _, .sumCase u v s => .sumCase (u.atEnds k) (v.atEnds k) s
  | _, .listCase z c xs => .listCase (z.atEnds k) (c.atEnds k) xs
  | _, e => k e

def IRExpr.fstOf {Γ : List IRTy} {A B : IRTy} : IRExpr Γ (.pair A B) → IRExpr Γ A
  | .pair a _ => a
  | e => .fst e

def IRExpr.sndOf {Γ : List IRTy} {A B : IRTy} : IRExpr Γ (.pair A B) → IRExpr Γ B
  | .pair _ b => b
  | e => .snd e

def IRExpr.part1 {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : IRExpr Γ A := p.atEnds fstOf
def IRExpr.part2 {Γ : List IRTy} {A B : IRTy} (p : IRExpr Γ (.pair A B)) : IRExpr Γ B := p.atEnds sndOf

/-! ### Folds -/

/-- `listFold`, or `listFoldFun` for a fold to functions whose step is a `lam` (#592). -/
def IRExpr.listFoldOpt {Γ : List IRTy} {A : IRTy} : {B : IRTy} →
    IRExpr Γ B → IRExpr (B :: .list A :: A :: Γ) B → IRExpr Γ (.list A) → IRExpr Γ B
  | .arr _ _, z, c, xs =>
      match c.lamBody? with
      | some body => .listFoldFun z body xs
      | none => .listFold z c xs
  | _, z, c, xs => .listFold z c xs

/-- `e` is the variable with index `i`. -/
def IRExpr.isVar {Γ : List IRTy} {A : IRTy} (i : Nat) : IRExpr Γ A → Bool
  | .var m => m.idx == i
  | _ => false

/-- A branch of a step that uses the recursive result, variable `0`: it is that result, or computes
    something from it. -/
def IRExpr.goOn {Δ : List IRTy} {B : IRTy} (e : IRExpr (B :: Δ) B) : IRExpr Δ B.step :=
  if e.isVar 0 then .inr (.inl .unitLit) else .inr (.inr (.lam e))

/-- The body `e` of a step, as its result where it does not use the recursive one, and with `goOn`
    where it does. It looks for the recursive result, which `r` puts in front, under the case
    splits, conditionals and `let`s that do not use it themselves. The `Bool` says whether there is a
    branch without it, other than for the last step of the fold: `i` is the index of the counter, or of
    the rest of the list, and `0` or the empty list there ends the fold anyway. -/
def IRExpr.early {Δ Γ : List IRTy} {B : IRTy} (i : Nat) (r : IRRen (B :: Δ) Γ) :
    IRExpr Γ B → Bool × IRExpr Δ B.step
  | .ite c t e =>
      match (c.rename r).prename IRPRen.drop0 with
      | some c' =>
          let t' := t.early i r
          let e' := e.early i r
          (t'.1 || e'.1, .ite c' t'.2 e'.2)
      | none => (false, ((IRExpr.ite c t e).rename r).goOn)
  | .natCase z s n =>
      match (n.rename r).prename IRPRen.drop0 with
      | some n' =>
          let z' := z.early i r
          let s' := s.early (i + 1) r.liftUnder
          (z'.1 && !n'.isVar i || s'.1, .natCase z'.2 s'.2 n')
      | none => (false, ((IRExpr.natCase z s n).rename r).goOn)
  | .sumCase u v s =>
      match (s.rename r).prename IRPRen.drop0 with
      | some s' =>
          let u' := u.early (i + 1) r.liftUnder
          let v' := v.early (i + 1) r.liftUnder
          (u'.1 || v'.1, .sumCase u'.2 v'.2 s')
      | none => (false, ((IRExpr.sumCase u v s).rename r).goOn)
  | .listCase z c xs =>
      match (xs.rename r).prename IRPRen.drop0 with
      | some xs' =>
          let z' := z.early i r
          let c' := c.early (i + 2) (IRRen.liftUnder (IRRen.liftUnder r))
          (z'.1 && !xs'.isVar i || c'.1, .listCase z'.2 c'.2 xs')
      | none => (false, ((IRExpr.listCase z c xs).rename r).goOn)
  | .letIn e body =>
      match (e.rename r).prename IRPRen.drop0 with
      | some e' =>
          let body' := body.early (i + 1) r.liftUnder
          (body'.1, .letIn e' body'.2)
      | none => (false, ((IRExpr.letIn e body).rename r).goOn)
  | e =>
      match (e.rename r).prename IRPRen.drop0 with
      | some e' => (true, .inl e')
      | none => (false, (e.rename r).goOn)

/-- A fold whose step does not always need the recursive result, as one that stops where it does not. A
    fold that computes every recursive result first makes a merge written in the usual way take
    exponential time, because the result it does not need is a merge of its own (#592). -/
def IRExpr.stopOpt {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr Γ A
  | .natFold z s n =>
      match s.early 0 (fun m => m) with
      | (true, s') => .natFoldStop z s' n
      | (false, _) => .natFold z s n
  | .listFold z c xs =>
      match c.early 0 (fun m => m) with
      | (true, c') => .listFoldStop z c' xs
      | (false, _) => .listFold z c xs
  | e => e

/-- Compute values only where they are used, from the inside out. -/
def IRExpr.optDemand {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr Γ A
  | .var m => .var m
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ e.optDemand
  | .natOp o a b => .natOp o a.optDemand b.optDemand
  | .ite c t e => .ite c.optDemand t.optDemand e.optDemand
  | .natCase z s n => .natCase z.optDemand s.optDemand n.optDemand
  | .natFold z s n => (IRExpr.natFold z.optDemand s.optDemand n.optDemand).stopOpt
  | .natFoldFun z s n => .natFoldFun z.optDemand s.optDemand n.optDemand
  | .pair a b => .pair a.optDemand b.optDemand
  | .fst p => p.optDemand.part1
  | .snd p => p.optDemand.part2
  | .inl a => .inl a.optDemand
  | .inr b => .inr b.optDemand
  | .sumCase u v s => .sumCase u.optDemand v.optDemand s.optDemand
  | .nil => .nil
  | .cons h t => .cons h.optDemand t.optDemand
  | .listCase z c xs => .listCase z.optDemand c.optDemand xs.optDemand
  | .listFold z c xs => (listFoldOpt z.optDemand c.optDemand xs.optDemand).stopOpt
  | .listFoldFun z c xs => .listFoldFun z.optDemand c.optDemand xs.optDemand
  | .natFoldStop z s n => .natFoldStop z.optDemand s.optDemand n.optDemand
  | .listFoldStop z c xs => .listFoldStop z.optDemand c.optDemand xs.optDemand
  | .lam body => .lam body.optDemand
  | .app f u => beta f.optDemand u.optDemand
  | .letIn e body => letAt e.optDemand body.optDemand

end Feijoa.Extract
