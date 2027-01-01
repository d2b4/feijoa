import Feijoa.Extract.CoreIR.Demand

namespace Feijoa.Extract

/-! ## 9. Recursions over the numbers below `n` (`optIndex`) -/

/-! ### Values put where they are used -/

/-- What each variable of `Γ` becomes. -/
abbrev IRSub (Δ Γ : List IRTy) := ∀ {A : IRTy}, IRMem Γ A → IRExpr Δ A

def IRSub.lift {Δ Γ : List IRTy} {B : IRTy} (σ : IRSub Δ Γ) : IRSub (B :: Δ) (B :: Γ)
  | _, .here => .var .here
  | _, .there m => (σ m).weaken1

def IRExpr.subst {Δ Γ : List IRTy} {A : IRTy} (σ : IRSub Δ Γ) : IRExpr Γ A → IRExpr Δ A
  | .var m => σ m
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ (e.subst σ)
  | .natOp o a b => .natOp o (a.subst σ) (b.subst σ)
  | .ite c t e => .ite (c.subst σ) (t.subst σ) (e.subst σ)
  | .natCase z s n => .natCase (z.subst σ) (s.subst σ.lift) (n.subst σ)
  | .natFold z s n => .natFold (z.subst σ) (s.subst (IRSub.lift σ.lift)) (n.subst σ)
  | .natFoldFun z s n => .natFoldFun (z.subst σ) (s.subst (IRSub.lift (IRSub.lift σ.lift))) (n.subst σ)
  | .pair a b => .pair (a.subst σ) (b.subst σ)
  | .fst p => .fst (p.subst σ)
  | .snd p => .snd (p.subst σ)
  | .inl a => .inl (a.subst σ)
  | .inr b => .inr (b.subst σ)
  | .sumCase u v s => .sumCase (u.subst σ.lift) (v.subst σ.lift) (s.subst σ)
  | .nil => .nil
  | .cons h t => .cons (h.subst σ) (t.subst σ)
  | .listCase z c xs => .listCase (z.subst σ) (c.subst (IRSub.lift σ.lift)) (xs.subst σ)
  | .listFold z c xs => .listFold (z.subst σ) (c.subst (IRSub.lift (IRSub.lift σ.lift))) (xs.subst σ)
  | .listFoldFun z c xs =>
      .listFoldFun (z.subst σ) (c.subst (IRSub.lift (IRSub.lift (IRSub.lift σ.lift)))) (xs.subst σ)
  | .natFoldStop z s n => .natFoldStop (z.subst σ) (s.subst σ.lift) (n.subst σ)
  | .listFoldStop z c xs => .listFoldStop (z.subst σ) (c.subst (IRSub.lift σ.lift)) (xs.subst σ)
  | .lam b => .lam (b.subst σ.lift)
  | .app f u => .app (f.subst σ) (u.subst σ)
  | .letIn e b => .letIn (e.subst σ) (b.subst σ.lift)

def IRSub.one {Γ : List IRTy} {X : IRTy} (e : IRExpr Γ X) : IRSub Γ (X :: Γ)
  | _, .here => e
  | _, .there m => .var m

def IRSub.two {Γ : List IRTy} {X Y : IRTy} (a : IRExpr Γ Y) (e : IRExpr Γ X) : IRSub Γ (Y :: X :: Γ)
  | _, .here => a
  | _, .there .here => e
  | _, .there (.there m) => .var m

/-- Whether the variable has the index `i`. It stops at the smaller of the two numbers. -/
def IRMem.isAt : {Γ : List IRTy} → {A : IRTy} → IRMem Γ A → Nat → Bool
  | _ :: _, _, .here, 0 => true
  | _ :: _, _, .here, _ + 1 | _ :: _, _, .there _, 0 => false
  | _ :: _, _, .there m, i + 1 => m.isAt i

/-- How often the variable with index `i` occurs. -/
def IRExpr.uses {Γ : List IRTy} {A : IRTy} (i : Nat) : IRExpr Γ A → Nat
  | .var m => if m.isAt i then 1 else 0
  | .unitLit | .bLit _ | .nLit _ | .nil => 0
  | .succ e | .fst e | .snd e | .inl e | .inr e => e.uses i
  | .natOp _ a b | .pair a b | .cons a b | .app a b => a.uses i + b.uses i
  | .ite c t e => c.uses i + t.uses i + e.uses i
  | .natCase z s n => z.uses i + s.uses (i + 1) + n.uses i
  | .natFold z s n => z.uses i + s.uses (i + 2) + n.uses i
  | .natFoldFun z s n => z.uses i + s.uses (i + 3) + n.uses i
  | .sumCase u v s => u.uses (i + 1) + v.uses (i + 1) + s.uses i
  | .listCase z c xs => z.uses i + c.uses (i + 2) + xs.uses i
  | .listFold z c xs => z.uses i + c.uses (i + 3) + xs.uses i
  | .listFoldFun z c xs => z.uses i + c.uses (i + 4) + xs.uses i
  | .natFoldStop z s n => z.uses i + s.uses (i + 1) + n.uses i
  | .listFoldStop z c xs => z.uses i + c.uses (i + 2) + xs.uses i
  | .lam b => b.uses (i + 1)
  | .letIn e b => e.uses i + b.uses (i + 1)

/-- An expression that takes no work to compute: a variable, a literal, a function or a pair of these. -/
def IRExpr.isValue {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Bool
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil | .lam _ => true
  | .pair a b => a.isValue && b.isValue
  | .inl a | .inr a => a.isValue
  | _ => false

def IRExpr.isAtom {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Bool
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => true
  | _ => false

/-- A function that is written out. -/
def IRExpr.isLam {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Bool
  | .lam _ => true
  | _ => false

/-- The number after an atom. -/
def IRExpr.isNext {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Bool
  | .succ e => e.isAtom
  | _ => false

/-- How many `succ` may stand above a variable when a value that begins with `succ` is copied there. -/
notation "succRoom" => (1 : Nat)

/-- Whether one more `succ` fits at each place of the variable `i`, where at most `succRoom` of them follow each other.
    `k` is what the `succ` right above leave of it. -/
def IRExpr.hasRoom {Γ : List IRTy} {A : IRTy} (i k : Nat) : IRExpr Γ A → Bool
  | .var m => if k = 0 then !m.isAt i else true
  | .unitLit | .bLit _ | .nLit _ | .nil => true
  | .succ e => e.hasRoom i (k - 1)
  | .fst e | .snd e | .inl e | .inr e => e.hasRoom i succRoom
  | .natOp _ a b | .pair a b | .cons a b | .app a b => a.hasRoom i succRoom && b.hasRoom i succRoom
  | .ite c t e => c.hasRoom i succRoom && t.hasRoom i succRoom && e.hasRoom i succRoom
  | .natCase z s n | .natFoldStop z s n =>
      z.hasRoom i succRoom && s.hasRoom (i + 1) succRoom && n.hasRoom i succRoom
  | .natFold z s n => z.hasRoom i succRoom && s.hasRoom (i + 2) succRoom && n.hasRoom i succRoom
  | .natFoldFun z s n => z.hasRoom i succRoom && s.hasRoom (i + 3) succRoom && n.hasRoom i succRoom
  | .sumCase u v s => u.hasRoom (i + 1) succRoom && v.hasRoom (i + 1) succRoom && s.hasRoom i succRoom
  | .listCase z c xs | .listFoldStop z c xs =>
      z.hasRoom i succRoom && c.hasRoom (i + 2) succRoom && xs.hasRoom i succRoom
  | .listFold z c xs => z.hasRoom i succRoom && c.hasRoom (i + 3) succRoom && xs.hasRoom i succRoom
  | .listFoldFun z c xs => z.hasRoom i succRoom && c.hasRoom (i + 4) succRoom && xs.hasRoom i succRoom
  | .lam b => b.hasRoom (i + 1) succRoom
  | .letIn e b => e.hasRoom i succRoom && b.hasRoom (i + 1) succRoom

/-- The size, up to a limit. -/
def IRExpr.fits {Γ : List IRTy} {A : IRTy} : Nat → IRExpr Γ A → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.fits n
    | .natOp _ a b | .pair a b | .cons a b | .app a b => a.fits n && b.fits n
    | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => true
    | _ => false

/-- Whether the variable `i` occurs at a place that is always computed, and once: not in a function, a branch or the
    step of a recursion. -/
def IRExpr.direct {Γ : List IRTy} {A : IRTy} (i : Nat) : IRExpr Γ A → Bool
  | .var m => m.isAt i
  | .succ e | .fst e | .snd e | .inl e | .inr e => e.direct i
  | .natOp _ a b | .pair a b | .cons a b | .app a b => a.direct i || b.direct i
  | .ite c _ _ => c.direct i
  | .natCase _ _ n | .natFoldStop _ _ n => n.direct i
  | .sumCase _ _ s => s.direct i
  | .listCase _ _ xs | .listFoldStop _ _ xs => xs.direct i
  | .natFold z _ n => z.direct i || n.direct i
  | .listFold z _ xs => z.direct i || xs.direct i
  | .letIn e b => e.direct i || b.direct (i + 1)
  | .unitLit | .bLit _ | .nLit _ | .nil | .lam _ | .natFoldFun _ _ _ | .listFoldFun _ _ _ => false

/-- Whether `e` can stand in `b` in place of the variable `i`, with no more work. Only an atom and the number after one are
    copied, and the second only where no `succ` stands already: a chain of numbers that each are one more than the number
    before would become a program of the square of its size. A function or a pair is not copied: in a chain of functions
    that each call the one before twice, the program would double at each step. -/
def IRExpr.goesIn {Γ Δ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr Δ A) (i : Nat) : Bool :=
  let u := b.uses i
  u = 0 || e.isAtom || (u = 1 && (e.isLam || b.direct i)) || (e.isNext && b.hasRoom i succRoom)

/-- `let x := e in b`, with `e` put in place of `x` where it can go. -/
def IRExpr.letS {Γ : List IRTy} {X A : IRTy} (e : IRExpr Γ X) (b : IRExpr (X :: Γ) A) : IRExpr Γ A :=
  if e.goesIn b 0 then b.subst (IRSub.one e) else .letIn e b

/-- The proof that two types are the same, if they are. -/
def IRTy.same : (A B : IRTy) → Option (PLift (A = B))
  | .unit, .unit | .bool, .bool | .nat, .nat => some ⟨rfl⟩
  | .list A, .list A' =>
      match A.same A' with
      | some ⟨h⟩ => some ⟨congrArg _ h⟩
      | none => none
  | .pair A B, .pair A' B' | .sum A B, .sum A' B' | .arr A B, .arr A' B' =>
      match A.same A', B.same B' with
      | some ⟨h⟩, some ⟨h'⟩ => some ⟨h ▸ h' ▸ rfl⟩
      | _, _ => none
  | _, _ => none

/-- `f` when the body is `f x`, for a variable `f` and the argument `x`. -/
def IRExpr.eta1 {Γ : List IRTy} {A B : IRTy} : IRExpr (A :: Γ) B → Option (IRExpr Γ (.arr A B))
  | .app (A := A') (.var m) a => match A'.same A with
      | some ⟨h⟩ => if a.isVar 0 then optMap .var (IRPRen.drop0 (h ▸ m)) else none
      | none => none
  | _ => none

/-- `f` when the body is `f x y`, for a variable `f` and the arguments `x` and `y`. -/
def IRExpr.eta2 {Γ : List IRTy} {A B C : IRTy} : IRExpr (B :: A :: Γ) C → Option (IRExpr Γ (.arr A (.arr B C)))
  | .app (A := B') (.app (A := A') (.var m) a) b =>
      match A'.same A, B'.same B with
      | some ⟨h⟩, some ⟨h'⟩ => if a.isVar 1 && b.isVar 0 then optMap .var (IRPRen.drop01 (h ▸ h' ▸ m)) else none
      | _, _ => none
  | _ => none

/-- `fun x => m x` for a variable `m`, and `fun x y => m x y`, are `m`. -/
def IRExpr.eta {Γ : List IRTy} {A : IRTy} : {B : IRTy} → IRExpr (A :: Γ) B → IRExpr Γ (.arr A B)
  | .arr _ _, .lam b => match b.eta2 with
    | some f => f
    | none => .lam (.lam b)
  | _, b => match b.eta1 with
    | some f => f
    | none => .lam b

def IRExpr.fstS {Γ : List IRTy} {A B : IRTy} : IRExpr Γ (.pair A B) → IRExpr Γ A
  | .pair a b => if b.isValue then a else .fst (.pair a b)
  | p => .fst p
def IRExpr.sndS {Γ : List IRTy} {A B : IRTy} : IRExpr Γ (.pair A B) → IRExpr Γ B
  | .pair a b => if a.isValue then b else .snd (.pair a b)
  | p => .snd p
def IRExpr.appS {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)) (a : IRExpr Γ A) : IRExpr Γ B :=
  match f.lamBody? with
  | some b => letS a b
  | none => .app f a

/-- `f e a`. For a function of two arguments, `e` and `a` go in together. One after the other they would leave a `let` for
    each call in a chain of calls. -/
def IRExpr.app2S {Γ : List IRTy} {A B C : IRTy} (f : IRExpr Γ (.arr A (.arr B C))) (e : IRExpr Γ A) (a : IRExpr Γ B) :
    IRExpr Γ C :=
  match f.lamBody? with
  | some g => match g.lamBody? with
    | some b => if a.goesIn b 0 && e.goesIn b 1 then b.subst (IRSub.two a e) else appS (letS e g) a
    | none => appS (letS e g) a
  | none => .app (.app f e) a

/-- `s`, for a case split that puts the sum `s` together again. -/
def IRExpr.sumS {Γ : List IRTy} {A B : IRTy} : {C : IRTy} →
    IRExpr (A :: Γ) C → IRExpr (B :: Γ) C → IRExpr Γ (.sum A B) → IRExpr Γ C
  | .sum A' B', u, v, s =>
      match A.same A', B.same B' with
      | some ⟨h⟩, some ⟨h'⟩ => if same (h ▸ u) true && same (h' ▸ v) false then h ▸ h' ▸ s else .sumCase u v s
      | _, _ => .sumCase u v s
  | _, u, v, s => .sumCase u v s
where
  same {Δ : List IRTy} {X C : IRTy} (e : IRExpr (X :: Δ) C) (l : Bool) : Bool :=
    match e with
    | .inl x => l && back x
    | .inr x => !l && back x
    | _ => false
  back {Δ : List IRTy} {X Y : IRTy} (x : IRExpr (X :: Δ) Y) : Bool :=
    x.isVar 0 || ((X matches .unit) && (x matches .unitLit))

/-- Whether a case split on a number puts it together again, from its two branches. -/
def IRExpr.isNatBack {Γ : List IRTy} {C : IRTy} : IRExpr Γ C → IRExpr (.nat :: Γ) C → Bool
  | .nLit 0, .succ x => x.isVar 0
  | _, _ => false

/-- `n`, for a case split that puts the number `n` together again. -/
def IRExpr.natS {Γ : List IRTy} {C : IRTy} (z : IRExpr Γ C) (s : IRExpr (.nat :: Γ) C) (n : IRExpr Γ .nat) :
    IRExpr Γ C :=
  match IRTy.nat.same C with
  | some ⟨h⟩ => if z.isNatBack s then h ▸ n else .natCase z s n
  | none => .natCase z s n

def IRExpr.simp {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr Γ A
  | .var m => .var m
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ e.simp
  | .natOp o a b => .natOp o a.simp b.simp
  | .ite c t e => .ite c.simp t.simp e.simp
  | .natCase z s n => natS z.simp s.simp n.simp
  | .natFold z s n => .natFold z.simp s.simp n.simp
  | .natFoldFun z s n => .natFoldFun z.simp s.simp n.simp
  | .pair a b => .pair a.simp b.simp
  | .fst p => p.simp.fstS
  | .snd p => p.simp.sndS
  | .inl a => .inl a.simp
  | .inr b => .inr b.simp
  | .sumCase u v s => sumS u.simp v.simp s.simp
  | .nil => .nil
  | .cons h t => .cons h.simp t.simp
  | .listCase z c xs => .listCase z.simp c.simp xs.simp
  | .listFold z c xs => .listFold z.simp c.simp xs.simp
  | .listFoldFun z c xs => .listFoldFun z.simp c.simp xs.simp
  | .natFoldStop z s n => .natFoldStop z.simp s.simp n.simp
  | .listFoldStop z c xs => .listFoldStop z.simp c.simp xs.simp
  | .lam b => eta b.simp
  | .app (.app f e) a => app2S f.simp e.simp a.simp
  | .app f u => appS f.simp u.simp
  | .letIn e b => letS e.simp b.simp

/-! ### Folds that pass their argument on -/

/-- `ih a`, where the step's variables from `d` up are its argument `a` and `ih`. -/
def IRExpr.isCall1 {Γ : List IRTy} {A : IRTy} (d : Nat) : IRExpr Γ A → Bool
  | .app f a => f.isVar (d + 1) && a.isVar d
  | _ => false

/-- `ih a b`, where the step's variables from `d` up are its arguments `b` and `a` and then `ih`. -/
def IRExpr.isCall2 {Γ : List IRTy} {A : IRTy} (d : Nat) : IRExpr Γ A → Bool
  | .app (.app f a) b => f.isVar (d + 2) && a.isVar (d + 1) && b.isVar d
  | _ => false

/-- In the step of a fold to functions, put the variable `q` for each recursive call with the arguments of the
    step itself, which `hit` finds. `none` if the recursive result is used in another way, or inside a function
    or the step of another fold, which may never run. -/
def IRExpr.passOn {Δ Γ : List IRTy} {A B : IRTy} (hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool)
    (r : IRPRen Δ Γ) (d : Nat) (q : IRMem Δ B) :
    IRExpr Γ A → Option (IRExpr Δ A)
  | .app f a =>
      if hit d (.app f a) then
        match B.same A with
        | some ⟨h⟩ => some (h ▸ .var q)
        | none => none
      else
        optBind (f.passOn hit r d q) fun f' => optMap (IRExpr.app f') (a.passOn hit r d q)
  | .succ e => optMap .succ (e.passOn hit r d q)
  | .fst e => optMap .fst (e.passOn hit r d q)
  | .snd e => optMap .snd (e.passOn hit r d q)
  | .inl e => optMap .inl (e.passOn hit r d q)
  | .inr e => optMap .inr (e.passOn hit r d q)
  | .natOp o a b => optBind (a.passOn hit r d q) fun a' => optMap (IRExpr.natOp o a') (b.passOn hit r d q)
  | .pair a b => optBind (a.passOn hit r d q) fun a' => optMap (IRExpr.pair a') (b.passOn hit r d q)
  | .cons a b => optBind (a.passOn hit r d q) fun a' => optMap (IRExpr.cons a') (b.passOn hit r d q)
  | .ite c t e =>
      optBind (c.passOn hit r d q) fun c' => optBind (t.passOn hit r d q) fun t' =>
      optMap (IRExpr.ite c' t') (e.passOn hit r d q)
  | .natCase z s n =>
      optBind (z.passOn hit r d q) fun z' => optBind (s.passOn hit r.lift (d + 1) (.there q)) fun s' =>
      optMap (IRExpr.natCase z' s') (n.passOn hit r d q)
  | .sumCase u v s =>
      optBind (u.passOn hit r.lift (d + 1) (.there q)) fun u' =>
      optBind (v.passOn hit r.lift (d + 1) (.there q)) fun v' =>
      optMap (IRExpr.sumCase u' v') (s.passOn hit r d q)
  | .listCase z c xs =>
      optBind (z.passOn hit r d q) fun z' =>
      optBind (c.passOn hit (IRPRen.lift r.lift) (d + 2) (.there (.there q))) fun c' =>
      optMap (IRExpr.listCase z' c') (xs.passOn hit r d q)
  | .letIn e b =>
      optBind (e.passOn hit r d q) fun e' => optMap (IRExpr.letIn e') (b.passOn hit r.lift (d + 1) (.there q))
  | e => e.prename r

/-- `r`, with `o` for one more variable. -/
def IRPRen.cons {Δ Γ : List IRTy} {X : IRTy} (o : Option (IRMem Δ X)) (r : IRPRen Δ Γ) : IRPRen Δ (X :: Γ)
  | _, .here => o
  | _, .there m => r m

/-- From the step of a `natFoldFun`, with the argument, the recursive function and the counter, to that of a
    `natFold`, with the recursive result, the counter and the argument. -/
def IRPRen.passed {Γ : List IRTy} {A B C : IRTy} : IRPRen (B :: .nat :: A :: Γ) (A :: C :: .nat :: Γ) :=
  IRPRen.cons (some (.there (.there .here))) (IRPRen.cons none (IRPRen.cons (some (.there .here))
    fun m => some (.there (.there (.there m)))))

/-- The same for two arguments. -/
def IRPRen.passed2 {Γ : List IRTy} {A A2 B C : IRTy} :
    IRPRen (B :: .nat :: A2 :: A :: Γ) (A2 :: A :: C :: .nat :: Γ) :=
  IRPRen.cons (some (.there (.there .here))) (IRPRen.cons (some (.there (.there (.there .here)))) (IRPRen.cons none
    (IRPRen.cons (some (.there .here)) fun m => some (.there (.there (.there (.there m)))))))

/-! ### Folds that wait for a number -/

def IRPRen.past {Δ Γ : List IRTy} {X : IRTy} (r : IRPRen Δ Γ) : IRPRen Δ (X :: Γ) := IRPRen.cons none r

/-- `p` for the expression `counter + p`. -/
def IRExpr.counter? {Γ : List IRTy} {A : IRTy} (k : Nat) : IRExpr Γ A → Option Nat
  | .var c => if c.idx = k then some 0 else none
  | .succ e => match e.counter? k with
    | some p => some (p + 1)
    | none => none
  | _ => none

def IRExpr.subS {Γ : List IRTy} (e : IRExpr Γ .nat) (p : Nat) : IRExpr Γ .nat :=
  if p = 0 then e else .natOp .sub e (.nLit p)

def IRExpr.maxS {Γ : List IRTy} : IRExpr Γ .nat → IRExpr Γ .nat → IRExpr Γ .nat
  | .nLit 0, b => b
  | a, .nLit 0 => a
  | a, b => .natOp .add a (.natOp .sub b a)

/-- For a comparison of the counter with `e`: a number `m`, and whether the difference is positive or zero
    whenever the counter is `m` or more. -/
def IRExpr.settled {Δ Γ : List IRTy} {A : IRTy} (k : Nat) (r : IRPRen Δ Γ) :
    IRExpr Γ A → Option (IRExpr Δ .nat × Bool)
  | .natOp .sub a b =>
      match a.counter? k, b.counter? k with
      | some p, none => match b.prename r with
        | some b' => if b'.isAtom then
            some (match p with | 0 => .succ b' | p + 1 => subS b' p, true) else none
        | none => none
      | none, some p => match a.prename r with
        | some a' => if a'.isAtom then some (subS a' p, false) else none
        | none => none
      | _, _ => none
  | _ => none

/-- The value of a condition whenever the counter is the given number or more. -/
def IRExpr.settles {Δ Γ : List IRTy} {A : IRTy} (k : Nat) (r : IRPRen Δ Γ) :
    IRExpr Γ A → Option (IRExpr Δ .nat × Bool)
  | .bLit b => some (.nLit 0, b)
  | .natCase z s c => match c.settled k r with
    | some (m, true) => match s.settles (k + 1) r.past with
      | some (m', b) => some (maxS m m', b)
      | none => none
    | some (m, false) => match z.settles k r with
      | some (m', b) => some (maxS m m', b)
      | none => none
    | none => none
  | _ => none

/-- An expression `m` such that the step gives the recursive result, variable `i`, back unchanged whenever the
    counter, variable `k`, is `m` or more. -/
def IRExpr.waits {Δ Γ : List IRTy} {A : IRTy} (k : Nat) (i : Nat) (r : IRPRen Δ Γ) : IRExpr Γ A → Option (IRExpr Δ .nat)
  | .var m => if m.idx = i then some (.nLit 0) else none
  | .natCase z s c => match c.settled k r with
    | some (m, true) => optMap (maxS m) (s.waits (k + 1) (i + 1) r.past)
    | some (m, false) => optMap (maxS m) (z.waits k i r)
    | none => none
  | .ite c t e => match c.settles k r with
    | some (m, true) => optMap (maxS m) (t.waits k i r)
    | some (m, false) => optMap (maxS m) (e.waits k i r)
    | none => none
  | _ => none

/-- `natFold`, begun at the largest counter where the step does something. -/
def IRExpr.foldFrom {Γ : List IRTy} {A : IRTy} (z : IRExpr Γ A) (s : IRExpr (A :: .nat :: Γ) A)
    (n : IRExpr Γ .nat) : IRExpr Γ A :=
  match s.waits 1 0 IRPRen.drop01 with
  | some (.nLit 0) => z
  | some m => if !m.fits 8 then .natFold z s n else .letIn n (.natFold z.weaken1 (s.rename (IRRen.lift (IRRen.lift (fun m => .there m))))
      (.natOp .sub (.var .here) (.natOp .sub (.var .here) m.weaken1)))
  | none => .natFold z s n

/-! ### When the recursive result is needed -/

/-- Whether an expression needs a value: not at all, on every way through it, or in some of its branches. `hidden` means that
    it needs the value on some ways only, and that the branches stand inside something else. -/
inductive Need where
  | no
  | always
  | inBranches
  | hidden

/-- Of an operation on two values. -/
def Need.both : Need → Need → Need
  | .no, .no => .no
  | .always, _ | _, .always => .always
  | _, _ => .hidden

/-- Of a choice between `a` and `b` that `c` decides. -/
def Need.choose : (c a b : Need) → Need
  | .no, .no, .no => .no
  | .always, _, _ | _, .always, .always => .always
  | .no, .hidden, _ | .no, _, .hidden => .hidden
  | .no, _, _ => .inBranches
  | _, _, _ => .hidden

/-- Of something that is computed if it is used anywhere. -/
def Need.strict : Need → Need
  | .no => .no
  | _ => .always

/-- Of something that may leave parts of what it uses out. -/
def Need.hide : Need → Need
  | .no => .no
  | _ => .hidden

/-- A set of variables. -/
abbrev IRSet (Γ : List IRTy) := ∀ {A : IRTy}, IRMem Γ A → Bool

def IRSet.cons {Γ : List IRTy} {X : IRTy} (b : Bool) (r : IRSet Γ) : IRSet (X :: Γ)
  | _, .here => b
  | _, .there m => r m

/-- Whether the expression is a function that is written here, after some `let`s. -/
def IRExpr.isFn {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Bool
  | .lam _ => true
  | .letIn _ b => b.isFn
  | _ => false

/-- Whether an expression for a pair does not build it. -/
def IRExpr.isGiven {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Bool
  | .var _ | .app _ _ | .fst _ | .snd _ => true
  | _ => false

/-- How an expression needs the variables in `r`. `optDemand` computes the value of a `let` only in the branches that use it.
    So the variable of a `let` joins `r` if its value needs `r`. -/
def IRExpr.need {Γ : List IRTy} {A : IRTy} (r : IRSet Γ) : IRExpr Γ A → Need
  | .var m => if r m then .always else .no
  | .unitLit | .bLit _ | .nLit _ | .nil => .no
  | .succ e | .inl e | .inr e => (e.need r).both .no
  | .fst p | .snd p => if p.isGiven then p.need r else (p.need r).hide
  | .natOp _ a b | .pair a b | .cons a b => (a.need r).both (b.need r)
  | .app f a => if f.isFn then ((f.need r).both (a.need r)).hide else (f.need r).both (a.need r)
  | .ite c t e => (c.need r).choose (t.need r) (e.need r)
  | .natCase z s n => (n.need r).choose (z.need r) (s.need (IRSet.cons false r))
  | .sumCase u v s => (s.need r).choose (u.need (IRSet.cons false r)) (v.need (IRSet.cons false r))
  | .listCase z c xs => (xs.need r).choose (z.need r) (c.need (IRSet.cons false (IRSet.cons false r)))
  | .natFold z s n => (((z.need r).both (n.need r)).both (s.need (IRSet.cons false (IRSet.cons false r)))).strict
  | .natFoldFun z s n =>
      (((z.need r).both (n.need r)).both (s.need (IRSet.cons false (IRSet.cons false (IRSet.cons false r))))).strict
  | .natFoldStop z s n => (((z.need r).both (n.need r)).both (s.need (IRSet.cons false r))).strict
  | .listFold z c xs =>
      (((z.need r).both (xs.need r)).both (c.need (IRSet.cons false (IRSet.cons false (IRSet.cons false r))))).strict
  | .listFoldFun z c xs =>
      (((z.need r).both (xs.need r)).both
        (c.need (IRSet.cons false (IRSet.cons false (IRSet.cons false (IRSet.cons false r)))))).strict
  | .listFoldStop z c xs => (((z.need r).both (xs.need r)).both (c.need (IRSet.cons false (IRSet.cons false r)))).strict
  | .lam b => (b.need (IRSet.cons false r)).strict
  | .letIn e b => match e.need r with
    | .no => b.need (IRSet.cons false r)
    | .always => b.need (IRSet.cons true r)
    | _ => (b.need (IRSet.cons true r)).hide

/-- Whether a loop with the step `s` does no more turns than the recursion that it comes from. That one computes the recursive
    result, variable `0`, where it needs it. A loop computes it before the step, or it stops where the step has a branch
    without it (`optDemand`). It does not find such a branch inside something else. -/
def IRExpr.canLoop {Γ : List IRTy} {A B : IRTy} (s : IRExpr (B :: Γ) A) : Bool :=
  match s.need (IRSet.cons true fun _ => false) with
  | .hidden => false
  | _ => true

/-- A recursion to functions, as a function that runs a loop. The number of turns and the base case are computed once, when
    the function is made, because it may be called many times. -/
def IRExpr.foldPass1 {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) : IRExpr Γ (.arr A B) :=
  match s.passOn (B := B) isCall1 IRPRen.passed 0 .here with
  | none => .natFoldFun z s n
  | some s' =>
      if s'.canLoop then
        letS n (letS z.weaken1 (.lam (foldFrom (.app (.var (.there .here)) (.var .here))
          (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift fun m => .there (.there m))))) (.var (.there (.there .here))))))
      else .natFoldFun z s n

/-- The same for a recursion to functions of two arguments. -/
def IRExpr.foldPass {Γ : List IRTy} : {A B : IRTy} → IRExpr Γ (.arr A B) →
    IRExpr (A :: .arr A B :: .nat :: Γ) B → IRExpr Γ .nat → IRExpr Γ (.arr A B)
  | _, .arr _ B, z, s, n =>
      match s.lamBody? with
      | none => foldPass1 z s n
      | some b => match b.passOn (B := B) isCall2 IRPRen.passed2 0 .here with
        | none => foldPass1 z s n
        | some s' =>
            if s'.canLoop then
              letS n (letS z.weaken1 (.lam (.lam (foldFrom (.app (.app (.var (.there (.there .here))) (.var (.there .here)))
                (.var .here)) (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift fun m => .there (.there m))))))
                (.var (.there (.there (.there .here))))))))
            else foldPass1 z s n
  | _, _, z, s, n => foldPass1 z s n

def IRExpr.optIndex {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → IRExpr Γ A
  | .var m => .var m
  | .unitLit => .unitLit
  | .bLit b => .bLit b
  | .nLit n => .nLit n
  | .succ e => .succ e.optIndex
  | .natOp o a b => .natOp o a.optIndex b.optIndex
  | .ite c t e => .ite c.optIndex t.optIndex e.optIndex
  | .natCase z s n => .natCase z.optIndex s.optIndex n.optIndex
  | .natFold z s n => foldFrom z.optIndex s.optIndex n.optIndex
  | .natFoldFun z s n => foldPass z.optIndex s.optIndex n.optIndex
  | .pair a b => .pair a.optIndex b.optIndex
  | .fst p => .fst p.optIndex
  | .snd p => .snd p.optIndex
  | .inl a => .inl a.optIndex
  | .inr b => .inr b.optIndex
  | .sumCase u v s => .sumCase u.optIndex v.optIndex s.optIndex
  | .nil => .nil
  | .cons h t => .cons h.optIndex t.optIndex
  | .listCase z c xs => .listCase z.optIndex c.optIndex xs.optIndex
  | .listFold z c xs => .listFold z.optIndex c.optIndex xs.optIndex
  | .listFoldFun z c xs => .listFoldFun z.optIndex c.optIndex xs.optIndex
  | .natFoldStop z s n => .natFoldStop z.optIndex s.optIndex n.optIndex
  | .listFoldStop z c xs => .listFoldStop z.optIndex c.optIndex xs.optIndex
  | .lam b => .lam b.optIndex
  | .app f u => .app f.optIndex u.optIndex
  | .letIn e b => .letIn e.optIndex b.optIndex

end Feijoa.Extract
