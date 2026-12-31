import Feijoa.Extract.CoreIR.Defs

namespace Feijoa.Extract

/-! ## 8. Values only where they are used (`optDemand`) -/

/-! ### Which variables a part uses -/

/-- How the parts of a program stand to each other, for `Uses`. -/
inductive Shape where
  /-- All parts are computed. -/
  | flat
  /-- `a` is the value of a variable, from the scope behind `skip` further variables, and `b` the program behind it. -/
  | bind (skip : Nat)
  /-- `a` decides which of `b` and `c` is computed. They have `m` and `n` more variables. `on` is the variable that `a` is. -/
  | branch (m n : Nat) (on : Option Nat)
  /-- `b` has `m` more variables, and may be computed many times. -/
  | loop (m : Nat)
  /-- The same, for a function. -/
  | fn

/-- For each part of a program two sets of variables, each written as the binary digits of a number: those that it `used`s,
    and those that it needs on every way through it (`sure`). -/
inductive Uses where
  | none
  | node (used sure : Nat) (shape : Shape) (a b c : Uses)

namespace Uses

def used : Uses → Nat
  | .none => 0
  | .node u .. => u
def sure : Uses → Nat
  | .none => 0
  | .node _ s .. => s
def a : Uses → Uses
  | .none => .none
  | .node _ _ _ a _ _ => a
def b : Uses → Uses
  | .none => .none
  | .node _ _ _ _ b _ => b
def c : Uses → Uses
  | .none => .none
  | .node _ _ _ _ _ c => c

def var (i : Nat) : Uses := .node (1 <<< i) (1 <<< i) .flat .none .none .none
def flat (a b c : Uses) : Uses :=
  .node (a.used ||| b.used ||| c.used) (a.sure ||| b.sure ||| c.sure) .flat a b c
def bind (skip : Nat) (a b : Uses) : Uses :=
  .node (b.used >>> 1 ||| if b.used.testBit 0 then a.used <<< skip else 0)
    (b.sure >>> 1 ||| if b.sure.testBit 0 then a.sure <<< skip else 0) (.bind skip) a b .none
def branch (m n : Nat) (on : Option Nat) (a b c : Uses) : Uses :=
  .node (a.used ||| b.used >>> m ||| c.used >>> n) (a.sure ||| (b.sure >>> m &&& c.sure >>> n)) (.branch m n on) a b c
def loop (m : Nat) (a b c : Uses) : Uses :=
  .node (a.used ||| b.used >>> m ||| c.used) (a.sure ||| c.sure) (.loop m) a b c
def fn (a : Uses) : Uses := .node (a.used >>> 1) 0 .fn a .none .none

end Uses

/-- How many arguments the expression takes with functions that are written in it. -/
def IRExpr.takes {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .lam b => b.takes + 1
  | .letIn _ b => b.takes
  | .app f _ => f.takes - 1
  | _ => 0

def IRExpr.varIdx? {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Option Nat
  | .var m => some m.idx
  | _ => none

/-- What is done with the value of an expression, for `uses`. -/
inductive UseItem where
  | fst
  | snd
  | arg (u : Uses) (skip : Nat)

def UseItem.under (k : Nat) : UseItem → UseItem
  | .arg u n => .arg u (n + k)
  | i => i

/-- What each part uses, when `st` is done with the value of the expression. -/
def IRExpr.usesIn {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → List UseItem → Uses
  | .var m, _ => .var m.idx
  | .unitLit, _ | .bLit _, _ | .nLit _, _ | .nil, _ => .flat .none .none .none
  | .succ e, _ | .inl e, _ | .inr e, _ => .flat (e.usesIn []) .none .none
  | .fst e, st => e.usesIn (.fst :: st)
  | .snd e, st => e.usesIn (.snd :: st)
  | .natOp _ a b, _ | .cons a b, _ => .flat (a.usesIn []) (b.usesIn []) .none
  | .pair a b, st =>
      match st with
      | .fst :: st => a.usesIn st
      | .snd :: st => b.usesIn st
      | _ => .flat (a.usesIn []) (b.usesIn []) .none
  | .app f a, st =>
      if f.takes = 0 then .flat (f.usesIn []) (a.usesIn []) .none else f.usesIn (.arg (a.usesIn []) 0 :: st)
  | .ite c t e, st => .branch 0 0 none (c.usesIn []) (t.usesIn st) (e.usesIn st)
  | .natCase z s n, st => .branch 0 1 n.varIdx? (n.usesIn []) (z.usesIn st) (s.usesIn (st.map (·.under 1)))
  | .sumCase u v s, st =>
      .branch 1 1 none (s.usesIn []) (u.usesIn (st.map (·.under 1))) (v.usesIn (st.map (·.under 1)))
  | .listCase z c xs, st => .branch 0 2 xs.varIdx? (xs.usesIn []) (z.usesIn st) (c.usesIn (st.map (·.under 2)))
  | .natFold z s n, _ => .loop 2 (n.usesIn []) (s.usesIn []) (z.usesIn [])
  | .natFoldFun z s n, _ => .loop 3 (n.usesIn []) (s.usesIn []) (z.usesIn [])
  | .natFoldStop z s n, _ => .loop 1 (n.usesIn []) (s.usesIn []) (z.usesIn [])
  | .listFold z c xs, _ => .loop 3 (xs.usesIn []) (c.usesIn []) (z.usesIn [])
  | .listFoldFun z c xs, _ => .loop 4 (xs.usesIn []) (c.usesIn []) (z.usesIn [])
  | .listFoldStop z c xs, _ => .loop 2 (xs.usesIn []) (c.usesIn []) (z.usesIn [])
  | .lam b, st =>
      match st with
      | .arg u n :: st => .bind n u (b.usesIn (st.map (·.under 1)))
      | _ => .fn (b.usesIn [])
  | .letIn e b, st => .bind 0 (e.usesIn []) (b.usesIn (st.map (·.under 1)))

def notVar : Option Nat → Nat → Bool
  | some j, i => !(j == i)
  | none, _ => true

/-- The step of a fold has a way through it that needs none of the variables `rs`, other than for the last turn: `i` is the
    counter, or the rest of the list, and `0` or the empty list there ends the fold anyway. -/
def Uses.stops (i rs : Nat) : Uses → Bool
  | .node u _ (.bind n) a b _ =>
      if u &&& rs = 0 then true
      else b.stops (i + 1) (2 * rs + if (a.used <<< n) &&& rs = 0 then 0 else 1)
  | .node u _ (.branch m n on) a b c =>
      if u &&& rs = 0 then true
      else if a.used &&& rs = 0 then
        (notVar on i && b.stops (i + m) (rs <<< m)) || c.stops (i + n) (rs <<< n)
      else false
  | .node u .. => u &&& rs = 0
  | .none => true

/-! ### The variables, and what they stand for -/

/-- `Γ` without its first variables. -/
inductive Skip : List IRTy → List IRTy → Type where
  | stay {Γ : List IRTy} : Skip Γ Γ
  | next {Γ Γ' : List IRTy} {X : IRTy} : Skip Γ Γ' → Skip (X :: Γ) Γ'

def Skip.count {Γ Γ' : List IRTy} : Skip Γ Γ' → Nat
  | .stay => 0
  | .next w => w.count + 1

/-- `n` without variable `0`, and with `u` if `n` has variable `0`. -/
def orIf (n u : Nat) : Nat := if n % 2 = 1 then n / 2 ||| u else n / 2

/-- What each variable of the program `Γ` is in the new program, which has the variables `Δ`. -/
inductive Places : List IRTy → List IRTy → Type where
  | nil {Δ : List IRTy} : Places [] Δ
  /-- A variable. -/
  | here {Γ Δ : List IRTy} {A : IRTy} (m : IRMem Δ A) (ρ : Places Γ Δ) : Places (A :: Γ) Δ
  /-- A value that waits for its place. It is from the scope behind `w`, and `used` and `sure` are what it uses, as variables
      of `Γ`. -/
  | wait {Γ Γ' Δ : List IRTy} {A : IRTy} (e : IRExpr Γ' A) (u : Uses) (w : Skip Γ Γ') (used sure : Nat) (ρ : Places Γ Δ) :
      Places (A :: Γ) Δ
  /-- A small expression of the new program, that may be copied to several places. -/
  | copy {Γ Δ : List IRTy} {A : IRTy} (e : IRExpr Δ A) (ρ : Places Γ Δ) : Places (A :: Γ) Δ
  /-- The recursive result, in the step of a fold that can stop. -/
  | absent {Γ Δ : List IRTy} {A : IRTy} (ρ : Places Γ Δ) : Places (A :: Γ) Δ

namespace Places

def shift {Γ Δ : List IRTy} {X : IRTy} : Places Γ Δ → Places Γ (X :: Δ)
  | .nil => .nil
  | .here m ρ => .here (.there m) ρ.shift
  | .wait e u w us su ρ => .wait e u w us su ρ.shift
  | .copy e ρ => .copy e.weaken1 ρ.shift
  | .absent ρ => .absent ρ.shift

def lift {Γ Δ : List IRTy} {X : IRTy} (ρ : Places Γ Δ) : Places (X :: Γ) (X :: Δ) := .here .here ρ.shift

def id : {Γ : List IRTy} → Places Γ Γ
  | [] => .nil
  | _ :: _ => id.lift

def tail {Γ Δ : List IRTy} {X : IRTy} : Places (X :: Γ) Δ → Places Γ Δ
  | .here _ ρ | .wait _ _ _ _ _ ρ | .copy _ ρ | .absent ρ => ρ

def drop {Γ Γ' Δ : List IRTy} : Skip Γ Γ' → Places Γ Δ → Places Γ' Δ
  | .stay, ρ => ρ
  | .next w, ρ => ρ.tail.drop w

/-- What one variable stands for. -/
inductive Found (Δ : List IRTy) (A : IRTy) : Type where
  | here (m : IRMem Δ A)
  | wait {Γ : List IRTy} (e : IRExpr Γ A) (u : Uses) (ρ : Places Γ Δ)
  | copy (e : IRExpr Δ A)
  | absent

def find {Γ Δ : List IRTy} {A : IRTy} : IRMem Γ A → Places Γ Δ → Found Δ A
  | .here, .here m _ => .here m
  | .here, .wait e u w _ _ ρ => .wait e u (ρ.drop w)
  | .here, .copy e _ => .copy e
  | .here, .absent _ => .absent
  | .there m, ρ => ρ.tail.find m

/-- Let the variable `r`, which stood for nothing, be the variable `m` of the new program. -/
def give {Γ Δ : List IRTy} {A : IRTy} : IRMem Γ A → IRMem Δ A → Places Γ Δ → Places Γ Δ
  | .here, m, .absent ρ => .here m ρ
  | .here, _, ρ => ρ
  | .there r, m, .here n ρ => .here n (ρ.give r m)
  | .there r, m, .wait e u w us su ρ => .wait e u w us su (ρ.give r m)
  | .there r, m, .copy e ρ => .copy e (ρ.give r m)
  | .there r, m, .absent ρ => .absent (ρ.give r m)

/-- The variables in `used`, or a value that waits and is used by them, use the variable `r`. -/
def reaches {Γ Δ : List IRTy} : (used r : Nat) → Places Γ Δ → Bool
  | _, _, .nil => false
  | used, 0, _ => used % 2 == 1
  | used, r + 1, .wait _ _ _ us _ ρ => ρ.reaches (orIf used us) r
  | used, r + 1, .here _ ρ | used, r + 1, .copy _ ρ | used, r + 1, .absent ρ => ρ.reaches (used / 2) r

/-- A value that gets its place now, with what the variables stand for then. -/
inductive Pick (Γ Δ : List IRTy) : Type where
  /-- It is computed here. -/
  | val {Γ' : List IRTy} {T : IRTy} (e : IRExpr Γ' T) (u : Uses) (ρ' : Places Γ' Δ) (ρ : Places Γ (T :: Δ))
  | small {T : IRTy} (e : IRExpr Δ T) (ρ : Places Γ (T :: Δ))
  /-- A function that computes it is written here. -/
  | fn {Γ' : List IRTy} {T : IRTy} (e : IRExpr Γ' T) (u : Uses) (ρ' : Places Γ' Δ) (ρ : Places Γ (.arr .unit T :: Δ))

def Pick.map {Γ Γ₂ Δ : List IRTy} (f : {Y : IRTy} → Places Γ (Y :: Δ) → Places Γ₂ (Y :: Δ)) : Pick Γ Δ → Pick Γ₂ Δ
  | .val e u ρ' ρ => .val e u ρ' (f ρ)
  | .small e ρ => .small e (f ρ)
  | .fn e u ρ' ρ => .fn e u ρ' (f ρ)

/-- Place the value of the variable `i`. -/
def pick {Γ Δ : List IRTy} (now : Bool) : Nat → Places Γ Δ → Option (Pick Γ Δ)
  | 0, .wait e u w _ _ ρ =>
      if now then some (.val e u (ρ.drop w) (.here .here ρ.shift))
      else some (.fn e u (ρ.drop w) (.copy (.app (.var .here) .unitLit) ρ.shift))
  | 0, .copy e ρ => some (.small e (.here .here ρ.shift))
  | i + 1, .here m ρ => (ρ.pick now i).map (·.map (.here (.there m)))
  | i + 1, .wait e u w us su ρ => (ρ.pick now i).map (·.map (.wait e u w us su))
  | i + 1, .copy e ρ => (ρ.pick now i).map (·.map (.copy e.weaken1))
  | i + 1, .absent ρ => (ρ.pick now i).map (·.map .absent)
  | _, _ => none

end Places

/-! ### Which value gets its place at a node -/

/-- The sets that say which part of a node uses a variable: two parts `s1` and `s2` that are always computed, two branches
    `b1` and `b2`, and a part `l` that may be computed many times. `y1` and `y2` are what the branches need on every way.
    `g1` and `f1` are what the values and functions that are placed at the node use, and `g2`, `f2` what two of them use. -/
structure Sweep where
  s1 : Nat := 0
  s2 : Nat := 0
  s3 : Nat := 0
  b1 : Nat := 0
  b2 : Nat := 0
  y1 : Nat := 0
  y2 : Nat := 0
  l : Nat := 0
  g1 : Nat := 0
  g2 : Nat := 0
  f1 : Nat := 0
  f2 : Nat := 0

inductive Choice where
  | pass
  | now
  | later

def bit (n : Nat) : Nat := n % 2

/-- What to do with the value of variable `0`. -/
def Sweep.choose (s : Sweep) (copy : Bool) : Choice :=
  let always := bit s.s1 + bit s.s2 + bit s.s3 + bit s.g1 + bit s.g2
  let some := bit s.b1 + bit s.b2 + bit s.f1 + bit s.f2
  if bit s.l = 1 then .now
  else if 2 ≤ always then .now
  else if always + some ≤ 1 then .pass
  else if always = 1 then .now
  else if bit s.y1 = 1 && bit s.y2 = 1 then .now
  else if copy then .pass
  else .later

/-- The sets without variable `0`, when it stands for no value that waits. -/
def Sweep.half (s : Sweep) : Sweep :=
  ⟨s.s1 / 2, s.s2 / 2, s.s3 / 2, s.b1 / 2, s.b2 / 2, s.y1 / 2, s.y2 / 2, s.l / 2, s.g1 / 2, s.g2 / 2, s.f1 / 2, s.f2 / 2⟩

/-- Add `u` to what two of the values use, if one uses variable `0`, and so `u`, and one uses it already. -/
def twice (n₁ n₂ u : Nat) : Nat := if n₁ % 2 = 1 then n₂ / 2 ||| (n₁ / 2 &&& u) else n₂ / 2

/-- The sets without variable `0`, when the parts that use it now use `u`, and need `y` where they needed it. -/
def Sweep.pass (s : Sweep) (u y : Nat) : Sweep :=
  ⟨orIf s.s1 u, orIf s.s2 u, orIf s.s3 u, orIf s.b1 u, orIf s.b2 u, orIf s.y1 y, orIf s.y2 y, s.l / 2,
    orIf s.g1 u, twice s.g1 s.g2 u, orIf s.f1 u, twice s.f1 s.f2 u⟩

/-- The sets when a value that uses `u` is computed at the node, or a function for it is written there. -/
def Sweep.computed (s : Sweep) (u : Nat) : Sweep := { s with g1 := s.g1 ||| u, g2 := s.g2 ||| (s.g1 &&& u) }
def Sweep.called (s : Sweep) (u : Nat) : Sweep := { s with f1 := s.f1 ||| u, f2 := s.f2 ||| (s.f1 &&& u) }

/-- The variables from here on that something uses. -/
def Sweep.left (s : Sweep) : Nat :=
  s.s1 ||| s.s2 ||| s.s3 ||| s.b1 ||| s.b2 ||| s.l ||| s.g1 ||| s.g2 ||| s.f1 ||| s.f2

/-- The variable furthest out whose value gets its place at this node, and whether it is computed here. -/
def Places.sweep {Γ Δ : List IRTy} (s : Sweep) (i : Nat) (best : Option (Nat × Bool)) : Places Γ Δ → Option (Nat × Bool)
  | .nil => best
  | .here _ ρ | .absent ρ => if s.left = 0 then best else ρ.sweep s.half (i + 1) best
  | .copy _ ρ =>
      match s.choose true with
      | .now => ρ.sweep s.half (i + 1) (some (i, true))
      | _ => ρ.sweep s.half (i + 1) best
  | .wait _ _ _ used sure ρ =>
      match s.choose false with
      | .pass => ρ.sweep (s.pass used sure) (i + 1) best
      | .now => ρ.sweep (s.half.computed used) (i + 1) (some (i, true))
      | .later => ρ.sweep (s.half.called used) (i + 1) (some (i, false))

def Uses.toSweep : Uses → Sweep
  | .node _ _ (.branch m n _) a b c =>
      { s1 := a.used, b1 := b.used >>> m, b2 := c.used >>> n, y1 := b.sure >>> m, y2 := c.sure >>> n }
  | .node _ _ (.loop m) a b c => { s1 := a.used, s2 := c.used, l := b.used >>> m }
  | .node _ _ .fn a _ _ => { l := a.used >>> 1 }
  | .node _ _ _ a b c => { s1 := a.used, s2 := b.used, s3 := c.used }
  | .none => {}

/-! ### The pass -/

/-- What is done with the value of an expression. -/
inductive Then : List IRTy → IRTy → IRTy → Type where
  | done {Γ : List IRTy} {A : IRTy} : Then Γ A A
  | fst {Γ : List IRTy} {A B C : IRTy} : Then Γ A C → Then Γ (.pair A B) C
  | snd {Γ : List IRTy} {A B C : IRTy} : Then Γ B C → Then Γ (.pair A B) C
  /-- It gets an argument from the scope behind `w`. -/
  | arg {Γ Γ' : List IRTy} {A B C : IRTy} : IRExpr Γ' A → Skip Γ Γ' → Then Γ B C → Then Γ (.arr A B) C
  /-- It ends the step of a fold that can stop. The recursive result is `r`. -/
  | stop {Γ : List IRTy} {A : IRTy} (r : IRMem Γ A) : Then Γ A A.step

namespace Then

def under {Γ : List IRTy} {A C X : IRTy} : Then Γ A C → Then (X :: Γ) A C
  | .done => .done
  | .fst k => .fst k.under
  | .snd k => .snd k.under
  | .arg a w k => .arg a (.next w) k.under
  | .stop r => .stop (.there r)

/-- `k` for a value that is known. It never has an argument then. -/
def close {Γ Δ : List IRTy} {A C : IRTy} : Then Γ A C → IRExpr Δ A → Option (IRExpr Δ C)
  | .done, e => some e
  | .fst k, e => k.close (.fst e)
  | .snd k, e => k.close (.snd e)
  | _, _ => none

/-- The end of a step, taken apart. -/
structure Stop (Γ : List IRTy) (A C : IRTy) where
  B : IRTy
  r : IRMem Γ B
  k : Then Γ A B
  eq : C = B.step

def stop? {Γ : List IRTy} {A C : IRTy} : Then Γ A C → Option (Stop Γ A C)
  | .done | .arg .. => none
  | .fst k => match k.stop? with
    | some ⟨B, r, k, h⟩ => some ⟨B, r, .fst k, h⟩
    | none => none
  | .snd k => match k.stop? with
    | some ⟨B, r, k, h⟩ => some ⟨B, r, .snd k, h⟩
    | none => none
  | .stop r => some ⟨_, r, .done, rfl⟩

end Then

/-- A few constructors, projections and binary operations on variables of the new program and literals, translated. Computing
    such an expression again costs little, and `n` bounds its depth, so copying it adds little code. -/
def IRExpr.small? {Γ Δ : List IRTy} {A : IRTy} (ρ : Places Γ Δ) : Nat → IRExpr Γ A → Option (IRExpr Δ A)
  | _, .var m => match ρ.find m with
    | .here m => some (.var m)
    | _ => none
  | _, .unitLit => some .unitLit
  | _, .bLit b => some (.bLit b)
  | _, .nLit n => some (.nLit n)
  | _, .nil => some .nil
  | n + 1, .succ e => optMap .succ (e.small? ρ n)
  | n + 1, .fst e => optMap .fst (e.small? ρ n)
  | n + 1, .snd e => optMap .snd (e.small? ρ n)
  | n + 1, .inl e => optMap .inl (e.small? ρ n)
  | n + 1, .inr e => optMap .inr (e.small? ρ n)
  | n + 1, .natOp o a b => optBind (a.small? ρ n) fun a => optMap (.natOp o a) (b.small? ρ n)
  | n + 1, .pair a b => optBind (a.small? ρ n) fun a => optMap (.pair a) (b.small? ρ n)
  | n + 1, .cons a b => optBind (a.small? ρ n) fun a => optMap (.cons a) (b.small? ρ n)
  | _, _ => none

def IRExpr.var? {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Option (IRMem Γ A)
  | .var m => some m
  | _ => none

/-- Let variable `0` stand for `e`. Another name for a variable stands for the same as the variable. -/
def Places.bind {Γ Γ' Δ : List IRTy} {A : IRTy} (ρ : Places Γ Δ) (e : IRExpr Γ' A) (u : Uses) (w : Skip Γ Γ') :
    Places (A :: Γ) Δ :=
  match optMap (fun m => (ρ.drop w).find m) e.var? with
  | some (.here m) => .here m ρ
  | some (.copy e) => .copy e ρ
  | _ => match e.small? (ρ.drop w) 2 with
    | some e' => .copy e' ρ
    | none =>
        let n := w.count
        .wait e u w (u.used <<< n) (u.sure <<< n) ρ

/-- `do` with a function whose steps can be counted (`Feijoa.Cost.Demand`). -/
local instance (priority := high) : Bind Option := ⟨optBind⟩

/-- The pass, for a smaller budget. -/
abbrev Rec : Type :=
  {Γ Δ : List IRTy} → {A C : IRTy} → Places Γ Δ → Uses → IRExpr Γ A → Then Γ A C → Option (IRExpr Δ C)

def IRExpr.listFoldFun? {Γ : List IRTy} {A : IRTy} : {B : IRTy} →
    IRExpr Γ B → IRExpr (B :: .list A :: A :: Γ) B → IRExpr Γ (.list A) → IRExpr Γ B
  | .arr _ _, z, c, xs =>
      match c.lamBody? with
      | some body => .listFoldFun z body xs
      | none => .listFold z c xs
  | _, z, c, xs => .listFold z c xs

def Uses.isFn : Uses → Bool
  | .node _ _ .fn _ _ _ => true
  | _ => false

/-- The node `e`, when no value gets its place here. -/
def IRExpr.build (go : Rec) {Γ Δ : List IRTy} {A C : IRTy} (ρ : Places Γ Δ) (u : Uses) (e : IRExpr Γ A) (k : Then Γ A C) :
    Option (IRExpr Δ C) :=
  match e with
  | .var m => match ρ.find m with
    | .here m => k.close (.var m)
    | .copy e => k.close e
    | .wait e u ρ => do k.close (← go ρ u e .done)
    | .absent => none
  | .unitLit => k.close .unitLit
  | .bLit b => k.close (.bLit b)
  | .nLit n => k.close (.nLit n)
  | .nil => k.close .nil
  | .succ e => do k.close (.succ (← go ρ u.a e .done))
  | .inl e => do k.close (.inl (← go ρ u.a e .done))
  | .inr e => do k.close (.inr (← go ρ u.a e .done))
  | .fst e => do k.close (.fst (← go ρ u e .done))
  | .snd e => do k.close (.snd (← go ρ u e .done))
  | .natOp o a b => do k.close (.natOp o (← go ρ u.a a .done) (← go ρ u.b b .done))
  | .cons a b => do k.close (.cons (← go ρ u.a a .done) (← go ρ u.b b .done))
  | .pair a b => do k.close (.pair (← go ρ u.a a .done) (← go ρ u.b b .done))
  | .app a b => do k.close (.app (← go ρ u.a a .done) (← go ρ u.b b .done))
  | .ite c t e => do return .ite (← go ρ u.a c .done) (← go ρ u.b t k) (← go ρ u.c e k)
  | .natCase z s n => do return .natCase (← go ρ u.b z k) (← go ρ.lift u.c s k.under) (← go ρ u.a n .done)
  | .sumCase l r s => do
      return .sumCase (← go ρ.lift u.b l k.under) (← go ρ.lift u.c r k.under) (← go ρ u.a s .done)
  | .listCase z c xs => do
      return .listCase (← go ρ u.b z k) (← go ρ.lift.lift u.c c k.under.under) (← go ρ u.a xs .done)
  | .natFold z s n => do
      let z ← go ρ u.c z .done
      let n ← go ρ u.a n .done
      if u.b.stops 1 1 then k.close (.natFoldStop z (← go (.absent ρ.lift) u.b s (.stop .here)) n)
      else k.close (.natFold z (← go ρ.lift.lift u.b s .done) n)
  | .listFold z c xs => do
      let z ← go ρ u.c z .done
      let xs ← go ρ u.a xs .done
      if !u.b.isFn && u.b.stops 1 1 then k.close (.listFoldStop z (← go (.absent ρ.lift.lift) u.b c (.stop .here)) xs)
      else k.close (listFoldFun? z (← go ρ.lift.lift.lift u.b c .done) xs)
  | .natFoldFun z s n => do
      k.close (.natFoldFun (← go ρ u.c z .done) (← go ρ.lift.lift.lift u.b s .done) (← go ρ u.a n .done))
  | .listFoldFun z c xs => do
      k.close (.listFoldFun (← go ρ u.c z .done) (← go ρ.lift.lift.lift.lift u.b c .done) (← go ρ u.a xs .done))
  | .natFoldStop z s n => do
      k.close (.natFoldStop (← go ρ u.c z .done) (← go ρ.lift u.b s .done) (← go ρ u.a n .done))
  | .listFoldStop z c xs => do
      k.close (.listFoldStop (← go ρ u.c z .done) (← go ρ.lift.lift u.b c .done) (← go ρ u.a xs .done))
  | .lam b => do k.close (.lam (← go ρ.lift u.a b .done))
  | .letIn e b => do return .letIn (← go ρ u.a e .done) (← go ρ.lift u.b b k.under)

/-- The recursive result, or a function that computes something from it. -/
def IRExpr.goOn (go : Rec) {Γ Δ : List IRTy} {A B : IRTy} (ρ : Places Γ Δ) (u : Uses) (e : IRExpr Γ A) (r : IRMem Γ B)
    (k : Then Γ A B) : Option (IRExpr Δ B.step) := do
  match ← go (ρ.shift.give r .here) u e k with
  | .var .here => return .inr (.inl .unitLit)
  | e => return .inr (.inr (.lam e))

/-- One value that gets its place at `e`, or `e` itself. -/
def IRExpr.settle (go : Rec) {Γ Δ : List IRTy} {A C : IRTy} (ρ : Places Γ Δ) (u : Uses) (e : IRExpr Γ A) (k : Then Γ A C) :
    Option (IRExpr Δ C) :=
  match ρ.sweep u.toSweep 0 none with
  | none => e.build go ρ u k
  | some (i, now) =>
      match ρ.pick now i with
      | none => none
      | some (.val v uv ρ' ρ) => do return .letIn (← go ρ' uv v .done) (← go ρ u e k)
      | some (.small v ρ) => do return .letIn v (← go ρ u e k)
      | some (.fn v uv ρ' ρ) => do return .letIn (.lam (← go ρ'.shift uv v .done)) (← go ρ u e k)

/-- The node decides between branches without the recursive result `r`, and no value that gets its place here uses `r`. -/
def Places.splits {Γ Δ : List IRTy} (ρ : Places Γ Δ) (u : Uses) (r : Nat) : Bool :=
  match u with
  | .node _ _ (.branch ..) a _ _ =>
      !ρ.reaches a.used r && match ρ.sweep u.toSweep 0 none with
        | none => true
        | some (i, _) => !(i < r && ρ.reaches (1 <<< i) r)
  | _ => false

/-- The node `e`, also where `k` ends the step of a fold. -/
def IRExpr.node (go : Rec) {Γ Δ : List IRTy} {A C : IRTy} (ρ : Places Γ Δ) (u : Uses) (e : IRExpr Γ A) (k : Then Γ A C) :
    Option (IRExpr Δ C) :=
  match k.stop? with
  | none => e.settle go ρ u k
  | some ⟨_, r, k', h⟩ =>
      if ρ.reaches u.used r.idx then
        if ρ.splits u r.idx then e.settle go ρ u k else optMap (h ▸ ·) (e.goOn go ρ u r k')
      else optMap (h ▸ .inl ·) (go ρ u e k')

/-- Translate `e`, when `k` is done with its value. -/
def IRExpr.place : Nat → Rec
  | 0, _, _, _, _, _, _, _, _ => none
  | n + 1, _, _, _, _, ρ, u, e, k =>
    match e, k with
    | .letIn a b, k => place n (ρ.bind a u.a .stay) u.b b k.under
    | .fst p, k => place n ρ u p (.fst k)
    | .snd p, k => place n ρ u p (.snd k)
    | .pair a _, .fst k => place n ρ u a k
    | .pair _ b, .snd k => place n ρ u b k
    | .lam b, .arg a w k => place n (ρ.bind a u.a w) u.b b k.under
    | .app f a, k => if f.takes = 0 then (IRExpr.app f a).node (place n) ρ u k else place n ρ u f (.arg a .stay k)
    | e, k => e.node (place n) ρ u k

/-- The number of nodes. -/
def IRExpr.nodes {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.nodes + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.nodes + b.nodes + 1
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .sumCase a b c | .listCase a b c
  | .listFold a b c | .listFoldFun a b c | .natFoldStop a b c | .listFoldStop a b c => a.nodes + b.nodes + c.nodes + 1

/-- Translate the whole program. The budget is as large as the proved bound on the steps of the walk, so it is never used up
    (`IRExpr.placeAll_isSome`). -/
def IRExpr.placeAll {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : Option (IRExpr Γ A) :=
  let n := e.nodes
  e.place (1100 * ((5 * n + 1) * n)) .id (e.usesIn []) .done

/-- Compute values only where they are used. For a closed program `placeAll` gives a program (`IRExpr.placeAll_isSome`). -/
def IRExpr.optDemand {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : IRExpr Γ A :=
  match e.placeAll with
  | some e' => e'
  | none => e

end Feijoa.Extract
