import Feijoa.Kernel.Eval.Base
import Feijoa.Kernel.Eval.Shared.Table

/-!
# An evaluator that computes each argument once (ADR-36)

`Shared.whnfTm` gives the weak-head normal form of a term, as `Kernel.whnfTm` does, but it runs the term
in an environment and keeps the values of arguments and definitions in a table
(`Eval/Shared/Table.lean`). `docs/design/shared-evaluation.md` describes the design.

Functions, pairs, paths and the eliminators of the inductive types run in the environment where the
rule is a plain computation rule. For every other rule the term is read back from the table and goes to
`stepTm` or `elimTm`, so both evaluators have the same rules.

A step that waits for another one passes down what it still needs (`Root`), so that a collection can
free the other cells. If a source is needed that a collection dropped, the evaluation starts again and
keeps that source (`attempt`). The last try drops none.

The fuel bounds the depth, exactly as in `Kernel.whnfTm`.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

/-- What stays the same while a term is evaluated. -/
structure Cx (d n : Nat) where
  /-- How often an evaluation inside this one may drop sources. With 0, this one drops none either. -/
  tries : Nat
  S : Sig
  Φ : FaceCtx d
  Γ : Ctx d n

inductive Res (d n : Nat) : Type where
  | ok (v : Val d n) (h : Table d n) : Res d n
  /-- A source was needed that a collection dropped, in the cells with these numbers. -/
  | retry (missing : List Nat) : Res d n
  | outOfFuel (s : FuelStage) : Res d n

@[inline] def Res.bind {d n : Nat} (r : Res d n) (f : Val d n → Table d n → Res d n) : Res d n :=
  match r with
  | .ok v h => f v h
  | .retry l => .retry l
  | .outOfFuel s => .outOfFuel s

/-- An evaluator with less fuel. -/
abbrev Ev (d n : Nat) := Bool → Code d n → List (Root d n) → Table d n → Res d n

section
variable {d n : Nat}

/-- A term that is a weak-head normal form, as a value. The parts of a constructor become arguments, so
    that their uses share them. -/
def Val.ofTm (t : Tm d n) (h : Table d n) : Val d n × Table d n :=
  match t with
  | .lam A b => (.clo (.of (k := 0) (.lam A b) .nil), h)
  | .plam b => (.clo (.of (k := 0) (.plam b) .nil), h)
  | .unOp op a =>
      if isCon1 op then let (x, h) := h.delay (k := 0) a .nil; (.con1 op x, h) else (.tm (.unOp op a), h)
  | .binOp op a b =>
      if isCon2 op then
        let (x, h) := h.delay (k := 0) a .nil
        let (y, h) := h.delay (k := 0) b .nil
        (.con2 op x y, h)
      else (.tm (.binOp op a b), h)
  | t => (.tm t, h)

/-- Apply a rule that works on terms, if reading back what it works on did not fail. -/
@[inline] def rule (h : Table d n) (r : Unit → CheckOutcome (Tm d n)) : Res d n :=
  match h.missing with
  | [] =>
    match r () with
    | .ok t => let (v, h) := Val.ofTm t h; .ok v h
    | .outOfFuel s => .outOfFuel s
    | .error _ => .outOfFuel .whnf
  | l => .retry l

/-- The value of a definition, from the table if it is there. -/
def unfold (ev : Ev d n) (S : Sig) (c : DeclId) (ls : List Lvl) (rs : List (Root d n)) (h : Table d n) :
    Res d n :=
  match h.getDef c ls with
  | some v => .ok v h
  | none =>
    match S.lookup c with
    | some ⟨_, .defDecl body, u⟩ =>
        if ls.length = u then
          (ev true (.clo (.of (k := 0) (body.lsubst ls).closedShiftFast .nil)) rs h).bind fun v h =>
            .ok v (h.setDef c ls v)
        else .ok (.tm (.const c ls)) h
    | _ => .ok (.tm (.const c ls)) h

/-- Go on from a value in which a definition can be folded. -/
@[inline] def finish (ev : Ev d n) (S : Sig) (u : Bool) (v : Val d n) (rs : List (Root d n))
    (h : Table d n) : Res d n :=
  match u, v with
  | true, .tm (.const c ls) => unfold ev S c ls rs h
  | _, v => .ok v h

/-- The value of an argument, from its cell if it is there. The cell gets the value with definitions
    folded. -/
def force (ev : Ev d n) (S : Sig) (u : Bool) (x : Arg d n) (rs : List (Root d n)) (h : Table d n) :
    Res d n :=
  match x with
  | .atom t _ => finish ev S u (.tm t) rs h
  | .ref a =>
    match h.cells[a]? with
    | some (.mk _ (some v) _ _) => finish ev S u v rs h
    | some (.mk (.code s) none _ _) =>
        (ev false s (.upd a :: rs) h).bind fun v h => finish ev S u v rs (h.setVal a v)
    | some (.mk _ none _ id) => .retry [id]
    | _ => .retry []

/-- Evaluate `t` in the environment `ρ`. A variable takes no fuel of its own, as with substitution. -/
def run (ev : Ev d n) (S : Sig) (u : Bool) {k : Nat} (t : Tm d (n + k)) (ρ : Env d n k)
    (rs : List (Root d n)) (h : Table d n) : Res d n :=
  match t with
  | .var x =>
      if hx : x.val < k then force ev S u (ρ.get x.val hx) rs h
      else .ok (.tm (.var ⟨x.val - k, by omega⟩)) h
  | t => ev u (.clo (.of t ρ)) rs h

/-- The body and the environment of `t`, if it is a `λ`, or a variable whose cell has a `λ`. -/
@[inline] def lamOf (h : Table d n) {k : Nat} (t : Tm d (n + k)) (ρ : Env d n k) :
    Option ((k' : Nat) × Tm d (n + k' + 1) × Env d n k') :=
  match t with
  | .lam _ b => some ⟨k, b, ρ⟩
  | .var x =>
      if hx : x.val < k then
        match ρ.get x.val hx with
        | .ref a =>
          match h.cells[a]? with
          | some (.mk .same (some (.clo ⟨.lam _ b, ρ, _, _⟩)) _ _) => some ⟨_, b, ρ⟩
          | _ => none
        | _ => none
      else none
  | _ => none

/-- Bind arguments to `λ`s for as long as there are both. Gives the rest of the term and the arguments
    that are left. -/
def bindArgs (h : Table d n) : {k : Nat} → Tm d (n + k) → Env d n k → List (Arg d n) →
    ((k' : Nat) × Tm d (n + k') × Env d n k') × List (Arg d n)
  | k, t, ρ, [] => (⟨k, t, ρ⟩, [])
  | k, t, ρ, x :: xs =>
      match lamOf h t ρ with
      | some ⟨k', b, ρ⟩ => bindArgs h (k := k' + 1) b (ρ.cons x) xs
      | none => (⟨k, t, ρ⟩, x :: xs)

/-- Apply a value to arguments. -/
def apply (ev : Ev d n) (S : Sig) (u : Bool) (v : Val d n) (xs : List (Arg d n)) (rs : List (Root d n))
    (h : Table d n) : Res d n :=
  let stuck : Unit → Res d n := fun _ =>
    let (t, h) := h.val v
    let (ts, h) := h.args xs
    rule h fun _ => .ok (mkApps t ts)
  match v with
  | .clo ⟨.lam A b, ρ, _, _⟩ =>
      match bindArgs h (.lam A b) ρ xs with
      | (⟨_, t, ρ⟩, []) => run ev S u t ρ rs h
      | (⟨_, t, ρ⟩, xs) => ev u (.app (.of t ρ) xs) rs h
  | _ => stuck ()

/-- The cell of a variable, if it is an application that is not evaluated yet. -/
def headCell (h : Table d n) {k : Nat} (t : Tm d (n + k)) (ρ : Env d n k) : Option (Nat × Clo d n) :=
  match t with
  | .var x =>
      if hx : x.val < k then
        match ρ.get x.val hx with
        | .ref a =>
          match h.cells[a]? with
          | some (.mk (.code (.clo c)) none _ _) =>
              match c.t with
              | .app _ _ => some (a, c)
              | _ => none
          | _ => none
        | _ => none
      else none
  | _ => none

/-- Evaluate `c` applied to `xs`. If the head is a variable whose cell holds an application, that one is
    evaluated on the way, and not one level deeper: substitution would put its arguments in front of the
    others, and a spine takes one unit of fuel, however long it is. Each such cell stands for a smaller
    term than the one before it, so `fuel` is enough if it is the number of cells. -/
def spine (ev : Ev d n) (S : Sig) : Nat → Bool → Clo d n → List (Arg d n) → List (Root d n) →
    Table d n → Res d n
  | fuel, u, c, xs, rs, h =>
    let sp := peelApps c.t []
    let rs' : List (Root d n) := .code (.clo (.of (mkApps .tt sp.2) c.ρ)) :: .args xs :: rs
    let go : Val d n → Table d n → Res d n := fun v h =>
      let (xs, h) := h.delayAll c.ρ xs sp.2
      apply ev S u v xs rs h
    let plain : Unit → Res d n := fun _ => (run ev S true sp.1 c.ρ rs' h).bind go
    match fuel with
    | 0 => plain ()
    | fuel + 1 =>
      match headCell h sp.1 c.ρ with
      | some (a, c') =>
          ((spine ev S fuel false c' [] (.upd a :: rs') h).bind fun v h =>
            finish ev S true v rs' (h.setVal a v)).bind go
      | none => plain ()

/-- Go on with the eliminator `c` when its scrutinee has the value `v`. The scrutinee that `c` itself
    has is not looked at. `slow` applies the rule to terms. -/
@[inline] def elim (ev : Ev d n) (S : Sig) (slow : Tm d n → Tm d n → CheckOutcome (Tm d n)) (u : Bool)
    (c : Clo d n) (v : Val d n) (rs : List (Root d n)) (h : Table d n) : Res d n :=
  let other : Unit → Res d n := fun _ =>
    let (x, h) := h.val v
    let (t, h) := h.clo c
    rule h fun _ => slow t x
  match c with
  | ⟨t, ρ, _, _⟩ =>
    match t with
    | .fst _ =>
        match v with
        | .con2 .pair x _ => force ev S u x rs h
        | _ => other ()
    | .snd _ =>
        match v with
        | .con2 .pair _ y => force ev S u y rs h
        | _ => other ()
    | .papp _ r =>
        match v with
        | .clo ⟨.plam b, ρ, _, _⟩ => run ev S u (b.dsubst1Fast r) ρ rs h
        | _ => other ()
    | .boolRec _ _ t f =>
        match v with
        | .tm .true => run ev S u t ρ rs h
        | .tm .false => run ev S u f ρ rs h
        | _ => other ()
    | .natRec _ z s _ =>
        let succ (x : Arg d n) : Res d n :=
          let (y, h) := h.alloc (.code (.elim c x)) none
          run ev S u s ((ρ.cons x).cons y) rs h
        match v with
        | .tm .zero | .tm (.natLit 0) => run ev S u z ρ rs h
        | .tm (.natLit (j + 1)) => succ (.atom (.natLit j) rfl)
        | .con1 .succ x => succ x
        | _ => other ()
    | .sumRec _ f g _ =>
        match v with
        | .con1 .inl x => run ev S u f (ρ.cons x) rs h
        | .con1 .inr x => run ev S u g (ρ.cons x) rs h
        | _ => other ()
    | .listRec _ z s _ =>
        match v with
        | .tm .nil => run ev S u z ρ rs h
        | .con2 .cons x xs =>
            let (y, h) := h.alloc (.code (.elim c xs)) none
            run ev S u s (((ρ.cons x).cons xs).cons y) rs h
        | _ => other ()
    | .truncRec _ f _ _ =>
        match v with
        | .con1 .inTrunc x => run ev S u f (ρ.cons x) rs h
        | _ => other ()
    | .quotRec _ f _ _ _ =>
        match v with
        | .con1 .quotIn x => run ev S u f (ρ.cons x) rs h
        | _ => other ()
    | .pushoutRec _ f g _ _ =>
        match v with
        | .con1 .inlP x => run ev S u f (ρ.cons x) rs h
        | .con1 .inrP x => run ev S u g (ρ.cons x) rs h
        | _ => other ()
    | _ => other ()

/-- One step. `slow` applies the rule for a term, and `slowElim` the rule for an eliminator and the
    normal form of its scrutinee. -/
@[inline] def step (ev : Ev d n) (S : Sig) (slow : Tm d n → CheckOutcome (Tm d n))
    (slowElim : Tm d n → Tm d n → CheckOutcome (Tm d n)) (u : Bool) (s : Code d n)
    (rs : List (Root d n)) (h : Table d n) : Res d n :=
  match s with
  | .app c xs => spine ev S (h.cells.size + 1) u c xs rs h
  | .elim c p =>
      (force ev S true p (.code (.clo c) :: rs) h).bind fun v h => elim ev S slowElim u c v rs h
  | .clo c =>
    match c with
    | ⟨t, ρ, _, _⟩ =>
      match t with
      | .app _ _ => spine ev S (h.cells.size + 1) u c [] rs h
      | .var x => run ev S u (.var x) ρ rs h
      | .const a ls => finish ev S u (.tm (.const a ls)) rs h
      | .leaf l => .ok (.tm (.leaf l)) h
      | .ann e _ => run ev S u e ρ rs h
      | .lam _ _ | .plam _ => .ok (.clo c) h
      | t =>
        match scrut? t with
        | some p =>
            let c := Clo.of (setScrut .tt t) ρ
            (run ev S true p ρ (.code (.clo c) :: rs) h).bind fun v h => elim ev S slowElim u c v rs h
        | none =>
          let other : Unit → Res d n := fun _ => let (t, h) := h.clo c; rule h fun _ => slow t
          match t with
          | .unOp op a =>
              if isCon1 op then let (x, h) := h.delay a ρ; .ok (.con1 op x) h else other ()
          | .binOp op a b =>
              if isCon2 op then
                let (x, h) := h.delay a ρ
                let (y, h) := h.delay b ρ
                .ok (.con2 op x y) h
              else other ()
          | _ => other ()

/-- Free cells if none are free and the table has reached its limit. -/
@[inline] def Table.tidy (h : Table d n) (full : Bool) (s : Code d n) (rs : List (Root d n)) : Table d n :=
  if h.free.isEmpty && Nat.ble h.limit h.cells.size then h.collect full (.code s :: rs) else h

/-- Evaluate with an empty table and read the value back. If a source is missing, do it again and keep
    that one. After `tries` tries, keep all. `ev` gets the tries for the evaluations inside this one:
    one, or none if this run keeps all. So nested evaluations add up their runs and do not multiply
    them. -/
def attempt (ev : Nat → Table d n → Res d n) : Nat → Tree Unit → CheckOutcome (Tm d n)
  | 0, want =>
    match ev 0 (.empty want) with
    | .ok v h =>
      match h.val v with
      | (t, h) => if h.missing.isEmpty then .ok t else .outOfFuel .whnf
    | .retry _ => .outOfFuel .whnf
    | .outOfFuel s => .outOfFuel s
  | tries + 1, want =>
    let again (l : List Nat) := attempt ev tries (l.foldl (fun w id => w.insert id () id) want)
    match ev 1 (.empty want) with
    | .ok v h =>
      match h.val v with
      | (t, h) => if h.missing.isEmpty then .ok t else again h.missing
    | .retry l => again l
    | .outOfFuel s => .outOfFuel s

end

variable [cmp : GlueCmp]

-- Structural recursion, so that `rfl` can still run the checker on a small declaration. Without the hint
-- Lean takes well-founded recursion, whose definitions it does not unfold. (`spine` looks at its fuel before
-- anything else for the same reason.)
mutual
  def evalTy (tries : Nat) : Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)
    | 0, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, S, _, _, Φ, Γ, A =>
        stepTy (fun Φ Γ A => evalTy tries fuel S Φ Γ A)
          (fun u {_ _} Φ Γ t =>
            if isNormal t then .ok t
            else attempt (fun tries h => eval fuel ⟨tries, S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] h) tries .leaf)
          Φ Γ A
  termination_by structural fuel => fuel

  /-- Evaluate `s`. The table and what the waiting steps need (`rs`) come from the caller. -/
  def eval : Nat → {d n : Nat} → Cx d n → Bool → Code d n → List (Root d n) → Table d n → Res d n
    | 0, _, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, _, _, cx, u, s, rs, h =>
        step (fun u s rs h => eval fuel cx u s rs h) cx.S
          (fun t => stepTm fuel (fun Φ Γ A => evalTy cx.tries fuel cx.S Φ Γ A)
            (fun u {_ _} Φ Γ t =>
              if isNormal t then .ok t
              else attempt (fun tries h => eval fuel ⟨tries, cx.S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] h)
                cx.tries .leaf)
            u cx.S cx.Φ cx.Γ t)
          (fun t x => elimTm (fun Φ Γ A => evalTy cx.tries fuel cx.S Φ Γ A)
            (fun u {_ _} Φ Γ t =>
              if isNormal t then .ok t
              else attempt (fun tries h => eval fuel ⟨tries, cx.S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] h)
                cx.tries .leaf)
            u cx.S cx.Φ cx.Γ t x)
          u s rs (h.tidy (Nat.beq cx.tries 0) s rs)
  termination_by structural fuel => fuel
end

/-- The weak-head normal form of a term. -/
def whnfTm (fuel : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Tm d n) :=
  if isNormal t then .ok t
  else attempt (fun tries h => eval fuel ⟨tries, S, Φ, Γ⟩ u (.clo (.of (k := 0) t .nil)) [] h) 3 .leaf

/-- The weak-head normal form of a type. -/
def whnfTy (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    CheckOutcome (Ty d n) := evalTy 3 fuel S Φ Γ A

end Feijoa.Kernel.Shared
