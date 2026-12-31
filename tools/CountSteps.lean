module

public meta import Lean.Elab.PreDefinition.Main
public meta import Lean.Elab.PreDefinition.Structural.Eqns
public meta import Lean.Elab.PreDefinition.WF.Eqns
public meta import Lean.Elab.Command
public meta import Lean.Meta.Match.MatcherApp
public meta import Lean.Elab.Tactic.Meta
public meta import Lean.Util.ForEachExpr

/-!
# Counting the steps of a function (`count_steps`)

`count_steps f` defines `f.steps`, which takes the arguments of `f` and returns how many calls `f` makes
on them, and `count_steps f g` does so for `f` and then for `g`. A proof that `f.steps` is small bounds
the work of `f` itself, since nobody writes the count: it is read off the definition of `f`. That it
counts what the definition does is this file's job, and is not proved. `docs/design/proof-coverage.md`
says how the bounds are used, and what they leave out.

**What counts.** One step for each call of `f`, plus the steps of every call in its body, as if each
argument, each `let` and each `Thunk` were evaluated before it is used. Only the branch that `if`, `match`, `&&` or `||` takes counts.
Building or taking apart a constructor and the operations in `freeOps` take no step of their own, and nor does the number of a constructor (`ctorIdx`).
Proofs and types take none, since they do not run.

**Functions as arguments.** If `f` takes a function `g`, then `f.steps` takes `g_steps` after it, the
steps of `g` on its arguments. If `g` changes in a recursion, write it after the `match`, as in
`| .succ e => fun g => ..`: a pattern for `g` would hide which function it is.

**Nothing is left out silently.** A call of a function with no count is an error. So is a function that
is passed where the type is a variable, an instance whose operations are not visible, and a call of a
function that some data carries. The ways out are to count that function too, or to write its
`steps` by hand, which then needs a line in `cost_exceptions.txt`.

**For proofs.** `unfold_steps` unfolds the counts in a goal once, and `use_bounds [h, ..]` adds what
hypotheses and `h, ..` say about those that are left. Then `omega` usually finishes.
-/

public meta section
open Lean Meta Elab

namespace Feijoa.Cost

/-- The functions with a generated count. A count that is not here was written by hand. -/
initialize countedExt : TagDeclarationExtension ← mkTagDeclarationExtension

/-- Operations that count as part of the call that they stand in. The ones on `Nat` take longer on numbers
    of more than 63 bits. A character is a number of 32 bits. -/
def freeOps : NameSet := .ofList [
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.lor, ``Nat.land, ``Nat.shiftRight, ``Nat.shiftLeft,
  ``Nat.testBit, ``Nat.succ,
  ``Nat.pred, ``Nat.beq, ``Nat.ble, ``Nat.max, ``Nat.min,
  ``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``instDecidableEqNat, ``instDecidableEqBool, ``Bool.decEq,
  ``Bool.not, ``not, ``Fin.val, ``HEq, ``Eq.refl, ``Array.size, ``Array.getInternal, ``Array.get!Internal,
  ``instDecidableNot, ``instDecidableEqFin, ``Char.toNat, ``Char.ofNat, ``instDecidableEqChar,
  ``UInt64.add, ``UInt64.mul, ``UInt64.xor, ``UInt64.shiftRight, ``UInt64.ofNat, ``UInt64.toNat, ``Nat.toUInt64]

/-- `n` gives the number of the constructor of a value, which takes no step either. -/
def isCtorIdx (env : Environment) : Name → Bool
  | .str ind s => s == "ctorIdx" && env.contains (.str ind "casesOn")
  | _ => false

def stepsName (n : Name) : Name := n ++ `steps

def isData (type : Expr) : MetaM Bool := do
  if ← isProp type then return false
  return !(← whnf type).isSort && !(← forallTelescopeReducing type fun _ b => return b.isSort)

/-- `some n`: a function that takes `n` arguments and computes. -/
def funArity? (type : Expr) : MetaM (Option Nat) := do
  unless ← isData type do return none
  let type ← whnfR type
  unless type.isForall do return none
  some <$> forallTelescopeReducing type fun xs _ => pure xs.size

structure Ctx where
  group : NameSet
  funs : Std.HashMap FVarId Expr := {}

abbrev CountM := ReaderT Ctx MetaM

def zero := mkNatLit 0
def plus (a b : Expr) : Expr :=
  if a == zero then b else if b == zero then a else mkNatAdd a b

def stepsType (type : Expr) (n : Nat) : MetaM Expr :=
  forallBoundedTelescope type n fun xs _ => mkForallFVars xs (mkConst ``Nat)

/-- `k` with the next `n` arguments of a function of this type. A function argument is followed by its own
    count, which `funs` then has. -/
partial def withCountedArgs {α : Type} (type : Expr) (n : Nat) (k : (args counted : Array Expr) → CountM α)
    (args counted : Array Expr := #[]) : CountM α := do
  if n == 0 then return ← k args counted
  forallBoundedTelescope type (some 1) fun xs type => do
    let x := xs[0]!
    let t ← inferType x
    let args := args.push x
    match ← funArity? t with
    | some m => withLocalDeclD ((← x.fvarId!.getUserName).appendAfter "_steps") (← stepsType t m) fun s =>
        withReader (fun c => { c with funs := c.funs.insert x.fvarId! s }) <|
          withCountedArgs type (n - 1) k args (counted ++ #[x, s])
    | none => withCountedArgs type (n - 1) k args (counted.push x)

mutual

partial def costArgs (args : Array Expr) : CountM Expr := do
  let mut r := zero
  for a in args do r := plus r (← cost a)
  return r

/-- The steps of a function value, as a function of its arguments. -/
partial def funCost (f : Expr) (n : Nat) : CountM Expr := do
  if let .fvar x := f then if let some s := (← read).funs[x]? then return s
  forallBoundedTelescope (← inferType f) n fun xs _ => do
    mkLambdaFVars xs (← cost (f.beta xs))

/-- The arguments of the counting function of a function of this type: a function argument is followed by
    its own count. -/
partial def countedArgs (who : MessageData) (type : Expr) (args : Array Expr) : CountM (Array Expr) := do
  let mut type := type
  let mut out := #[]
  for a in args do
    type ← whnf type
    let .forallE _ d b _ := type | throwError "count_steps: {who} is applied to more arguments than its definition takes"
    out := out.push a
    let actual ← instantiateMVars (← inferType a)
    match ← funArity? d, ← funArity? actual with
    | some n, _ => out := out.push (← funCost a n)
    | none, some _ => throwError "count_steps: {who} takes a function at a type variable, so its steps are not seen:{indentExpr a}"
    | none, none => if (← isClass? d).isSome && !(← isProp d) && !d.isAppOf ``Decidable then
        throwError "count_steps: {who} takes an instance whose steps are not seen:{indentExpr a}"
    type := b.instantiate1 a
  return out

/-- The steps of evaluating `e`, arguments first. -/
partial def cost (e : Expr) : CountM Expr := do
  match e with
  | .mdata _ e => cost e
  | .proj _ _ e => cost e
  | .letE x t v b _ =>
      if ← isData t then
        if let some n ← funArity? t then
          let v' := v.consumeMData
          unless v'.isLambda || v'.isConst || v'.isFVar do
            throwError "count_steps: this `let` works out a function, and a count at its calls would leave that \
              work out. Write its value as a `fun`:{indentExpr v}"
          let s ← funCost v n
          return ← withLocalDeclD x t fun x => do
            let r ← withReader (fun c => { c with funs := c.funs.insert x.fvarId! s }) (cost (b.instantiate1 x))
            return r.replaceFVar x v
      let r ← withLetDecl x t v fun x => do mkLetFVars (usedLetOnly := true) #[x] (← cost (b.instantiate1 x))
      return plus (← cost v) r
  | .lam .. | .lit _ | .sort _ | .forallE .. | .bvar _ | .mvar _ => return zero
  | .fvar _ => return zero
  | .const n _ => callOf e n #[]
  | .app .. =>
    if ← isProof e <||> isType e then return zero
    let f := e.getAppFn; let args := e.getAppArgs
    match f with
    | .lam .. => match f, args with
      | .lam x t b _, args => cost (mkAppN (.letE x t args[0]! (mkAppN b (args.extract 1 args.size |>.map (·.liftLooseBVars 0 1))) false) #[])
      | _, _ => unreachable!
    | .fvar x =>
      let some s := (← read).funs[x]? | throwError "count_steps: the steps of a function are not known:{indentExpr e}"
      return plus (← costArgs args) (s.beta args)
    | .const n _ => callOf e n args
    | .mdata _ f => cost (mkAppN f args)
    | _ => throwError "count_steps: cannot count{indentExpr e}"

partial def callOf (e : Expr) (n : Name) (args : Array Expr) : CountM Expr := do
  let env ← getEnv
  if ← isProof e <||> isType e then return zero
  match n, args with
  | ``ite, #[_, c, i, t, u] => return plus (← cost i) (← branch c i (← cost t) (← cost u))
  | ``dite, #[_, c, i, t, u] =>
      let arm (t : Expr) (c : Expr) := withLocalDeclD `h c fun h => do mkLambdaFVars #[h] (← cost (t.beta #[h]))
      let t' ← arm t c; let u' ← arm u (mkNot c)
      if t'.bindingBody! == zero && u'.bindingBody! == zero then return ← cost i
      return plus (← cost i) (mkAppN (mkConst ``dite [1]) #[mkConst ``Nat, c, i, t', u'])
  | ``cond, #[_, c, t, u] => return plus (← cost c) (← ifBool c (← cost t) (← cost u))
  | ``and, #[a, b] => return plus (← cost a) (← ifBool a (← cost b) zero)
  | ``or, #[a, b] => return plus (← cost a) (← ifBool a zero (← cost b))
  | ``Eq.rec, #[_, _, _, m, _, _] | ``Eq.ndrec, #[_, _, _, m, _, _] | ``Eq.mpr, #[_, _, _, m] | ``cast, #[_, _, _, m]
  | ``id, #[_, m] => return ← cost m
  -- A thunk is evaluated once at most, so all of it counts where it is built, and nothing where it is used.
  | ``Thunk.mk, #[_, f] => return ← cost (f.beta #[mkConst ``Unit.unit])
  | ``Thunk.pure, #[_, m] | ``Thunk.get, #[_, m] => return ← cost m
  | _, _ => pure ()
  if let some m ← matchMatcherApp? e (alsoCasesOn := true) then return ← matchCost m
  if (← read).group.contains n || env.contains (stepsName n) then
    let info ← getConstInfo n
    let arity := (← forallTelescopeReducing info.type fun xs _ => pure xs.size)
    if args.size < arity then
      if (← funArity? (← inferType e)).isSome && !args.isEmpty then return ← costArgs args
      return zero
    let lvls := e.getAppFn.constLevels!
    let as ← countedArgs (.ofConstName n) (info.type.instantiateLevelParams info.levelParams lvls) args
    return plus (← costArgs args) (mkAppN (.const (stepsName n) lvls) as)
  if env.isConstructor n || freeOps.contains n || isCtorIdx env n || (← isTypeFormer n) then return ← costArgs args
  if let some p ← getProjectionFnInfo? n then
    if p.fromClass then
      if let some c ← share? e then return c
      if let some e' ← withDefault <| unfoldProj? e then return ← cost e'
      throwError "count_steps: cannot see which function this is:{indentExpr e}"
    if args.size > p.numParams + 1 then
      throwError "count_steps: the steps of a function that data carries are not known:{indentExpr e}"
    return ← costArgs args
  if (← isInstance n) || (← isReducible n) then
    if let some c ← share? e then return c
    if let some e' ← withDefault <| unfoldDefinition? e then return ← cost e'
  throwError "count_steps: {.ofConstName n} has no count. Give it one first"
where
  isTypeFormer (n : Name) : MetaM Bool := do return !(← isData (← getConstInfo n).type)
  /-- The steps of the arguments of `e` that take work, and those of `e` with a variable for each, so that
      unfolding `e` does not count them again. -/
  share? (e : Expr) : CountM (Option Expr) := do
    let rec go (i : Nat) (args xs vs : Array Expr) : CountM (Option Expr) := do
      if h : i < args.size then
        let a := args[i].consumeMData
        if a.isApp && a.getAppFn.isConst then
          let t ← inferType a
          if (← isData t) && (← funArity? t).isNone && (← isClass? t).isNone then
            if (← cost a) != zero then
              return ← withLocalDeclD `a t fun x => go (i + 1) (args.set i x) (xs.push x) (vs.push a)
        go (i + 1) args xs vs
      else if xs.isEmpty then return none
      else
        let c ← cost (mkAppN e.getAppFn args)
        return some (plus (← costArgs vs) (c.replaceFVars xs vs))
    go 0 e.getAppArgs #[] #[]
  unfoldProj? (e : Expr) : MetaM (Option Expr) := do
    let some e ← unfoldDefinition? e | return none
    return some (← whnfCore e)
  branch (c i t u : Expr) : MetaM Expr := do
    if t == zero && u == zero then return zero
    return mkAppN (mkConst ``ite [1]) #[mkConst ``Nat, c, i, t, u]
  ifBool (c t u : Expr) : MetaM Expr := do
    if t == zero && u == zero then return zero
    return mkAppN (mkConst ``cond [1]) #[mkConst ``Nat, c, t, u]

/-- For each branch of a `match` on functions too, as in `List.any`: which of its variables are such functions, and
    their steps. -/
partial def funFields (m : MatcherApp) : CountM (Array (Array (Nat × Expr))) := do
  let mut steps : Array (Nat × Expr) := #[]
  for d in m.discrs, i in 0...* do
    if let some n ← funArity? (← inferType d) then steps := steps.push (i, ← funCost d n)
  if steps.isEmpty then return #[]
  let type ← instantiateForall (← inferType (.const m.matcherName m.matcherLevels.toList)) m.params
  forallBoundedTelescope type (some (1 + m.discrs.size + m.alts.size)) fun xs _ => do
    let mut out := #[]
    for alt in xs.extract (1 + m.discrs.size) xs.size do
      out := out.push (← forallTelescope (← inferType alt) fun ys r => do
        let pats := r.getAppArgs
        return steps.filterMap fun (i, s) => do
          let p ← pats[i]?
          return (← ys.findIdx? (· == p), s))
    return out

partial def matchCost (m : MatcherApp) : CountM Expr := do
  let k := m.remaining.size
  let motive ← lambdaBoundedTelescope m.motive m.discrs.size fun xs b => do
    let b ← whnfR b
    withCountedArgs b k fun _ ys => do mkLambdaFVars xs (← mkForallFVars ys (mkConst ``Nat))
  let funs ← funFields m
  let mut allZero := true
  let mut alts := #[]
  for a in m.alts, i in 0...* do
    let info := m.altInfos[i]!
    let n := info.numFields + info.numOverlaps + (if info.hasUnitThunk then 1 else 0) + (m.discrInfos.filter (·.hName?.isSome)).size
    let alt ← forallBoundedTelescope (← inferType a) n fun xs _ => do
      let a := a.beta xs
      let known := (funs[i]?.getD #[]).foldl (init := (← read).funs) fun known (j, s) => match xs[j]? with
        | some x => known.insert x.fvarId! s
        | none => known
      withReader ({ · with funs := known }) <| withCountedArgs (← inferType a) k fun args ys => do
        let c ← cost (a.beta args)
        return (← mkLambdaFVars xs (← mkLambdaFVars ys c), c == zero)
    allZero := allZero && alt.2
    alts := alts.push alt.1
  let d := plus (← costArgs m.discrs) (← costArgs m.remaining)
  if allZero then return d
  let lvls := match m.uElimPos? with | some i => m.matcherLevels.set! i 1 | none => m.matcherLevels
  let mut remaining := #[]
  for a in m.remaining do
    remaining := remaining.push a
    if let some n ← funArity? (← inferType a) then remaining := remaining.push (← funCost a n)
  return plus d (mkAppN (.const m.matcherName lvls.toList) (m.params ++ #[motive] ++ m.discrs ++ alts ++ remaining))
end

/-- Put `+ 1` where a value of the counted function is reached. -/
partial def addOne (e : Expr) : Expr := mkNatAdd e (mkNatLit 1)

def bodyOf (n : Name) : MetaM (Array Name × Expr) := do
  let env ← getEnv
  if let some i := Structural.eqnInfoExt.find? env n then return (i.declNames, i.value)
  if let some i := WF.eqnInfoExt.find? env n then return (i.declNames, i.value)
  let some v := (← getConstInfo n).value? | throwError "count_steps: {.ofConstName n} has no definition"
  return (#[n], v)

/-- The type and the body of `g.steps`. -/
partial def stepsDef (group : NameSet) (value : Expr) (xs : Array Expr) (i : Nat) (ys : Array Expr)
    (funs : Std.HashMap FVarId Expr) : MetaM (Expr × Expr) := do
  if h : i < xs.size then
    let x := xs[i]
    let t ← inferType x
    match ← funArity? t with
    | some n =>
        withLocalDeclD ((← x.fvarId!.getUserName).appendAfter "_steps") (← stepsType t n) fun s =>
          stepsDef group value xs (i + 1) (ys ++ #[x, s]) (funs.insert x.fvarId! s)
    | none => stepsDef group value xs (i + 1) (ys.push x) funs
  else
    let c ← (cost (value.beta xs)).run { group, funs }
    return (← mkForallFVars ys (mkConst ``Nat), ← mkLambdaFVars ys (addOne c))

/-- Define `f.steps` for `f` and the functions that are defined together with it. -/
def countSteps (ref : Syntax) (f : Name) : TermElabM Unit := do
  let (group, _) ← bodyOf f
  let mut pre := #[]
  for g in group do
    let info ← getConstInfo g
    let (_, value) ← bodyOf g
    let (type, value) ← forallTelescopeReducing info.type fun xs _ => stepsDef (.ofArray group) value xs 0 #[] {}
    let value ← instantiateMVars value
    pre := pre.push { ref, kind := .def, levelParams := info.levelParams, modifiers := {}, declName := stepsName g,
                      binders := mkNullNode, type := ← instantiateMVars type, value, termination := .none : PreDefinition }
  addPreDefinitions ({}, #[]) pre
  for g in group do modifyEnv (countedExt.tag · (stepsName g))

/-- Is `e` a call of a counting function? -/
def isStepsCall (e : Expr) : Bool := match e.getAppFn with
  | .const (.str _ "steps") _ => e.isApp && !e.hasLooseBVars
  | _ => false

/-- Reduce each `match` in `e` whose branch is decided. -/
def reduceMatches (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    match ← reduceMatcher? e with
    | .reduced e' => return .visit e'.headBeta
    | _ => return .continue)

/-- Replace each call of a counting function by its count for these arguments, where their shape decides it. -/
def unfoldSteps (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    unless isStepsCall e do return .continue
    match ← unfoldDefinition? e with
    | some e' => return .done (← reduceMatches (← whnfCore e'))
    | none => return .continue)

/-- `unfold_steps`: the goal with every count unfolded once. It evaluates, so it needs no equation lemmas. -/
elab "unfold_steps" : tactic => Tactic.liftMetaTactic1 fun g => g.withContext do
  g.replaceTargetDefEq (← unfoldSteps (← instantiateMVars (← g.getType)))

/-- `use_bounds [h, ..]`: for each count in the goal, add what the local hypotheses and `h, ..` say about it. -/
elab "use_bounds" "[" hs:ident,* "]" : tactic => Tactic.withMainContext do
  let mut facts := #[]
  for h in hs.getElems do facts := facts.push (← Term.withSynthesize <| Term.elabTerm (← `(@$h)) none)
  for d in ← getLCtx do
    unless d.isImplementationDetail do if ← isProp d.type then facts := facts.push d.toExpr
  let found ← IO.mkRef (#[] : Array Expr)
  (← instantiateMVars (← Tactic.getMainTarget)).forEach fun e => do
    if isStepsCall e && !(← found.get).contains e then found.modify (·.push e)
  let calls ← found.get
  let mut g ← Tactic.getMainGoal
  for c in calls do
    for f in facts do
      let r ← observing? do
        let type ← inferType f
        let (xs, _, body) ← forallMetaTelescopeReducing type
        let some p := body.find? fun e => isStepsCall e && e.getAppFn == c.getAppFn | failure
        unless ← withReducible (isDefEq p c) do failure
        let pr ← instantiateMVars (mkAppN f xs)
        if pr.hasExprMVar then failure
        return pr
      if let some pr := r then
        let (_, g') ← (← g.assert `bound (← instantiateMVars (← inferType pr)) pr).intro1
        g := g'
  Tactic.replaceMainGoal [g]

/-- `count_steps f g ..` defines `f.steps`, `g.steps` and so on. -/
syntax (name := countStepsCmd) "count_steps " ident+ : command

@[command_elab countStepsCmd] def elabCountSteps : Command.CommandElab := fun stx => do
  for f in stx[1].getArgs do
    Command.liftTermElabM do
      let n ← realizeGlobalConstNoOverloadWithInfo f
      Term.withDeclName (stepsName n) <| countSteps f n

end Feijoa.Cost
