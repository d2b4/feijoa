import CountSteps

/-!
# Which functions have a proved cost bound (`cost-coverage`)

`cost-coverage DIR` compares three lists in `DIR` (`scripts/gates/`) with the compiled code:

- `cost_gaps.txt` has the functions that had no good bound when the rule began (ADR-45). It only gets shorter:
  `--shrink DIR` prints it without the lines that are no longer true, and `scripts/gates/cost_list.py` refuses new ones.
  If a bound on the calls of a function moved it to another kind, its line gets that kind.
- `cost_exceptions.txt` has those that came or changed since and got no bound, each with a reason that the
  reviewers accepted.
- `cost_phases.txt` has the phases of the program, each with the function that runs it and the theorem that
  bounds its steps, or the issue for proving one.

`cost-coverage` alone prints every function without a good bound. Modules named after `DIR` are read too, for
the tests of this gate.

**The functions** are the recursive ones that `feijoa` can reach. A line starts with the kind of recursion
(`kindOf`), or with `written` if the only bound is in the size of a term written out (`writtenOut`). Then comes a
fingerprint of the definition's text, so that a function that changed is no longer on the list. Each `f.steps` that
somebody wrote by hand instead of with `count_steps`, in any module, is a line too.

A theorem in `Feijoa/Cost/` bounds `f` if it ends in `a ≤ b` or `a = b`, where `a` mentions `f.steps` and
`b` mentions no count. So a bound can't be stated in terms of the steps themselves.

A function that loops only through a function of Lean's library, such as `List.map`, is not listed. The bound of
the phase that runs it has to count those loops.
-/

open Lean Elab

/-- Is `n` a count? -/
def isSteps : Name → Bool
  | .str _ "steps" => true
  | _ => false

def countsIn (e : Expr) : Array Name := e.getUsedConstants.filter isSteps

/-- The functions that this theorem statement bounds. -/
partial def boundedBy : Expr → Array Name
  | .forallE _ _ b _ => boundedBy b
  | .mdata _ b => boundedBy b
  | e =>
    let sides? := match e.getAppFn, e.getAppArgs with
      | .const ``LE.le _, #[_, _, a, b] => some (a, b)
      | .const ``Eq _, #[_, a, b] => some (a, b)
      | _, _ => none
    match sides? with
    | some (a, b) => if (countsIn b).isEmpty then (countsIn a).map (·.getPrefix) else #[]
    | none => #[]

section
private def c (n : Name) : Expr := mkConst n
private def le (a b : Expr) := mkApp4 (mkConst ``LE.le [0]) (c ``Nat) (c ``instLENat) a b
private def bounds (a b : Expr) := boundedBy (.forallE `x (c ``Nat) (le a b) .default)
#guard bounds (mkNatAdd (c `f.steps) (c `three)) (c `size) == #[`f]
#guard bounds (c `f.steps) (mkNatAdd (c `size) (c `g.steps)) == #[]
#guard bounds (c `size) (c `f.steps) == #[]
#guard boundedBy (mkApp3 (mkConst ``Eq [1]) (c ``Nat) (c `f.steps) (c `size)) == #[`f]
end

def moduleOf (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).elim .anonymous fun i => env.header.moduleNames[i.toNat]!

def isOurs (module : Name) : Bool := module.getRoot matches `Feijoa | `Main

def isFunction (env : Environment) (n : Name) : Bool :=
  env.find? n matches some (.defnInfo _) | some (.opaqueInfo _) | some (.axiomInfo _)

/-- The definition as written, before Lean compiled its recursion, if it is recursive. -/
def recursive? (env : Environment) (n : Name) : Option Expr :=
  (Structural.eqnInfoExt.find? env n).map (·.value) <|> (WF.eqnInfoExt.find? env n).map (·.value)

/-- Every function of ours that `main` reaches. Proofs are left out, since they do not run. -/
partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: todo, seen =>
    if seen.contains n || !isOurs (moduleOf env n) then reach env todo seen else
    match env.find? n with
    | some (.defnInfo d) =>
      reach env (((recursive? env n).getD d.value).getUsedConstants.toList ++ todo) (seen.insert n)
    | _ => reach env todo seen

/-! ## What kind of recursion it is -/

def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

/-- Does a function of type `t` return a structure with functions in it? -/
def returnsFunctions (env : Environment) : Expr → Bool
  | .forallE _ _ b _ => returnsFunctions env b
  | t => t.getAppFn.constName?.any fun n =>
    isOurs (moduleOf env n) && match env.find? n with
      | some (.inductInfo { ctors := [c], numParams, .. }) =>
        fields ((env.find? c).elim t (·.type)) numParams
      | _ => false
where fields : Expr → Nat → Bool
  | .forallE _ _ b _, k + 1 => fields b k
  | .forallE _ (.forallE ..) _ _, 0 => true
  | .forallE _ _ b _, 0 => fields b 0
  | _, _ => false

/-- Where the arguments of a `match` or `casesOn` are: those it takes apart, and its cases. -/
def cases? (env : Environment) (n : Name) : Option ((Nat × Nat) × (Nat × Nat)) :=
  if let some m := Meta.Match.Extension.getMatcherInfo? env n then
    let first := m.numParams + 1
    let alts := first + m.numDiscrs
    some ((first, alts), (alts, alts + m.numAlts))
  else if isCasesOnRecursor env n then
    match env.find? n.getPrefix with
    | some (.inductInfo i) =>
      let major := i.numParams + 1 + i.numIndices
      some ((major, major + 1), (major + 1, major + 1 + i.ctors.length))
    | _ => none
  else none

/-- The most calls of functions in `group` on one way through `e`, of those whose arguments `counts` accepts. A
    function that is handed on counts as often as `runs` says, and a call that returns functions counts twice. -/
partial def callsOn (env : Environment) (group : NameSet) (counts : Name → Array Expr → Bool) (e : Expr) : Nat :=
  let go := callsOn env group counts
  -- How often `f` runs its argument `k` on one way: at most twice is all that we need to know.
  let runs (f : Name) (k : Nat) : Nat :=
    if f.getRoot matches `List | `Array then 2
    else if !isOurs (moduleOf env f) && !(moduleOf env f).isAnonymous || env.isConstructor f then 1
    else if (recursive? env f).isSome then 2
    else match env.find? f with
      | some (.defnInfo d) =>
        let rec at' : Nat → Expr → Nat
          | 0, .lam _ _ b _ => callsOn env (.ofList [`argument]) (fun _ _ => true) (b.instantiate1 (.const `argument []))
          | k + 1, .lam _ _ b _ => at' k b
          | _, _ => 2
        min 2 (at' k d.value)
      | _ => 2
  let handedOn (a : Expr) := a.isLambda || a.getAppFn.constName?.any fun f =>
    group.contains f && a.getAppNumArgs < (env.find? f).elim 1 (arity ·.type)
  let sum (es : Array Expr) := es.foldl (· + go ·) 0
  let most (es : Array Expr) := es.foldl (max · <| go ·) 0
  match e with
  | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    match f with
    | .const n _ =>
      if group.contains n then
        (if !counts n as then 0 else if returnsFunctions env ((env.find? n).elim e (·.type)) then 2 else 1) + sum as
      else if let some (_, alts, stop) := cases? env n then
        sum (as.extract 0 alts) + most (as.extract alts stop) + sum (as.extract stop as.size)
      else if n matches ``ite | ``dite then go as[1]! + go as[2]! + most (as.extract 3 as.size)
      else if n == ``cond then go as[1]! + most (as.extract 2 as.size)
      else
        as.foldl (init := (0, 0)) (fun (i, sum) a =>
          let calls := go a
          (i + 1, sum + if calls > 0 && handedOn a then runs n i * calls else calls)) |>.2
    | _ => go f + sum as
  | .const n _ => if group.contains n && counts n #[] then 1 else 0
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => go b
  | .letE _ _ v b _ => go v + go b
  | _ => 0

/-- For each variable, those that it is a part of. -/
abbrev Parts := Std.HashMap FVarId (Array FVarId)

/-- Gives each bound variable of `e` a name of its own, writes a function that a `let` names
    out at each use, drops each `let` that nothing uses, as the compiler does, and notes for the variables of a case of a `match` which
    variables were taken apart. -/
partial def nameVars (env : Environment) (whole : Array FVarId) (e : Expr) : StateM (Nat × Parts) Expr := do
  let fresh (b : Expr) (whole : Array FVarId) := do
    let v : FVarId := ⟨.num `v (← get).1⟩
    modify fun (k, ps) => (k + 1, ps.insert v whole)
    nameVars env whole (b.instantiate1 (.fvar v))
  match e with
  | .app .. =>
    let as := e.getAppArgs
    let taken := e.getAppFn.constName?.bind (cases? env)
    let mut out := #[]
    for a in as, k in [0:as.size] do
      let inside := match taken with
        | some ((d, d'), (c, c')) =>
          if c ≤ k && k < c' then (out.extract d d').filterMap fun | .fvar v => some v | _ => none else #[]
        | none => #[]
      out := out.push (← nameVars env inside a)
    return mkAppN (← nameVars env #[] e.getAppFn) out
  | .lam n t b i => return .lam n t (← fresh b whole) i
  | .letE n t v b i =>
    if t.isForall then nameVars env whole (b.instantiate1 v)
    else if b.hasLooseBVar 0 then return .letE n t (← nameVars env #[] v) (← fresh b #[]) i
    else nameVars env whole (b.lowerLooseBVars 1 1)
  | .mdata m b => return .mdata m (← nameVars env whole b)
  | .proj n i b => return .proj n i (← nameVars env #[] b)
  | _ => return e

/-- `v` and what it is a part of. -/
partial def wholes (ps : Parts) (v : FVarId) : List FVarId := v :: ((ps.getD v #[]).toList.flatMap (wholes ps))

/-- Is the recursion on a part of an argument, and not on a number? -/
def onData (env : Environment) (n : Name) : Bool :=
  let rec arg : Nat → Expr → Bool
    | 0, .forallE _ t _ _ => t.getAppFn.constName?.any (· != ``Nat)
    | k + 1, .forallE _ _ b _ => arg k b
    | _, _ => false
  (Structural.eqnInfoExt.find? env n).any fun i => arg i.recArgPos i.type

/-- The kind of a recursion:
    - `branches`: on some way through the body, two calls get the same part of an argument, or parts of which one is
      inside the other. Or the recursion counts down a number or another measure, and calls itself twice. So the work
      can double at each level.
    - `loops`: it counts down a number or another measure, and calls itself at most once on each way.
    - `walks`: each call gets another part of an argument. -/
def kindOf (env : Environment) (n : Name) (body : Expr) : String :=
  let group := .ofArray (((Structural.eqnInfoExt.find? env n).map (·.declNames) <|>
    (WF.eqnInfoExt.find? env n).map (·.declNames)).getD #[n])
  let (body, _, parts) := (nameVars env #[] body).run (0, {})
  if onData env n then
    let getsPart (v : FVarId) (f : Name) (as : Array Expr) :=
      let smaller := (Structural.eqnInfoExt.find? env f).bind fun i => as[i.recArgPos]?
      smaller.any fun a => (wholes parts v).any fun w => a.containsFVar w
    if parts.keys.any fun v => callsOn env group (getsPart v) body ≥ 2 then "branches" else "walks"
  else if callsOn env group (fun _ _ => true) body ≥ 2 then "branches" else "loops"

section
private def once : List Nat → Nat
  | [] => 0
  | x :: xs => x + once xs
private def twice : List Nat → Nat
  | [] => 0
  | _ :: xs => if twice xs == 0 then 1 else twice xs
private def inner : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: y :: xs => inner xs + inner (y :: xs)
private def oneWay : List Nat → Nat
  | [] => 0
  | x :: xs => if x == 0 then oneWay xs else oneWay xs + 1
private def andThen (x : Option Nat) (f : Nat → Option Nat) : Option Nat := x.bind f
private def bound : List Nat → List Nat → Option Nat
  | [], ys => some ys.length
  | x :: xs, ys => andThen (some x) fun k => bound xs (k :: ys)
private def again (f : List Nat → Nat) (xs : List Nat) : Nat := if f xs == 0 then 0 else f xs
private def pass (f : List Nat → Nat) (xs : List Nat) : Nat := again f xs
private def handedOn : Nat → List Nat → Nat
  | 0, _ => 0
  | n + 1, xs => pass (handedOn n) xs
private def named : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => let go := named n; go x + go (x + 1)
private def fuel : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => fuel n x + 1
private def fuel2 : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => fuel2 n (fuel2 n x)
run_cmd do
  let env ← getEnv
  for (f, kind) in [(``once, "walks"), (``twice, "branches"), (``inner, "branches"), (``oneWay, "walks"),
      (``bound, "walks"), (``handedOn, "branches"), (``named, "branches"), (``fuel, "loops"), (``fuel2, "branches")] do
    let some body := recursive? env f | throwError "{f} is not recursive"
    unless kindOf env f body == kind do throwError "{f} is {kindOf env f body} and not {kind}"
end

/-! ## Whether it changed -/

/-- What the text of a definition says, in 32 bits. It does not depend on the names of bound variables, on the
    numbers that Lean gives to the functions it makes for each `match`, or on what is `private`. -/
partial def fingerprint (env : Environment) (e : Expr) : UInt64 :=
  let e := e.replace fun
    | .const n _ =>
      let user := (privateToUserName? n).getD n
      if user.isInternalDetail || (Meta.Match.Extension.getMatcherInfo? env n).isSome then
        some (.lit (.natVal ((env.find? n).elim 0 fun i => (fingerprint env i.type).toNat)))
      else some (.const user [])
    | .mdata _ b => some (.lit (.natVal (fingerprint env b).toNat))
    | _ => none
  (e.hash >>> 32) ^^^ (e.hash &&& 0xffffffff)

def hex (n : UInt64) : String := String.ofList ((List.range 8).reverse.map fun i => ((n.toNat >>> (4 * i)) % 16).digitChar)

/-! ## Bounds in the size of a term written out

Evaluation builds terms that share parts. Such a term can be exponentially larger written out than it is in memory, so
a bound in its written-out size does not rule out exponential time (`Feijoa/Cost/Stored.lean`, issue #697). -/

/-- The types of the terms that evaluation and extraction build. -/
def builtTypes : NameSet := .ofList [`Feijoa.Syntax.Tm, `Feijoa.Syntax.Ty, `Feijoa.Extract.IRExpr]

/-- Measures of such terms that count a shared part once, or not at all. -/
def storedMeasures : NameSet := .ofList [`Feijoa.Syntax.Tm.StoredIn, `Feijoa.Syntax.Ty.StoredIn]

def takesBuilt : Expr → Bool
  | .forallE _ t b _ => t.getAppFn.constName?.any builtTypes.contains || takesBuilt b
  | _ => false

/-- Does `e` mention, itself or through definitions of ours, a recursive function on a type of `builtTypes`? -/
partial def writtenOut (env : Environment) (e : Expr) : Bool := go e.getUsedConstants.toList {}
where go : List Name → NameSet → Bool
  | [], _ => false
  | n :: todo, seen =>
    if seen.contains n || storedMeasures.contains n || !isOurs (moduleOf env n) then go todo seen else
    match env.find? n with
    | some (.defnInfo d) =>
      match recursive? env n with
      | some v => takesBuilt d.type || go (v.getUsedConstants.toList ++ todo) (seen.insert n)
      | none => go (d.value.getUsedConstants.toList ++ todo) (seen.insert n)
    | _ => go todo seen

/-- A bound without its left side: the assumptions and the right side, as the arguments of one expression. -/
def statedIn (e : Expr) (assumed : Expr := .sort .zero) : Expr :=
  match e with
  | .forallE _ t b _ => statedIn b (.app assumed t)
  | .mdata _ b => statedIn b assumed
  | e => .app assumed e.appArg!

/-- A function without a good bound. -/
structure Gap where
  kind : String
  text : String
  place : String
  deriving BEq

def Gap.line (g : Gap) : String := s!"{g.kind} {g.text} {g.place}"

def Gap.ofLine (l : String) : Gap :=
  match l.splitOn " " with
  | kind :: text :: place => ⟨kind, text, " ".intercalate place⟩
  | _ => ⟨"", "", l⟩

def order (g : Gap) : Nat := ["by", "branches", "loops", "written", "walks"].idxOf g.kind

def sorted (gs : Array Gap) : Array Gap :=
  gs.qsort fun a b => order a < order b || order a == order b && a.place < b.place

def placeOf (env : Environment) (n : Name) : String := s!"{moduleOf env n}: {(privateToUserName? n).getD n}"

/-- The functions of `feijoa` without a good bound. -/
def gaps (env : Environment) : Array Gap := Id.run do
  let mut bounded : NameSet := {}
  let mut written : NameSet := {}
  let mut out : Array Gap := #[]
  for (n, info) in env.constants.map₁ do
    let m := moduleOf env n
    unless isOurs m do continue
    match info with
    | .thmInfo t =>
      -- Lean's own equations for a count, such as `f.steps.eq_1 : f.steps [] = 1`, bound only one case.
      if (`Feijoa.Cost).isPrefixOf m && !isSteps n.getPrefix then
        for f in boundedBy t.type do
          if writtenOut env (statedIn t.type) then written := written.insert f else bounded := bounded.insert f
    | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ =>
      -- `count_steps` takes a constant of this name as the count of `n.getPrefix`, wherever it is.
      if isSteps n && isFunction env n.getPrefix && !Feijoa.Cost.countedExt.isTagged env n then
        out := out.push ⟨"by", "hand:", s!"{n}"⟩
    | _ => pure ()
  for n in (reach env [`main] {}).toList do
    if bounded.contains n then continue
    if let some body := recursive? env n then
      let kind := if written.contains n then "written" else kindOf env n body
      out := out.push ⟨kind, hex (fingerprint env body), placeOf env n⟩
  return sorted (out.toList.eraseDups.toArray)

/-- The lines of a list, without comments. -/
def entries (file : System.FilePath) : IO (Array String) :=
  return (← IO.FS.lines file).filter fun l => !(l.startsWith "#" || l.isEmpty)

/-- `KIND TEXT MODULE: NAME | REASON`. The reason links an issue, or starts with "Accepted: ". -/
def readException (l : String) : Except String Gap :=
  match l.splitOn " | " with
  | [g, reason] =>
    if reason.startsWith "Accepted: " || (reason.splitOn "#").any (·.front.isDigit) then .ok (.ofLine g)
    else .error s!"no reason that names an issue, and none that starts with \"Accepted: \": {l}"
  | _ => .error s!"not of the form KIND TEXT MODULE: NAME | REASON: {l}"

/-- Does the line `l` still say what `g` does? A function that got a bound in the size written out may keep its line. -/
def Gap.isStill (l g : Gap) : Bool :=
  l.text == g.text && l.place == g.place && (l.kind == g.kind || g.kind == "written")

/-- What is wrong with the two lists, given what the compiled code has. -/
def problems (now listed excepted : Array Gap) : Array String := Id.run do
  let mut out := #[]
  for g in now do
    if (listed ++ excepted).any (·.isStill g) then continue
    let old := (listed ++ excepted).find? (·.place == g.place)
    let what := match old, g.kind with
      | _, "written" => "its bound is in the size of a term written out, which can be exponentially larger than what is stored"
      | some o, _ => if o.text == g.text then s!"it is `{g.kind}` now, and not `{o.kind}`" else "it changed, and no theorem bounds its steps"
      | none, "by" => "this count is written by hand"
      | none, _ => "it is new, and no theorem bounds its steps"
    out := out.push s!"{g.line}\n      {what}"
  for g in listed ++ excepted do
    unless now.any g.isStill do out := out.push s!"{g.line}\n      this line is no longer true"
  for g in listed do
    if excepted.contains g || listed.count g > 1 then out := out.push s!"{g.line}\n      this line is there twice"
  return out

section
private def f1 : Gap := ⟨"walks", "1", "M: f"⟩
#guard (problems #[f1] #[f1] #[]).isEmpty
#guard (problems #[f1] #[] #[f1]).isEmpty
#guard (problems #[f1] #[] #[]).size == 1
#guard (problems #[{ f1 with kind := "written" }] #[f1] #[]).isEmpty
#guard (problems #[f1] #[{ f1 with kind := "written" }] #[]).size == 2
#guard (problems #[{ f1 with text := "2" }] #[f1] #[]).size == 2
#guard (problems #[] #[f1] #[]).size == 1
#guard (problems #[f1] #[f1] #[f1]).size == 1
#guard (readException "walks 1 M: f | Accepted: it runs once").isOk
#guard (readException "walks 1 M: f | it searches (#5)").isOk
#guard !(readException "walks 1 M: f | it searches").isOk
#guard !(readException "walks 1 M: f").isOk
end

/-- `PHASE | ENTRY | THEOREM or #ISSUE`. Checks the entry, and that the theorem bounds it. Prints how many functions
    that the phase reaches have no good bound. -/
def phase (env : Environment) (now : Array Gap) (l : String) : IO (Option String) := do
  let [title, entry, goal] := l.splitOn " | " | return s!"not of the form PHASE | FUNCTION | THEOREM or #ISSUE: {l}"
  let entry := entry.toName
  unless (reach env [`main] {}).contains entry do return s!"`feijoa` does not run {entry}: {l}"
  let runs := (reach env [entry] {}).toList.map (placeOf env)
  let runs : Std.HashSet String := .ofList runs
  let open_ := now.filter (runs.contains ·.place)
  let count k := (open_.filter (·.kind == k)).size
  if goal.startsWith "#" then
    IO.println s!"    {title}: no theorem yet ({goal}). Of what it runs, {count "branches"} branch, {count "loops"} loop, {count "walks"} walk without a bound, and {count "written"} have one in the size written out"
    return none
  match env.find? goal.toName with
  | some (.thmInfo t) =>
    if (boundedBy t.type).contains entry && !writtenOut env (statedIn t.type) then
      IO.println s!"    {title}: {goal}"
      return none
    return s!"{goal} is no bound on the steps of {entry}: {l}"
  | _ => return s!"no theorem {goal}: {l}"

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let (dir, shrink, extra) := match args with
    | "--shrink" :: dir :: extra => (dir, true, extra)
    | dir :: extra => (dir, false, extra)
    | [] => (".", false, [])
  let modules := #[`Feijoa.Audit, `Main, `CountSteps] ++ extra.toArray.map String.toName
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true)
  let now := gaps env
  if args.isEmpty then
    for g in now do IO.println g.line
    return 0
  let dir : System.FilePath := dir
  let listed := (← entries (dir / "cost_gaps.txt")).map Gap.ofLine
  if shrink then
    let still := listed.filterMap fun g =>
      if now.any g.isStill then some g else now.find? fun n => n.text == g.text && n.place == g.place
    for g in sorted still do IO.println g.line
    return 0
  let mut wrong := #[]
  let mut excepted := #[]
  for l in ← entries (dir / "cost_exceptions.txt") do
    match readException l with
    | .ok g => excepted := excepted.push g
    | .error e => wrong := wrong.push e
  wrong := wrong ++ problems now listed excepted
  for l in ← entries (dir / "cost_phases.txt") do
    if let some e ← phase env now l then wrong := wrong.push e
  if wrong.isEmpty then
    IO.println s!"    OK: {listed.size} functions of before 2026-12-31 without a good bound, {excepted.size} exceptions"
    return 0
  IO.eprintln "COST COVERAGE FAILED:"
  for e in wrong do IO.eprintln s!"  - {e}"
  IO.eprintln "Prove a bound in Feijoa/Cost/. `bash scripts/gates/cost_coverage.sh --write` takes lines out that are no longer true.\n\
    Where no bound can exist, docs/design/checker-cost.md says how to ask for an exception."
  return 1
