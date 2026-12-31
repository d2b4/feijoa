import Feijoa.CLI.CheckModule

/-!
# Rewrites that Must Not Change the Verdict (`fj-rewrites`)

Most recorded defects refused correct input (`docs/design/proof-coverage.md`). No theorem says what the elaborator accepts,
nor that the matcher and the kernel accept what it makes. This tests a property instead, on every declaration of the library: if a
declaration is accepted, so is the same one with its body annotated, bound by a `let`, passed through a
`fun`, given by a tactic, or with one argument named, and with its type given by the name of a definition (#670).

It rewrites one declaration at a time, elaborates it, and runs the matcher and the kernel on the result. The declarations
before it are the unchanged ones, from the interface files and the module's core file. A recursive body stays as it is where
the rewrite would hide the recursion.

By default each declaration gets one rewrite, in turn, which costs about as much as the elaboration. With `--all` it gets
every one, as in the weekly run. A rewrite that is refused for a good reason has a line in the file of exceptions, and
a line that is no longer needed is an error. `tests/boundaries.sh` ([#670]) tests that these are reported.

Usage: `fj-rewrites [--all] <output> <source> <its interface file> <its core file> <exceptions> [<file of an import>]...`
with the interface file (`.fji`) and the checked interface (`.fjk`) of each import.
-/

open Feijoa.CLI Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.ObjectFile

/-- The rewritten declaration, after any that it needs. None means that the rewrite does not apply. -/
abbrev Rewrite := SurfaceDecl → List SurfaceDecl

/-- A name that no source uses. -/
def fresh : Name := "rewrite_fresh".toList

/-- `f` with the body `b`, without the copy that has the old body's positions. -/
def withBody (d : SurfaceDecl) (b : SurfaceExpr) : SurfaceDecl := { d with body := some b, located := fun _ => none }

/-- The body, if the declaration is not recursive and its body is no tactic block. -/
def plainBody? (d : SurfaceDecl) : Option SurfaceExpr :=
  d.body.filter fun b => !b.isByTactics &&
    !b.anyScoped { onVar := fun _ _ x _ => nameEq x d.name, enterTactics := true } ()

def onBody (f : SurfaceDecl → SurfaceExpr → SurfaceExpr) : Rewrite := fun d =>
  (plainBody? d).toList.map fun b => withBody d (f d b)

/-- Move the parameters into the type, and let `f` take them off again. -/
def curried (f : SurfaceDecl → SurfaceExpr → SurfaceExpr) : Rewrite := fun d =>
  if d.isInstance || d.params.isEmpty || !d.params.all (·.mode == .explicit) then [] else
    (plainBody? d).toList.map fun b =>
      { withBody d (f d b) with params := [], retTy := d.params.foldr (fun p t => .pi .explicit p.name p.ty t) d.retTy }

/-- Tactics are for theorems and opaque definitions. -/
def ifOpaque (r : Rewrite) : Rewrite := fun d => if d.kind == .defDecl then [] else r d

/-- A definition of `body` with the name `fresh`, the type `retTy` and the parameters of `d`. Its parameters are explicit. -/
def typeAlias (d : SurfaceDecl) (retTy body : SurfaceExpr) : SurfaceDecl :=
  let params := d.params.map fun p => { p with mode := if p.mode == .inst then .inst else .explicit }
  { span := d.span, kind := .defDecl, name := fresh, levelParams := d.levelParams, params, retTy, body := some body }

/-- Name the type by a definition in the universe `level`. The universe has to be the exact one: Feijoa's are not
    cumulative (ADR-10). -/
def nameType (level : SurfaceDecl → SLvl) : Rewrite := fun d =>
  let names := d.params.map (·.name)
  if names.any (nameEq · wildcardName) || !names.Nodup || d.body.isNone then [] else
    let levels? := if d.levelParams.isEmpty then none else some (d.levelParams.map .var)
    let retTy := d.params.foldl (fun e p =>
      .app e (if p.mode == .inst then .unOp .instArg (.var p.name) else .var p.name)) (.var fresh levels?)
    [typeAlias d (.leaf (.u (level d))) d.retTy, { d with retTy, located := fun _ => none }]

/-- `e` with `f` applied at its `k`-th place among those where `f` applies, or the number of places that are missing.
    It looks below applications, `fun`, `let` and the constructors, not into types or eliminators. -/
partial def atPlace (f : SurfaceExpr → Option SurfaceExpr) (e : SurfaceExpr) (k : Nat) : Except Nat SurfaceExpr :=
  let two (a b : SurfaceExpr) (mk : SurfaceExpr → SurfaceExpr → SurfaceExpr) (k : Nat) : Except Nat SurfaceExpr :=
    match atPlace f a k with
    | .ok a' => .ok (mk a' b)
    | .error k => (atPlace f b k).map (mk a)
  -- The head `g a` of `g a b` is no place of its own.
  let rec inSpine (e : SurfaceExpr) (k : Nat) : Except Nat SurfaceExpr :=
    match e with
    | .app a b => match inSpine a k with
      | .ok a' => .ok (.app a' b)
      | .error k => (atPlace f b k).map (.app a)
    | _ => atPlace f e k
  let below (k : Nat) : Except Nat SurfaceExpr :=
    match e with
    | .unOp op a => (atPlace f a k).map (.unOp op)
    | .binOp .ann a b => (atPlace f a k).map (.binOp .ann · b)
    | .binOp op a b => two a b (.binOp op) k
    | .app .. => inSpine e k
    | .lam x A b => (atPlace f b k).map (.lam x A)
    | .plam x b => (atPlace f b k).map (.plam x)
    | .proj a x => (atPlace f a k).map (.proj · x)
    | .letIn x t a b => two a b (.letIn x t) k
    | _ => .error k
  match f e with
  | some e' => if k == 0 then .ok e' else below (k - 1)
  | none => below k

def headIsName : SurfaceExpr → Bool
  | .app f _ => headIsName f
  | .var .. | .qvar .. => true
  | _ => false

/-- `let x := v in g … x …` for an application `g … v …`, where `v` is its first argument that applies a name. -/
def nameArgument (e : SurfaceExpr) : Option SurfaceExpr :=
  let rec go : SurfaceExpr → Option (SurfaceExpr × SurfaceExpr)
    | .app f u =>
        match go f, u with
        | some (v, f'), _ => some (v, .app f' u)
        | none, .app .. => if headIsName u then some (u, .app f (.var fresh)) else none
        | none, _ => none
    | _ => none
  (go e).map fun (v, e') => .letIn fresh none v e'

def nameArgumentAt (k : Nat) : Rewrite := fun d =>
  match d.body.map (atPlace nameArgument · k) with
  | some (.ok b) => [withBody d b]
  | _ => []

def rewrites (level : SurfaceDecl → SLvl) : List (String × Rewrite) :=
  [("annotate", onBody fun d b => .binOp .ann b d.retTy),
   ("let", onBody fun d b => .letIn fresh (some d.retTy) b (.var fresh)),
   ("unused-let", onBody fun _ b => .letIn fresh none (.leaf .tt) b),
   ("beta", onBody fun d b => .app (.lam fresh (some d.retTy) (.var fresh)) b),
   ("exact", ifOpaque (onBody fun _ b => .byTactics [.exact b])),
   ("fun", curried fun d b => d.params.foldr (fun p e => .lam p.name none e) b),
   ("intro", ifOpaque (curried fun d b => .byTactics [.intro (d.params.map (·.name)), .exact b])),
   ("name-type", nameType level)] ++
  (List.range 4).map fun k => (s!"name-argument-{k}", nameArgumentAt k)

/-- What a run knows before a declaration: for the elaborator, for the matcher and for the kernel. -/
structure Before where
  globals : List GlobalInfo
  env : SurfaceMetaEnv
  state : CheckState

/-- Run the matcher and the kernel on the declarations `ds` of `m` with the core `cs`. -/
def check (m : SurfaceModule) (before : Before) (ds : List SurfaceDecl) (cs : List CoreDecl) :
    Except Diagnostic (SurfaceMetaEnv × CheckState) := do
  let env ← (checkSurfaceDeclsMatches m.name m.effectiveImportSpecs before.env ds cs).mapError diagnosticOfSurfaceValErr
  let state ← (checkModDecls ({} : CheckModuleArgs).fuel m.name (m.imports.map Prod.snd) before.state cs).mapError
    diagnosticOfFrontErr
  .ok (env, state)

/-- The first error of the declarations, elaborated and checked in order after `before`. -/
def refusal? (m : SurfaceModule) (before : Before) (ds : List SurfaceDecl) : Option Diagnostic :=
  let outcome := do
    let (cs, _) ← (elabSurfaceDecls ({} : ElaborateArgs).fuel m.name m.effectiveImportSpecs before.globals ds).mapError
      fun e => diagnosticOfElabErr (.elab e)
    check m before ds cs
  match outcome with
  | .ok _ => none
  | .error e => some e

/-- The universe of the type of `d`: the elaborator finds it where the type is the argument of a definition that takes any
    small type. If it does not, the answer is the lowest one, and the rewrite that needs it will most likely be refused. -/
def levelOfType (m : SurfaceModule) (globals : List GlobalInfo) (d : SurfaceDecl) : SLvl :=
  let u := "u".toList
  let probe := "rewrite_probe".toList
  let anyType : SurfaceDecl :=
    { typeAlias { d with levelParams := [u], params := [] } (.pi .explicit fresh (.leaf (.u (.var u))) (.leaf .nat))
        (.lam fresh none (.leaf .zero)) with name := probe }
  let rec level? : ETm → Option SLvl
    | .lam _ _ b => level? b
    | .binOp .app f _ => level? f
    | .leaf (.gvar _ _ [l]) => some l.toText
    | _ => none
  match elabSurfaceDecls ({} : ElaborateArgs).fuel m.name m.effectiveImportSpecs globals
      [anyType, typeAlias d (.leaf .nat) (.app (.var probe) d.retTy)] with
  | .ok ([_, c], _) => (c.body.bind level?).getD (.nat 0)
  | _ => .nat 0

def main (args : List String) : IO UInt32 := do
  let (all, args) := match args with
    | "--all" :: rest => (true, rest)
    | _ => (false, args)
  let output :: source :: own :: core :: exceptions :: imported := args
    | IO.eprintln "usage: fj-rewrites [--all] <output> <source> <interface> <core> <exceptions> [<file of an import>]..."
      return 2
  let read {α : Type} (decode : ByteArray → Except ReadErr α) (path : String) : IO α := do
    match decode (← IO.FS.readBinFile path) with
    | .ok i => pure i
    | .error e => throw (IO.userError s!"cannot use '{path}': {e.describe}")
  let own ← read decodeInterface own
  let core ← read decodeCore core
  let (checked, imported) := imported.partition (·.endsWith ".fjk")
  let checked ← checked.mapM (read decodeChecked)
  let imported ← imported.mapM (read decodeInterface)
  let excepted := (← IO.FS.lines exceptions).toList.filter fun l => !l.isEmpty && !l.startsWith "#"
  let failed (e : ElabErr) : IO UInt32 := do
    IO.eprintln s!"error: {source}: {(diagnosticOfElabErr e).renderHuman}"; return 1
  let m ← match parseSurfaceChars (← IO.FS.readFile source).toList with
    | .ok m => pure m
    | .error e => return ← failed (.parse e)
  let blocks ← match blocksOf imported m.name (m.imports.map Prod.snd) with
    | .ok b => pure b
    | .error e => return ← failed e
  let globals := globalsAt blocks (importClosure blocks (m.imports.map Prod.snd))
  let used ← match importsAmong (·.checked.name) (·.imports) checked m.name (m.imports.map Prod.snd) with
    | .ok u => pure u
    | .error _ => IO.eprintln s!"error: {source}: the checked interfaces are not those of its imports"; return 1
  let some state := fastViewOf (used.reverse.map (·.checked))
    | IO.eprintln s!"error: {source}: the checked interfaces of its imports do not fit together"; return 1
  let mut env := entriesOf (used.map (·.matcher))
  let mut state := state
  let mut problems := 0
  let mut seen : List String := []
  for ((d, c), i) in (m.decls.zip core.module.decls).zipIdx do
    -- The interface lists the newest declaration first.
    let before := { globals := own.globals.drop (own.globals.length - i) ++ globals, env, state }
    let applicable := (rewrites (levelOfType m before.globals)).filter fun (_, r) => !(r d).isEmpty
    let chosen := if all then applicable else (applicable.drop (i % applicable.length)).take 1
    for (name, r) in chosen do
      let line := s!"{modNameToString m.name}.{String.ofList d.name} {name}"
      seen := line :: seen
      match refusal? m before (r d), excepted.contains line with
      | none, true =>
          IO.eprintln s!"error: {exceptions}: '{line}' is accepted now, so its line has to go"
          problems := problems + 1
      | some e, false =>
          IO.eprintln s!"error: '{line}': a rewrite that keeps the meaning is refused: \
            {e.renderHuman}"
          problems := problems + 1
      | _, _ => pure ()
    match check m before [d] [c] with
    | .ok (env', state') => env := env'; state := state'
    | .error e => IO.eprintln s!"error: {source}: {e.renderHuman}"; return 1
  -- A line for this module that no rewrite had is stale too. Only `--all` tries them all.
  if all then
    for line in excepted do
      let ofModule := ".".intercalate ((line.splitOn " ").headD "" |>.splitOn "." |>.dropLast)
      if ofModule == modNameToString m.name && !seen.contains line then
        IO.eprintln s!"error: {exceptions}: '{line}' names no rewrite of {source}, so it has to go"
        problems := problems + 1
  if problems > 0 then return 1
  IO.FS.writeFile output ""
  return 0
