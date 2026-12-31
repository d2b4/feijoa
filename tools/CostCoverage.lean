import CountSteps

/-!
# Which functions have a proved cost bound (`cost-coverage`)

`cost-coverage LIST` compares `LIST` (`scripts/gates/cost_gaps.txt`) with the compiled code, and fails
if they differ. `cost-coverage` alone prints what the list should be. Modules named after `LIST` are read
too, for the tests of this gate. The list has:

- each recursive function that `feijoa` can reach and that no theorem bounds, with its module;
- each `f.steps`, in any module, that somebody wrote by hand instead of with `count_steps`.

A theorem in `Feijoa/Cost/` bounds `f` if it ends in `a ≤ b` or `a = b`, where `a` mentions `f.steps` and
`b` mentions no count. So a bound can't be stated in terms of the steps themselves.

A function that loops only through a function of Lean's library, such as `List.map`, is not listed. A
bound of a function that calls it still has to count those loops.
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

def gaps (env : Environment) : Array String := Id.run do
  let mut bounded : NameSet := {}
  let mut byHand : Array String := #[]
  for (n, info) in env.constants.map₁ do
    let m := moduleOf env n
    unless isOurs m do continue
    match info with
    | .thmInfo t =>
      if (`Feijoa.Cost).isPrefixOf m then for f in boundedBy t.type do bounded := bounded.insert f
    | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ =>
      -- `count_steps` takes a constant of this name as the count of `n.getPrefix`, wherever it is.
      if isSteps n && isFunction env n.getPrefix && !Feijoa.Cost.countedExt.isTagged env n then
        byHand := byHand.push s!"by hand: {n}"
    | _ => pure ()
  let mut open_ : Array String := #[]
  for n in (reach env [`main] {}).toList do
    if (recursive? env n).isSome && !bounded.contains n then
      open_ := open_.push s!"{moduleOf env n}: {(privateToUserName? n).getD n}"
  let sort (a : Array String) := (a.qsort (· < ·)).toList.eraseDups.toArray
  return sort byHand ++ sort open_

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let modules := #[`Feijoa.Audit, `Main, `CountSteps] ++ (args.drop 1).map String.toName
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true)
  let now := gaps env
  let list :: _ := args | do
    for g in now do IO.println g
    return 0
  let listed := (← IO.FS.lines list).filter fun l => !(l.startsWith "#" || l.isEmpty)
  let new := now.filter (!listed.contains ·)
  let gone := listed.filter (!now.contains ·)
  if new.isEmpty && gone.isEmpty && listed.size == now.size then
    IO.println s!"    OK: {now.size} lines in {list} match the compiled code"
    return 0
  IO.eprintln "COST COVERAGE FAILED:"
  for g in new do IO.eprintln s!"  - not in {list}: {g}"
  for g in gone do IO.eprintln s!"  - in {list}, but no longer true: {g}"
  if new.isEmpty && gone.isEmpty then IO.eprintln s!"  - {list} has a line twice"
  IO.eprintln s!"Prove a bound in Feijoa/Cost/ (docs/design/proof-coverage.md), or change the list."
  return 1
