import Feijoa
import Lean.CompactedRegion
/-! Prototype object files: `build` writes one per module and tests that elaboration depends only on imports; `use` rechecks from them. A throwaway spike for docs/design/object-files.md; not built by lake. -/

open Feijoa Feijoa.Syntax Feijoa.Kernel Feijoa.Frontend Feijoa.Frontend.V2

/-- Prototype stage-1 object: the module's elaborated core, and what importers' elaboration needs. -/
structure FObj where
  core : SModule
  globals : List GlobalInfo   -- entries this module adds, newest first

def ms (a b : Nat) : String := toString ((b-a)/1000000) ++ "ms"
def ex {ε α} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError what)
def readMod (root : String) (m : ModName) : IO (Option (List Char)) := do
  let p := root ++ "/" ++ String.intercalate "/" (m.map String.ofList) ++ ".fj"
  if ← System.FilePath.pathExists p then return some (← IO.FS.readFile p).toList else return none
def pth (d : String) (m : ModName) := d ++ "/" ++ Feijoa.CLI.modNameToPath m ++ ".fjo"

unsafe def main (args : List String) : IO Unit := do
  let mode :: root :: listing :: dir :: roots := args | throw (IO.userError "args")
  let names := (← IO.FS.lines listing).toList.filter (· ≠ "")
  let mut tbl : List (ModName × List Char) := []
  for n in names do
    let mn := (n.splitOn ".").map String.toList
    if let some cs ← readMod root mn then tbl := (mn, cs) :: tbl
  let files : ModName → Option (List Char) := fun m => (tbl.find? (fun p => p.1 == m)).map (·.2)
  let fuel := 1024
  if mode == "build" then
    let mods ← ex "load" (loadV2ModuleGraph (fuel+64) files ["Lib".toList])
    let mut globals : List GlobalInfo := []
    let mut objs : List (ModName × FObj) := []
    for m in mods do
      let (sm, g2) ← ex "elab" (elabV2Module fuel globals m)
      let new := g2.take (g2.length - globals.length)
      objs := (m.name, ⟨sm, new⟩) :: objs
      globals := g2
      let _ ← Lean.CompactedRegion.save (pth dir m.name) `o (FObj.mk sm new) #[] none
    -- locality: elaborate each module again after only its own import closure, in its own order
    let objs' := objs
    let ts ← mods.mapM fun m => IO.asTask (prio := .dedicated) (do
      let cl ← ex "load" (loadV2ModuleGraph (fuel+64) files m.name)
      let before := cl.filter (fun x => x.name != m.name)
      let g := before.foldl (fun acc x => ((objs'.find? (·.1 == x.name)).map (·.2.globals)).getD [] ++ acc) []
      let (sm, _) ← ex "elab2" (elabV2Module fuel g m)
      let some (_, o) := objs'.find? (·.1 == m.name) | throw (IO.userError "x")
      return (m.name, before.length, decide (sm = o.core)))
    let mut same := 0
    for t in ts do
      let (n, _, b) ← IO.ofExcept t.get
      if b then same := same + 1 else IO.println s!"DIFFERENT {Feijoa.CLI.modNameToPath n}"
    IO.println s!"locality: {same} of {mods.length} modules elaborate identically under their own closure"
  else
    for r in roots do
      let rt := (r.splitOn ".").map String.toList
      let t0 ← IO.monoNanosNow
      let mods ← ex "load" (loadV2ModuleGraph (fuel+64) files rt)
      let mut n := mods.length
      let t1 ← IO.monoNanosNow
      let mut objs : List FObj := []
      let mut bytes := 0
      for m in mods do
        let (o, reg) ← Lean.CompactedRegion.read (α := FObj) (pth dir m.name) #[]
        objs := o :: objs; bytes := bytes + reg.size.toNat
      let t2 ← IO.monoNanosNow
      let core := objs.reverse.map (·.core)
      let res := checkV2ValidatedModules fuel mods core
      let nd := match res with | .ok (_, rep) => rep.decls.length | .error _ => 0
      n := n + nd
      let t3 ← IO.monoNanosNow
      IO.println s!"{r}: modules {mods.length} decls {nd} parse {ms t0 t1} map {(t2-t1)/1000}us bytes {bytes} validate+resolve+kernel {ms t2 t3} total {ms t0 t3}"
