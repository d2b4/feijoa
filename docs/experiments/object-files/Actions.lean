import Feijoa
import Lean.CompactedRegion
/-! The two build steps of a module as separate processes, as a build system would run them: `elab` reads one source file and its imports' interface files; `check` rechecks a module and its imports from source and core files. A throwaway spike for docs/design/object-files.md; not built by lake. -/

open Feijoa Feijoa.Syntax Feijoa.Kernel Feijoa.Frontend Feijoa.Frontend.V2

def ex {ε α} (what : String) : Except ε α → IO α
  | .ok a => pure a
  | .error _ => throw (IO.userError what)
def modn (s : String) : ModName := (s.splitOn ".").map String.toList
def src (root : String) (m : String) : IO (List Char) :=
  return (← IO.FS.readFile (root ++ "/" ++ "/".intercalate (m.splitOn ".") ++ ".fj")).toList

unsafe def main (args : List String) : IO Unit := do
  let fuel := 1024
  match args with
  | ["order", root, listing] =>
    -- each module, then the modules it needs in the order its own load gives them
    let names := (← IO.FS.lines listing).toList.filter (· ≠ "")
    let tbl ← names.mapM fun n => return (modn n, ← src root n)
    let files : ModName → Option (List Char) := fun m => (tbl.find? (fun p => p.1 == m)).map (·.2)
    for n in names do
      let mods ← ex "load" (loadV2ModuleGraph (fuel+64) files (modn n))
      let ns := mods.map fun m => ".".intercalate (m.name.map String.ofList)
      IO.println (" ".intercalate (n :: ns.filter (· ≠ n)))
  | "elab" :: root :: dir :: name :: deps =>
    let m ← ex "parse" (parseV2Chars (← src root name))
    let mut globals : List GlobalInfo := []
    for d in deps do
      let (g, _) ← Lean.CompactedRegion.read (α := List GlobalInfo) (dir ++ "/" ++ d ++ ".fji") #[]
      globals := g ++ globals
    let (core, g2) ← ex "elab" (elabV2Module fuel globals m)
    let new := g2.take (g2.length - globals.length)
    let _ ← Lean.CompactedRegion.save (dir ++ "/" ++ name ++ ".fji") `o new #[] none
    let _ ← Lean.CompactedRegion.save (dir ++ "/" ++ name ++ ".fjo") `o core #[] none
  | "check" :: root :: dir :: name :: deps =>
    let all := deps ++ [name]
    let tbl ← all.mapM fun n => return (modn n, ← src root n)
    let files : ModName → Option (List Char) := fun m => (tbl.find? (fun p => p.1 == m)).map (·.2)
    let mods ← ex "load" (loadV2ModuleGraph (fuel+64) files (modn name))
    let core ← mods.mapM fun m => return (← Lean.CompactedRegion.read (α := SModule)
      (dir ++ "/" ++ ".".intercalate (m.name.map String.ofList) ++ ".fjo") #[]).1
    let (_, rep) ← ex "check" (checkV2ValidatedModules fuel mods core)
    IO.println s!"{name} ok {rep.decls.length}"
  | _ => throw (IO.userError "args")
