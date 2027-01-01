import Feijoa.Frontend.ObjectFile.CheckModule
import Feijoa.CLI.Diagnostics

/-!
# Do the statements of the library still mean the same? (`old-types`)

Run this after a change to the elaborator that gives statements another core text. For every declaration whose core
type differs between two builds of the library and the examples, the kernel checks, over the new build, a
theorem that has the old type and whose proof is the new declaration. It accepts one only if the two types
convert. For every `def` whose body differs, it checks the constant path from the new declaration to the
old body. These theorems stand in a module of their own, `Old`, which imports what the module imports, so
the names that the module declares itself are qualified first. `docs/testing.md` has the commands.

    old-types OLD_BUILD NEW_BUILD [MODULE ...]

It also reports each module and declaration that is gone, and each declaration of another kind, such as an
axiom that was a theorem. It names new modules, and does not look into them.

A build is a folder with the object files of `lib` and `examples` in two folders of these names.
-/

open Feijoa.Frontend Feijoa.Frontend.Surface Feijoa.Frontend.ObjectFile

def read {α : Type} (f : ByteArray → Except ReadErr α) (p : String) : IO α := do
  let rebuild := "Build this version again. If its module is gone, delete the files left over from it first."
  let bytes ← try IO.FS.readBinFile p catch _ => throw (.userError s!"{p} is missing. {rebuild}")
  match f bytes with
  | .ok a => return a
  | .error _ => throw (.userError s!"{p} is not an object file of this version. {rebuild}")

def oldMod : ModName := [['O', 'l', 'd']]

/-- `t` of module `m`, with the names in `own`, which `m` declares, written with the name of `m`. -/
def qualify (m : ModName) (own : List CoreDecl) (t : ETm) : ETm :=
  qualifyGlobalRefs (own.map fun d => { mod := m, name := d.name, ty := d.ty, modes := [], body? := none }) m [] t

/-- The theorem `NAME_old : OLD_TYPE := NAME`. -/
def oldTheorem (m : ModName) (old : CoreDecl) : CoreDecl :=
  { old with
    kind := .theoremDecl, name := old.name ++ ['_', 'o', 'l', 'd']
    body := some (.leaf (.gvar (some m) old.name (old.levelParams.map .lparam))) }

/-- The theorem `NAME_old : PathP (_. OLD_TYPE) OLD_BODY NAME := <_> NAME`. -/
def oldBody (m : ModName) (old : CoreDecl) (body : ETm) : CoreDecl :=
  let t := oldTheorem m old
  let new := t.body.getD body
  { t with ty := .pathP ['_'] (old.ty.dshift 0 1) body new, body := some (.plam ['_'] (new.dshift 0 1)) }

/-- How many types and bodies of one module have another text, and how many the kernel refuses. `path` is
    the module's folder and name in a build. -/
def compareModule (oldDir newDir : String) (checked : List CheckedFile) (path : String) :
    IO (Nat × Nat × Nat) := do
  let m := (path.splitOn "/").getLast!
  let old := (← read decodeCore s!"{oldDir}/{path}.fjo").module
  let new := (← read decodeCore s!"{newDir}/{path}.fjo").module
  let named (d : CoreDecl) : CoreDecl :=
    { d with ty := qualify new.name old.decls d.ty, body := d.body.map (qualify new.name old.decls) }
  let mut (types, bodies, gone) := ([], [], 0)
  for d in old.decls do
    match new.decls.find? (·.name == d.name) with
    | none =>
        gone := gone + 1
        IO.println s!"{m}.{String.ofList d.name}: gone"
    | some d' =>
        if d.kind != d'.kind then
          gone := gone + 1
          IO.println s!"{m}.{String.ofList d.name}: was {Feijoa.CLI.declKindToString d.kind}, and is {Feijoa.CLI.declKindToString d'.kind}"
        if d.ty != d'.ty || d.levelParams != d'.levelParams then types := oldTheorem new.name (named d) :: types
        if let (.defDecl, .defDecl, some b) := (d.kind, d'.kind, (named d).body) then
          if d.body != d'.body then bodies := oldBody new.name (named d) b :: bodies
  if types.isEmpty && bodies.isEmpty then return (0, 0, gone)
  let .ok used := importsAmong (·.checked.name) (·.imports) checked oldMod
      (new.name :: new.imports.map Prod.snd)
    | throw (.userError s!"{m}: an object file of a module that it imports is missing")
  let some view := fastViewOf (used.reverse.map (·.checked)) | throw (.userError s!"{m}: the object files of its imports do not fit together")
  let mut bad := gone
  for (part, d) in types.map ("the type", ·) ++ bodies.map ("the body", ·) do
    match checkModDecls 4096 oldMod (used.map (·.checked.name)) view [d] with
    | .ok _ => pure ()
    | .error e =>
        bad := bad + 1
        IO.println s!"{m}.{String.ofList (d.name.take (d.name.length - 4))}: {part} is not the same: {(Feijoa.CLI.diagnosticOfFrontErr e).code}"
  return (types.length, bodies.length, bad)

/-- The modules of a build, each as its folder and name. -/
def modulesOf (dir : String) : IO (List String) := do
  let parts ← ["lib", "examples"].mapM fun part => do
    return (← (⟨s!"{dir}/{part}"⟩ : System.FilePath).readDir).toList.filterMap fun e =>
      if e.fileName.endsWith ".fjo" then some s!"{part}/{(e.fileName.dropEnd 4).toString}" else none
  return parts.flatten

def main (args : List String) : IO UInt32 := do
  let oldDir :: newDir :: only := args | throw (.userError "usage: old-types OLD NEW [MODULE ...]")
  let old ← modulesOf oldDir
  let mods ← modulesOf newDir
  let checked ← mods.mapM fun m => read decodeChecked s!"{newDir}/{m}.fjk"
  let chosen := fun (path : String) => only.isEmpty || only.contains (path.splitOn "/").getLast!
  let mut (types, bodies, bad) := (0, 0, 0)
  for m in old.filter fun m => chosen m && !mods.contains m do
    bad := bad + 1
    IO.println s!"{m}: the module is gone"
  for m in mods.filter fun m => chosen m && !old.contains m do IO.println s!"{m}: a new module"
  for m in mods.filter fun m => chosen m && old.contains m do
    let (t, b, r) ← compareModule oldDir newDir checked m
    types := types + t; bodies := bodies + b; bad := bad + r
  IO.println s!"with another text: {types} types and {bodies} bodies of definitions; gone, of another kind, or refused by the kernel: {bad}"
  return if bad = 0 then 0 else 1
