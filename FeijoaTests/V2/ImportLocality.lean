import FeijoaTests.V2.Base

/-! # A Module's Core Depends Only on Its Source and Its Imports

Each case elaborates one module twice: as the root of its own load, and inside a larger load. -/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

private def files (srcs : List (String × String)) : ModName → Option (List Char) := fun mn =>
  (srcs.find? fun s => pathToModName s.1 == mn).map (·.2.toList)

/-- The core of module `m` when `root` is loaded. -/
private def coreOf (srcs : List (String × String)) (root m : String) : Option SModule :=
  match checkV2CharModules (files srcs) (pathToModName root) 128 with
  | .ok rep => rep.v1Report.modules.find? (·.name == pathToModName m)
  | .error _ => none

/-- Both loads are accepted, and `m` has the same core in each. -/
private def sameCore (srcs : List (String × String)) (root m : String) : Bool :=
  match coreOf srcs m m, coreOf srcs root m with
  | some a, some b => decide (a = b)
  | _, _ => false

/-! ## An unrelated module with a declaration of the same name

`Client` uses the `twice` it imports, inside a `let` whose variable occurs twice. `Other` also has a
`twice`, and `Client` does not import it. When the elaborator searched every loaded module, it could
not tell the two apart in `Before`, and translated the `let` in another way. -/

private def sameName : List (String × String) := [
  ("Lib", "module Lib\ndef twice (n : Nat) : Nat := succ (succ n)\n"),
  ("Other", "module Other\ndef twice (b : Bool) : Bool := b\n"),
  ("Client", "module Client\nimport Lib\n\
    def g (a b : Nat) : Nat := a\n\
    def f (n : Nat) : Nat := let x := twice n in g (twice x) (twice x)\n"),
  ("Before", "module Before\nimport Other\nimport Client\n"),
  ("After", "module After\nimport Client\nimport Other\n")]

#guard sameCore sameName "Before" "Client"
#guard sameCore sameName "After" "Client"

/-! ## Imports that the larger load reaches in another order

`Client` imports `A` and then `B`, and `Root` loads `B` first. -/

private def order : List (String × String) := [
  ("Base", "module Base\ndef one : Nat := succ zero\n"),
  ("A", "module A\nimport Base\ndef a (n : Nat) : Nat := succ n\n"),
  ("B", "module B\nimport Base\ndef b (n : Nat) : Nat := succ (succ n)\n"),
  ("Client", "module Client\nimport A\nimport B\ndef f (n : Nat) : Nat := let x := a n in b (a x)\n"),
  ("Root", "module Root\nimport B\nimport Client\n")]

#guard sameCore order "Root" "Client"

private def closureNames (srcs : List (String × String)) (root m : String) : Option (List ModName) :=
  match loadV2ModuleGraph 128 (files srcs) (pathToModName root) with
  | .error _ => none
  | .ok mods => do
      let before := (mods.takeWhile (·.name != pathToModName m)).reverse
      -- Only the names and imports matter here, so the blocks hold no entries.
      let blocks := before.foldr (fun x bs =>
        { name := x.name, imports := importClosure bs (x.imports.map Prod.snd), globals := [] } :: bs) []
      let mod ← mods.find? (·.name == pathToModName m)
      (importClosure blocks (mod.imports.map Prod.snd)).reverse.mapM fun p =>
        (blocks.reverse[p]?).map (·.name)

-- The order is the loader's own for `Client`, not the order in which `Root` loads the same modules.
#guard closureNames order "Root" "Client" == some (["Base", "A", "B"].map pathToModName)
#guard closureNames order "Client" "Client" == some (["Base", "A", "B"].map pathToModName)

end Feijoa.V2.Tests
