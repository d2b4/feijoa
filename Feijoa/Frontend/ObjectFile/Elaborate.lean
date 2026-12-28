import Feijoa.Frontend.ObjectFile.ImportOrder
import Feijoa.Frontend.ObjectFile.Interface
import Feijoa.Frontend.Surface.Parser

/-!
# Elaborating One Module (`Feijoa.Frontend.ObjectFile.Elaborate`)

`feijoa elaborate` elaborates a module against the interfaces of the modules it imports, directly
or not, without their sources. `FeijoaTests/Surface/ObjectFile.lean` tests that the result is the one
that a run from source gives.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Frontend
open Feijoa.Frontend.Surface

inductive ElabErr where
  | parse (err : FrontErr)
  | elab (err : SurfaceElabErr)
  | imports (err : ImportErr)

/-- The blocks of everything that a module `m` with these imports reads. Other interfaces are
    ignored. -/
def blocksOf (interfaces : List Interface) (m : ModName) (imports : List ModName) :
    Except ElabErr (List ElabBlock) := do
  let used ← (importsAmong (·.name) (·.imports) interfaces m imports).mapError .imports
  .ok <| used.foldr (init := []) fun i blocks =>
    { name := i.name, imports := importClosure blocks i.imports, globals := i.globals } :: blocks

structure Elaborated where
  core : CoreModule
  interface : Interface
  /-- Every module that this one imports, directly or not. -/
  imports : List ModName

/-- Elaborate the module with source `cs`. The interfaces may come in any order. -/
def elaborate (fuel : Nat) (interfaces : List Interface) (cs : List Char) :
    Except ElabErr Elaborated := do
  let m ← (parseSurfaceChars cs).mapError fun e => .parse (e.withEofSpan (eofSpan cs))
  let imports := m.imports.map Prod.snd
  let blocks ← blocksOf interfaces m.name imports
  let (core, block) ← (elabSurfaceBlock fuel blocks m).mapError .elab
  .ok {
    core, interface := { name := m.name, imports, globals := block.globals }
    imports := blocks.map (·.name) }

end Feijoa.Frontend.ObjectFile
