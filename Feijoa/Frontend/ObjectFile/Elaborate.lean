import Feijoa.Frontend.ObjectFile.Interface
import Feijoa.Frontend.V2.Parser

/-!
# Elaborating One Module (`Feijoa.Frontend.ObjectFile.Elaborate`)

`feijoa elaborate` elaborates a module against the interfaces of the modules it imports, directly
or not, without their sources. `FeijoaTests/V2/ObjectFile.lean` tests that the result is the one
that a run from source gives.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Frontend
open Feijoa.Frontend.V2

inductive ElabErr where
  | parse (err : FrontErr)
  | elab (err : V2ElabErr)
  /-- `importer` needs the interface of `imp`, and it was not given, or not before `importer`'s. -/
  | noInterface (importer imp : ModName)
  /-- Two interfaces of one module were given. -/
  | twoInterfaces (mod : ModName)
  /-- The module being elaborated is among the interfaces given, perhaps in an older version. -/
  | ownInterface (mod : ModName)

private def checkImports (blocks : List ElabBlock) (m : ModName) (imports : List ModName) :
    Except ElabErr Unit :=
  imports.forM fun i => if (findBlock i blocks).isSome then .ok () else .error (.noInterface m i)

/-- The blocks of `interfaces`, in which each module comes after the modules it imports. -/
def blocksOf (interfaces : List Interface) : Except ElabErr (List ElabBlock) :=
  interfaces.foldlM (init := []) fun blocks i => do
    if (findBlock i.name blocks).isSome then .error (.twoInterfaces i.name)
    checkImports blocks i.name i.imports
    .ok ({ name := i.name, imports := importClosure blocks i.imports, globals := i.globals } ::
      blocks)

/-- Elaborate the module with source `cs`. -/
def elaborate (fuel : Nat) (interfaces : List Interface) (cs : List Char) :
    Except ElabErr (SModule × Interface) := do
  let m ← (parseV2Chars cs).mapError fun e => .parse (e.withEofSpan (eofSpan cs))
  let blocks ← blocksOf interfaces
  let imports := m.imports.map Prod.snd
  if (findBlock m.name blocks).isSome then .error (.ownInterface m.name)
  checkImports blocks m.name imports
  let (core, block) ← (elabV2Block fuel blocks m).mapError .elab
  .ok (core, { name := m.name, imports, globals := block.globals })

end Feijoa.Frontend.ObjectFile
