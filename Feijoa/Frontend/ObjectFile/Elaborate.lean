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
  /-- `importer` needs the interface of `imp`, and it was not given. -/
  | noInterface (importer imp : ModName)
  /-- Two interfaces of one module were given. -/
  | twoInterfaces (mod : ModName)
  /-- The module imports itself, directly or through others. -/
  | cycle (mod : ModName)

private def noDuplicates : List Interface → Except ElabErr Unit
  | [] => .ok ()
  | i :: is => if is.any (·.name == i.name) then .error (.twoInterfaces i.name) else noDuplicates is

/-- Add the blocks of the modules in `imports`, which `importer` imports, to `blocks`, each after the
    blocks of its own imports. This is the order in which a run from source loads them, so it does
    not depend on the order of `interfaces`. The first argument bounds the length of a chain of
    imports. -/
private def addBlocks (interfaces : List Interface) :
    Nat → ModName → List ModName → List ElabBlock → Except ElabErr (List ElabBlock)
  | 0, importer, _, _ => .error (.cycle importer)
  | k + 1, importer, imports, blocks =>
      imports.foldlM (init := blocks) fun blocks name =>
        if (findBlock name blocks).isSome then .ok blocks
        else match interfaces.find? (·.name == name) with
          | none => .error (.noInterface importer name)
          | some i => do
              let blocks ← addBlocks interfaces k name i.imports blocks
              .ok ({ name, imports := importClosure blocks i.imports, globals := i.globals } :: blocks)

/-- The blocks of everything that a module `m` with these imports reads. Other interfaces are
    ignored. -/
def blocksOf (interfaces : List Interface) (m : ModName) (imports : List ModName) :
    Except ElabErr (List ElabBlock) := do
  noDuplicates interfaces
  if imports.contains m then .error (.cycle m)
  let blocks ← addBlocks interfaces (interfaces.length + 1) m imports []
  if (findBlock m blocks).isSome then .error (.cycle m)
  .ok blocks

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
