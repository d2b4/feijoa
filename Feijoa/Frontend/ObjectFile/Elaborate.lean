import Feijoa.Frontend.ObjectFile.ImportOrder
import Feijoa.Frontend.ObjectFile.Interface
import Feijoa.Frontend.Surface.Parser

/-!
# Elaborating One Module (`Feijoa.Frontend.ObjectFile.Elaborate`)

`feijoa elaborate` elaborates a module against the interfaces of the modules it imports, directly
or not, without their sources. `FeijoaTests/Surface/ObjectFile.lean` tests that the result is the one
that a run from source gives.

An interface can be made without elaborating any proof (`elaborateStatements`), so that a build can start
on the importers of a module before its proofs are done.
-/

namespace Feijoa.Frontend.ObjectFile

open Feijoa.Frontend
open Feijoa.Frontend.Surface

inductive ElabErr where
  | parse (err : FrontErr)
  | elab (err : SurfaceElabErr)
  | imports (err : ImportErr)

/-- The modules of these interfaces as blocks for the elaborator. Each must come before those that it
    imports. -/
def blocksFrom (used : List Interface) : List ElabBlock :=
  used.foldr (init := []) fun i blocks =>
    { name := i.name, imports := importClosure blocks i.imports, globals := i.globals } :: blocks

theorem blocksFrom_names : ∀ (used : List Interface),
    (blocksFrom used).map (·.name) = used.map (·.name)
  | [] => rfl
  | i :: used => congrArg (i.name :: ·) (blocksFrom_names used)

/-- The blocks of everything that a module `m` with these imports reads. Other interfaces are
    ignored. -/
def blocksOf (interfaces : List Interface) (m : ModName) (imports : List ModName) :
    Except ElabErr (List ElabBlock) := do
  let used ← (importsAmong (·.name) (·.imports) interfaces m imports).mapError .imports
  .ok (blocksFrom used)

structure Elaborated where
  core : CoreModule
  interface : Interface
  /-- Every module that this one imports, directly or not. -/
  imports : List ModName

/-- The module with only the statement of each `theorem` and `opaque` declaration. Its importers see
    no more of these (`surfaceDeclGlobalInfo`). -/
def statementsOf (m : SurfaceModule) : SurfaceModule :=
  { m with decls := m.decls.map fun d =>
      if d.kind = .defDecl then d else { d with kind := .axiomDecl, body := none } }

private def parse (cs : List Char) : Except ElabErr SurfaceModule :=
  (parseSurfaceChars cs).mapError fun e => .parse (e.withEofSpan (eofSpan cs))

private def interfaceOf (m : SurfaceModule) (block : ElabBlock) : Interface :=
  { name := m.name, imports := m.imports.map Prod.snd, globals := block.globals }

/-- The interface of the module with source `cs`, made without elaborating any proof. If `elaborate`
    accepts the module, it gives the same interface, unless a statement leaves out an argument that
    only the proof determines. Whoever uses this one has to compare the two. -/
def elaborateStatements (fuel : Nat) (interfaces : List Interface) (cs : List Char) :
    Except ElabErr Interface := do
  let m ← parse cs
  let blocks ← blocksOf interfaces m.name (m.imports.map Prod.snd)
  let (_, block) ← (elabSurfaceBlock fuel blocks (statementsOf m)).mapError .elab
  .ok (interfaceOf m block)

/-- Elaborate the module with source `cs`. The interfaces may come in any order. -/
def elaborate (fuel : Nat) (interfaces : List Interface) (cs : List Char) :
    Except ElabErr Elaborated := do
  let m ← parse cs
  let blocks ← blocksOf interfaces m.name (m.imports.map Prod.snd)
  let (core, block) ← (elabSurfaceBlock fuel blocks m).mapError .elab
  .ok { core, interface := interfaceOf m block, imports := blocks.map (·.name) }

/-- What an accepted run of `elaborate` consists of. -/
theorem elaborate_ok {fuel : Nat} {interfaces : List Interface} {cs : List Char} {made : Elaborated}
    (h : elaborate fuel interfaces cs = .ok made) :
    ∃ m used block, parseSurfaceChars cs = .ok m ∧
      importsAmong Interface.name Interface.imports interfaces m.name (m.imports.map Prod.snd) = .ok used ∧
      elabSurfaceBlock fuel (blocksFrom used) m = .ok (made.core, block) ∧
      made.interface.globals = block.globals ∧ made.imports = used.map (·.name) := by
  obtain ⟨m, hm, h⟩ := except_bind_ok h
  obtain ⟨blocks, hblocks, h⟩ := except_bind_ok h
  obtain ⟨⟨core, block⟩, hblock, h⟩ := except_bind_ok h
  obtain ⟨used, hused, hfrom⟩ := except_bind_ok hblocks
  cases hfrom
  cases h
  exact ⟨m, used, block, except_mapError_ok hm, except_mapError_ok hused, except_mapError_ok hblock, rfl,
    blocksFrom_names used⟩

end Feijoa.Frontend.ObjectFile
