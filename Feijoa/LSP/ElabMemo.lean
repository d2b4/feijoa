import Feijoa.Frontend.ObjectFile.Interface

/-!
# Remembering the Elaboration of Imports (`Feijoa.LSP.ElabMemo`)

`feijoa lsp` elaborates every import of the module it checks. What a module elaborates to depends
only on the fuel, the module, and the entries of the modules that it reaches (`elabSurfaceBlock`).
So the server stores those three with the result, and uses the result again when all three are the
same. An edited import that still gives the same entries then costs one elaboration, its own.

`elabDepModulesMemo_eq` in `Feijoa.LSP.ElabMemoSound` proves that the answer is the one that
elaborating everything gives.
-/

namespace Feijoa.LSP

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.Frontend.ObjectFile

/-- One elaborated import, with everything that its elaboration depended on. -/
structure ElabMemo where
  fuel : Nat
  surface : SurfaceModule
  /-- The entries of the modules that it reaches, as `globalsAt` lists them. -/
  seen : List GlobalInfo
  core : CoreModule
  /-- The entries that its own declarations add, newest first. -/
  added : List GlobalInfo

/-- Whether two surface modules are the same, source positions included: the core module and the
    error messages carry positions. -/
def sameDecls : List SurfaceDecl → List SurfaceDecl → Bool
  | [], [] => true
  | a :: as, b :: bs => a.span == b.span && SurfaceDecl.beqNoSpan a b && sameDecls as bs
  | _, _ => false

@[inherit_doc sameDecls]
def sameSurfaceModule (a b : SurfaceModule) : Bool :=
  a.name == b.name && a.imports == b.imports && a.importSpecs == b.importSpecs &&
    sameDecls a.decls b.decls

/-- Whether two lists of entries are the same. -/
def sameGlobals : List GlobalInfo → List GlobalInfo → Bool
  | [], [] => true
  | a :: as, b :: bs => sameGlobal a b && sameGlobals as bs
  | _, _ => false

/-- Whether `e` holds the elaboration of `m` with this fuel and these entries. -/
def ElabMemo.holds (e : ElabMemo) (fuel : Nat) (seen : List GlobalInfo) (m : SurfaceModule) : Bool :=
  e.fuel == fuel && sameSurfaceModule e.surface m && sameGlobals e.seen seen

/-- Elaborate a module that sees the entries `seen`, and return its core and the entries that it adds.
    An elaboration in `objects` that fits is used instead of elaborating. They are read from
    object files, and nothing here tests that they hold what the elaborator gives. -/
def elabModuleWith (objects : List ElabMemo) (fuel : Nat) (seen : List GlobalInfo) (m : SurfaceModule) :
    Except SurfaceElabErr (CoreModule × List GlobalInfo) :=
  match objects.find? (·.holds fuel seen m) with
  | some e => .ok (e.core, e.added)
  | none => (elabSurfaceModule fuel seen m).map fun (core, globals') => (core, globals'.take m.decls.length)

/-- Elaborate a topological list of dependency modules, and return what a module that imports them
    all sees. -/
def elabDepModulesWithGlobals (objects : List ElabMemo) (fuel : Nat) :
    List ElabBlock → List SurfaceModule → Except SurfaceElabErr (List CoreModule × List GlobalInfo)
  | blocks, [] => .ok ([], allGlobals blocks)
  | blocks, m :: ms => do
      let imports := importClosure blocks (m.imports.map Prod.snd)
      let (core, added) ← elabModuleWith objects fuel (globalsAt blocks imports) m
      let (rest, globalsEnd) ←
        elabDepModulesWithGlobals objects fuel ({ name := m.name, imports, globals := added } :: blocks) ms
      .ok (core :: rest, globalsEnd)

/-- Store `e` in place of an older elaboration of a module with that name. The bound keeps a long
    session over many libraries from growing without end. -/
def upsertElabMemo (memo : List ElabMemo) (e : ElabMemo) : List ElabMemo :=
  (e :: memo.filter (fun x => !(x.surface.name == e.surface.name))).take 512

/-- `elabDepModulesWithGlobals` that uses the stored elaborations and stores the new ones. It also
    returns how many it used, those in `objects` included. The new store comes back even when a module
    fails, so a mistake in one import does not cost the elaboration of those before it. -/
def elabDepModulesMemo (objects : List ElabMemo) (fuel : Nat) :
    List ElabMemo → List ElabBlock → List SurfaceModule →
    List ElabMemo × Nat × Except SurfaceElabErr (List CoreModule × List GlobalInfo)
  | memo, blocks, [] => (memo, 0, .ok ([], allGlobals blocks))
  | memo, blocks, m :: ms =>
      let imports := importClosure blocks (m.imports.map Prod.snd)
      let seen := globalsAt blocks imports
      match (memo.find? (·.holds fuel seen m)).or (objects.find? (·.holds fuel seen m)) with
      | some e =>
          let (memo', used, r) :=
            elabDepModulesMemo objects fuel memo ({ name := m.name, imports, globals := e.added } :: blocks) ms
          (memo', used + 1, r.map fun (rest, globalsEnd) => (e.core :: rest, globalsEnd))
      | none =>
          match elabSurfaceModule fuel seen m with
          | .error err => (memo, 0, .error err)
          | .ok (core, globals') =>
              let added := globals'.take m.decls.length
              let memo := upsertElabMemo memo { fuel, surface := m, seen, core, added }
              let (memo', used, r) :=
                elabDepModulesMemo objects fuel memo ({ name := m.name, imports, globals := added } :: blocks) ms
              (memo', used, r.map fun (rest, globalsEnd) => (core :: rest, globalsEnd))

end Feijoa.LSP
