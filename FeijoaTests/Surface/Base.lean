import Feijoa.CLI.Defs
import FeijoaTests.CoreText
import Feijoa.Frontend.Surface.Validate.Numbered

/-!
# Shared Helpers for Modular Surface Front-End Test Shards (`FeijoaTests.Surface.Base`)

Imports `Feijoa.CLI.Defs`, `FeijoaTests.CoreText` and `Validate.Numbered` only (`0` `*Sound` proof modules) so runtime surface / `CLI` edits
rebuild targeted `FeijoaTests.Surface.*` shards without waiting on `Prop` soundness proofs.
-/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI
open Feijoa.CoreText

def surfaceSmokeSrc : String :=
  "module Examples.SurfaceSmoke\n\
   def idNat (n : Nat) : Nat := n\n\
   def addPair (p : Nat * Nat) : Nat := fst p\n\
   def constFn (a b : Nat) : Nat -> Nat := fun (c : Nat) => a\n\
   def reflNat (n : Nat) : Path Nat n n := <i> n\n\
   def reflEq (n : Nat) : n =[Nat] n := <i> n\n\
   def polyId : Pi (A : U 0) (x : El A) -> El A := fun (A : U 0) (x : El A) => x\n\
   def pairProj : (Sigma (x y : Nat) * Path Nat x y) -> Nat := fun (t : Sigma (x : Nat) * Sigma (y : Nat) * Path Nat x y) => fst t\n\
   theorem reflThm (n : Nat) : Path Nat n n := <i> n\n\
   def rec (sym trans cong : Nat) : Nat := sym\n"

def surfaceSmokeFiles : ModulePath → Option String := fun m =>
  if m == "Examples.SurfaceSmoke" then some surfaceSmokeSrc else none

/-- Check `files` with core modules from `hints` in place of the elaborator's output, so that a test
    can hand the validator a module that the elaborator would not produce. -/
def checkSurfaceFilesWithHintsStrict (files : ModulePath → Option String)
    (hints : ModName → Option CoreModule) (root : ModulePath) (fuel : Nat) :
    Except SurfaceFrontErr CheckSurfaceReport :=
  checkSurfaceCharModulesWithHintsStrict (filesToCharMap files) hints (pathToModName root) fuel

def mkName (s : String) : Name := s.toList
def mkMod (s : String) : ModName := [s.toList]

def mustParseSurface (src : String) : SurfaceModule :=
  match parseSurfaceChars src.toList with
  | .ok m => m
  | .error _ => { name := [], imports := [], decls := [] }

/-- A core module written as text (`FeijoaTests.CoreText`): nothing in it is elaborated. -/
def mustParseCore (src : String) : CoreModule :=
  let _ : Inhabited CoreModule := ⟨{ name := [], imports := [], decls := [] }⟩
  match parseCoreChars src.toList with
  | .ok m => m
  | .error e => panic! s!"unreadable core module ({repr e}): {src}"

/-- Check core modules written as text with the resolver and the kernel alone. -/
def checkCoreFiles (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except FrontErr CheckCharReport :=
  checkCoreCharModules (filesToCharMap files) (pathToModName root) fuel

def coreChecksOk (m : CoreModule) : Bool :=
  match checkCoreModules [m] 64 with
  | .ok _ => true
  | .error _ => false

/-- What the rules for core with numbered variables (`Validate.Numbered`, ADR-31) say about these modules:
    0 accepted, 1 a body differs, 2 a statement differs, 3 not core that can be read with numbers. -/
def numberedVerdict (texts : List SurfaceModule) (cores : List CoreModule) : Nat := Id.run do
  let mut env : SurfaceMetaEnv := []
  for (m, k) in texts.zip cores do
    if m.decls.length != k.decls.length then return 3
    for (d, c) in m.decls.zip k.decls do
      let G : Numbered.Globals := ⟨d.name, d.levelParams, m.name, m.effectiveImportSpecs, env⟩
      let some ty := coreExprToETm [] [] c.ty | return 3
      if !(d.kind == c.kind && d.name == c.name && d.levelParams == c.levelParams &&
          Numbered.check G 300 {} (d.params.foldr (fun p r => .pi p.mode p.name p.ty r) d.retTy) ty) then return 2
      if d.kind == .defDecl then
        let some e := d.body | return 1
        let some t := c.body.bind (coreExprToETm [] []) | return 1
        if e.isByTactics || !Numbered.checkBody G 300 { c := {}, left := d.params } e t then return 1
      env := { mod := m.name, name := d.name, modes := declModes d, levelArity := d.levelParams.length,
               structMeta? := d.structMeta?.map (resolveStructMetaParentsSpecs env m.name m.effectiveImportSpecs),
               isInstance := d.isInstance } :: env
  return 0

/-- Core differs from the text only in the name beside a binder. Today's validator refuses the body. With
    numbers that name means nothing, so the new rules accept it. -/
def onlyBinderNamesDiffer (text : SurfaceModule) (core : CoreModule) : Bool :=
  numberedVerdict [text] [core] == 0 && match Feijoa.Frontend.Surface.checkSurfaceValidatedModules 64 [text] [core] with
    | .error (.valErr (.bodyMismatch ..)) => true
    | _ => false

/-- Today's validator, which this hides on purpose, so that every test that hands it a pair of text and
    core also asks the rules for numbered variables. If the two disagree, the answer is
    `moduleCountMismatch`, which no test expects. -/
def checkSurfaceValidatedModules (fuel : Nat) (texts : List SurfaceModule) (cores : List CoreModule) :
    Except SurfaceCertErr (SurfaceMetaEnv × CheckCharReport) :=
  let today := Feijoa.Frontend.Surface.checkSurfaceValidatedModules fuel texts cores
  let want? := match today with
    | .ok _ => some 0
    | .error (.valErr (.bodyMismatch ..)) => some 1
    | .error (.valErr (.stmtMismatch ..)) => some 2
    | .error _ => none
  if want?.all (· == numberedVerdict texts cores) then today else .error (.valErr .moduleCountMismatch)

def hygVerdict (v2 : SurfaceModule) (v1 : CoreModule) : Nat :=
  match checkSurfaceValidatedModules 64 [v2] [v1] with
  | .ok _ => 0
  | .error (.valErr (.bodyMismatch _ _ _)) => 1
  | .error (.valErr (.stmtMismatch _ _ _)) => 2
  | .error _ => 3

def hygFile (name src : String) : Except SurfaceFrontErr CheckSurfaceReport :=
  checkSurfaceFiles (fun k => if k == name then some src else none) name 128

end Feijoa.Surface.Tests
