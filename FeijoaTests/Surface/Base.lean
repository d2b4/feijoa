import Feijoa.CLI.Defs
import FeijoaTests.CoreText

/-!
# Shared Helpers for Modular Surface Front-End Test Shards (`FeijoaTests.Surface.Base`)

Imports `Feijoa.CLI.Defs` and `FeijoaTests.CoreText` only (`0` `*Sound` proof modules) so runtime surface / `CLI` edits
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

/-- What the matcher says about these modules, without the kernel: 0 accepted, 1 a body differs, 2 a
    statement differs, 3 anything else. -/
def matchVerdict (texts : List SurfaceModule) (cores : List CoreModule) : Nat :=
  match checkSurfaceModsMatches 64 [] texts cores with
  | .ok _ => 0
  | .error (.bodyMismatch ..) => 1
  | .error (.stmtMismatch ..) => 2
  | .error _ => 3

def hygVerdict (v2 : SurfaceModule) (v1 : CoreModule) : Nat :=
  match checkSurfaceValidatedModules 64 [v2] [v1] with
  | .ok _ => 0
  | .error (.valErr (.bodyMismatch _ _ _)) => 1
  | .error (.valErr (.stmtMismatch _ _ _)) => 2
  | .error _ => 3

/-- `r` with only the error of the kernel, where that comes with an explanation. Most tests are about the
    verdict; `ErrorPositions` has those about the explanation. -/
def plain (r : Except SurfaceFrontErr CheckSurfaceReport) : Except SurfaceFrontErr CheckSurfaceReport :=
  r.mapError fun
    | .falseEq err _ => .certErr (.coreErr err)
    | e => e

def checkFiles (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except SurfaceFrontErr CheckSurfaceReport :=
  plain (checkSurfaceFiles files root fuel)

def hygFile (name src : String) : Except SurfaceFrontErr CheckSurfaceReport :=
  checkFiles (fun k => if k == name then some src else none) name 128

end Feijoa.Surface.Tests
