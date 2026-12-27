import Feijoa.CLI.Defs
import FeijoaTests.CoreText

/-!
# Shared Helpers for Modular `V2` Front-End Test Shards (`FeijoaTests.V2.Base`)

Imports `Feijoa.CLI.Defs` and `FeijoaTests.CoreText` only (`0` `*Sound` proof modules) so runtime `V2` / `CLI` edits
rebuild targeted `FeijoaTests.V2.*` shards without waiting on `Prop` soundness proofs.
-/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI
open Feijoa.CoreText

def v2SmokeSrc : String :=
  "module Examples.V2Smoke\n\
   def idNat (n : Nat) : Nat := n\n\
   def addPair (p : Nat * Nat) : Nat := fst p\n\
   def constFn (a b : Nat) : Nat -> Nat := fun (c : Nat) => a\n\
   def reflNat (n : Nat) : Path Nat n n := <i> n\n\
   def reflEq (n : Nat) : n =[Nat] n := <i> n\n\
   def polyId : Pi (A : U 0) (x : El A) -> El A := fun (A : U 0) (x : El A) => x\n\
   def pairProj : (Sigma (x y : Nat) * Path Nat x y) -> Nat := fun (t : Sigma (x : Nat) * Sigma (y : Nat) * Path Nat x y) => fst t\n\
   theorem reflThm (n : Nat) : Path Nat n n := <i> n\n\
   def rec (sym trans cong : Nat) : Nat := sym\n"

def v2SmokeFiles : ModulePath → Option String := fun m =>
  if m == "Examples.V2Smoke" then some v2SmokeSrc else none

/-- Check `files` with core modules from `hints` in place of the elaborator's output, so that a test
    can hand the validator a module that the elaborator would not produce. -/
def checkV2FilesWithHintsStrict (files : ModulePath → Option String)
    (hints : ModName → Option SModule) (root : ModulePath) (fuel : Nat) :
    Except V2FrontErr CheckV2Report :=
  checkV2CharModulesWithHintsStrict (filesToCharMap files) hints (pathToModName root) fuel

def mkName (s : String) : Name := s.toList
def mkMod (s : String) : ModName := [s.toList]

def mustParseV2 (src : String) : V2Module :=
  match parseV2Chars src.toList with
  | .ok m => m
  | .error _ => { name := [], imports := [], decls := [] }

/-- A core module written as text (`FeijoaTests.CoreText`): nothing in it is elaborated. -/
def mustParseV1 (src : String) : SModule :=
  let _ : Inhabited SModule := ⟨{ name := [], imports := [], decls := [] }⟩
  match parseCoreChars src.toList with
  | .ok m => m
  | .error e => panic! s!"unreadable core module ({repr e}): {src}"

/-- Check core modules written as text with the resolver and the kernel alone. -/
def checkCoreFiles (files : ModulePath → Option String) (root : ModulePath) (fuel : Nat) :
    Except FrontErr CheckCharReport :=
  checkCoreCharModules (filesToCharMap files) (pathToModName root) fuel

def v1ChecksOk (m : SModule) : Bool :=
  match checkSModules [m] 64 with
  | .ok _ => true
  | .error _ => false

def hygVerdict (v2 : V2Module) (v1 : SModule) : Nat :=
  match checkV2ValidatedModules 64 [v2] [v1] with
  | .ok _ => 0
  | .error (.valErr (.bodyMismatch _ _ _)) => 1
  | .error (.valErr (.stmtMismatch _ _ _)) => 2
  | .error _ => 3

def hygFile (name src : String) : Except V2FrontErr CheckV2Report :=
  checkV2Files (fun k => if k == name then some src else none) name 128

end Feijoa.V2.Tests
