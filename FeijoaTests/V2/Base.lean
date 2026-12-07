import Feijoa.CLI.Defs

/-!
# Shared Helpers for Modular `V2` Front-End Test Shards (`FeijoaTests.V2.Base`)

Imports `Feijoa.CLI.Defs` only (`0` `*Sound` proof modules) so runtime `V2` / `CLI` edits
rebuild targeted `FeijoaTests.V2.*` shards without waiting on `Prop` soundness proofs.
-/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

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

def mkName (s : String) : Name := s.toList
def mkMod (s : String) : ModName := [s.toList]

def mustParseV2 (src : String) : V2Module :=
  match parseV2Chars src.toList with
  | .ok m => m
  | .error _ => { name := [], imports := [], decls := [] }

def mustParseV1 (src : String) : SModule :=
  match parseChars src.toList with
  | .ok m => m
  | .error _ => { name := [], imports := [], decls := [] }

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
