import Feijoa.Extract
import Feijoa.CLI

namespace Feijoa.Extract.Tests

open Feijoa.Syntax
open Feijoa.Frontend
open Feijoa.Extract

private def modN (segs : List String) : ModName := segs.map String.toList

-- F2 static cubical extraction: `coe` (Nat, Sum, Pi, dependent Sigma), `com` regularity,
-- `com` true face, `fhcom` refutable tube, and static `split` reduction.
private def extractF2Src : List Char :=
  String.toList
    "module Examples.ExtractF2\n\
     def coeNat : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => coe (_. Nat) 0 1 n\n\
     def coeSum : Pi (s : Sum Nat Bool) -> Sum Nat Bool :=\n\
       fun (s : Sum Nat Bool) => coe (_. Sum Nat Bool) 0 1 s\n\
     def coePiApp : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => (coe (_. Pi (x : Nat) -> Nat) 0 1 (fun (x : Nat) => succ x)) n\n\
     def transportCert :\n\
       Pi (x : Nat) -> Pi (y : Nat) -> Pi (p : PathP (_. Nat) x y) ->\n\
       Pi (s : Sigma (n : Nat) * PathP (_. Nat) x n) ->\n\
       Sigma (n : Nat) * PathP (_. Nat) y n :=\n\
       fun (x : Nat) => fun (y : Nat) => fun (p : PathP (_. Nat) x y) =>\n\
       fun (s : Sigma (n : Nat) * PathP (_. Nat) x n) =>\n\
         coe (i. Sigma (n : Nat) * PathP (_. Nat) (p @ i) n) 0 1 s\n\
     def comRefl : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => com (_. Nat) 0 0 [0 = 0 -> _. succ n] (succ n)\n\
     def comFace : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => com (_. Nat) 0 1 [0 = 0 -> _. succ n] (succ n)\n\
     def fhcomRefut : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => fhcom Nat 0 1 [0 = 1 -> _. abort] (succ n)\n\
     def splitStatic : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => split [0 = 0 -> succ n | 0 = 1 -> zero]\n"

private def extractF2Files : ModName → Option (List Char) := fun m =>
  if m = modN ["Examples", "ExtractF2"] then some extractF2Src else none

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
example :
    (match checkCharModules extractF2Files (modN ["Examples", "ExtractF2"]) 64 with
     | .error _ => none
     | .ok r =>
         let evalNat1 (id : DeclId) (arg : Nat) : Option Nat :=
           match extractToIR 64 r.sig id with
           | .ok prog =>
               if h : prog.sig = { inputs := [.nat], output := .nat } then
                 some (((h ▸ prog.ir).eval ()) arg)
               else none
           | .error _ => none
         let rCoeSum :=
           match extractToIR 64 r.sig 1 with
           | .ok prog =>
               if h : prog.sig = { inputs := [.sum .nat .bool], output := .sum .nat .bool } then
                 let f := (h ▸ prog.ir).eval ()
                 some (f (.inl 7), f (.inr true))
               else none
           | .error _ => none
         let rTransport :=
           match extractToIR 64 r.sig 3 with
           | .ok prog =>
               if h : prog.sig = { inputs := [.nat, .nat, .nat], output := .nat } then
                 let f : Nat → Nat → Nat → Nat := (h ▸ prog.ir).eval ()
                 some (f 10 20 99)
               else none
           | .error _ => none
         some (evalNat1 0 42, rCoeSum, evalNat1 2 41, rTransport,
               evalNat1 4 41, evalNat1 5 41, evalNat1 6 41, evalNat1 7 41)) =
      some (some 42, some (.inl 7, .inr true), some 42, some 99,
            some 42, some 42, some 42, some 42) := rfl

end Feijoa.Extract.Tests
