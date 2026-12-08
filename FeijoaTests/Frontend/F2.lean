import Feijoa.Frontend.Resolve.Check.Defs

namespace Feijoa.Frontend.Tests

open Feijoa.Frontend

set_option maxRecDepth 8192

private def modName (parts : List String) : ModName :=
  parts.map String.toList

-- F2 front-end surface syntax: `hcom`, `com`, `coe`, `split`, `\/`, `/\`, `forall`, `abort`.
private def f2FrontSrc : List Char :=
  String.toList
    "module Examples.F2Surface\n\
     def coeN : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => coe (_. Nat) 0 1 n\n\
     def symN : Pi (x : Nat) -> Pi (y : Nat) -> Pi (p : PathP (_. Nat) x y) -> PathP (_. Nat) y x :=\n\
       fun (x : Nat) => fun (y : Nat) => fun (p : PathP (_. Nat) x y) =>\n\
         <i> hcom Nat 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x\n\
     def fhcomN : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => fhcom Nat 0 1 [0 = 1 -> _. abort] n\n\
     def allCofTest : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => com (_. Nat) 0 1 [forall i. i = 0 \\/ i = 1 -> _. abort] n\n"

private def f2FrontFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "F2Surface"] then some f2FrontSrc else none

set_option maxHeartbeats 800000 in
example :
    (match checkCharModules f2FrontFiles (modName ["Examples", "F2Surface"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 4, [[], [], [], []]) := by
  decide

end Feijoa.Frontend.Tests
