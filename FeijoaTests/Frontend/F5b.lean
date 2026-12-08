import Feijoa.Frontend.Resolve.Check.Defs

namespace Feijoa.Frontend.Tests

open Feijoa.Frontend

set_option maxRecDepth 8192

private def modName (parts : List String) : ModName :=
  parts.map String.toList

/-! ## Fragment `F5b` (`M6.8`) `V1` Universe-Polymorphic Surface Pipeline -/

private def f5bFrontSrc : List Char :=
  ("module Examples.F5bSurface\n" ++
   "def id.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n" ++
   "def pairCode.{u, v} : Pi (A : U u) -> Pi (B : U v) -> U (max u v) := fun (A : U u) => fun (B : U v) => cSigma (_ : A) * B\n" ++
   "def liftCode.{u, v} : Pi (A : U u) -> U (max u v) := fun (A : U u) => cSigma (_ : A) * cUnit v\n" ++
   "def uCode.{u} : U (succ u) := cU (succ u) u\n" ++
   "def useId0 : Bool := id.{0} (cBool 0) true\n" ++
   "def useId1 : U 0 := id.{1} (cU 1 0) (cBool 0)\n" ++
   "theorem idBeta.{u} : Pi (A : U u) -> Pi (x : El A) -> PathP (_. El A) (id.{u} A x) x := fun (A : U u) => fun (x : El A) => <_> x\n").toList

private def f5bFrontFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "F5bSurface"] then some f5bFrontSrc else none

set_option maxHeartbeats 800000 in
example :
    (match checkCharModules f5bFrontFiles (modName ["Examples", "F5bSurface"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 7, [[], [], [], [], [], [], []]) := by
  decide

end Feijoa.Frontend.Tests
