import Feijoa.Frontend.Resolve.Check.Defs

namespace Feijoa.Frontend.Tests

open Feijoa.Frontend

set_option maxRecDepth 8192

private def modName (parts : List String) : ModName :=
  parts.map String.toList

private def natAddSrc : List Char :=
  String.toList
    "module Examples.NatAdd\n\
     -- Worked V1 example from docs/design/language.md\n\
     def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
       fun (m : Nat) =>\n\
         natRec (_. Pi (n : Nat) -> Nat)\n\
           (fun (n : Nat) => n)\n\
           (k rec. fun (n : Nat) => succ (rec n))\n\
           m\n\
     theorem add_zero_left :\n\
       Pi (n : Nat) -> PathP (_. Nat) (add zero n) n :=\n\
       fun (n : Nat) => <i> n\n"

private def natAddFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "NatAdd"] then some natAddSrc else none

-- Examples.NatAdd checks cleanly, covers both decls, and has zero assumptions.
example :
    (match checkCharModules natAddFiles (modName ["Examples", "NatAdd"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 2, [[], []]) := by
  decide

private def funextSrc : List Char :=
  String.toList
    "module Examples.Funext\n\
     theorem funext :\n\
       Pi (f : Pi (x : Nat) -> Nat) ->\n\
       Pi (g : Pi (x : Nat) -> Nat) ->\n\
       Pi (h : Pi (x : Nat) -> PathP (_. Nat) (f x) (g x)) ->\n\
       PathP (_. Pi (x : Nat) -> Nat) f g :=\n\
       fun (f : Pi (x : Nat) -> Nat) =>\n\
       fun (g : Pi (x : Nat) -> Nat) =>\n\
       fun (h : Pi (x : Nat) -> PathP (_. Nat) (f x) (g x)) =>\n\
         <i> fun (x : Nat) => (h x) @ i\n"

private def funextFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "Funext"] then some funextSrc else none

example :
    (match checkCharModules funextFiles (modName ["Examples", "Funext"]) 64 with
     | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
     | .error _ => (0, 0, [])) = (1, 1, [[]]) := by
  decide

private def natBaseSrc : List Char :=
  String.toList
    "module Examples.NatBase\n\
     def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
       fun (m : Nat) =>\n\
         natRec (_. Pi (n : Nat) -> Nat)\n\
           (fun (n : Nat) => n)\n\
           (k rec. fun (n : Nat) => succ (rec n))\n\
           m\n\
     def one : Nat := succ zero\n\
     def double : Pi (n : Nat) -> Nat :=\n\
       fun (n : Nat) => add n n\n"

private def natClientSrc : List Char :=
  String.toList
    "module Examples.NatClient\n\
     import Examples.NatBase\n\
     def two : Nat := Examples.NatBase.double one\n\
     def pairDemo : Sigma (x : Nat) * Bool := (add one one, true)\n\
     def sumDemo : Pi (s : Sum Nat Bool) -> Nat :=\n\
       fun (s : Sum Nat Bool) =>\n\
         sumRec (_. Nat) (a. a) (b. boolRec (_. Nat) b one zero) s\n\
     def exfalso : Pi (e : Empty) -> Unit :=\n\
       fun (e : Empty) => emptyRec (_. Unit) e\n\
     theorem two_eq : PathP (_. Nat) two (succ (succ zero)) :=\n\
       <i> succ (succ zero)\n"

private def multiFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "NatBase"] then some natBaseSrc
  else if m = modName ["Examples", "NatClient"] then some natClientSrc
  else none

-- Multi-file import resolution: NatBase loaded strictly before NatClient, 8 total decls.
set_option maxHeartbeats 800000 in
example :
    (match checkCharModules multiFiles (modName ["Examples", "NatClient"]) 64 with
     | .ok r => (r.modules.map (·.name), r.decls.length)
     | .error _ => ([], 0)) =
      ([modName ["Examples", "NatBase"], modName ["Examples", "NatClient"]], 8) := by
  decide

-- Transitive assumption ledger tracks axioms across def and theorem declarations.
private def axiomLedgerSrc : List Char :=
  String.toList
    "module Examples.Assumps\n\
     axiom magic : Nat\n\
     def useMagic : Nat := magic\n\
     theorem thmMagic : PathP (_. Nat) useMagic magic := <i> magic\n\
     def clean : Nat := zero\n"

private def axiomLedgerFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "Assumps"] then some axiomLedgerSrc else none

example :
    (match checkCharModules axiomLedgerFiles (modName ["Examples", "Assumps"]) 64 with
     | .ok r => r.decls.map (fun d => d.assumptions)
     | .error _ => []) = [[0], [0], [0], []] := by
  decide

-- Qualified name disambiguates two imported modules exporting the same symbol name.
private def ambigASrc : List Char := String.toList "module A\ndef foo : Nat := zero\n"
private def ambigBSrc : List Char := String.toList "module B\ndef foo : Nat := succ zero\n"
private def qualOkSrc : List Char :=
  String.toList "module C\nimport A\nimport B\ndef ok : Nat := A.foo\n"

private def qualOkFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["A"] then some ambigASrc
  else if m = modName ["B"] then some ambigBSrc
  else if m = modName ["C"] then some qualOkSrc
  else none

example :
    (match checkCharModules qualOkFiles (modName ["C"]) 64 with
     | .ok r => r.decls.length
     | .error _ => 0) = 3 := by
  decide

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

/-! ## Fragment `F6a` (`M10.2`) `V1` Set Quotients Surface Pipeline -/

private def f6aFrontSrc : List Char :=
  ("module Examples.F6aSurface\n" ++
   "def SetQuot.{u, v} : Pi (A : U u) -> Pi (R : Pi (x : El A) -> Pi (y : El A) -> U v) -> U (max u v) :=\n" ++
   "  fun (A : U u) => fun (R : Pi (x : El A) -> Pi (y : El A) -> U v) =>\n" ++
   "    cQuot A (x y. R x y)\n" ++
   "def Q : U 0 := cQuot (cBool 0) (x y. cUnit 0)\n" ++
   "def qTrue : Quot Bool (x y. Unit) := quotIn true\n" ++
   "def qFalse : Quot Bool (x y. Unit) := quotIn false\n" ++
   "def qEq : PathP (_. Quot Bool (x y. Unit)) qTrue qFalse :=\n" ++
   "  <i> quotEq true false tt i\n" ++
   "def qSq : PathP (i. PathP (_. Quot Bool (x y. Unit)) qTrue qFalse) qEq qEq :=\n" ++
   "  <i> <j> quotTrunc qTrue qFalse qEq qEq i j\n" ++
   "def qToUnit : Pi (q : Quot Bool (x y. Unit)) -> Unit :=\n" ++
   "  fun (q : Quot Bool (x y. Unit)) =>\n" ++
   "    quotRec (_. Unit) (_. tt)\n" ++
   "      (fun (a0 : Bool) => fun (a1 : Bool) => fun (r : Unit) => <_> tt)\n" ++
   "      (fun (x : Quot Bool (x y. Unit)) => fun (y : Quot Bool (x y. Unit)) =>\n" ++
   "       fun (p : PathP (_. Quot Bool (x y. Unit)) x y) =>\n" ++
   "       fun (q2 : PathP (_. Quot Bool (x y. Unit)) x y) =>\n" ++
   "       fun (cx : Unit) => fun (cy : Unit) =>\n" ++
   "       fun (cp : PathP (_. Unit) cx cy) => fun (cq : PathP (_. Unit) cx cy) =>\n" ++
   "         <_> <_> tt)\n" ++
   "      q\n" ++
   "def qCoe : Pi (q : Quot Bool (x y. Unit)) -> Quot Bool (x y. Unit) :=\n" ++
   "  fun (q : Quot Bool (x y. Unit)) => coeQuot (_. Bool, (x y. Unit)) 0 1 q\n" ++
   "theorem qBeta : PathP (_. Unit) (qToUnit qTrue) tt := <_> tt\n" ++
   "theorem qCoeRefl : Pi (q : Quot Bool (x y. Unit)) -> PathP (_. Quot Bool (x y. Unit)) (coeQuot (_. Bool, (x y. Unit)) 0 0 q) q :=\n" ++
   "  fun (q : Quot Bool (x y. Unit)) => <_> q\n").toList

private def f6aFrontFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "F6aSurface"] then some f6aFrontSrc else none

-- Full 10-declaration V1 F6a module and negative controls (`#guard` keeps `lake test` fast;
-- `checkCharModules_sound` is proved generically in `Feijoa/Frontend/Resolve/Check.lean`).
#guard
  (match checkCharModules f6aFrontFiles (modName ["Examples", "F6aSurface"]) 64 with
   | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
   | .error _ => (0, 0, [])) == (1, 10, [[], [], [], [], [], [], [], [], [], []])

-- Negative V1 F6a controls: `.notQuot`, boundary mismatch, unbound variable in `Quot`, unbound dim in `coeQuot`.
private def f6aBadNotQuotSrc : List Char :=
  ("module Examples.F6aBadNotQuot\n" ++
   "def bad : Bool := quotIn true\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6aBadNotQuot"] then some f6aBadNotQuotSrc else none)
      (modName ["Examples", "F6aBadNotQuot"]) 32 with
   | .error (.kernelError _ _ _ .notQuot) => true
   | _ => false)

private def f6aBadBdrySrc : List Char :=
  ("module Examples.F6aBadBdry\n" ++
   "def bad : PathP (_. Quot Bool (x y. Unit)) (quotIn true) (quotIn true) :=\n" ++
   "  <i> quotEq true false tt i\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6aBadBdry"] then some f6aBadBdrySrc else none)
      (modName ["Examples", "F6aBadBdry"]) 32 with
   | .error (.kernelError _ _ _ .rightBoundaryMismatch) => true
   | _ => false)

private def f6aBadUnboundVarSrc : List Char :=
  ("module Examples.F6aBadVar\n" ++
   "def bad : U 0 := cQuot (cBool 0) (x y. z)\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6aBadVar"] then some f6aBadUnboundVarSrc else none)
      (modName ["Examples", "F6aBadVar"]) 32 with
   | .error (.inModule m (.unknownName _ _)) => m == modName ["Examples", "F6aBadVar"]
   | _ => false)

private def f6aBadUnboundDimSrc : List Char :=
  ("module Examples.F6aBadDim\n" ++
   "def bad : Pi (q : Quot Bool (x y. Unit)) -> Quot Bool (x y. Unit) :=\n" ++
   "  fun (q : Quot Bool (x y. Unit)) => coeQuot (_. Bool, (x y. PathP (_. Bool) x y)) 0 j q\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6aBadDim"] then some f6aBadUnboundDimSrc else none)
      (modName ["Examples", "F6aBadDim"]) 32 with
   | .error (.inModule m (.unknownDimVar _ _)) => m == modName ["Examples", "F6aBadDim"]
   | _ => false)

/-! ## Fragment `F6b` (`M10.4b`) `V1` Homotopy Pushouts Surface Pipeline -/

private def f6bFrontSrc : List Char :=
  ("module Examples.F6bSurface\n" ++
   "def PushoutTy.{u, v, w} : Pi (A : U u) -> Pi (B : U v) -> Pi (C : U w) ->\n" ++
   "    Pi (f : Pi (_ : El C) -> El A) -> Pi (g : Pi (_ : El C) -> El B) -> U (max u (max v w)) :=\n" ++
   "  fun (A : U u) => fun (B : U v) => fun (C : U w) =>\n" ++
   "  fun (f : Pi (_ : El C) -> El A) => fun (g : Pi (_ : El C) -> El B) =>\n" ++
   "    cPushout A B C f g\n" ++
   "def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) (fun (_ : Bool) => tt) (fun (_ : Bool) => tt)\n" ++
   "def pL : El P := inlP tt\n" ++
   "def pR : El P := inrP tt\n" ++
   "def pGlue : Pi (b : Bool) -> PathP (_. El P) pL pR :=\n" ++
   "  fun (b : Bool) => <i> glueP (fun (_ : Bool) => tt) (fun (_ : Bool) => tt) b i\n" ++
   "def pToS1 : Pi (x : El P) -> S1 :=\n" ++
   "  fun (x : El P) =>\n" ++
   "    pushoutRec (_. S1) (_. base) (_. base)\n" ++
   "      (b i. (boolRec (_. PathP (_. S1) base base) b (<j> loop j) (<j> base)) @ i) x\n" ++
   "def pCoe : Pi (x : El P) -> El P :=\n" ++
   "  fun (x : El P) => coePushout (_. Unit, Unit, Bool, fun (_ : Bool) => tt, fun (_ : Bool) => tt) 0 1 x\n" ++
   "theorem pBetaL : PathP (_. S1) (pToS1 pL) base := <_> base\n" ++
   "theorem pBetaGlue : PathP (_. PathP (_. S1) base base) (<i> pToS1 ((pGlue true) @ i)) (<i> loop i) :=\n" ++
   "  <_> <i> loop i\n" ++
   "theorem pCoeRefl : Pi (x : El P) -> PathP (_. El P)\n" ++
   "    (coePushout (_. Unit, Unit, Bool, fun (_ : Bool) => tt, fun (_ : Bool) => tt) 0 0 x) x :=\n" ++
   "  fun (x : El P) => <_> x\n").toList

private def f6bFrontFiles : ModName → Option (List Char) := fun m =>
  if m = modName ["Examples", "F6bSurface"] then some f6bFrontSrc else none

#guard
  (match checkCharModules f6bFrontFiles (modName ["Examples", "F6bSurface"]) 64 with
   | .ok r => (r.modules.length, r.decls.length, r.decls.map (fun d => d.assumptions))
   | .error _ => (0, 0, [])) == (1, 10, [[], [], [], [], [], [], [], [], [], []])

-- Negative V1 F6b controls: `.notPushout`, boundary mismatch, unbound var in `cPushout`, unbound dim in `coePushout`.
private def f6bBadNotPushoutSrc : List Char :=
  ("module Examples.F6bBadNotPushout\n" ++
   "def bad : Bool := inlP true\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6bBadNotPushout"] then some f6bBadNotPushoutSrc else none)
      (modName ["Examples", "F6bBadNotPushout"]) 32 with
   | .error (.kernelError _ _ _ .notPushout) => true
   | _ => false)

private def f6bBadBdrySrc : List Char :=
  ("module Examples.F6bBadBdry\n" ++
   "def bad : PathP (_. Pushout Bool Bool Unit (fun (_ : Unit) => true) (fun (_ : Unit) => false))\n" ++
   "    (inlP true) (inrP true) :=\n" ++
   "  <i> glueP (fun (_ : Unit) => true) (fun (_ : Unit) => false) tt i\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6bBadBdry"] then some f6bBadBdrySrc else none)
      (modName ["Examples", "F6bBadBdry"]) 32 with
   | .error (.kernelError _ _ _ .rightBoundaryMismatch) => true
   | _ => false)

private def f6bBadUnboundVarSrc : List Char :=
  ("module Examples.F6bBadVar\n" ++
   "def bad : U 0 := cPushout (cBool 0) (cBool 0) (cUnit 0) z (fun (_ : Unit) => false)\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6bBadVar"] then some f6bBadUnboundVarSrc else none)
      (modName ["Examples", "F6bBadVar"]) 32 with
   | .error (.inModule m (.unknownName _ _)) => m == modName ["Examples", "F6bBadVar"]
   | _ => false)

private def f6bBadUnboundDimSrc : List Char :=
  ("module Examples.F6bBadDim\n" ++
   "def bad : Pi (x : Pushout Bool Bool Unit (fun (_ : Unit) => true) (fun (_ : Unit) => false)) ->\n" ++
   "    Pushout Bool Bool Unit (fun (_ : Unit) => true) (fun (_ : Unit) => false) :=\n" ++
   "  fun (x : Pushout Bool Bool Unit (fun (_ : Unit) => true) (fun (_ : Unit) => false)) =>\n" ++
   "    coePushout (_. Bool, Bool, Unit, fun (_ : Unit) => true, fun (_ : Unit) => false) 0 j x\n").toList

#guard
  (match checkCharModules (fun m => if m = modName ["Examples", "F6bBadDim"] then some f6bBadUnboundDimSrc else none)
      (modName ["Examples", "F6bBadDim"]) 32 with
   | .error (.inModule m (.unknownDimVar _ _)) => m == modName ["Examples", "F6bBadDim"]
   | _ => false)

end Feijoa.Frontend.Tests
