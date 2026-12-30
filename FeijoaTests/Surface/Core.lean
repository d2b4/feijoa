import FeijoaTests.Surface.Base

/-! # Surface Core, Tactics, Adversarial Validator & HIT/Poly/Id Tests (§1–§40) -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI
open Feijoa.CoreText

-- 1. End-to-end `checkSurfaceFiles` succeeds with 0 assumptions on all 9 declarations
#guard match checkSurfaceFiles surfaceSmokeFiles "Examples.SurfaceSmoke" 128 with
  | .ok rep =>
      rep.coreReport.modules.length == 1 &&
      rep.coreReport.decls.length == 9 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 2. `--emit-core` (`prettyCoreModule`) round-trips cleanly through directly verified core `checkCoreFiles`
#guard match checkSurfaceFiles surfaceSmokeFiles "Examples.SurfaceSmoke" 128 with
  | .ok rep =>
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          let coreFiles : ModulePath → Option String := fun k =>
            if k == "Examples.SurfaceSmoke" then some emitted else none
          match checkCoreFiles coreFiles "Examples.SurfaceSmoke" 128 with
          | .ok r1 => r1.decls.length == 9 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 3. The tests' core reader refuses surface-only syntax (parameter telescopes & `->`)
#guard match parseCoreChars surfaceSmokeSrc.toList with
  | .error _ => true
  | .ok _ => false

-- 4. Multi-module surface import graph check (imported module uses surface syntax too)
private def surfaceBaseSrc : String :=
  "module SurfaceBase\n\
   def twice (f : Nat -> Nat) (n : Nat) : Nat := f (f n)\n"

private def surfaceClientSrc : String :=
  "module SurfaceClient\n\
   import SurfaceBase\n\
   def addTwo (n : Nat) : Nat := twice (fun (k : Nat) => succ k) n\n"

private def surfaceMultiFiles : ModulePath → Option String := fun m =>
  if m == "SurfaceBase" then some surfaceBaseSrc
  else if m == "SurfaceClient" then some surfaceClientSrc
  else none

#guard match checkSurfaceFiles surfaceMultiFiles "SurfaceClient" 128 with
  | .ok rep => rep.coreReport.modules.length == 2 && rep.coreReport.decls.length == 2
  | .error _ => false

-- 5. Negative test: planted statement tampering is rejected by verified `checkSurfaceModMatches`

private def surfaceStmtMod : SurfaceModule :=
  { name := mkMod "TamperStmt"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         params := []
         retTy := .path (.leaf .nat) (.leaf .zero) (.unOp .succ (.leaf .zero))
         body := some (.plam (mkName "i") (.leaf .zero)) }] }

-- Tampered core module silently weakens `Path Nat zero (succ zero)` to `Path Nat zero zero`!
private def coreTamperedStmtMod : CoreModule :=
  { name := mkMod "TamperStmt"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         ty := core (.pathP (mkName "_") .nat .zero .zero)
         body := some (core (.plam (mkName "i") .zero)) }] }

example :
    checkSurfaceModMatches 64 [] surfaceStmtMod coreTamperedStmtMod =
      .error (.stmtMismatch (mkMod "TamperStmt") (mkName "t") ⟨1, 1⟩) := rfl

example :
    match checkSurfaceValidatedModules 64 [surfaceStmtMod] [coreTamperedStmtMod] with
    | .error (.valErr (.stmtMismatch _ _ _)) => true
    | _ => false := rfl

-- 6. Negative test: planted transparent-`def` body tampering is rejected by `checkSurfaceModMatches`
private def surfaceDefMod : SurfaceModule :=
  { name := mkMod "TamperDef"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .defDecl
         name := mkName "inc"
         params := [{ mode := .explicit, name := mkName "n", ty := .leaf .nat }]
         retTy := .leaf .nat
         body := some (.unOp .succ (.var (mkName "n"))) }] }

-- Tampered core module silently replaces `succ n` with `zero` while keeping exact type `Nat -> Nat`!
private def coreTamperedDefMod : CoreModule :=
  { name := mkMod "TamperDef"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .defDecl
         name := mkName "inc"
         ty := core (.pi (mkName "n") .nat .nat)
         body := some (core (.lam (mkName "n") .nat .zero)) }] }

example :
    checkSurfaceModMatches 64 [] surfaceDefMod coreTamperedDefMod =
      .error (.bodyMismatch (mkMod "TamperDef") (mkName "inc") ⟨1, 1⟩) := rfl

-- 7. Negative test: `by { ... }` in transparent `def` is rejected by BOTH elaborator AND validator
private def surfaceTacticInDefSrc : String :=
  "module BadTacticDef\n\
   def bad (n : Nat) : Nat := by { exact n }\n"

#guard match checkSurfaceFiles (fun k => if k == "BadTacticDef" then some surfaceTacticInDefSrc else none) "BadTacticDef" 64 with
  | .error (.elabErr (.tacticInTransparentDef _ _ _)) => true
  | _ => false

private def surfaceTacticInDefMod : SurfaceModule :=
  { name := mkMod "BadTacticDef"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "bad"
         params := [{ mode := .explicit, name := mkName "n", ty := .leaf .nat }]
         retTy := .leaf .nat
         body := some (.byTactics [.exact (.var (mkName "n"))]) }] }

private def coreFakeTacticDefMod : CoreModule :=
  { name := mkMod "BadTacticDef"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "bad"
         ty := core (.pi (mkName "n") .nat .nat)
         body := some (core (.lam (mkName "n") .nat (.var (mkName "n")))) }] }

example :
    checkSurfaceModMatches 64 [] surfaceTacticInDefMod coreFakeTacticDefMod =
      .error (.tacticInTransparentDef (mkMod "BadTacticDef") (mkName "bad") ⟨2, 1⟩) := rfl

-- 8. Negative test: named hole `?h` rejected by BOTH elaborator AND validator
private def surfaceHoleSrc : String :=
  "module BadHole\n\
   def h (n : Nat) : Nat := ?todo\n"

#guard match checkSurfaceFiles (fun k => if k == "BadHole" then some surfaceHoleSrc else none) "BadHole" 64 with
  | .error (.elabErr (.unsolvedHole _ _ _ h)) => h == "todo".toList
  | _ => false

private def surfaceHoleMod : SurfaceModule :=
  { name := mkMod "BadHole"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "h"
         params := [{ mode := .explicit, name := mkName "n", ty := .leaf .nat }]
         retTy := .leaf .nat
         body := some (.hole (some (mkName "todo"))) }] }

private def coreHoleBypassMod : CoreModule :=
  { name := mkMod "BadHole"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "h"
         ty := core (.pi (mkName "n") .nat .nat)
         body := some (core (.lam (mkName "n") .nat .zero)) }] }

example :
    checkSurfaceModMatches 64 [] surfaceHoleMod coreHoleBypassMod =
      .error (.namedHole (mkMod "BadHole") (mkName "h") ⟨2, 1⟩) := rfl

/-! ## `M5.2` Tests: Implicits, `@f`, `El`/Code/`lift^k`, Dual `let`, Optional Motives & Scoped Metas -/

private def surfaceM52LibSrc : String :=
  "module SurfaceM52Lib\n\
   def polyId {A : U 0} (x : A) : A := x\n\
   def refl {A : U 0} {x : A} : x = x := <i> x\n\
   def sym {A : U 0} {x y : A} (p : x = y) : y = x :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x\n\
   def trans {A : U 0} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n\
   def ap {A B : U 0} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n\
     <i> f (p @ i)\n"

private def surfaceM52ClientSrc : String :=
  "module SurfaceM52Client\n\
   import SurfaceM52Lib\n\
   def usePolyNat : Nat := polyId zero\n\
   def usePolyList : List Nat := polyId (cons zero nil)\n\
   def useExplicitAt : Nat := @polyId Nat (succ zero)\n\
   def codeArrow : U 0 := Nat -> Bool\n\
   def codeListSum : U 0 := List (Sum Nat Bool)\n\
   def codePath : U 0 := Path Nat zero zero\n\
   def autoLift2 : U 2 := cNat 0\n\
   def autoLift1 : U 1 := Nat\n\
   def letShare (n : Nat) : Nat * Nat :=\n\
     let y := succ n in (y, y)\n\
   def letDep (n : Nat) : succ n = succ n :=\n\
     let y := succ n in (<i> y : y = succ n)\n\
   def addAutoMotive (m n : Nat) : Nat :=\n\
     natRec _ n (k r. succ r) m\n\
   def addZeroR (n : Nat) : addAutoMotive n zero = n :=\n\
     natRec _ refl (k r. ap (fun x => succ x) r) n\n\
   def chainPaths (n : Nat) : addAutoMotive n zero = n :=\n\
     trans (addZeroR n) (sym refl)\n\
   def okSameFace : Path Nat zero zero :=\n\
     <i> hcom Nat 0 1 [i = 0 -> _. let m : Nat := _ in (refl : Path Nat m zero) @ i] zero\n"

private def surfaceM52Files : ModulePath → Option String := fun m =>
  if m == "SurfaceM52Lib" then some surfaceM52LibSrc
  else if m == "SurfaceM52Client" then some surfaceM52ClientSrc
  else none

-- 9. Multi-module M5.2 suite passes validating `checkSurfaceFiles` with 0 assumptions
#guard match checkSurfaceFiles surfaceM52Files "SurfaceM52Client" 256 with
  | .ok rep =>
      rep.coreReport.modules.length == 2 &&
      rep.coreReport.decls.length == 19 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 10. Multi-module `--emit-core` (`prettyCoreModule`) round-trips cleanly through strict core `checkCoreFiles`
#guard match checkSurfaceFiles surfaceM52Files "SurfaceM52Client" 256 with
  | .ok rep =>
      match rep.coreReport.modules with
      | [mLib, mCli] =>
          let sLib := prettyCoreModule mLib
          let sCli := prettyCoreModule mCli
          let coreMap : ModulePath → Option String := fun k =>
            if k == "SurfaceM52Lib" then some sLib
            else if k == "SurfaceM52Client" then some sCli
            else none
          match checkCoreFiles coreMap "SurfaceM52Client" 256 with
          | .ok r1 => r1.decls.length == 19 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 11. Negative test (`M5.2`): term binder scope escape rejected (`META_SCOPE_ESCAPE`)
private def badTermScopeSrc : String :=
  "module BadTermScope\n\
   def reflN {x : Nat} : Path Nat x x := <i> x\n\
   def bad : Pi (x : Nat) -> Path Nat x x :=\n\
     let m : Nat := _ in fun (x : Nat) => (reflN : Path Nat m x)\n"

#guard match checkSurfaceFiles (fun k => if k == "BadTermScope" then some badTermScopeSrc else none) "BadTermScope" 64 with
  | .error (.elabErr (.metaScopeEscape _ _ _ _)) => true
  | _ => false

-- 12. Negative test (`M5.2`): dimension binder scope escape rejected (`META_SCOPE_ESCAPE`)
private def badDimScopeSrc : String :=
  "module BadDimScope\n\
   def reflS {x : S1} : Path S1 x x := <i> x\n\
   def bad : Path S1 base base :=\n\
     let m : S1 := _ in <i> (reflS : Path S1 m (loop i)) @ i\n"

#guard match checkSurfaceFiles (fun k => if k == "BadDimScope" then some badDimScopeSrc else none) "BadDimScope" 64 with
  | .error (.elabErr (.metaScopeEscape _ _ _ _)) => true
  | _ => false

-- 13. Negative test (`M5.2`): cubical face-strength escape frozen via `entailsDec` (`META_FACE_ESCAPE`)
private def badFaceEscapeSrc : String :=
  "module BadFaceEscape\n\
   def reflN {x : Nat} : Path Nat x x := <i> x\n\
   def bad : Path Nat zero zero :=\n\
     let m : Nat := _ in\n\
     <i> hcom Nat 0 1 [i = 0 -> _. (reflN : Path Nat m zero) @ i] zero\n"

#guard match checkSurfaceFiles (fun k => if k == "BadFaceEscape" then some badFaceEscapeSrc else none) "BadFaceEscape" 64 with
  | .error (.elabErr (.metaFaceEscape _ _ _ _)) => true
  | _ => false

-- 14. Negative test (`M5.2`): ambiguous/unconstrained implicit rejected cleanly (`UNSOLVED_META`)
private def badUnsolvedMetaSrc : String :=
  "module BadUnsolvedMeta\n\
   def ignore {A : U 0} (n : Nat) : Nat := n\n\
   def bad : Nat := ignore zero\n"

#guard match checkSurfaceFiles (fun k => if k == "BadUnsolvedMeta" then some badUnsolvedMetaSrc else none) "BadUnsolvedMeta" 64 with
  | .error (.elabErr (.unsolvedMeta _ _ _ _)) => true
  | _ => false

/-! ## `M5.3` Tests: Surface `match`, Structural Recursion (`def` & `theorem`), Surface Extraction & Negatives -/

private def surfaceM53Src : String :=
  "module SurfaceM53\n\
   def refl {A : U 0} {x : A} : x = x := <i> x\n\
   def sym {A : U 0} {x y : A} (p : x = y) : y = x :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x\n\
   def trans {A : U 0} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n\
   def ap {A B : U 0} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n\
     <i> f (p @ i)\n\
   def absurd {A : U 0} (e : Empty) : A := match e with end\n\
   def notB (b : Bool) : Bool := match b with | true => false | false => true end\n\
   def sumTag (z : Sum Nat Nat) : Bool := match z with | inl a => true | inr b => false end\n\
   def s1Id (x : S1) : S1 := match x with | base => base | loop i => loop i end\n\
   def add (m n : Nat) : Nat :=\n\
     match m with\n\
     | zero => n\n\
     | succ k => succ (add k n)\n\
     end\n\
   def addAcc (m : Nat) : Nat -> Nat :=\n\
     match m with\n\
     | zero => fun n => n\n\
     | succ k => fun n => addAcc k (succ n)\n\
     end\n\
   def append {A : U 0} (xs ys : List A) : List A :=\n\
     match xs with\n\
     | nil => ys\n\
     | cons h t => cons h (append t ys)\n\
     end\n\
   def appendNat (xs ys : List Nat) : List Nat := append xs ys\n\
   theorem add_zero_right (n : Nat) : add n zero = n :=\n\
     match n with\n\
     | zero => refl\n\
     | succ k => ap (fun x => succ x) (add_zero_right k)\n\
     end\n\
   theorem add_succ_right (m n : Nat) : add m (succ n) = succ (add m n) :=\n\
     match m with\n\
     | zero => refl\n\
     | succ k => ap (fun x => succ x) (add_succ_right k n)\n\
     end\n\
   theorem add_comm (m n : Nat) : add m n = add n m :=\n\
     match m with\n\
     | zero => sym (add_zero_right n)\n\
     | succ k => trans (ap (fun x => succ x) (add_comm k n)) (sym (add_succ_right n k))\n\
     end\n\
   theorem append_nil {A : U 0} (xs : List A) : append xs nil = xs :=\n\
     match xs with\n\
     | nil => refl\n\
     | cons h t => ap (fun ys => cons h ys) (append_nil t)\n\
     end\n\
   def certAdd (m n : Nat) : Sigma (s : Nat) * (s = add n m) := (add m n, add_comm m n)\n"

private def surfaceM53Files : ModulePath → Option String := fun k =>
  if k == "SurfaceM53" then some surfaceM53Src else none

-- 15. Surface `match` on all 6 types + structural recursion in `def` and `theorem` + `--emit-core` round-trip
#guard match checkSurfaceFiles surfaceM53Files "SurfaceM53" 256 with
  | .ok rep =>
      rep.coreReport.decls.length == 17 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "SurfaceM53" then some emitted else none) "SurfaceM53" 256 with
          | .ok r1 => r1.decls.length == 17 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 16. Certified `extractSurfaceFromFiles` on `SurfaceM53.certAdd` and `SurfaceM53.appendNat` (`assumptions = []`, `noPreconds = true`)
#guard match extractSurfaceFromFiles surfaceM53Files "SurfaceM53" "SurfaceM53.certAdd" 256 false false false with
  | .ok out => out.assumptions.isEmpty && !out.hasErasedInputPreconds
  | .error _ => false

#guard match extractSurfaceFromFiles surfaceM53Files "SurfaceM53" "SurfaceM53.appendNat" 256 false false false with
  | .ok out => out.assumptions.isEmpty && !out.hasErasedInputPreconds
  | .error _ => false

-- 17. Negative tests (`M5.3`): non-structural recursion rejected (`NON_STRUCTURAL_RECURSION`)
private def badNonDecSrc : String :=
  "module BadNonDec\n\
   def bad (n : Nat) : Nat := match n with | zero => zero | succ k => bad (succ k) end\n"

private def badVaryPreSrc : String :=
  "module BadVaryPre\n\
   def bad (n m : Nat) : Nat := match m with | zero => n | succ k => bad (succ n) k end\n"

private def okVaryAccSrc : String :=
  "module OkVaryAcc\n\
   def accAdd (m n : Nat) : Nat := match m with | zero => n | succ k => accAdd k (succ n) end\n\
   theorem checkAcc : accAdd 3 4 = 7 := <i> 7\n"

private def badUnguardedSrc : String :=
  "module BadUnguarded\n\
   def bad (n : Nat) : Nat := bad n\n"

private def badMatchSrc : String :=
  "module BadMatch\n\
   def bad (n : Nat) : Nat := match n with | true => zero | false => zero end\n"

#guard match checkSurfaceFiles (fun k => if k == "BadNonDec" then some badNonDecSrc else none) "BadNonDec" 64 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadVaryPre" then some badVaryPreSrc else none) "BadVaryPre" 64 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "OkVaryAcc" then some okVaryAccSrc else none) "OkVaryAcc" 64 with
  | .ok _ => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadUnguarded" then some badUnguardedSrc else none) "BadUnguarded" 64 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadMatch" then some badMatchSrc else none) "BadMatch" 64 with
  | .error (.elabErr (.badMatch _ _ _)) => true
  | _ => false

/-! ## `M5.4` Tests: Batch Cubical Tactics (`by { ... }`), HoTT `rewrite` & `--goals` -/

private def surfaceM54Src : String :=
  "module SurfaceM54\n\
   def add (m n : Nat) : Nat :=\n\
     match m with | zero => n | succ k => succ (add k n) end\n\
   def append {A : U 0} (xs ys : List A) : List A :=\n\
     match xs with | nil => ys | cons h t => cons h (append t ys) end\n\
   theorem introExact : Nat -> Nat := by { intro n; exact n }\n\
   theorem introDimRfl (n : Nat) : n = n := by { intro <i>; exact n }\n\
   theorem symTactic (x y : Nat) (p : x = y) : y = x := by { sym; exact p }\n\
   theorem transTactic (x y z : Nat) (p : x = y) (q : y = z) : x = z := by {\n\
     trans y; exact p; exact q\n\
   }\n\
   theorem splitTactic (n : Nat) : Sigma (x : Nat) * (x = n) := by {\n\
     split; exact n; rfl\n\
   }\n\
   theorem refineTactic (x y : Nat) (p : x = y) : y = x := by {\n\
     refine symTactic _ _ _; exact p\n\
   }\n\
   theorem applyTactic (x y : Nat) (p : x = y) : y = x := by {\n\
     apply symTactic; exact p\n\
   }\n\
   theorem casesEmpty (e : Empty) : Nat := by { cases e }\n\
   theorem casesBool (b : Bool) : b = b := by { cases b; rfl; rfl }\n\
   theorem casesSum (s : Sum Nat Nat) : s = s := by { cases s; rfl; rfl }\n\
   theorem indS1 (x : S1) : x = x := by { induction x; rfl; rfl }\n\
   theorem add_zero_right : Pi (n : Nat) -> add n zero = n := by {\n\
     intro n; induction n; rfl; ap (fun (k : Nat) => succ k); exact ih\n\
   }\n\
   theorem add_succ_right (m n : Nat) : add m (succ n) = succ (add m n) := by {\n\
     induction m; rfl; cong (fun (k : Nat) => succ k); exact ih\n\
   }\n\
   theorem add_comm (m n : Nat) : add m n = add n m := by {\n\
     induction m; sym; exact add_zero_right n;\n\
     rewrite (add_succ_right n m); ap (fun (k : Nat) => succ k); exact ih\n\
   }\n\
   theorem rewriteBack (m n : Nat) (p : m = n) : n = m := by {\n\
     rewrite <- p; rfl\n\
   }\n\
   theorem append_nil {A : U 0} (xs : List A) : append xs nil = xs := by {\n\
     induction xs; rfl; ap (fun (ys : List A) => cons h ys); exact ih\n\
   }\n"

private def surfaceM54Files : ModulePath → Option String := fun k =>
  if k == "SurfaceM54" then some surfaceM54Src else none

-- 18. All 12 tactics + HoTT `rewrite` / `rewrite <-` verify AND `--emit-core` round-trips through core `checkCoreFiles`!
#guard match checkSurfaceFiles surfaceM54Files "SurfaceM54" 256 with
  | .ok rep =>
      rep.coreReport.decls.length == 18 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "SurfaceM54" then some emitted else none) "SurfaceM54" 256 with
          | .ok r1 => r1.decls.length == 18 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 19. Negative test (`M5.4`): HoTT-unsafe UIP/K self-loop `rewrite` rejected cleanly (`REWRITE_MOTIVE_ILL_TYPED`)
private def badUipRewriteSrc : String :=
  "module BadUipRewrite\n\
   theorem uip_bad (p : Path S1 base base) : p = (<i> base) := by { rewrite p; rfl }\n"

#guard match checkSurfaceFiles (fun k => if k == "BadUipRewrite" then some badUipRewriteSrc else none) "BadUipRewrite" 64 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

-- 20. Goal inspection (`inspectSurfaceFileGoals` for `--goals`): collects open `?h` and tactic subgoals with context
private def goalsInspectSrc : String :=
  "module GoalsDemo\n\
   theorem wip1 (n : Nat) : n = n := ?needRefl\n\
   theorem wip2 (n : Nat) : n = n := by { induction n; rfl }\n"

#guard match inspectSurfaceFileGoals (fun k => if k == "GoalsDemo" then some goalsInspectSrc else none) "GoalsDemo" 64 with
  | .ok gs =>
      gs.length == 2 &&
      match gs with
      | [g1, g2] => g1.holeName == some "needRefl".toList && g2.holeName == none && g2.locals.length == 3
      | _ => false
  | .error _ => false

-- 21. `M5.5` regression: unbounded AST depth `zonk` (> 16 nested nodes), nested `match` preserving
--     outer structural recursion, and `insertImplicits` preserving folded type aliases
private def surfaceM55RegSrc : String :=
  "module SurfaceM55Reg\n\
   def idPoly {A : U 0} (x : A) : A := x\n\
   def deepZonk (n : Nat) : Nat :=\n\
     succ (succ (succ (succ (succ (succ (succ (succ (succ (succ\n\
     (succ (succ (succ (succ (succ (succ (succ (succ (idPoly n))))))))))))))))))\n\
   def NatEqCode (m : Nat) : Nat -> U 0 :=\n\
     match m with\n\
     | zero => fun n => match n with | zero => cUnit 0 | succ _ => cEmpty 0 end\n\
     | succ m1 => fun n => match n with | zero => cEmpty 0 | succ n1 => NatEqCode m1 n1 end\n\
     end\n\
   theorem propCode (m : Nat) : Pi (n : Nat) -> Pi (a b : NatEqCode m n) -> a = b :=\n\
     match m with\n\
     | zero => fun n =>\n\
         match n with | zero => fun a b => <i> tt | succ k => fun a b => emptyRec _ a end\n\
     | succ m1 => fun n =>\n\
         match n with | zero => fun a b => emptyRec _ a | succ n1 => fun a b => propCode m1 n1 a b end\n\
     end\n"

#guard match checkSurfaceFiles (fun k => if k == "SurfaceM55Reg" then some surfaceM55RegSrc else none) "SurfaceM55Reg" 128 with
  | .ok rep => rep.coreReport.decls.length == 4 && rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 22. Negative test (`M5.5` Category 5): ambiguous `nil = nil` without carrier type rejected cleanly
private def badAmbigNilSrc : String :=
  "module BadAmbigNil\n\
   theorem bad : nil = nil := rfl\n"

#guard match checkSurfaceFiles (fun k => if k == "BadAmbigNil" then some badAmbigNilSrc else none) "BadAmbigNil" 64 with
  | .error (.elabErr _) => true
  | _ => false

-- ============================================================================
-- Adversarial Trust-Boundary Tests (`F-1` & `F-2` Red-Team Regression Suite)
-- ============================================================================
-- Every tampering test below verifies TWO properties:
--   (a) the tampered core module passes the trusted kernel (`checkCoreModules = .ok _`), so the
--       kernel alone would accept it; AND
--   (b) `checkSurfaceValidatedModules` rejects the `(v2, v1)` pair with the expected `SurfaceValErr`.

-- 23a. `F-2a` (`eqPath` dependent-carrier bypass): surface `true = false` cannot be matched by
--      a core `PathP (i. El (uaBool @ i)) true false` whose carrier mentions `i`.
private def advEqPathSurface : SurfaceModule := mustParseSurface
  "module AdvEqPath\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus (p : PathP (i. El (uaBool @ i)) true false) : true = false := p\n"

private def advEqPathCore : CoreModule := mustParseCore
  "module AdvEqPath\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus : Pi (p : PathP (i. El (uaBool @ i)) true false) -> PathP (i. El (uaBool @ i)) true false :=\n\
     fun (p : PathP (i. El (uaBool @ i)) true false) => p\n"

#guard coreChecksOk advEqPathCore
#guard match checkSurfaceValidatedModules 64 [advEqPathSurface] [advEqPathCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 23b. `F-2a` (`path` dim-capture bypass): explicit `Path Bool true false` cannot be matched by
--      `PathP (i. El (uaBool @ i)) true false` where `i` is free in the carrier.
private def advPathCapSurface : SurfaceModule := mustParseSurface
  "module AdvPathCap\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus (p : PathP (i. El (uaBool @ i)) true false) : Path (El (uaBool @ i)) true false := p\n"

private def advPathCapCore : CoreModule := mustParseCore
  "module AdvPathCap\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus : Pi (p : PathP (i. El (uaBool @ i)) true false) -> PathP (i. El (uaBool @ i)) true false :=\n\
     fun (p : PathP (i. El (uaBool @ i)) true false) => p\n"

#guard coreChecksOk advPathCapCore
#guard match checkSurfaceValidatedModules 64 [advPathCapSurface] [advPathCapCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 24. `F-2b.1` (`prod` binder-capture bypass): `Nat * (x = zero)` under `(x : Nat)` cannot be
--     matched by `Sigma (x : Nat) * PathP (_. Nat) x zero` capturing the outer `x`.
private def advProdCapSurface : SurfaceModule := mustParseSurface
  "module AdvProdCap\n\
   theorem bogus (x : Nat) : Nat * (x = zero) := (zero, rfl)\n"

private def advProdCapCore : CoreModule := mustParseCore
  "module AdvProdCap\n\
   theorem bogus : Pi (x : Nat) -> Sigma (x : Nat) * PathP (_. Nat) x zero :=\n\
     fun (x : Nat) => (zero, <i> zero)\n"

#guard coreChecksOk advProdCapCore
#guard match checkSurfaceValidatedModules 64 [advProdCapSurface] [advProdCapCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 25. `F-2b.2` (`arrow` binder-capture bypass): `(Nat -> x = zero) -> succ zero = zero` under
--     `(x : Nat)` cannot be matched by `Pi (f : Pi (x : Nat) -> PathP (_. Nat) x zero) -> ...`.
private def advArrowCapSurface : SurfaceModule := mustParseSurface
  "module AdvArrowCap\n\
   theorem bogus (x : Nat) : (Nat -> x = zero) -> succ zero = zero := fun f => f (succ zero)\n"

private def advArrowCapCore : CoreModule := mustParseCore
  "module AdvArrowCap\n\
   theorem bogus : Pi (x : Nat) -> Pi (f : Pi (x : Nat) -> PathP (_. Nat) x zero) -> PathP (_. Nat) (succ zero) zero :=\n\
     fun (x : Nat) => fun (f : Pi (x : Nat) -> PathP (_. Nat) x zero) => f (succ zero)\n"

#guard coreChecksOk advArrowCapCore
#guard match checkSurfaceValidatedModules 64 [advArrowCapSurface] [advArrowCapCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 26a. `F-2c.1` (`recSelfCall` argument-dropping bypass): `addAcc k (succ m)` cannot be
--      matched by bare `ih` dropping the updated accumulator argument `(succ m)`.
private def advRecDropSurface : SurfaceModule := mustParseSurface
  "module AdvRecDrop\n\
   def addAcc (n m : Nat) : Nat :=\n\
     match n with\n\
     | zero => m\n\
     | succ k => addAcc k (succ m)\n\
     end\n"

private def advRecDropCore : CoreModule := mustParseCore
  "module AdvRecDrop\n\
   def addAcc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => natRec (_. Nat) m (k ih. ih) n\n"

#guard coreChecksOk advRecDropCore
#guard match checkSurfaceValidatedModules 64 [advRecDropSurface] [advRecDropCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 26b. Positive control for accumulator-passing structural recursion (accumulator after `match`):
private def okRecAccSrc : String :=
  "module OkRecAcc\n\
   def addAcc (n : Nat) : Nat -> Nat :=\n\
     match n with\n\
     | zero => fun m => m\n\
     | succ k => fun m => addAcc k (succ m)\n\
     end\n"

#guard match checkSurfaceFiles (fun k => if k == "OkRecAcc" then some okRecAccSrc else none) "OkRecAcc" 64 with
  | .ok rep => rep.coreReport.decls.length == 1 && rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 27. `F-2c.2` (shadowed `recCtx` bypass): shadowing the pattern variable `k` invalidates
--     `recCtx` so `badShadow k` under `fun (k : Nat) => ...` cannot be matched by `ih`.
private def advRecShadowSurface : SurfaceModule := mustParseSurface
  "module AdvRecShadow\n\
   def badShadow (n : Nat) : Nat :=\n\
     match n with\n\
     | zero => zero\n\
     | succ k => (fun (k : Nat) => badShadow k) zero\n\
     end\n"

private def advRecShadowCore : CoreModule := mustParseCore
  "module AdvRecShadow\n\
   def badShadow : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (_. Nat) zero (k ih. (fun (k : Nat) => ih) zero) n\n"

#guard coreChecksOk advRecShadowCore
#guard match checkSurfaceValidatedModules 64 [advRecShadowSurface] [advRecShadowCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 28. Shadowed `letEnv` bypass: inner `fun (y : Nat) => y` shadows `let y := zero`, so the
--     validator rejects replacing the inner `y` with `zero`.
private def advLetShadowSurface : SurfaceModule := mustParseSurface
  "module AdvLetShadow\n\
   def badLetShadow : Nat -> Nat := let y := zero in fun (y : Nat) => y\n"

private def advLetShadowCore : CoreModule := mustParseCore
  "module AdvLetShadow\n\
   def badLetShadow : Pi (_ : Nat) -> Nat := fun (y : Nat) => zero\n"

#guard coreChecksOk advLetShadowCore
#guard match checkSurfaceValidatedModules 64 [advLetShadowSurface] [advLetShadowCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 29a. Dead unused `let` drop bypass: zeta-reduction cannot silently discard an unused `let`.
private def advDeadLetSurface : SurfaceModule := mustParseSurface
  "module AdvDeadLet\n\
   def badDeadLet : Nat := let x := zero in succ zero\n"

private def advDeadLetCore : CoreModule := mustParseCore
  "module AdvDeadLet\n\
   def badDeadLet : Nat := succ zero\n"

#guard coreChecksOk advDeadLetCore
#guard match checkSurfaceValidatedModules 64 [advDeadLetSurface] [advDeadLetCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 29b. Bogus-type annotated `letZeta` bypass: `let x : Bool := zero in x` cannot be zeta-reduced
--      to unannotated `zero` bypassing the `: Bool` annotation.
private def advBogusTyLetSurface : SurfaceModule := mustParseSurface
  "module AdvBogusTyLet\n\
   def badTyLet : Nat := let x : Bool := zero in x\n"

private def advBogusTyLetCore : CoreModule := mustParseCore
  "module AdvBogusTyLet\n\
   def badTyLet : Nat := zero\n"

#guard coreChecksOk advBogusTyLetCore
#guard match checkSurfaceValidatedModules 64 [advBogusTyLetSurface] [advBogusTyLetCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 29c. Positive control: honest `Elab.lean` compiles unused `let` (via `letBetaAnn`) and
--      annotated zeta-`let` (via `.ann`) cleanly through `Validate.lean`.
private def okLetFormsSrc : String :=
  "module OkLetForms\n\
   def okDeadLet : Nat := let x : Nat := zero in succ zero\n\
   def okTyLet : Nat := let x : Nat := zero in x\n"

#guard match checkSurfaceFiles (fun k => if k == "OkLetForms" then some okLetFormsSrc else none) "OkLetForms" 64 with
  | .ok rep => rep.coreReport.decls.length == 2 && rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 30. `F-1` (`SurfaceModuleGraphValid` negative tests): vacuous empty `surfaceModules = []` cannot satisfy
--     `SurfaceModuleGraphValid`, and `loadSurfaceModuleGraph` rejects missing root modules.
example (files : ModName → Option (List Char)) (root : ModName) :
    ¬ SurfaceModuleGraphValid files root [] := by
  intro ⟨_, _, hm, _⟩
  exact List.not_mem_nil hm

#guard match loadSurfaceModuleGraph 16 (fun _ => none) (mkMod "MissingMod") with
  | .error (.missingModule _) => true
  | _ => false

-- ============================================================================
-- `M6.2` Tests: `Susp A` Front End (core + surface), Tactics & Adversarial Red-Team
-- ============================================================================

private def surfaceM62Src : String :=
  "module SurfaceM62\n\
   def cS2 : U 0 := Susp S1\n\
   def cS2Code : U 0 := cSusp (cS1 0)\n\
   def suspEmptyToBool (x : Susp Empty) : Bool :=\n\
     match x with\n\
     | north => true\n\
     | south => false\n\
     | merid a i => (emptyRec (_. Path Bool true false) a) @ i\n\
     end\n\
   def suspBoolConst (x : Susp Bool) : Bool :=\n\
     suspRec _ true true (a i. true) x\n\
   def coeSuspId (x : Susp Bool) : Susp Bool :=\n\
     coeSusp (i. Bool) 0 1 x\n\
   theorem coeSuspIdNorth : coeSuspId north = north := <i> north\n\
   theorem suspReflTac (x : Susp Bool) : x = x := by { cases x; rfl; rfl; rfl }\n"

private def surfaceM62Files : ModulePath → Option String := fun k =>
  if k == "SurfaceM62" then some surfaceM62Src else none

-- 31. `M6.2` positive test: `Susp`, `cSusp`, `north`, `south`, `merid`, `suspRec`, `coeSusp`,
--     `match` on `Susp`, `cases` tactic on `Susp`, AND `--emit-core` → core `checkCoreFiles` round-trip!
#guard match checkSurfaceFiles surfaceM62Files "SurfaceM62" 128 with
  | .ok rep =>
      rep.coreReport.decls.length == 7 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "SurfaceM62" then some emitted else none) "SurfaceM62" 128 with
          | .ok r1 => r1.decls.length == 7 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 32. `M6.2` negative elaboration & kernel diagnostics for `Susp`
private def badSuspMatchSrc : String :=
  "module BadSuspMatch\n\
   def bad (x : Susp Bool) : Bool := match x with | north => true | south => false end\n"

private def badNorthTySrc : String :=
  "module BadNorthTy\n\
   def bad : Nat := north\n"

private def badSuspBdrySrc : String :=
  "module BadSuspBdry\n\
   def bad (x : Susp Bool) : Bool :=\n\
     match x with | north => true | south => false | merid a i => true end\n"

#guard match checkSurfaceFiles (fun k => if k == "BadSuspMatch" then some badSuspMatchSrc else none) "BadSuspMatch" 64 with
  | .error (.elabErr (.badMatch _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadNorthTy" then some badNorthTySrc else none) "BadNorthTy" 64 with
  | .error (.elabErr (.expectedSusp _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadSuspBdry" then some badSuspBdrySrc else none) "BadSuspBdry" 64 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 33a. Adversarial `M6.2`: tampered statement `Susp Bool` → `Susp Nat` rejected by `Validate`
private def advSuspStmtSurface : SurfaceModule := mustParseSurface
  "module AdvSuspStmt\n\
   theorem bogus : Susp Bool := north\n"

private def advSuspStmtCore : CoreModule := mustParseCore
  "module AdvSuspStmt\n\
   theorem bogus : Susp Nat := north\n"

#guard coreChecksOk advSuspStmtCore
#guard match checkSurfaceValidatedModules 64 [advSuspStmtSurface] [advSuspStmtCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 33b. Adversarial `M6.2`: tampered `north` → `south` in transparent `def` rejected by `Validate`
private def advSuspPoleSurface : SurfaceModule := mustParseSurface
  "module AdvSuspPole\n\
   def pole : Susp Bool := north\n"

private def advSuspPoleCore : CoreModule := mustParseCore
  "module AdvSuspPole\n\
   def pole : Susp Bool := south\n"

#guard coreChecksOk advSuspPoleCore
#guard match checkSurfaceValidatedModules 64 [advSuspPoleSurface] [advSuspPoleCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33c. Adversarial `M6.2`: tampered `merid true 0` → `merid true 1` rejected by `Validate`
private def advSuspMeridSurface : SurfaceModule := mustParseSurface
  "module AdvSuspMerid\n\
   def pt : Susp Bool := merid true 0\n"

private def advSuspMeridCore : CoreModule := mustParseCore
  "module AdvSuspMerid\n\
   def pt : Susp Bool := merid true 1\n"

#guard coreChecksOk advSuspMeridCore
#guard match checkSurfaceValidatedModules 64 [advSuspMeridSurface] [advSuspMeridCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33d. Adversarial `M6.2`: zeta-shadowing bypass through `match ... | merid a i => ...` binder `a`
--      rejected by `Validate` (`ctx.bindVar a` MUST shadow outer `let a := true`)
private def advMatchSuspShadowSurface : SurfaceModule := mustParseSurface
  "module AdvMatchSuspShadow\n\
   def f (x : Susp Bool) : Susp Bool :=\n\
     let a := true in\n\
     match x with\n\
     | north => north\n\
     | south => south\n\
     | merid a i => merid a i\n\
     end\n"

private def advMatchSuspShadowCore : CoreModule := mustParseCore
  "module AdvMatchSuspShadow\n\
   def f : Pi (x : Susp Bool) -> Susp Bool :=\n\
     fun (x : Susp Bool) => suspRec (_. Susp Bool) north south (a i. merid true i) x\n"

#guard coreChecksOk advMatchSuspShadowCore
#guard match checkSurfaceValidatedModules 64 [advMatchSuspShadowSurface] [advMatchSuspShadowCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33e. Adversarial `M6.2`: zeta-shadowing bypass through explicit `suspRec` binder `a` rejected
private def advSuspRecShadowSurface : SurfaceModule := mustParseSurface
  "module AdvSuspRecShadow\n\
   def f (x : Susp Bool) : Susp Bool :=\n\
     let a := true in\n\
     suspRec _ north south (a i. merid a i) x\n"

private def advSuspRecShadowCore : CoreModule := mustParseCore
  "module AdvSuspRecShadow\n\
   def f : Pi (x : Susp Bool) -> Susp Bool :=\n\
     fun (x : Susp Bool) => suspRec (_. Susp Bool) north south (a i. merid true i) x\n"

#guard coreChecksOk advSuspRecShadowCore
#guard match checkSurfaceValidatedModules 64 [advSuspRecShadowSurface] [advSuspRecShadowCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33f. Adversarial `M6.2`: tampered `coeSusp` body (`north` → `south`) rejected by `Validate`
private def advCoeSuspSurface : SurfaceModule := mustParseSurface
  "module AdvCoeSusp\n\
   def c : Susp Bool := coeSusp (i. Bool) 0 1 north\n"

private def advCoeSuspCore : CoreModule := mustParseCore
  "module AdvCoeSusp\n\
   def c : Susp Bool := coeSusp (i. Bool) 0 1 south\n"

#guard coreChecksOk advCoeSuspCore
#guard match checkSurfaceValidatedModules 64 [advCoeSuspSurface] [advCoeSuspCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- ============================================================================
-- `M6.4` Tests: `Trunc A` Front End (core + surface), Tactics & Adversarial Red-Team
-- ============================================================================

private def surfaceM64Src : String :=
  "module SurfaceM64\n\
   def cTruncBool : U 0 := Trunc Bool\n\
   def cTruncCode : U 0 := cTrunc (cBool 0)\n\
   def truncToUnit (x : Trunc Bool) : Unit :=\n\
     match x with\n\
     | inTrunc _ => tt\n\
     | squash => fun _ _ _ _ => <i> tt\n\
     end\n\
   def truncMapId (x : Trunc Bool) : Trunc Bool :=\n\
     truncRec _ (a. inTrunc a) (fun _ _ u v => <i> squash u v i) x\n\
   def coeTruncId (x : Trunc Bool) : Trunc Bool :=\n\
     coeTrunc (i. Bool) 0 1 x\n\
   theorem coeTruncIdIn : coeTruncId (inTrunc true) = inTrunc true := <i> inTrunc true\n\
   theorem truncReflTac (x : Trunc Bool) : x = x := by {\n\
     cases x; rfl; intro x0; intro y0; intro u; intro v; exact (<j> <i> squash (u @ i) (v @ i) j)\n\
   }\n"

private def surfaceM64Files : ModulePath → Option String := fun k =>
  if k == "SurfaceM64" then some surfaceM64Src else none

-- 34. `M6.4` positive test: `Trunc`, `cTrunc`, `inTrunc`, `squash`, `truncRec`, `coeTrunc`,
--     `match` on `Trunc`, `cases` tactic on `Trunc`, AND `--emit-core` → core `checkCoreFiles` round-trip!
#guard match checkSurfaceFiles surfaceM64Files "SurfaceM64" 128 with
  | .ok rep =>
      rep.coreReport.decls.length == 7 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "SurfaceM64" then some emitted else none) "SurfaceM64" 128 with
          | .ok r1 => r1.decls.length == 7 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 35. `M6.4` negative elaboration & kernel diagnostics for `Trunc`
private def badTruncMatchSrc : String :=
  "module BadTruncMatch\n\
   def bad (x : Trunc Bool) : Unit := match x with | inTrunc _ => tt end\n"

private def badInTruncTySrc : String :=
  "module BadInTruncTy\n\
   def bad : Nat := inTrunc true\n"

private def badSquashTySrc : String :=
  "module BadSquashTy\n\
   def bad : Nat := squash (inTrunc true) (inTrunc false) 0\n"

private def badTruncSqSrc : String :=
  "module BadTruncSq\n\
   def bad (x : Trunc Bool) : Bool :=\n\
     match x with | inTrunc b => b | squash => fun _ _ _ _ => <i> true end\n"

#guard match checkSurfaceFiles (fun k => if k == "BadTruncMatch" then some badTruncMatchSrc else none) "BadTruncMatch" 64 with
  | .error (.elabErr (.badMatch _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadInTruncTy" then some badInTruncTySrc else none) "BadInTruncTy" 64 with
  | .error (.elabErr (.expectedTrunc _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadSquashTy" then some badSquashTySrc else none) "BadSquashTy" 64 with
  | .error (.elabErr (.expectedTrunc _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadTruncSq" then some badTruncSqSrc else none) "BadTruncSq" 64 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .leftBoundaryMismatch))) => true
  | _ => false

-- 36a. Adversarial `M6.4`: tampered statement `Trunc Bool` → `Trunc Nat` rejected by `Validate`
private def advTruncStmtSurface : SurfaceModule := mustParseSurface
  "module AdvTruncStmt\n\
   theorem bogus : Trunc Bool := inTrunc true\n"

private def advTruncStmtCore : CoreModule := mustParseCore
  "module AdvTruncStmt\n\
   theorem bogus : Trunc Nat := inTrunc zero\n"

#guard coreChecksOk advTruncStmtCore
#guard match checkSurfaceValidatedModules 64 [advTruncStmtSurface] [advTruncStmtCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 36b. Adversarial `M6.4`: tampered `inTrunc true` → `inTrunc false` rejected by `Validate`
private def advTruncInSurface : SurfaceModule := mustParseSurface
  "module AdvTruncIn\n\
   def pt : Trunc Bool := inTrunc true\n"

private def advTruncInCore : CoreModule := mustParseCore
  "module AdvTruncIn\n\
   def pt : Trunc Bool := inTrunc false\n"

#guard coreChecksOk advTruncInCore
#guard match checkSurfaceValidatedModules 64 [advTruncInSurface] [advTruncInCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36c. Adversarial `M6.4`: tampered `squash ... 0` → `squash ... 1` rejected by `Validate`
private def advTruncSquashSurface : SurfaceModule := mustParseSurface
  "module AdvTruncSquash\n\
   def pt : Trunc Bool := squash (inTrunc true) (inTrunc false) 0\n"

private def advTruncSquashCore : CoreModule := mustParseCore
  "module AdvTruncSquash\n\
   def pt : Trunc Bool := squash (inTrunc true) (inTrunc false) 1\n"

#guard coreChecksOk advTruncSquashCore
#guard match checkSurfaceValidatedModules 64 [advTruncSquashSurface] [advTruncSquashCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36d. Adversarial `M6.4`: zeta-shadowing bypass through `match ... | inTrunc a => ...` binder `a`
--      rejected by `Validate` (`ctx.bindVar a` MUST shadow outer `let a := true`)
private def advMatchTruncShadowSurface : SurfaceModule := mustParseSurface
  "module AdvMatchTruncShadow\n\
   def f (x : Trunc Bool) : Trunc Bool :=\n\
     let a := true in\n\
     match x with\n\
     | inTrunc a => inTrunc a\n\
     | squash => fun _ _ u v => <i> squash u v i\n\
     end\n"

private def advMatchTruncShadowCore : CoreModule := mustParseCore
  "module AdvMatchTruncShadow\n\
   def f : Pi (x : Trunc Bool) -> Trunc Bool :=\n\
     fun (x : Trunc Bool) =>\n\
       truncRec (_. Trunc Bool) (a. inTrunc true)\n\
         (fun (x0 : Trunc Bool) => fun (y0 : Trunc Bool) =>\n\
           fun (u : Trunc Bool) => fun (v : Trunc Bool) => <i> squash u v i) x\n"

#guard coreChecksOk advMatchTruncShadowCore
#guard match checkSurfaceValidatedModules 64 [advMatchTruncShadowSurface] [advMatchTruncShadowCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36e. Adversarial `M6.4`: zeta-shadowing bypass through explicit `truncRec` binder `a` rejected
private def advTruncRecShadowSurface : SurfaceModule := mustParseSurface
  "module AdvTruncRecShadow\n\
   def f (x : Trunc Bool) : Trunc Bool :=\n\
     let a := true in\n\
     truncRec _ (a. inTrunc a) (fun _ _ u v => <i> squash u v i) x\n"

private def advTruncRecShadowCore : CoreModule := mustParseCore
  "module AdvTruncRecShadow\n\
   def f : Pi (x : Trunc Bool) -> Trunc Bool :=\n\
     fun (x : Trunc Bool) =>\n\
       truncRec (_. Trunc Bool) (a. inTrunc true)\n\
         (fun (x0 : Trunc Bool) => fun (y0 : Trunc Bool) =>\n\
           fun (u : Trunc Bool) => fun (v : Trunc Bool) => <i> squash u v i) x\n"

#guard coreChecksOk advTruncRecShadowCore
#guard match checkSurfaceValidatedModules 64 [advTruncRecShadowSurface] [advTruncRecShadowCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36f. Adversarial `M6.4`: tampered `coeTrunc` body (`inTrunc true` → `inTrunc false`) rejected
private def advCoeTruncSurface : SurfaceModule := mustParseSurface
  "module AdvCoeTrunc\n\
   def c : Trunc Bool := coeTrunc (i. Bool) 0 1 (inTrunc true)\n"

private def advCoeTruncCore : CoreModule := mustParseCore
  "module AdvCoeTrunc\n\
   def c : Trunc Bool := coeTrunc (i. Bool) 0 1 (inTrunc false)\n"

#guard coreChecksOk advCoeTruncCore
#guard match checkSurfaceValidatedModules 64 [advCoeTruncSurface] [advCoeTruncCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- ============================================================================
-- `M6.8` Tests: `F5b` Universe Polymorphism (Surface Level Inference + 7 Adversarial `Validate` Regressions)
-- ============================================================================

private def surfaceM68Src : String :=
  "module SurfaceM68\n\
   def id.{u} {A : U u} (x : A) : A := x\n\
   def refl.{u} {A : U u} (x : A) : x = x := <_> x\n\
   def comp.{u, v, w} {A : U u} {B : U v} {C : U w} (g : B -> C) (f : A -> B) (x : A) : C := g (f x)\n\
   def Lift.{u, v} (A : U u) : U (max u v) := cSigma (_ : A) * cUnit v\n\
   def useIdBool : Bool := id true\n\
   def useIdPoly.{u} {A : U u} (x : A) : A := id x\n\
   def useIdU0 : U 0 := id (cBool 0)\n\
   def useReflU0 : Path (U 0) (cBool 0) (cBool 0) := refl (cBool 0)\n\
   def useComp.{u} {A : U u} (f : A -> A) : A -> A := comp f f\n\
   def useExplicit : Bool := id.{0} true\n\
   def useAtExplicit : Bool := @id.{0} (cBool 0) true\n\
   def useLift : U 1 := Lift.{0, 1} Bool\n\
   theorem reflTac.{u} {A : U u} (x : A) : id x = x := by { rfl }\n"

private def surfaceM68Files : ModulePath → Option String := fun k =>
  if k == "SurfaceM68" then some surfaceM68Src else none

-- 37. `M6.8` positive test: polymorphic decls, automatic level-meta inference (base types,
--     level params, `U 0` → `.{1}`, heterogeneous `Lift.{u, v}`), tactics, AND `--emit-core` → core round-trip!
#guard match checkSurfaceFiles surfaceM68Files "SurfaceM68" 128 with
  | .ok rep =>
      rep.coreReport.decls.length == 13 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "SurfaceM68" then some emitted else none) "SurfaceM68" 128 with
          | .ok r1 => r1.decls.length == 13 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 38. `M6.8` negative surface elaboration diagnostics (`UNSOLVED_LEVEL_META`, `UNKNOWN_LEVEL_VAR`,
--     `DUPLICATE_LEVEL_PARAM`, `LEVEL_ARITY_MISMATCH`)
private def badUnsolvedLvlSrc : String :=
  "module BadUnsolvedLvl\n\
   def phantom.{u} : Nat := zero\n\
   def bad : Nat := phantom\n"

private def badUnknownLvlSrc : String :=
  "module BadUnknownLvl\n\
   def bad.{u} : U v := cBool 0\n"

private def badDupLvlSrc : String :=
  "module BadDupLvl\n\
   def bad.{u, u} : U u := cBool u\n"

private def badArityLvlSrc : String :=
  "module BadArityLvl\n\
   def id.{u} {A : U u} (x : A) : A := x\n\
   def bad : Bool := id.{0, 1} true\n"

#guard match checkSurfaceFiles (fun k => if k == "BadUnsolvedLvl" then some badUnsolvedLvlSrc else none) "BadUnsolvedLvl" 64 with
  | .error (.elabErr (.unsolvedLvlMeta _ _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadUnknownLvl" then some badUnknownLvlSrc else none) "BadUnknownLvl" 64 with
  | .error (.elabErr (.unknownLevelVar _ _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadDupLvl" then some badDupLvlSrc else none) "BadDupLvl" 64 with
  | .error (.elabErr (.duplicateLevelParam _ _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun k => if k == "BadArityLvl" then some badArityLvlSrc else none) "BadArityLvl" 64 with
  | .error (.elabErr (.levelArityMismatch _ _ _ _ 1 2)) => true
  | _ => false

-- 39a. Adversarial `M6.8` #1: forged declaration level arity (dropped `.{u}`) rejected by `Validate`
private def advDropLvlSurface : SurfaceModule := mustParseSurface
  "module AdvDropLvl\n\
   theorem bogus.{u} : Nat := zero\n"

private def advDropLvlCore : CoreModule := mustParseCore
  "module AdvDropLvl\n\
   theorem bogus : Nat := zero\n"

#guard coreChecksOk advDropLvlCore
#guard match checkSurfaceValidatedModules 64 [advDropLvlSurface] [advDropLvlCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 39b. Adversarial `M6.8` #2: swapped/permuted level parameter order (`.{u, v}` vs `.{v, u}`) rejected
private def advSwapLvlSurface : SurfaceModule := mustParseSurface
  "module AdvSwapLvl\n\
   theorem bogus.{u, v} (A : U u) (B : U v) : Nat := zero\n"

private def advSwapLvlCore : CoreModule := mustParseCore
  "module AdvSwapLvl\n\
   theorem bogus.{v, u} : Pi (A : U u) -> Pi (B : U v) -> Nat := fun (A : U u) => fun (B : U v) => zero\n"

#guard coreChecksOk advSwapLvlCore
#guard match checkSurfaceValidatedModules 64 [advSwapLvlSurface] [advSwapLvlCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 39c. Adversarial `M6.8` #3: forged explicit `.{...}` instantiation (`g.{1}` → `g.{0}`) rejected
private def advForgeExplicitLvlSurface : SurfaceModule := mustParseSurface
  "module AdvForgeExplicitLvl\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g.{1}\n"

private def advForgeExplicitLvlCore : CoreModule := mustParseCore
  "module AdvForgeExplicitLvl\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g.{0}\n"

#guard coreChecksOk advForgeExplicitLvlCore
#guard match checkSurfaceValidatedModules 64 [advForgeExplicitLvlSurface] [advForgeExplicitLvlCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 39d. Adversarial `M6.8` #4: forged level arity on bare/inferred global ref (`g` → `g.{0, 1}`) rejected
private def advForgeAritySurface : SurfaceModule := mustParseSurface
  "module AdvForgeArity\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g\n"

private def advForgeArityCore : CoreModule := mustParseCore
  "module AdvForgeArity\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g.{0, 1}\n"

#guard match checkSurfaceModsMatches 64 [] [advForgeAritySurface] [advForgeArityCore] with
  | .error (.bodyMismatch _ _ _) => true
  | _ => false

-- 39e. Adversarial `M6.8` #5: forged universe level in type signature (`U u` → `U 0`) rejected
private def advForgeSigLvlSurface : SurfaceModule := mustParseSurface
  "module AdvForgeSigLvl\n\
   theorem bogus.{u} (A : U u) : U u := A\n"

private def advForgeSigLvlCore : CoreModule := mustParseCore
  "module AdvForgeSigLvl\n\
   theorem bogus.{u} : Pi (A : U 0) -> U 0 := fun (A : U 0) => A\n"

#guard coreChecksOk advForgeSigLvlCore
#guard match checkSurfaceValidatedModules 64 [advForgeSigLvlSurface] [advForgeSigLvlCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 39f. Adversarial `M6.8` #6: forged level instantiation attached to shadowed local var rejected
private def advLocalLvlSurface : SurfaceModule := mustParseSurface
  "module AdvLocalLvl\n\
   def g.{u} : Nat := zero\n\
   def f (g : Nat) : Nat := g\n"

private def advLocalLvlCore : CoreModule := mustParseCore
  "module AdvLocalLvl\n\
   def g.{u} : Nat := zero\n\
   def f : Pi (g : Nat) -> Nat := fun (g : Nat) => g.{0}\n"

#guard match checkSurfaceModsMatches 64 [] [advLocalLvlSurface] [advLocalLvlCore] with
  | .error (.bodyMismatch _ _ _) => true
  | _ => false

-- 39g. Adversarial `M6.8` #7: forged level arg on recursive self-call (`recFn.{0} k` inside `recFn.{u}`) rejected
private def advRecLvlSurface : SurfaceModule := mustParseSurface
  "module AdvRecLvl\n\
   def recFn.{u} (n : Nat) : Nat :=\n\
     match n with\n\
     | zero => zero\n\
     | succ k => recFn.{0} k\n\
     end\n"

private def advRecLvlCore : CoreModule := mustParseCore
  "module AdvRecLvl\n\
   def recFn.{u} : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (_. Nat) zero (k ih. ih) n\n"

#guard coreChecksOk advRecLvlCore
#guard match checkSurfaceValidatedModules 64 [advRecLvlSurface] [advRecLvlCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

/-! ## Section 40: `M6.13` Swan's `Id` (`F5c`) Surface Syntax, Tactics & 6 Adversarial Regressions -/

-- 40a. Strict core module exercising `Id`, `cId`, `idIn`, `idRec`, `coeId` directly
private def coreIdSrc : String :=
  "module Examples.CoreId\n\
   def idCode : U 0 := cId (cNat 0) zero zero\n\
   def reflZero : Id Nat zero zero := idIn [0 = 0] (<i> zero)\n\
   def botRefl : Id Nat zero zero := idIn [0 = 1] (<i> zero)\n\
   def jZero : Nat := idRec (y p. Nat) Nat zero (succ zero) reflZero\n\
   def coeZero : Id Nat zero zero := coeId (i. Nat, zero, zero) 0 1 reflZero\n\
   theorem jZeroBeta : Id Nat jZero (succ zero) := idIn [0 = 0] (<i> succ zero)\n"

#guard match checkCoreFiles (fun m => if m == "Examples.CoreId" then some coreIdSrc else none) "Examples.CoreId" 128 with
  | .ok rep => rep.decls.length == 6 && rep.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 40b. Surface module exercising polymorphic `reflId.{u}`, `J.{u, v}`, strict `J` β by `rfl` on
-- non-regular motives (`S1`, `Susp Bool`, `Trunc Bool`, `U 0`), `_` inferred args in `idRec`,
-- automatic Tarski reification `Id ↦ cId`, `coeId`, and `rfl`/`sym`/`trans`/`ap` tactics on `Id`!
private def surfaceIdCleanSrc : String :=
  "module Examples.SurfaceId\n\
   def reflId.{u} {A : U u} {x : A} : Id A x x := idIn [0 = 0] (<i> x)\n\
   def J.{u, v} {A : U u} {a : A} (C : Pi (y : A) (p : Id A a y) -> U v)\n\
     (d : C a (@reflId.{u} A a)) {b : A} (p : Id A a b) : C b p :=\n\
     idRec (y q. C y q) _ _ d p\n\
   def idAsCode.{u} (A : U u) (x y : A) : U u := Id A x y\n\
   theorem jBetaPoly.{u, v} {A : U u} {a : A} (C : Pi (y : A) (p : Id A a y) -> U v)\n\
     (d : C a (@reflId.{u} A a)) : Id (C a (@reflId.{u} A a)) (J C d (@reflId.{u} A a)) d := by { rfl }\n\
   theorem jBetaS1 (x : S1) : Id S1 (idRec (y q. S1) _ _ x (@reflId.{0} S1 x)) x := by { rfl }\n\
   theorem jBetaSusp (x : Susp Bool) : Id (Susp Bool) (idRec (y q. Susp Bool) _ _ x (@reflId.{0} (Susp Bool) x)) x := by { rfl }\n\
   theorem jBetaTrunc (x : Trunc Bool) : Id (Trunc Bool) (idRec (y q. Trunc Bool) _ _ x (@reflId.{0} (Trunc Bool) x)) x := by { rfl }\n\
   theorem jBetaU0 (A : U 0) : Id (U 0) (idRec (y q. U 0) _ _ A (@reflId.{1} (U 0) A)) A := by { rfl }\n\
   def coeIdConst (p : Id Nat zero zero) : Id Nat zero zero :=\n\
     coeId (i. Nat, zero, zero) 0 1 p\n\
   theorem symTac {A : U 0} {x y : A} (p : Id A x y) : Id A y x := by { sym; exact p }\n\
   theorem transTac {A : U 0} {x y z : A} (p : Id A x y) (q : Id A y z) : Id A x z :=\n\
     by { trans y; exact p; exact q }\n\
   theorem apTac {A B : U 0} (f : A -> B) {x y : A} (p : Id A x y) : Id B (f x) (f y) :=\n\
     by { ap f; exact p }\n"

private def surfaceIdFiles : ModulePath → Option String := fun m =>
  if m == "Examples.SurfaceId" then some surfaceIdCleanSrc else none

#guard match checkSurfaceFiles surfaceIdFiles "Examples.SurfaceId" 256 with
  | .ok rep =>
      rep.coreReport.decls.length == 12 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 40c. `--emit-core` (`prettyCoreModule`) round-trip of `surfaceIdCleanSrc` through directly verified core `checkCoreFiles`
#guard match checkSurfaceFiles surfaceIdFiles "Examples.SurfaceId" 256 with
  | .ok rep =>
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "Examples.SurfaceId" then some emitted else none) "Examples.SurfaceId" 256 with
          | .ok r1 => r1.decls.length == 12 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 40d. Adversarial `M6.13` #1: forged `Id` endpoint in `theorem` statement (`Id Bool true false` → `Id Bool true true`)
private def advIdEndSurface : SurfaceModule := mustParseSurface
  "module AdvIdEnd\n\
   theorem bogus : Id Bool true false := idIn [0 = 0] (<i> true)\n"

private def advIdEndCore : CoreModule := mustParseCore
  "module AdvIdEnd\n\
   theorem bogus : Id Bool true true := idIn [0 = 0] (<i> true)\n"

#guard coreChecksOk advIdEndCore
#guard match checkSurfaceValidatedModules 64 [advIdEndSurface] [advIdEndCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 40e. Adversarial `M6.13` #2: forged `Id` → `PathP` substitution in `theorem` statement (both kernel-valid!)
private def advIdToPathSurface : SurfaceModule := mustParseSurface
  "module AdvIdToPath\n\
   theorem bogus : Id Nat zero zero := by { rfl }\n"

private def advIdToPathCore : CoreModule := mustParseCore
  "module AdvIdToPath\n\
   theorem bogus : PathP (_. Nat) zero zero := <i> zero\n"

#guard coreChecksOk advIdToPathCore
#guard match checkSurfaceValidatedModules 64 [advIdToPathSurface] [advIdToPathCore] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 40f. Adversarial `M6.13` #3: tampered `idIn` cofibration `[0 = 1]` → `[0 = 0]` in transparent `def` body (kernel-valid!)
private def advIdInCofSurface : SurfaceModule := mustParseSurface
  "module AdvIdInCof\n\
   def f : Id Nat zero zero := idIn [0 = 1] (<i> zero)\n"

private def advIdInCofCore : CoreModule := mustParseCore
  "module AdvIdInCof\n\
   def f : Id Nat zero zero := idIn [0 = 0] (<i> zero)\n"

#guard coreChecksOk advIdInCofCore
#guard match checkSurfaceValidatedModules 64 [advIdInCofSurface] [advIdInCofCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40g. Adversarial `M6.13` #4: tampered `idRec` base branch `d` in transparent `def` body (kernel-valid!)
private def advIdRecBranchSurface : SurfaceModule := mustParseSurface
  "module AdvIdRecBranch\n\
   def f : Nat := idRec (y p. Nat) Nat zero (succ zero) (idIn [0 = 0] (<i> zero))\n"

private def advIdRecBranchCore : CoreModule := mustParseCore
  "module AdvIdRecBranch\n\
   def f : Nat := idRec (y p. Nat) Nat zero zero (idIn [0 = 0] (<i> zero) : Id Nat zero zero)\n"

#guard coreChecksOk advIdRecBranchCore
#guard match checkSurfaceValidatedModules 64 [advIdRecBranchSurface] [advIdRecBranchCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40h. Adversarial `M6.13` #5: collapsing `idRec` to constant `d` in transparent `def` body (judgmentally equal & kernel-valid!)
private def advIdRecDropSurface : SurfaceModule := mustParseSurface
  "module AdvIdRecDrop\n\
   def f : Nat := idRec (y p. Nat) Nat zero zero (idIn [0 = 0] (<i> zero))\n"

private def advIdRecDropCore : CoreModule := mustParseCore
  "module AdvIdRecDrop\n\
   def f : Nat := zero\n"

#guard coreChecksOk advIdRecDropCore
#guard match checkSurfaceValidatedModules 64 [advIdRecDropSurface] [advIdRecDropCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40i. Adversarial `M6.13` #6: tampered `coeId` endpoints `0 1` → `0 0` in transparent `def` body (kernel-valid!)
private def advCoeIdEndSurface : SurfaceModule := mustParseSurface
  "module AdvCoeIdEnd\n\
   def f (p : Id Nat zero zero) : Id Nat zero zero := coeId (i. Nat, zero, zero) 0 1 p\n"

private def advCoeIdEndCore : CoreModule := mustParseCore
  "module AdvCoeIdEnd\n\
   def f : Pi (p : Id Nat zero zero) -> Id Nat zero zero :=\n\
     fun (p : Id Nat zero zero) => coeId (i. Nat, zero, zero) 0 0 p\n"

#guard coreChecksOk advCoeIdEndCore
#guard match checkSurfaceValidatedModules 64 [advCoeIdEndSurface] [advCoeIdEndCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40j. Negative surface elaboration (`NOT_ID`) & kernel constancy (`BAD_ID_CONSTANT`) checks
private def badNotIdSurfaceSrc : String :=
  "module BadNotId\n\
   def bad : Nat := idIn [0 = 0] (<i> zero)\n"

#guard match checkSurfaceFiles (fun m => if m == "BadNotId" then some badNotIdSurfaceSrc else none) "BadNotId" 64 with
  | .error (.elabErr (.expectedId _ _ _)) => true
  | _ => false

private def badIdConstSurfaceSrc : String :=
  "module BadIdConst\n\
   def bad : Id S1 base base := idIn [0 = 0] (<i> loop i)\n"

#guard match checkSurfaceFiles (fun m => if m == "BadIdConst" then some badIdConstSurfaceSrc else none) "BadIdConst" 64 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .badIdConstant))) => true
  | _ => false

end Feijoa.Surface.Tests
