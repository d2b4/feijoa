import Feijoa.Frontend.V2.Binding.Defs
import Feijoa.CLI

/-!
# `V2` Certifying Front-End Unit & Negative Tests (`FeijoaTests.V2`)

Covers `M5.1` (`Feijoa.Frontend.V2` AST, Lexer, Parser, Validate, PrettyV1, Lower, CLI):
1. Positive `V2` surface syntax (parameter telescopes, `A -> B`, `A * B`, `Path A a0 a1`,
   `a =[A] b`, multi-binder `Pi`/`Sigma`/`fun`) checking via `checkV2CharModules` and
   `checkV2Files`, plus `--emit-v1` (`prettySModule`) round-trip through `V1` `checkCharModules`.
2. Backwards compatibility: `rec`, `Path` in module headers, and tactic verbs (`sym`, `trans`,
   `cong`, `intro`, `rewrite`) remain ordinary identifiers outside `by { ... }`.
3. Mandatory negative tests:
   - Planted statement tampering rejected by verified `checkV2ModMatches` (`V2ValErr.stmtMismatch`).
   - Planted transparent-`def` body tampering rejected by `checkV2ModMatches` (`V2ValErr.bodyMismatch`).
   - `by { ... }` in transparent `def` rejected by BOTH elaborator AND validator (`tacticInTransparentDef`).
   - Named hole `?h` rejected by BOTH elaborator (`V2ElabErr.unsolvedHole`) AND validator (`namedHole` / `stmtMismatch`).
   - Strict `V1` parser (`parseChars`) rejects `V2`-only syntax (`->`, telescopes, `match`, `by`).
-/

namespace Feijoa.V2.Tests

open Feijoa.Frontend
open Feijoa.Frontend.V2
open Feijoa.CLI

private def v2SmokeSrc : String :=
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

private def v2SmokeFiles : ModulePath → Option String := fun m =>
  if m == "Examples.V2Smoke" then some v2SmokeSrc else none

-- 1. End-to-end `checkV2Files` succeeds with 0 assumptions on all 9 declarations
#guard match checkV2Files v2SmokeFiles "Examples.V2Smoke" 128 with
  | .ok rep =>
      rep.v1Report.modules.length == 1 &&
      rep.v1Report.decls.length == 9 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 2. `--emit-v1` (`prettySModule`) round-trips cleanly through directly verified `V1` `checkFiles`
#guard match checkV2Files v2SmokeFiles "Examples.V2Smoke" 128 with
  | .ok rep =>
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          let v1Files : ModulePath → Option String := fun k =>
            if k == "Examples.V2Smoke" then some emitted else none
          match checkFiles v1Files "Examples.V2Smoke" 128 with
          | .ok r1 => r1.decls.length == 9 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 3. `V1` strict parser rejects `V2`-only syntax (parameter telescopes & `->`)
#guard match parseChars v2SmokeSrc.toList with
  | .error _ => true
  | .ok _ => false

-- 4. Multi-module `V2` import graph check (imported module uses `V2` syntax too)
private def v2BaseSrc : String :=
  "module V2Base\n\
   def twice (f : Nat -> Nat) (n : Nat) : Nat := f (f n)\n"

private def v2ClientSrc : String :=
  "module V2Client\n\
   import V2Base\n\
   def addTwo (n : Nat) : Nat := twice (fun (k : Nat) => succ k) n\n"

private def v2MultiFiles : ModulePath → Option String := fun m =>
  if m == "V2Base" then some v2BaseSrc
  else if m == "V2Client" then some v2ClientSrc
  else none

#guard match checkV2Files v2MultiFiles "V2Client" 128 with
  | .ok rep => rep.v1Report.modules.length == 2 && rep.v1Report.decls.length == 2
  | .error _ => false

-- 5. Negative test: planted statement tampering is rejected by verified `checkV2ModMatches`
private def mkName (s : String) : Name := s.toList
private def mkMod (s : String) : ModName := [s.toList]

private def v2StmtMod : V2Module :=
  { name := mkMod "TamperStmt"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         params := []
         retTy := .path (.leaf .nat) (.leaf .zero) (.unOp .succ (.leaf .zero))
         body := some (.plam (mkName "i") (.leaf .zero)) }] }

-- Tampered V1 module silently weakens `Path Nat zero (succ zero)` to `Path Nat zero zero`!
private def v1TamperedStmtMod : SModule :=
  { name := mkMod "TamperStmt"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         ty := .pathP (mkName "_") .nat .zero .zero
         body := some (.plam (mkName "i") .zero) }] }

example :
    checkV2ModMatches 64 [] v2StmtMod v1TamperedStmtMod =
      .error (.stmtMismatch (mkMod "TamperStmt") (mkName "t") ⟨1, 1⟩) := rfl

example :
    match checkV2ValidatedModules 64 [v2StmtMod] [v1TamperedStmtMod] with
    | .error (.valErr (.stmtMismatch _ _ _)) => true
    | _ => false := rfl

-- 6. Negative test: planted transparent-`def` body tampering is rejected by `checkV2ModMatches`
private def v2DefMod : V2Module :=
  { name := mkMod "TamperDef"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .defDecl
         name := mkName "inc"
         params := [{ mode := .explicit, name := mkName "n", ty := .leaf .nat }]
         retTy := .leaf .nat
         body := some (.unOp .succ (.var (mkName "n"))) }] }

-- Tampered V1 module silently replaces `succ n` with `zero` while keeping exact type `Nat -> Nat`!
private def v1TamperedDefMod : SModule :=
  { name := mkMod "TamperDef"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .defDecl
         name := mkName "inc"
         ty := .pi (mkName "n") .nat .nat
         body := some (.lam (mkName "n") .nat .zero) }] }

example :
    checkV2ModMatches 64 [] v2DefMod v1TamperedDefMod =
      .error (.bodyMismatch (mkMod "TamperDef") (mkName "inc") ⟨1, 1⟩) := rfl

-- 7. Negative test: `by { ... }` in transparent `def` is rejected by BOTH elaborator AND validator
private def v2TacticInDefSrc : String :=
  "module BadTacticDef\n\
   def bad (n : Nat) : Nat := by { exact n }\n"

#guard match checkV2Files (fun k => if k == "BadTacticDef" then some v2TacticInDefSrc else none) "BadTacticDef" 64 with
  | .error (.elabErr (.tacticInTransparentDef _ _ _)) => true
  | _ => false

private def v2TacticInDefMod : V2Module :=
  { name := mkMod "BadTacticDef"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "bad"
         params := [{ mode := .explicit, name := mkName "n", ty := .leaf .nat }]
         retTy := .leaf .nat
         body := some (.byTactics [.exact (.var (mkName "n"))]) }] }

private def v1FakeTacticDefMod : SModule :=
  { name := mkMod "BadTacticDef"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "bad"
         ty := .pi (mkName "n") .nat .nat
         body := some (.lam (mkName "n") .nat (.var (mkName "n"))) }] }

example :
    checkV2ModMatches 64 [] v2TacticInDefMod v1FakeTacticDefMod =
      .error (.tacticInTransparentDef (mkMod "BadTacticDef") (mkName "bad") ⟨2, 1⟩) := rfl

-- 8. Negative test: named hole `?h` rejected by BOTH elaborator AND validator
private def v2HoleSrc : String :=
  "module BadHole\n\
   def h (n : Nat) : Nat := ?todo\n"

#guard match checkV2Files (fun k => if k == "BadHole" then some v2HoleSrc else none) "BadHole" 64 with
  | .error (.elabErr (.unsolvedHole _ _ _ h)) => h == "todo".toList
  | _ => false

private def v2HoleMod : V2Module :=
  { name := mkMod "BadHole"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "h"
         params := [{ mode := .explicit, name := mkName "n", ty := .leaf .nat }]
         retTy := .leaf .nat
         body := some (.hole (some (mkName "todo"))) }] }

private def v1HoleBypassMod : SModule :=
  { name := mkMod "BadHole"
    imports := []
    decls :=
      [{ span := ⟨2, 1⟩
         kind := .defDecl
         name := mkName "h"
         ty := .pi (mkName "n") .nat .nat
         body := some (.lam (mkName "n") .nat .zero) }] }

example :
    checkV2ModMatches 64 [] v2HoleMod v1HoleBypassMod =
      .error (.namedHole (mkMod "BadHole") (mkName "h") ⟨2, 1⟩) := rfl

/-! ## `M5.2` Tests: Implicits, `@f`, `El`/Code/`lift^k`, Dual `let`, Optional Motives & Scoped Metas -/

private def v2M52LibSrc : String :=
  "module V2M52Lib\n\
   def polyId {A : U 0} (x : A) : A := x\n\
   def refl {A : U 0} {x : A} : x = x := <i> x\n\
   def sym {A : U 0} {x y : A} (p : x = y) : y = x :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> p @ j | i = 1 -> x]] x\n\
   def trans {A : U 0} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n\
   def ap {A B : U 0} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n\
     <i> f (p @ i)\n"

private def v2M52ClientSrc : String :=
  "module V2M52Client\n\
   import V2M52Lib\n\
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

private def v2M52Files : ModulePath → Option String := fun m =>
  if m == "V2M52Lib" then some v2M52LibSrc
  else if m == "V2M52Client" then some v2M52ClientSrc
  else none

-- 9. Multi-module M5.2 suite passes certifying `checkV2Files` with 0 assumptions
#guard match checkV2Files v2M52Files "V2M52Client" 256 with
  | .ok rep =>
      rep.v1Report.modules.length == 2 &&
      rep.v1Report.decls.length == 19 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 10. Multi-module `--emit-v1` (`prettySModule`) round-trips cleanly through strict `V1` `checkFiles`
#guard match checkV2Files v2M52Files "V2M52Client" 256 with
  | .ok rep =>
      match rep.v1Report.modules with
      | [mLib, mCli] =>
          let sLib := prettySModule mLib
          let sCli := prettySModule mCli
          let v1Map : ModulePath → Option String := fun k =>
            if k == "V2M52Lib" then some sLib
            else if k == "V2M52Client" then some sCli
            else none
          match checkFiles v1Map "V2M52Client" 256 with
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

#guard match checkV2Files (fun k => if k == "BadTermScope" then some badTermScopeSrc else none) "BadTermScope" 64 with
  | .error (.elabErr (.metaScopeEscape _ _ _ _)) => true
  | _ => false

-- 12. Negative test (`M5.2`): dimension binder scope escape rejected (`META_SCOPE_ESCAPE`)
private def badDimScopeSrc : String :=
  "module BadDimScope\n\
   def reflS {x : S1} : Path S1 x x := <i> x\n\
   def bad : Path S1 base base :=\n\
     let m : S1 := _ in <i> (reflS : Path S1 m (loop i)) @ i\n"

#guard match checkV2Files (fun k => if k == "BadDimScope" then some badDimScopeSrc else none) "BadDimScope" 64 with
  | .error (.elabErr (.metaScopeEscape _ _ _ _)) => true
  | _ => false

-- 13. Negative test (`M5.2`): cubical face-strength escape frozen via `entailsDec` (`META_FACE_ESCAPE`)
private def badFaceEscapeSrc : String :=
  "module BadFaceEscape\n\
   def reflN {x : Nat} : Path Nat x x := <i> x\n\
   def bad : Path Nat zero zero :=\n\
     let m : Nat := _ in\n\
     <i> hcom Nat 0 1 [i = 0 -> _. (reflN : Path Nat m zero) @ i] zero\n"

#guard match checkV2Files (fun k => if k == "BadFaceEscape" then some badFaceEscapeSrc else none) "BadFaceEscape" 64 with
  | .error (.elabErr (.metaFaceEscape _ _ _ _)) => true
  | _ => false

-- 14. Negative test (`M5.2`): ambiguous/unconstrained implicit rejected cleanly (`UNSOLVED_META`)
private def badUnsolvedMetaSrc : String :=
  "module BadUnsolvedMeta\n\
   def ignore {A : U 0} (n : Nat) : Nat := n\n\
   def bad : Nat := ignore zero\n"

#guard match checkV2Files (fun k => if k == "BadUnsolvedMeta" then some badUnsolvedMetaSrc else none) "BadUnsolvedMeta" 64 with
  | .error (.elabErr (.unsolvedMeta _ _ _ _)) => true
  | _ => false

/-! ## `M5.3` Tests: Surface `match`, Structural Recursion (`def` & `theorem`), `V2` Extraction & Negatives -/

private def v2M53Src : String :=
  "module V2M53\n\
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

private def v2M53Files : ModulePath → Option String := fun k =>
  if k == "V2M53" then some v2M53Src else none

-- 15. Surface `match` on all 6 types + structural recursion in `def` and `theorem` + `--emit-v1` round-trip
#guard match checkV2Files v2M53Files "V2M53" 256 with
  | .ok rep =>
      rep.v1Report.decls.length == 17 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "V2M53" then some emitted else none) "V2M53" 256 with
          | .ok r1 => r1.decls.length == 17 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 16. Certified `extractV2FromFiles` on `V2M53.certAdd` and `V2M53.appendNat` (`assumptions = []`, `noPreconds = true`)
#guard match extractV2FromFiles v2M53Files "V2M53" "V2M53.certAdd" 256 false false false with
  | .ok out => out.assumptions.isEmpty && !out.hasErasedInputPreconds
  | .error _ => false

#guard match extractV2FromFiles v2M53Files "V2M53" "V2M53.appendNat" 256 false false false with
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

#guard match checkV2Files (fun k => if k == "BadNonDec" then some badNonDecSrc else none) "BadNonDec" 64 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadVaryPre" then some badVaryPreSrc else none) "BadVaryPre" 64 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "OkVaryAcc" then some okVaryAccSrc else none) "OkVaryAcc" 64 with
  | .ok _ => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadUnguarded" then some badUnguardedSrc else none) "BadUnguarded" 64 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadMatch" then some badMatchSrc else none) "BadMatch" 64 with
  | .error (.elabErr (.badMatch _ _ _)) => true
  | _ => false

/-! ## `M5.4` Tests: Batch Cubical Tactics (`by { ... }`), HoTT `rewrite` & `--goals` -/

private def v2M54Src : String :=
  "module V2M54\n\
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

private def v2M54Files : ModulePath → Option String := fun k =>
  if k == "V2M54" then some v2M54Src else none

-- 18. All 12 tactics + HoTT `rewrite` / `rewrite <-` verify AND `--emit-v1` round-trips through `V1` `checkFiles`!
#guard match checkV2Files v2M54Files "V2M54" 256 with
  | .ok rep =>
      rep.v1Report.decls.length == 18 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "V2M54" then some emitted else none) "V2M54" 256 with
          | .ok r1 => r1.decls.length == 18 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 19. Negative test (`M5.4`): HoTT-unsafe UIP/K self-loop `rewrite` rejected cleanly (`REWRITE_MOTIVE_ILL_TYPED`)
private def badUipRewriteSrc : String :=
  "module BadUipRewrite\n\
   theorem uip_bad (p : Path S1 base base) : p = (<i> base) := by { rewrite p; rfl }\n"

#guard match checkV2Files (fun k => if k == "BadUipRewrite" then some badUipRewriteSrc else none) "BadUipRewrite" 64 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

-- 20. Goal inspection (`inspectV2FileGoals` for `--goals`): collects open `?h` and tactic subgoals with context
private def goalsInspectSrc : String :=
  "module GoalsDemo\n\
   theorem wip1 (n : Nat) : n = n := ?needRefl\n\
   theorem wip2 (n : Nat) : n = n := by { induction n; rfl }\n"

#guard match inspectV2FileGoals (fun k => if k == "GoalsDemo" then some goalsInspectSrc else none) "GoalsDemo" 64 with
  | .ok gs =>
      gs.length == 2 &&
      match gs with
      | [g1, g2] => g1.holeName == some "needRefl".toList && g2.holeName == none && g2.locals.length == 3
      | _ => false
  | .error _ => false

-- 21. `M5.5` regression: unbounded AST depth `zonk` (> 16 nested nodes), nested `match` preserving
--     outer structural recursion, and `insertImplicits` preserving folded type aliases
private def v2M55RegSrc : String :=
  "module V2M55Reg\n\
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

#guard match checkV2Files (fun k => if k == "V2M55Reg" then some v2M55RegSrc else none) "V2M55Reg" 128 with
  | .ok rep => rep.v1Report.decls.length == 4 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 22. Negative test (`M5.5` Category 5): ambiguous `nil = nil` without carrier type rejected cleanly
private def badAmbigNilSrc : String :=
  "module BadAmbigNil\n\
   theorem bad : nil = nil := rfl\n"

#guard match checkV2Files (fun k => if k == "BadAmbigNil" then some badAmbigNilSrc else none) "BadAmbigNil" 64 with
  | .error (.elabErr _) => true
  | _ => false

-- ============================================================================
-- Adversarial Trust-Boundary Tests (`F-1` & `F-2` Red-Team Regression Suite)
-- ============================================================================
-- Every tampering test below verifies TWO properties:
--   (a) the tampered `V1` module passes the trusted kernel (`checkSModules = .ok _`), so the
--       kernel alone would accept it; AND
--   (b) `checkV2ValidatedModules` rejects the `(v2, v1)` pair with the expected `V2ValErr`.

private def mustParseV2 (src : String) : V2Module :=
  match parseV2Chars src.toList with
  | .ok m => m
  | .error _ => { name := [], imports := [], decls := [] }

private def mustParseV1 (src : String) : SModule :=
  match parseChars src.toList with
  | .ok m => m
  | .error _ => { name := [], imports := [], decls := [] }

private def v1ChecksOk (m : SModule) : Bool :=
  match checkSModules [m] 64 with
  | .ok _ => true
  | .error _ => false

-- 23a. `F-2a` (`eqPath` dependent-carrier bypass): `V2` `true = false` cannot be matched by
--      a `V1` `PathP (i. El (uaBool @ i)) true false` whose carrier mentions `i`.
private def advEqPathV2 : V2Module := mustParseV2
  "module AdvEqPath\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus (p : PathP (i. El (uaBool @ i)) true false) : true = false := p\n"

private def advEqPathV1 : SModule := mustParseV1
  "module AdvEqPath\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus : Pi (p : PathP (i. El (uaBool @ i)) true false) -> PathP (i. El (uaBool @ i)) true false :=\n\
     fun (p : PathP (i. El (uaBool @ i)) true false) => p\n"

#guard v1ChecksOk advEqPathV1
#guard match checkV2ValidatedModules 64 [advEqPathV2] [advEqPathV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 23b. `F-2a` (`path` dim-capture bypass): explicit `Path Bool true false` cannot be matched by
--      `PathP (i. El (uaBool @ i)) true false` where `i` is free in the carrier.
private def advPathCapV2 : V2Module := mustParseV2
  "module AdvPathCap\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus (p : PathP (i. El (uaBool @ i)) true false) : Path (El (uaBool @ i)) true false := p\n"

private def advPathCapV1 : SModule := mustParseV1
  "module AdvPathCap\n\
   axiom uaBool : PathP (i. U 0) (cBool 0) (cBool 0)\n\
   theorem bogus : Pi (p : PathP (i. El (uaBool @ i)) true false) -> PathP (i. El (uaBool @ i)) true false :=\n\
     fun (p : PathP (i. El (uaBool @ i)) true false) => p\n"

#guard v1ChecksOk advPathCapV1
#guard match checkV2ValidatedModules 64 [advPathCapV2] [advPathCapV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 24. `F-2b.1` (`prod` binder-capture bypass): `Nat * (x = zero)` under `(x : Nat)` cannot be
--     matched by `Sigma (x : Nat) * PathP (_. Nat) x zero` capturing the outer `x`.
private def advProdCapV2 : V2Module := mustParseV2
  "module AdvProdCap\n\
   theorem bogus (x : Nat) : Nat * (x = zero) := (zero, rfl)\n"

private def advProdCapV1 : SModule := mustParseV1
  "module AdvProdCap\n\
   theorem bogus : Pi (x : Nat) -> Sigma (x : Nat) * PathP (_. Nat) x zero :=\n\
     fun (x : Nat) => (zero, <i> zero)\n"

#guard v1ChecksOk advProdCapV1
#guard match checkV2ValidatedModules 64 [advProdCapV2] [advProdCapV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 25. `F-2b.2` (`arrow` binder-capture bypass): `(Nat -> x = zero) -> succ zero = zero` under
--     `(x : Nat)` cannot be matched by `Pi (f : Pi (x : Nat) -> PathP (_. Nat) x zero) -> ...`.
private def advArrowCapV2 : V2Module := mustParseV2
  "module AdvArrowCap\n\
   theorem bogus (x : Nat) : (Nat -> x = zero) -> succ zero = zero := fun f => f (succ zero)\n"

private def advArrowCapV1 : SModule := mustParseV1
  "module AdvArrowCap\n\
   theorem bogus : Pi (x : Nat) -> Pi (f : Pi (x : Nat) -> PathP (_. Nat) x zero) -> PathP (_. Nat) (succ zero) zero :=\n\
     fun (x : Nat) => fun (f : Pi (x : Nat) -> PathP (_. Nat) x zero) => f (succ zero)\n"

#guard v1ChecksOk advArrowCapV1
#guard match checkV2ValidatedModules 64 [advArrowCapV2] [advArrowCapV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 26a. `F-2c.1` (`recSelfCall` argument-dropping bypass): `addAcc k (succ m)` cannot be
--      matched by bare `ih` dropping the updated accumulator argument `(succ m)`.
private def advRecDropV2 : V2Module := mustParseV2
  "module AdvRecDrop\n\
   def addAcc (n m : Nat) : Nat :=\n\
     match n with\n\
     | zero => m\n\
     | succ k => addAcc k (succ m)\n\
     end\n"

private def advRecDropV1 : SModule := mustParseV1
  "module AdvRecDrop\n\
   def addAcc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => natRec (_. Nat) m (k ih. ih) n\n"

#guard v1ChecksOk advRecDropV1
#guard match checkV2ValidatedModules 64 [advRecDropV2] [advRecDropV1] with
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

#guard match checkV2Files (fun k => if k == "OkRecAcc" then some okRecAccSrc else none) "OkRecAcc" 64 with
  | .ok rep => rep.v1Report.decls.length == 1 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 27. `F-2c.2` (shadowed `recCtx` bypass): shadowing the pattern variable `k` invalidates
--     `recCtx` so `badShadow k` under `fun (k : Nat) => ...` cannot be matched by `ih`.
private def advRecShadowV2 : V2Module := mustParseV2
  "module AdvRecShadow\n\
   def badShadow (n : Nat) : Nat :=\n\
     match n with\n\
     | zero => zero\n\
     | succ k => (fun (k : Nat) => badShadow k) zero\n\
     end\n"

private def advRecShadowV1 : SModule := mustParseV1
  "module AdvRecShadow\n\
   def badShadow : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (_. Nat) zero (k ih. (fun (k : Nat) => ih) zero) n\n"

#guard v1ChecksOk advRecShadowV1
#guard match checkV2ValidatedModules 64 [advRecShadowV2] [advRecShadowV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 28. Shadowed `letEnv` bypass: inner `fun (y : Nat) => y` shadows `let y := zero`, so the
--     validator rejects replacing the inner `y` with `zero`.
private def advLetShadowV2 : V2Module := mustParseV2
  "module AdvLetShadow\n\
   def badLetShadow : Nat -> Nat := let y := zero in fun (y : Nat) => y\n"

private def advLetShadowV1 : SModule := mustParseV1
  "module AdvLetShadow\n\
   def badLetShadow : Pi (_ : Nat) -> Nat := fun (y : Nat) => zero\n"

#guard v1ChecksOk advLetShadowV1
#guard match checkV2ValidatedModules 64 [advLetShadowV2] [advLetShadowV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 29a. Dead unused `let` drop bypass: zeta-reduction cannot silently discard an unused `let`.
private def advDeadLetV2 : V2Module := mustParseV2
  "module AdvDeadLet\n\
   def badDeadLet : Nat := let x := zero in succ zero\n"

private def advDeadLetV1 : SModule := mustParseV1
  "module AdvDeadLet\n\
   def badDeadLet : Nat := succ zero\n"

#guard v1ChecksOk advDeadLetV1
#guard match checkV2ValidatedModules 64 [advDeadLetV2] [advDeadLetV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 29b. Bogus-type annotated `letZeta` bypass: `let x : Bool := zero in x` cannot be zeta-reduced
--      to unannotated `zero` bypassing the `: Bool` annotation.
private def advBogusTyLetV2 : V2Module := mustParseV2
  "module AdvBogusTyLet\n\
   def badTyLet : Nat := let x : Bool := zero in x\n"

private def advBogusTyLetV1 : SModule := mustParseV1
  "module AdvBogusTyLet\n\
   def badTyLet : Nat := zero\n"

#guard v1ChecksOk advBogusTyLetV1
#guard match checkV2ValidatedModules 64 [advBogusTyLetV2] [advBogusTyLetV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 29c. Positive control: honest `Elab.lean` compiles unused `let` (via `letBetaAnn`) and
--      annotated zeta-`let` (via `.ann`) cleanly through `Validate.lean`.
private def okLetFormsSrc : String :=
  "module OkLetForms\n\
   def okDeadLet : Nat := let x : Nat := zero in succ zero\n\
   def okTyLet : Nat := let x : Nat := zero in x\n"

#guard match checkV2Files (fun k => if k == "OkLetForms" then some okLetFormsSrc else none) "OkLetForms" 64 with
  | .ok rep => rep.v1Report.decls.length == 2 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 30. `F-1` (`V2ModuleGraphValid` negative tests): vacuous empty `v2Modules = []` cannot satisfy
--     `V2ModuleGraphValid`, and `loadV2ModuleGraph` rejects missing root modules.
example (files : ModName → Option (List Char)) (root : ModName) :
    ¬ V2ModuleGraphValid files root [] := by
  intro ⟨_, _, hm, _⟩
  exact List.not_mem_nil hm

#guard match loadV2ModuleGraph 16 (fun _ => none) (mkMod "MissingMod") with
  | .error (.missingModule _) => true
  | _ => false

-- ============================================================================
-- `M6.2` Tests: `Susp A` Front End (`V1` + `V2`), Tactics & Adversarial Red-Team
-- ============================================================================

private def v2M62Src : String :=
  "module V2M62\n\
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

private def v2M62Files : ModulePath → Option String := fun k =>
  if k == "V2M62" then some v2M62Src else none

-- 31. `M6.2` positive test: `Susp`, `cSusp`, `north`, `south`, `merid`, `suspRec`, `coeSusp`,
--     `match` on `Susp`, `cases` tactic on `Susp`, AND `--emit-v1` → `V1` `checkFiles` round-trip!
#guard match checkV2Files v2M62Files "V2M62" 128 with
  | .ok rep =>
      rep.v1Report.decls.length == 7 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "V2M62" then some emitted else none) "V2M62" 128 with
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

#guard match checkV2Files (fun k => if k == "BadSuspMatch" then some badSuspMatchSrc else none) "BadSuspMatch" 64 with
  | .error (.elabErr (.badMatch _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadNorthTy" then some badNorthTySrc else none) "BadNorthTy" 64 with
  | .error (.elabErr (.expectedSusp _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadSuspBdry" then some badSuspBdrySrc else none) "BadSuspBdry" 64 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 33a. Adversarial `M6.2`: tampered statement `Susp Bool` → `Susp Nat` rejected by `Validate`
private def advSuspStmtV2 : V2Module := mustParseV2
  "module AdvSuspStmt\n\
   theorem bogus : Susp Bool := north\n"

private def advSuspStmtV1 : SModule := mustParseV1
  "module AdvSuspStmt\n\
   theorem bogus : Susp Nat := north\n"

#guard v1ChecksOk advSuspStmtV1
#guard match checkV2ValidatedModules 64 [advSuspStmtV2] [advSuspStmtV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 33b. Adversarial `M6.2`: tampered `north` → `south` in transparent `def` rejected by `Validate`
private def advSuspPoleV2 : V2Module := mustParseV2
  "module AdvSuspPole\n\
   def pole : Susp Bool := north\n"

private def advSuspPoleV1 : SModule := mustParseV1
  "module AdvSuspPole\n\
   def pole : Susp Bool := south\n"

#guard v1ChecksOk advSuspPoleV1
#guard match checkV2ValidatedModules 64 [advSuspPoleV2] [advSuspPoleV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33c. Adversarial `M6.2`: tampered `merid true 0` → `merid true 1` rejected by `Validate`
private def advSuspMeridV2 : V2Module := mustParseV2
  "module AdvSuspMerid\n\
   def pt : Susp Bool := merid true 0\n"

private def advSuspMeridV1 : SModule := mustParseV1
  "module AdvSuspMerid\n\
   def pt : Susp Bool := merid true 1\n"

#guard v1ChecksOk advSuspMeridV1
#guard match checkV2ValidatedModules 64 [advSuspMeridV2] [advSuspMeridV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33d. Adversarial `M6.2`: zeta-shadowing bypass through `match ... | merid a i => ...` binder `a`
--      rejected by `Validate` (`ctx.bindVar a` MUST shadow outer `let a := true`)
private def advMatchSuspShadowV2 : V2Module := mustParseV2
  "module AdvMatchSuspShadow\n\
   def f (x : Susp Bool) : Susp Bool :=\n\
     let a := true in\n\
     match x with\n\
     | north => north\n\
     | south => south\n\
     | merid a i => merid a i\n\
     end\n"

private def advMatchSuspShadowV1 : SModule := mustParseV1
  "module AdvMatchSuspShadow\n\
   def f : Pi (x : Susp Bool) -> Susp Bool :=\n\
     fun (x : Susp Bool) => suspRec (_. Susp Bool) north south (a i. merid true i) x\n"

#guard v1ChecksOk advMatchSuspShadowV1
#guard match checkV2ValidatedModules 64 [advMatchSuspShadowV2] [advMatchSuspShadowV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33e. Adversarial `M6.2`: zeta-shadowing bypass through explicit `suspRec` binder `a` rejected
private def advSuspRecShadowV2 : V2Module := mustParseV2
  "module AdvSuspRecShadow\n\
   def f (x : Susp Bool) : Susp Bool :=\n\
     let a := true in\n\
     suspRec _ north south (a i. merid a i) x\n"

private def advSuspRecShadowV1 : SModule := mustParseV1
  "module AdvSuspRecShadow\n\
   def f : Pi (x : Susp Bool) -> Susp Bool :=\n\
     fun (x : Susp Bool) => suspRec (_. Susp Bool) north south (a i. merid true i) x\n"

#guard v1ChecksOk advSuspRecShadowV1
#guard match checkV2ValidatedModules 64 [advSuspRecShadowV2] [advSuspRecShadowV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 33f. Adversarial `M6.2`: tampered `coeSusp` body (`north` → `south`) rejected by `Validate`
private def advCoeSuspV2 : V2Module := mustParseV2
  "module AdvCoeSusp\n\
   def c : Susp Bool := coeSusp (i. Bool) 0 1 north\n"

private def advCoeSuspV1 : SModule := mustParseV1
  "module AdvCoeSusp\n\
   def c : Susp Bool := coeSusp (i. Bool) 0 1 south\n"

#guard v1ChecksOk advCoeSuspV1
#guard match checkV2ValidatedModules 64 [advCoeSuspV2] [advCoeSuspV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- ============================================================================
-- `M6.4` Tests: `Trunc A` Front End (`V1` + `V2`), Tactics & Adversarial Red-Team
-- ============================================================================

private def v2M64Src : String :=
  "module V2M64\n\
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

private def v2M64Files : ModulePath → Option String := fun k =>
  if k == "V2M64" then some v2M64Src else none

-- 34. `M6.4` positive test: `Trunc`, `cTrunc`, `inTrunc`, `squash`, `truncRec`, `coeTrunc`,
--     `match` on `Trunc`, `cases` tactic on `Trunc`, AND `--emit-v1` → `V1` `checkFiles` round-trip!
#guard match checkV2Files v2M64Files "V2M64" 128 with
  | .ok rep =>
      rep.v1Report.decls.length == 7 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "V2M64" then some emitted else none) "V2M64" 128 with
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

#guard match checkV2Files (fun k => if k == "BadTruncMatch" then some badTruncMatchSrc else none) "BadTruncMatch" 64 with
  | .error (.elabErr (.badMatch _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadInTruncTy" then some badInTruncTySrc else none) "BadInTruncTy" 64 with
  | .error (.elabErr (.expectedTrunc _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadSquashTy" then some badSquashTySrc else none) "BadSquashTy" 64 with
  | .error (.elabErr (.expectedTrunc _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadTruncSq" then some badTruncSqSrc else none) "BadTruncSq" 64 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .leftBoundaryMismatch))) => true
  | _ => false

-- 36a. Adversarial `M6.4`: tampered statement `Trunc Bool` → `Trunc Nat` rejected by `Validate`
private def advTruncStmtV2 : V2Module := mustParseV2
  "module AdvTruncStmt\n\
   theorem bogus : Trunc Bool := inTrunc true\n"

private def advTruncStmtV1 : SModule := mustParseV1
  "module AdvTruncStmt\n\
   theorem bogus : Trunc Nat := inTrunc zero\n"

#guard v1ChecksOk advTruncStmtV1
#guard match checkV2ValidatedModules 64 [advTruncStmtV2] [advTruncStmtV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 36b. Adversarial `M6.4`: tampered `inTrunc true` → `inTrunc false` rejected by `Validate`
private def advTruncInV2 : V2Module := mustParseV2
  "module AdvTruncIn\n\
   def pt : Trunc Bool := inTrunc true\n"

private def advTruncInV1 : SModule := mustParseV1
  "module AdvTruncIn\n\
   def pt : Trunc Bool := inTrunc false\n"

#guard v1ChecksOk advTruncInV1
#guard match checkV2ValidatedModules 64 [advTruncInV2] [advTruncInV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36c. Adversarial `M6.4`: tampered `squash ... 0` → `squash ... 1` rejected by `Validate`
private def advTruncSquashV2 : V2Module := mustParseV2
  "module AdvTruncSquash\n\
   def pt : Trunc Bool := squash (inTrunc true) (inTrunc false) 0\n"

private def advTruncSquashV1 : SModule := mustParseV1
  "module AdvTruncSquash\n\
   def pt : Trunc Bool := squash (inTrunc true) (inTrunc false) 1\n"

#guard v1ChecksOk advTruncSquashV1
#guard match checkV2ValidatedModules 64 [advTruncSquashV2] [advTruncSquashV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36d. Adversarial `M6.4`: zeta-shadowing bypass through `match ... | inTrunc a => ...` binder `a`
--      rejected by `Validate` (`ctx.bindVar a` MUST shadow outer `let a := true`)
private def advMatchTruncShadowV2 : V2Module := mustParseV2
  "module AdvMatchTruncShadow\n\
   def f (x : Trunc Bool) : Trunc Bool :=\n\
     let a := true in\n\
     match x with\n\
     | inTrunc a => inTrunc a\n\
     | squash => fun _ _ u v => <i> squash u v i\n\
     end\n"

private def advMatchTruncShadowV1 : SModule := mustParseV1
  "module AdvMatchTruncShadow\n\
   def f : Pi (x : Trunc Bool) -> Trunc Bool :=\n\
     fun (x : Trunc Bool) =>\n\
       truncRec (_. Trunc Bool) (a. inTrunc true)\n\
         (fun (x0 : Trunc Bool) => fun (y0 : Trunc Bool) =>\n\
           fun (u : Trunc Bool) => fun (v : Trunc Bool) => <i> squash u v i) x\n"

#guard v1ChecksOk advMatchTruncShadowV1
#guard match checkV2ValidatedModules 64 [advMatchTruncShadowV2] [advMatchTruncShadowV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36e. Adversarial `M6.4`: zeta-shadowing bypass through explicit `truncRec` binder `a` rejected
private def advTruncRecShadowV2 : V2Module := mustParseV2
  "module AdvTruncRecShadow\n\
   def f (x : Trunc Bool) : Trunc Bool :=\n\
     let a := true in\n\
     truncRec _ (a. inTrunc a) (fun _ _ u v => <i> squash u v i) x\n"

private def advTruncRecShadowV1 : SModule := mustParseV1
  "module AdvTruncRecShadow\n\
   def f : Pi (x : Trunc Bool) -> Trunc Bool :=\n\
     fun (x : Trunc Bool) =>\n\
       truncRec (_. Trunc Bool) (a. inTrunc true)\n\
         (fun (x0 : Trunc Bool) => fun (y0 : Trunc Bool) =>\n\
           fun (u : Trunc Bool) => fun (v : Trunc Bool) => <i> squash u v i) x\n"

#guard v1ChecksOk advTruncRecShadowV1
#guard match checkV2ValidatedModules 64 [advTruncRecShadowV2] [advTruncRecShadowV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 36f. Adversarial `M6.4`: tampered `coeTrunc` body (`inTrunc true` → `inTrunc false`) rejected
private def advCoeTruncV2 : V2Module := mustParseV2
  "module AdvCoeTrunc\n\
   def c : Trunc Bool := coeTrunc (i. Bool) 0 1 (inTrunc true)\n"

private def advCoeTruncV1 : SModule := mustParseV1
  "module AdvCoeTrunc\n\
   def c : Trunc Bool := coeTrunc (i. Bool) 0 1 (inTrunc false)\n"

#guard v1ChecksOk advCoeTruncV1
#guard match checkV2ValidatedModules 64 [advCoeTruncV2] [advCoeTruncV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- ============================================================================
-- `M6.8` Tests: `F5b` Universe Polymorphism (`V2` Level Inference + 7 Adversarial `Validate` Regressions)
-- ============================================================================

private def v2M68Src : String :=
  "module V2M68\n\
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

private def v2M68Files : ModulePath → Option String := fun k =>
  if k == "V2M68" then some v2M68Src else none

-- 37. `M6.8` positive test: polymorphic decls, automatic level-meta inference (base types,
--     level params, `U 0` → `.{1}`, heterogeneous `Lift.{u, v}`), tactics, AND `--emit-v1` → `V1` round-trip!
#guard match checkV2Files v2M68Files "V2M68" 128 with
  | .ok rep =>
      rep.v1Report.decls.length == 13 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "V2M68" then some emitted else none) "V2M68" 128 with
          | .ok r1 => r1.decls.length == 13 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 38. `M6.8` negative `V2` elaboration diagnostics (`UNSOLVED_LEVEL_META`, `UNKNOWN_LEVEL_VAR`,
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

#guard match checkV2Files (fun k => if k == "BadUnsolvedLvl" then some badUnsolvedLvlSrc else none) "BadUnsolvedLvl" 64 with
  | .error (.elabErr (.unsolvedLvlMeta _ _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadUnknownLvl" then some badUnknownLvlSrc else none) "BadUnknownLvl" 64 with
  | .error (.elabErr (.unknownLevelVar _ _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadDupLvl" then some badDupLvlSrc else none) "BadDupLvl" 64 with
  | .error (.elabErr (.duplicateLevelParam _ _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "BadArityLvl" then some badArityLvlSrc else none) "BadArityLvl" 64 with
  | .error (.elabErr (.levelArityMismatch _ _ _ _ 1 2)) => true
  | _ => false

-- 39a. Adversarial `M6.8` #1: forged declaration level arity (dropped `.{u}`) rejected by `Validate`
private def advDropLvlV2 : V2Module := mustParseV2
  "module AdvDropLvl\n\
   theorem bogus.{u} : Nat := zero\n"

private def advDropLvlV1 : SModule := mustParseV1
  "module AdvDropLvl\n\
   theorem bogus : Nat := zero\n"

#guard v1ChecksOk advDropLvlV1
#guard match checkV2ValidatedModules 64 [advDropLvlV2] [advDropLvlV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 39b. Adversarial `M6.8` #2: swapped/permuted level parameter order (`.{u, v}` vs `.{v, u}`) rejected
private def advSwapLvlV2 : V2Module := mustParseV2
  "module AdvSwapLvl\n\
   theorem bogus.{u, v} (A : U u) (B : U v) : Nat := zero\n"

private def advSwapLvlV1 : SModule := mustParseV1
  "module AdvSwapLvl\n\
   theorem bogus.{v, u} : Pi (A : U u) -> Pi (B : U v) -> Nat := fun (A : U u) => fun (B : U v) => zero\n"

#guard v1ChecksOk advSwapLvlV1
#guard match checkV2ValidatedModules 64 [advSwapLvlV2] [advSwapLvlV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 39c. Adversarial `M6.8` #3: forged explicit `.{...}` instantiation (`g.{1}` → `g.{0}`) rejected
private def advForgeExplicitLvlV2 : V2Module := mustParseV2
  "module AdvForgeExplicitLvl\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g.{1}\n"

private def advForgeExplicitLvlV1 : SModule := mustParseV1
  "module AdvForgeExplicitLvl\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g.{0}\n"

#guard v1ChecksOk advForgeExplicitLvlV1
#guard match checkV2ValidatedModules 64 [advForgeExplicitLvlV2] [advForgeExplicitLvlV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 39d. Adversarial `M6.8` #4: forged level arity on bare/inferred global ref (`g` → `g.{0, 1}`) rejected
private def advForgeArityV2 : V2Module := mustParseV2
  "module AdvForgeArity\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g\n"

private def advForgeArityV1 : SModule := mustParseV1
  "module AdvForgeArity\n\
   def g.{u} : Nat := zero\n\
   def f : Nat := g.{0, 1}\n"

#guard match checkV2ModsMatches 64 [] [advForgeArityV2] [advForgeArityV1] with
  | .error (.bodyMismatch _ _ _) => true
  | _ => false

-- 39e. Adversarial `M6.8` #5: forged universe level in type signature (`U u` → `U 0`) rejected
private def advForgeSigLvlV2 : V2Module := mustParseV2
  "module AdvForgeSigLvl\n\
   theorem bogus.{u} (A : U u) : U u := A\n"

private def advForgeSigLvlV1 : SModule := mustParseV1
  "module AdvForgeSigLvl\n\
   theorem bogus.{u} : Pi (A : U 0) -> U 0 := fun (A : U 0) => A\n"

#guard v1ChecksOk advForgeSigLvlV1
#guard match checkV2ValidatedModules 64 [advForgeSigLvlV2] [advForgeSigLvlV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 39f. Adversarial `M6.8` #6: forged level instantiation attached to shadowed local var rejected
private def advLocalLvlV2 : V2Module := mustParseV2
  "module AdvLocalLvl\n\
   def g.{u} : Nat := zero\n\
   def f (g : Nat) : Nat := g\n"

private def advLocalLvlV1 : SModule := mustParseV1
  "module AdvLocalLvl\n\
   def g.{u} : Nat := zero\n\
   def f : Pi (g : Nat) -> Nat := fun (g : Nat) => g.{0}\n"

#guard match checkV2ModsMatches 64 [] [advLocalLvlV2] [advLocalLvlV1] with
  | .error (.bodyMismatch _ _ _) => true
  | _ => false

-- 39g. Adversarial `M6.8` #7: forged level arg on recursive self-call (`recFn.{0} k` inside `recFn.{u}`) rejected
private def advRecLvlV2 : V2Module := mustParseV2
  "module AdvRecLvl\n\
   def recFn.{u} (n : Nat) : Nat :=\n\
     match n with\n\
     | zero => zero\n\
     | succ k => recFn.{0} k\n\
     end\n"

private def advRecLvlV1 : SModule := mustParseV1
  "module AdvRecLvl\n\
   def recFn.{u} : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (_. Nat) zero (k ih. ih) n\n"

#guard v1ChecksOk advRecLvlV1
#guard match checkV2ValidatedModules 64 [advRecLvlV2] [advRecLvlV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

/-! ## Section 40: `M6.13` Swan's `Id` (`F5c`) `V1`/`V2` Surface Syntax, Tactics & 6 Adversarial Regressions -/

-- 40a. Strict `V1` module exercising `Id`, `cId`, `idIn`, `idRec`, `coeId` directly
private def v1IdSrc : String :=
  "module Examples.V1Id\n\
   def idCode : U 0 := cId (cNat 0) zero zero\n\
   def reflZero : Id Nat zero zero := idIn [0 = 0] (<i> zero)\n\
   def botRefl : Id Nat zero zero := idIn [0 = 1] (<i> zero)\n\
   def jZero : Nat := idRec (y p. Nat) Nat zero (succ zero) reflZero\n\
   def coeZero : Id Nat zero zero := coeId (i. Nat, zero, zero) 0 1 reflZero\n\
   theorem jZeroBeta : Id Nat jZero (succ zero) := idIn [0 = 0] (<i> succ zero)\n"

#guard match checkFiles (fun m => if m == "Examples.V1Id" then some v1IdSrc else none) "Examples.V1Id" 128 with
  | .ok rep => rep.decls.length == 6 && rep.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 40b. `V2` module exercising polymorphic `reflId.{u}`, `J.{u, v}`, strict `J` β by `rfl` on
-- non-regular motives (`S1`, `Susp Bool`, `Trunc Bool`, `U 0`), `_` inferred args in `idRec`,
-- automatic Tarski reification `Id ↦ cId`, `coeId`, and `rfl`/`sym`/`trans`/`ap` tactics on `Id`!
private def v2IdCleanSrc : String :=
  "module Examples.V2Id\n\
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

private def v2IdFiles : ModulePath → Option String := fun m =>
  if m == "Examples.V2Id" then some v2IdCleanSrc else none

#guard match checkV2Files v2IdFiles "Examples.V2Id" 256 with
  | .ok rep =>
      rep.v1Report.decls.length == 12 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 40c. `--emit-v1` (`prettySModule`) round-trip of `v2IdCleanSrc` through directly verified `V1` `checkFiles`
#guard match checkV2Files v2IdFiles "Examples.V2Id" 256 with
  | .ok rep =>
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "Examples.V2Id" then some emitted else none) "Examples.V2Id" 256 with
          | .ok r1 => r1.decls.length == 12 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- 40d. Adversarial `M6.13` #1: forged `Id` endpoint in `theorem` statement (`Id Bool true false` → `Id Bool true true`)
private def advIdEndV2 : V2Module := mustParseV2
  "module AdvIdEnd\n\
   theorem bogus : Id Bool true false := idIn [0 = 0] (<i> true)\n"

private def advIdEndV1 : SModule := mustParseV1
  "module AdvIdEnd\n\
   theorem bogus : Id Bool true true := idIn [0 = 0] (<i> true)\n"

#guard v1ChecksOk advIdEndV1
#guard match checkV2ValidatedModules 64 [advIdEndV2] [advIdEndV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 40e. Adversarial `M6.13` #2: forged `Id` → `PathP` substitution in `theorem` statement (both kernel-valid!)
private def advIdToPathV2 : V2Module := mustParseV2
  "module AdvIdToPath\n\
   theorem bogus : Id Nat zero zero := by { rfl }\n"

private def advIdToPathV1 : SModule := mustParseV1
  "module AdvIdToPath\n\
   theorem bogus : PathP (_. Nat) zero zero := <i> zero\n"

#guard v1ChecksOk advIdToPathV1
#guard match checkV2ValidatedModules 64 [advIdToPathV2] [advIdToPathV1] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true
  | _ => false

-- 40f. Adversarial `M6.13` #3: tampered `idIn` cofibration `[0 = 1]` → `[0 = 0]` in transparent `def` body (kernel-valid!)
private def advIdInCofV2 : V2Module := mustParseV2
  "module AdvIdInCof\n\
   def f : Id Nat zero zero := idIn [0 = 1] (<i> zero)\n"

private def advIdInCofV1 : SModule := mustParseV1
  "module AdvIdInCof\n\
   def f : Id Nat zero zero := idIn [0 = 0] (<i> zero)\n"

#guard v1ChecksOk advIdInCofV1
#guard match checkV2ValidatedModules 64 [advIdInCofV2] [advIdInCofV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40g. Adversarial `M6.13` #4: tampered `idRec` base branch `d` in transparent `def` body (kernel-valid!)
private def advIdRecBranchV2 : V2Module := mustParseV2
  "module AdvIdRecBranch\n\
   def f : Nat := idRec (y p. Nat) Nat zero (succ zero) (idIn [0 = 0] (<i> zero))\n"

private def advIdRecBranchV1 : SModule := mustParseV1
  "module AdvIdRecBranch\n\
   def f : Nat := idRec (y p. Nat) Nat zero zero (idIn [0 = 0] (<i> zero) : Id Nat zero zero)\n"

#guard v1ChecksOk advIdRecBranchV1
#guard match checkV2ValidatedModules 64 [advIdRecBranchV2] [advIdRecBranchV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40h. Adversarial `M6.13` #5: collapsing `idRec` to constant `d` in transparent `def` body (judgmentally equal & kernel-valid!)
private def advIdRecDropV2 : V2Module := mustParseV2
  "module AdvIdRecDrop\n\
   def f : Nat := idRec (y p. Nat) Nat zero zero (idIn [0 = 0] (<i> zero))\n"

private def advIdRecDropV1 : SModule := mustParseV1
  "module AdvIdRecDrop\n\
   def f : Nat := zero\n"

#guard v1ChecksOk advIdRecDropV1
#guard match checkV2ValidatedModules 64 [advIdRecDropV2] [advIdRecDropV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40i. Adversarial `M6.13` #6: tampered `coeId` endpoints `0 1` → `0 0` in transparent `def` body (kernel-valid!)
private def advCoeIdEndV2 : V2Module := mustParseV2
  "module AdvCoeIdEnd\n\
   def f (p : Id Nat zero zero) : Id Nat zero zero := coeId (i. Nat, zero, zero) 0 1 p\n"

private def advCoeIdEndV1 : SModule := mustParseV1
  "module AdvCoeIdEnd\n\
   def f : Pi (p : Id Nat zero zero) -> Id Nat zero zero :=\n\
     fun (p : Id Nat zero zero) => coeId (i. Nat, zero, zero) 0 0 p\n"

#guard v1ChecksOk advCoeIdEndV1
#guard match checkV2ValidatedModules 64 [advCoeIdEndV2] [advCoeIdEndV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 40j. Negative `V2` elaboration (`NOT_ID`) & kernel constancy (`BAD_ID_CONSTANT`) checks
private def badNotIdV2Src : String :=
  "module BadNotId\n\
   def bad : Nat := idIn [0 = 0] (<i> zero)\n"

#guard match checkV2Files (fun m => if m == "BadNotId" then some badNotIdV2Src else none) "BadNotId" 64 with
  | .error (.elabErr (.expectedId _ _ _)) => true
  | _ => false

private def badIdConstV2Src : String :=
  "module BadIdConst\n\
   def bad : Id S1 base base := idIn [0 = 0] (<i> loop i)\n"

#guard match checkV2Files (fun m => if m == "BadIdConst" then some badIdConstV2Src else none) "BadIdConst" 64 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .badIdConstant))) => true
  | _ => false

/-! ## 41. Phase 7b (`M7.2`) Verified Incremental Prefix Resumption & Hint-Assisted Checking -/

private def m72LibSrc : String :=
  "module M72Lib\n\
   def idPoly.{u} {A : U u} (x : A) : A := x\n\
   def add1 (n : Nat) : Nat := succ n\n\
   theorem add1_zero : add1 zero = succ zero := <i> succ zero\n"

private def m72ClientSrc : String :=
  "module M72Client\n\
   import M72Lib\n\
   def add2 (n : Nat) : Nat := add1 (add1 n)\n\
   def usePoly (n : Nat) : Nat := idPoly (add2 n)\n\
   theorem usePoly_zero : usePoly zero = succ (succ zero) := <i> succ (succ zero)\n"

private def m72Files : ModName → Option (List Char) := fun mn =>
  if mn == pathToModName "M72Lib" then some m72LibSrc.toList
  else if mn == pathToModName "M72Client" then some m72ClientSrc.toList
  else none

-- 41a. Module-prefix & declaration-prefix resumption match full `checkSModules` bit-for-bit
#guard match checkV2CharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep =>
      match rep.v1Report.modules with
      | [mLib, mCli] =>
          match checkModList 128 initCheckState [mLib] with
          | .ok stLib =>
              let modResOk :=
                match checkSModulesFrom [mLib] [mCli] stLib 128 with
                | .ok repRes =>
                    repRes.sig.len == rep.v1Report.sig.len &&
                    repRes.decls.length == rep.v1Report.decls.length
                | _ => false
              let declResOk :=
                match mCli.decls with
                | d1 :: d2 :: d3 :: [] =>
                    match checkModDeclsTrace 128 mCli.name (mCli.imports.map Prod.snd) stLib [d1, d2] with
                    | .ok (stD2, tr) =>
                        tr.length == 2 &&
                        match checkDeclPrefixFrom [mLib] mCli [d1, d2] [d3] stD2 128 with
                        | .ok repDecl =>
                            repDecl.sig.len == rep.v1Report.sig.len &&
                            repDecl.decls.length == rep.v1Report.decls.length
                        | _ => false
                    | _ => false
                | _ => false
              modResOk && declResOk
          | _ => false
      | _ => false
  | .error _ => false

-- 41b. Positive hint-assisted check: pre-elaborated `M72Lib` hint skips re-elaboration and checks cleanly
#guard match checkV2CharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep =>
      match rep.v1Report.modules with
      | [mLib, _] =>
          let hints : ModName → Option SModule := fun mn =>
            if mn == pathToModName "M72Lib" then some mLib else none
          match checkV2CharModulesWithHints m72Files hints (pathToModName "M72Client") 128,
                checkV2CharModulesWithHintsStrict m72Files hints (pathToModName "M72Client") 128 with
          | .ok repH, .ok repS =>
              repH.v1Report.sig.len == rep.v1Report.sig.len &&
              repS.v1Report.sig.len == rep.v1Report.sig.len
          | _, _ => false
      | _ => false
  | .error _ => false

-- 41c. Adversarial tampered statement hint (kernel-valid fake rewriting theorem type to `Unit`!)
private def m72TamperedStmtLib : SModule := mustParseV1
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n\
   theorem add1_zero : Unit := tt\n"

#guard v1ChecksOk m72TamperedStmtLib
#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72TamperedStmtLib else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.stmtMismatch _ _ _))) => true
  | _ => false

-- 41d. Adversarial tampered transparent `def`-body hint (kernel-valid fake rewriting `add1` body to `zero`!)
private def m72TamperedBodyLib : SModule := mustParseV1
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => zero\n\
   theorem add1_zero : PathP (_. Nat) (add1 zero) zero := <i> zero\n"

#guard v1ChecksOk m72TamperedBodyLib
#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72TamperedBodyLib else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.bodyMismatch _ _ _))) => true
  | _ => false

-- 41e. Adversarial dropped-declaration hints rejected strictly (`V2_DECL_COUNT_MISMATCH` on root,
--      error on imported dep), and heal cleanly via re-elaboration in fallback mode
private def m72DroppedDeclLib : SModule := mustParseV1
  "module M72Lib\n\
   def idPoly.{u} : Pi (A : U u) -> Pi (x : El A) -> El A := fun (A : U u) => fun (x : El A) => x\n\
   def add1 : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"

private def m72DroppedDeclClient : SModule := mustParseV1
  "module M72Client\n\
   import M72Lib\n\
   def add2 : Pi (n : Nat) -> Nat := fun (n : Nat) => add1 (add1 n)\n"

#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Client" then some m72DroppedDeclClient else none)
    (pathToModName "M72Client") 128 with
  | .error (.certErr (.valErr (.declCountMismatch _))) => true
  | _ => false
#guard match checkV2CharModulesWithHintsStrict m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72DroppedDeclLib else none)
    (pathToModName "M72Client") 128 with
  | .error _ => true
  | .ok _ => false
#guard match checkV2CharModulesWithHints m72Files
    (fun mn => if mn == pathToModName "M72Lib" then some m72DroppedDeclLib else none)
    (pathToModName "M72Client") 128 with
  | .ok rep => rep.v1Report.decls.length == 6
  | .error _ => false

/-! ## 42. Phase 7b (`M7.3`) Total RFC 8259 JSON Codec & `.fjc` Content-Addressed Cache Unit Tests -/

-- 42a. JSON round-trip (escapes, nested objects/arrays, negative ints, booleans, null) + negative rejections
private def sampleJsonVal : JsonVal :=
  .obj [
    ("ok", .bool true),
    ("neg", .int (-42)),
    ("nil", .null),
    ("text", .str "line1\n\"quoted\"\\tab\t"),
    ("arr", .arr [.int 0, .int 123, .bool false])
  ]

#guard match parseJson sampleJsonVal.render with
  | .ok parsed =>
      parsed.getBool? "ok" == some true &&
      parsed.getInt? "neg" == some (-42) &&
      parsed.getStr? "text" == some "line1\n\"quoted\"\\tab\t" &&
      match parsed.getArr? "arr" with
      | some [_, _, _] => true
      | _ => false
  | .error _ => false

#guard match parseJson "{\"a\": 01}" with | .error _ => true | .ok _ => false
#guard match parseJson "{\"a\": 1} trailing" with | .error _ => true | .ok _ => false
#guard match parseJson "\"unterminated" with | .error _ => true | .ok _ => false

-- 42a'. `\uXXXX` escapes (issue #93). Python's `json.dumps` and other JSON-RPC clients send a
--       character outside the BMP, such as `𝔽` (U+1D53D), as a UTF-16 surrogate pair. It decodes
--       to that one character, not to `??`: `?` is Feijoa's hole. An unpaired surrogate decodes
--       to U+FFFD, which the lexer rejects as an unexpected character.
private def jsonStrCodes (src : String) : Option (List Nat) :=
  match parseJson src with
  | .ok (.str s) => some (s.toList.map Char.toNat)
  | _ => none

#guard jsonStrCodes "\"\\uD835\\uDD3D\"" == some [0x1D53D]
#guard jsonStrCodes "\"a\\ud83d\\ude00b\"" == some [97, 0x1F600, 98]
#guard jsonStrCodes "\"\\u00e9\\u0041\"" == some [0xE9, 65]
#guard jsonStrCodes "\"a\\uD835b\"" == some [97, 0xFFFD, 98]
#guard jsonStrCodes "\"\\uDD3D\"" == some [0xFFFD]
#guard jsonStrCodes "\"\\uD835\\u0041\"" == some [0xFFFD, 65]
#guard jsonStrCodes "\"\\uD835\\uD835\\uDD3D\"" == some [0xFFFD, 0x1D53D]
#guard jsonStrCodes "\"\\uD835\\uZZZZ\"" == none
#guard jsonStrCodes (JsonVal.str (String.ofList [Char.ofNat 0x1D53D, 'x'])).render == some [0x1D53D, 120]

-- 42b. Content-addressed `.fjc` store (issue #57): `CacheArtifact` round-trip, SHA-256 keys,
--      transitive invalidation, coexisting versions, a different checker, and four kinds of
--      tampering (payload changed, payload hash forged over an unparseable `v1Source`, an object
--      stored under another module's key, and an on-disk corrupt/unparseable JSON object).
private def m72PathFiles (libSrc : String) : ModulePath → Option String := fun m =>
  if m == "M72Lib" then some libSrc
  else if m == "M72Client" then some m72ClientSrc
  else none

#guard match checkV2Files (m72PathFiles m72LibSrc) "M72Client" 128,
             checkV2Files (m72PathFiles (m72LibSrc ++ "\n-- comment edit\n")) "M72Client" 128 with
  | .ok rep, .ok repEdited =>
      let fMap := m72PathFiles m72LibSrc
      let fMapEdited := m72PathFiles (m72LibSrc ++ "\n-- comment edit\n")
      let arts := buildCacheArtifacts "v2" 128 "test-checker" fMap rep
      let artsEdited := buildCacheArtifacts "v2" 128 "test-checker" fMapEdited repEdited
      let store (as : List CacheArtifact) : String → DiskObject := fun key =>
        match as.find? (fun a => a.key == key) with
        | some a => .ok a
        | none => .missing
      let roundTripOk := arts.length == 2 && arts.all (fun a => CacheArtifact.parse? a.render == some a)
      let keysOk := arts.all (fun a => isCacheKey a.key && isCacheKey a.sourceHash &&
        a.payloadHash == a.computePayloadHash)
      -- Every artifact is a hit under its own key.
      let resHit := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules (store arts)
      let hitOk := resHit.hitMods.length == 2 && resHit.missMods.isEmpty && resHit.tamperedMods.isEmpty
      -- Editing M72Lib changes its key and, through the import key, M72Client's: both miss.
      let resInv := resolveCacheHints "v2" 128 "test-checker" fMapEdited rep.v2Modules (store arts)
      let invOk := resInv.hitMods.isEmpty && resInv.missMods.length == 2 && resInv.tamperedMods.isEmpty &&
        (resInv.keys.zip resHit.keys).all (fun (a, b) => a.key != b.key)
      -- Both versions in one store: each source version finds its own artifacts.
      let both := store (arts ++ artsEdited)
      let coexistOk :=
        (resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules both).hitMods.length == 2 &&
        (resolveCacheHints "v2" 128 "test-checker" fMapEdited repEdited.v2Modules both).hitMods.length == 2
      -- Another checker's keys differ: clean misses, not tampering.
      let resOther := resolveCacheHints "v2" 128 "other-checker" fMap rep.v2Modules (store arts)
      let otherOk := resOther.hitMods.isEmpty && resOther.missMods.length == 2 && resOther.tamperedMods.isEmpty
      -- Tampering 1: `v1Source` changed, payload hash left as it was.
      let t1 := arts.map fun a => if a.moduleName == "M72Lib" then { a with v1Source := a.v1Source ++ " " } else a
      let r1 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules (store t1)
      -- Tampering 2: unparseable `v1Source` with a recomputed payload hash.
      let t2 := arts.map fun a =>
        if a.moduleName == "M72Lib" then
          let b := { a with v1Source := "module ??? bad" }
          { b with payloadHash := b.computePayloadHash }
        else a
      let r2 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules (store t2)
      -- Tampering 3: M72Lib's artifact served under M72Client's key.
      let libArt? := arts.find? (fun a => a.moduleName == "M72Lib")
      let libKey := libArt?.map (·.key)
      let cliKey := (arts.find? (fun a => a.moduleName == "M72Client")).map (·.key)
      let t3 : String → DiskObject := fun key =>
        if some key == cliKey then
          match libArt? with | some a => .ok a | none => .missing
        else store arts key
      let r3 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules t3
      -- Tampering 4: corrupt/unparseable JSON object stored at M72Lib's key.
      let t4 : String → DiskObject := fun key =>
        if some key == libKey then .corrupt "cached object failed JSON parse" else store arts key
      let r4 := resolveCacheHints "v2" 128 "test-checker" fMap rep.v2Modules t4
      let tampOk :=
        r1.tamperedMods.map Prod.fst == ["M72Lib"] && r1.hitMods == ["M72Client"] &&
        r2.tamperedMods.map Prod.fst == ["M72Lib"] &&
        r3.tamperedMods.map Prod.fst == ["M72Client"] && r3.hitMods == ["M72Lib"] &&
        r4.tamperedMods.map Prod.fst == ["M72Lib"] && r4.missMods == ["M72Lib"] && r4.hitMods == ["M72Client"]
      roundTripOk && keysOk && hitOk && invOk && coexistOk && otherOk && tampOk
  | _, _ => false

-- Object paths: `<dir>/objects/<key[0:2]>/<key>.fjc`; a string that is not a key is never one.
#guard (cacheObjectPath "c" "ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34").toString ==
  "c/objects/ab/ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34ab12cd34.fjc"
#guard !isCacheKey "../../etc/passwd" && !isCacheKey "" &&
  !isCacheKey "AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34AB12CD34"

-- The key covers every input: changing any one of them changes the key.
#guard
  let k := computeModuleKey "v2" 128 "c" "M" "s" [("A", "a")]
  [computeModuleKey "v1" 128 "c" "M" "s" [("A", "a")], computeModuleKey "v2" 129 "c" "M" "s" [("A", "a")],
   computeModuleKey "v2" 128 "d" "M" "s" [("A", "a")], computeModuleKey "v2" 128 "c" "N" "s" [("A", "a")],
   computeModuleKey "v2" 128 "c" "M" "t" [("A", "a")], computeModuleKey "v2" 128 "c" "M" "s" [("A", "b")],
   computeModuleKey "v2" 128 "c" "M" "s" [("B", "a")], computeModuleKey "v2" 128 "c" "M" "s" []].all (· != k)

-- 42c. Adversarial `?h` named-hole bypass under kernel-valid `.fjc` hints (self-review hardening):
--      `checkV2CharModulesWithHints` and `checkV2CharModulesWithHintsStrict` MUST reject `?h`
--      inside `theorem` and `opaque` bodies (including inside `by { refine ?h }`) even when a
--      tampered `.fjc` hint supplies a kernel-valid `V1` proof!
private def holeThmV2Src : String :=
  "module HoleBypass\n\
   theorem badThm : Nat := ?h\n"

private def holeOpaqueByV2Src : String :=
  "module HoleBypassOp\n\
   opaque badOp : Nat := by { refine ?h }\n"

private def holeThmValidV1Hint : SModule := mustParseV1
  "module HoleBypass\n\
   theorem badThm : Nat := zero\n"

private def holeOpaqueValidV1Hint : SModule := mustParseV1
  "module HoleBypassOp\n\
   opaque badOp : Nat := zero\n"

#guard v1ChecksOk holeThmValidV1Hint
#guard v1ChecksOk holeOpaqueValidV1Hint

#guard match checkV2CharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHints
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueByV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueValidV1Hint else none)
    (pathToModName "HoleBypassOp") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHints
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueByV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypassOp" then some holeOpaqueValidV1Hint else none)
    (pathToModName "HoleBypassOp") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

-- ============================================================================
-- `M9.2` Tests: Wildcard `fun _ =>`, `ELvl` Inference on Eliminator/PathP, & Swan `Id` `rewrite`
-- ============================================================================


-- 42c'. Issue #155: a `?h` inside a non-final `refine` is a named hole too. Before, the check skipped
--       a non-final `refine e`: unfinished proofs passed under a kernel-valid hint, and batch
--       checking accepted a `?h` that unification solved or a nested `exact ?h` under `refine`.
private def holeRefineV2Src : String :=
  "module HoleRefine\n\
   theorem wip1 : Sigma (a : Unit) * Unit := by { refine (?done, ?todo); exact tt }\n\
   theorem wip2 : Unit -> Unit := by { refine ?todo; intro x }\n"

private def holeRefineValidV1Hint : SModule := mustParseV1
  "module HoleRefine\n\
   theorem wip1 : Sigma (a : Unit) * Unit := (tt, tt)\n\
   theorem wip2 : Pi (_ : Unit) -> Unit := fun (x : Unit) => x\n"

#guard v1ChecksOk holeRefineValidV1Hint

#guard match checkV2CharModulesWithHintsStrict
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineValidV1Hint else none)
    (pathToModName "HoleRefine") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

#guard match checkV2CharModulesWithHints
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleRefine" then some holeRefineValidV1Hint else none)
    (pathToModName "HoleRefine") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

/-- Batch checking (no hints) of a one-module source: rejected by the validator's `namedHole`. -/
private def batchNamedHole (name src : String) : Bool :=
  match checkV2CharModules (fun mn => if mn == pathToModName name then some src.toList else none)
      (pathToModName name) 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

-- `?h` solved by unification inside a non-final `refine`.
#guard batchNamedHole "HoleUnify"
  "module HoleUnify\n\
   def idU (A : U 0) (x : El A) : El A := x\n\
   theorem t : Sigma (u : Unit) * Nat := by { refine (_, idU ?h zero); exact tt }\n"
-- `exact ?h` in a `by` block nested in a non-final `refine`.
#guard batchNamedHole "HoleNestedExact"
  "module HoleNestedExact\n\
   theorem t : Sigma (u : Unit) * Unit := by { refine (by { exact ?h }, tt); exact tt }\n"
-- A named subgoal `?sub` that a later tactic closes: batch checking accepts `_` there, not `?sub`.
#guard batchNamedHole "RefineSub"
  "module RefineSub\n\
   theorem symT (x y : Nat) (p : x = y) : y = x := by { sym; exact p }\n\
   theorem r (x y : Nat) (p : x = y) : y = x := by { refine symT _ _ ?sub; exact p }\n"

-- 42d. `--trust-cache` (issue #57, step 2): a trusted module skips the validator and the kernel.
--      With genuine hints the trusted checker reports exactly what the verified checker does
--      (`checkV2CharModulesTrusted_agrees`); with nothing trusted it is the verified checker.
--      A hint that does not match its source is accepted only when trusted, which shows trusted
--      modules really are not re-checked.
private def m72GenuineHints : ModName → Option SModule := fun mn =>
  match checkV2CharModules m72Files (pathToModName "M72Client") 128 with
  | .ok rep => rep.v1Report.modules.find? (fun m => m.name == mn)
  | .error _ => none

private def m72StrictReport? : Option CheckV2Report :=
  match checkV2CharModulesWithHintsStrict m72Files m72GenuineHints (pathToModName "M72Client") 128 with
  | .ok rep => some rep
  | .error _ => none

#guard (m72StrictReport?.map (·.v1Report.decls.length)) == some 6

#guard match m72StrictReport?, checkV2CharModulesTrusted m72Files m72GenuineHints (fun _ => true)
    (pathToModName "M72Client") 128 with
  | some full, .ok trusted => trusted.v1Report == full.v1Report && trusted.metaEnv == full.metaEnv
  | _, _ => false

#guard match m72StrictReport?, checkV2CharModulesTrusted m72Files m72GenuineHints
    (fun mn => mn == pathToModName "M72Lib") (pathToModName "M72Client") 128 with
  | some full, .ok trusted => trusted.v1Report == full.v1Report && trusted.metaEnv == full.metaEnv
  | _, _ => false

-- The mismatched `?h` hint of §42c: accepted when trusted, rejected by the validator otherwise.
#guard match checkV2CharModulesTrusted
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (fun _ => true) (pathToModName "HoleBypass") 128 with
  | .ok rep => rep.v1Report.decls.length == 1
  | .error _ => false

#guard match checkV2CharModulesTrusted
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmV2Src.toList else none)
    (fun mn => if mn == pathToModName "HoleBypass" then some holeThmValidV1Hint else none)
    (fun _ => false) (pathToModName "HoleBypass") 128 with
  | .error (.certErr (.valErr (.namedHole _ _ _))) => true
  | _ => false

-- Which modules are trusted: hits whose imports are all trusted, and none for a checker that
-- could not identify itself.
private def trustKey (m : String) (imps : List String) : ComputedModKey :=
  { mod := pathToModName m, modPath := m, sourceHash := "", importKeys := imps.map (·, ""), key := "" }

private def trustRes (hits : List String) : CacheResolution :=
  { keys := [trustKey "A" [], trustKey "B" ["A"], trustKey "C" ["B"], trustKey "D" ["A"]]
    hints := [], hitMods := hits, missMods := [], tamperedMods := [] }

private def trustCheckerId : String := String.ofList (List.replicate 64 'a')

#guard trustedModulePaths trustCheckerId (trustRes ["A", "B", "C", "D"]) == ["A", "B", "C", "D"]
-- `B` missed: `C` is a hit but rests on `B`, so it is checked; `D` rests only on `A`.
#guard trustedModulePaths trustCheckerId (trustRes ["A", "C", "D"]) == ["A", "D"]
#guard trustedModulePaths trustCheckerId (trustRes ["B", "C", "D"]) == []
#guard trustedModulePaths "unidentified-checker" (trustRes ["A", "B", "C", "D"]) == []

-- 43a. Positive wildcard `fun _ =>` / `intro _` (including dependent motives referencing `_`)
private def m92WildSrc : String :=
  "module M92Wild\n\
   def isProp.{u} (A : U u) : U u := Pi (x y : A) -> Path A x y\n\
   def refl.{u} {A : U u} {x : A} : x = x := <i> x\n\
   def propEmpty : isProp.{0} Empty := fun x _ => emptyRec _ x\n\
   def propUnit : isProp.{0} Unit := fun _ _ => refl\n\
   def constBool (a : Bool) : Bool -> Bool := fun _ => a\n\
   theorem propEmptyTac : isProp.{0} Empty := by { intro x _; exact emptyRec _ x }\n"

#guard match checkV2Files (fun k => if k == "M92Wild" then some m92WildSrc else none) "M92Wild" 128 with
  | .ok rep => rep.v1Report.decls.length == 6 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 43b. Adversarial `Validate.lean` capture red-team (`lamWild` MUST block direct, `let`-zeta, and global capture!)
private def advWildDirectCapV2 : V2Module := mustParseV2
  "module AdvWildCap\n\
   def constBool (a : Bool) : Bool -> Bool := fun _ => a\n"

private def advWildDirectCapV1 : SModule := mustParseV1
  "module AdvWildCap\n\
   def constBool : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard v1ChecksOk advWildDirectCapV1
#guard match checkV2ValidatedModules 64 [advWildDirectCapV2] [advWildDirectCapV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

private def advWildLetCapV2 : V2Module := mustParseV2
  "module AdvWildLetCap\n\
   def constLet (a : Bool) : Bool -> Bool := let y := a in fun _ => y\n"

private def advWildLetCapV1 : SModule := mustParseV1
  "module AdvWildLetCap\n\
   def constLet : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard v1ChecksOk advWildLetCapV1
#guard match checkV2ValidatedModules 64 [advWildLetCapV2] [advWildLetCapV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

private def advWildGlobalCapV2 : V2Module := mustParseV2
  "module AdvWildGlobalCap\n\
   def g : Bool := true\n\
   def f : Bool -> Bool := fun _ => g\n"

private def advWildGlobalCapV1 : SModule := mustParseV1
  "module AdvWildGlobalCap\n\
   def g : Bool := true\n\
   def f : Pi (_ : Bool) -> Bool := fun (g : Bool) => g\n"

#guard v1ChecksOk advWildGlobalCapV1
#guard match checkV2ValidatedModules 64 [advWildGlobalCapV2] [advWildGlobalCapV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 44. `ELvl` inference through `match`-defined type families and raw `PathP` codomains (no `.{0, 0}` needed!)
private def m92LvlInferSrc : String :=
  "module M92LvlInfer\n\
   def ap.{u, v} {A : U u} {B : U v} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n\
     <i> f (p @ i)\n\
   def Code (x y : Bool) : U 0 :=\n\
     match x with\n\
     | true => match y with | true => Unit | false => Empty end\n\
     | false => match y with | true => Empty | false => Unit end\n\
     end\n\
   def decode (x y : Bool) : Code x y -> x = y :=\n\
     match x with\n\
     | true => match y with | true => fun _ => <i> true | false => fun e => emptyRec _ e end\n\
     | false => match y with | true => fun e => emptyRec _ e | false => fun _ => <i> false end\n\
     end\n\
   theorem apOnCode (x y : Bool) (c1 c2 : Code x y) (p : c1 = c2) : decode x y c1 = decode x y c2 :=\n\
     ap (decode x y) p\n"

#guard match checkV2Files (fun k => if k == "M92LvlInfer" then some m92LvlInferSrc else none) "M92LvlInfer" 128 with
  | .ok rep => rep.v1Report.decls.length == 4 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 45. HoTT-respecting Swan `Id` `rewrite` / `rewrite <-` (positive + strict `reflId` computation + No-UIP rejection)
private def m92IdRewriteSrc : String :=
  "module M92IdRewrite\n\
   def reflId.{u} {A : U u} (a : A) : Id A a a := idIn [0 = 0] (<i> a)\n\
   theorem idRwFwd (A : U 0) (P : A -> U 0) (a b : A) (p : Id A a b) (pb : P b) : P a :=\n\
     by { rewrite p; exact pb }\n\
   theorem idRwRev (A : U 0) (P : A -> U 0) (a b : A) (p : Id A a b) (pa : P a) : P b :=\n\
     by { rewrite <- p; exact pa }\n\
   theorem idRwTrans (A : U 0) (a b c : A) (p : Id A a b) (q : Id A b c) : Id A a c :=\n\
     by { rewrite p; exact q }\n\
   theorem idRwReflFwd (A : U 0) (P : A -> U 0) (a : A) (pa : P a) : P a :=\n\
     by { rewrite (reflId a); exact pa }\n\
   theorem idRwReflRev (A : U 0) (P : A -> U 0) (a : A) (pa : P a) : P a :=\n\
     by { rewrite <- (reflId a); exact pa }\n"

#guard match checkV2Files (fun k => if k == "M92IdRewrite" then some m92IdRewriteSrc else none) "M92IdRewrite" 128 with
  | .ok rep => rep.v1Report.decls.length == 6 && rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 45b. Adversarial No-UIP / K guard for Swan `Id` `rewrite` (both forward and reverse MUST fail with `rewriteMotiveIllTyped`)
private def m92IdBadKSrc : String :=
  "module M92IdBadK\n\
   theorem badIdK (A : U 0) (a : A) (p : Id A a a) : Id (Id A a a) p (idIn [0 = 0] (<i> a)) :=\n\
     by { rewrite p; rfl }\n"

private def m92IdBadKRevSrc : String :=
  "module M92IdBadKRev\n\
   theorem badIdKRev (A : U 0) (a : A) (p : Id A a a) : Id (Id A a a) p (idIn [0 = 0] (<i> a)) :=\n\
     by { rewrite <- p; rfl }\n"

#guard match checkV2Files (fun k => if k == "M92IdBadK" then some m92IdBadKSrc else none) "M92IdBadK" 128 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun k => if k == "M92IdBadKRev" then some m92IdBadKRevSrc else none) "M92IdBadKRev" 128 with
  | .error (.elabErr (.rewriteMotiveIllTyped _ _ _)) => true
  | _ => false

-- 46. Binder-hygiene red team (2026-11-26 full-repository review, defects `D4`/`D5`).
--     Every pair below is kernel-valid `V1` that computes or states something different from the
--     `V2` text. Before the fix `checkV2ValidatedModules` accepted all of them.
private def hygVerdict (v2 : V2Module) (v1 : SModule) : Nat :=
  match checkV2ValidatedModules 64 [v2] [v1] with
  | .ok _ => 0
  | .error (.valErr (.bodyMismatch _ _ _)) => 1
  | .error (.valErr (.stmtMismatch _ _ _)) => 2
  | .error _ => 3

-- 46a. `V1`-only induction-hypothesis binder capturing an outer parameter (`Nat` and `List`).
private def hygIhV2 : V2Module := mustParseV2
  "module HygIh\n\
   def pick (r : Nat) (n : Nat) : Nat := match n with | zero => zero | succ k => r end\n"

private def hygIhFaithfulV1 : SModule := mustParseV1
  "module HygIh\n\
   def pick : Pi (r : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (r : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k ih. r) n\n"

private def hygIhCapturedV1 : SModule := mustParseV1
  "module HygIh\n\
   def pick : Pi (r : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (r : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k r. r) n\n"

#guard v1ChecksOk hygIhFaithfulV1 && v1ChecksOk hygIhCapturedV1
#guard hygVerdict hygIhV2 hygIhFaithfulV1 == 0
#guard hygVerdict hygIhV2 hygIhCapturedV1 == 1

private def hygIhListV2 : V2Module := mustParseV2
  "module HygIhList\n\
   def pickL (r : Nat) (xs : List Nat) : Nat := match xs with | nil => zero | cons h t => r end\n"

private def hygIhListCapturedV1 : SModule := mustParseV1
  "module HygIhList\n\
   def pickL : Pi (r : Nat) -> Pi (xs : List Nat) -> Nat :=\n\
     fun (r : Nat) => fun (xs : List Nat) => listRec (x. Nat) zero (h t r. r) xs\n"

#guard v1ChecksOk hygIhListCapturedV1
#guard hygVerdict hygIhListV2 hygIhListCapturedV1 == 1

-- 46b. The same capture inside a theorem *statement*: as written the statement is false.
private def hygStmtV2 : V2Module := mustParseV2
  "module HygStmt\n\
   theorem st (r : Nat) (n : Nat) : (match n with | zero => zero | succ k => r end) = zero := <i> zero\n"

private def hygStmtCapturedV1 : SModule := mustParseV1
  "module HygStmt\n\
   theorem st : Pi (r : Nat) -> Pi (n : Nat) -> PathP (_. Nat) (natRec (x. Nat) zero (k r. r) n) zero :=\n\
     fun (r : Nat) => fun (n : Nat) =>\n\
       natRec (m. PathP (_. Nat) (natRec (x. Nat) zero (k r. r) m) zero) (<i> zero) (k ih. ih) n\n"

#guard v1ChecksOk hygStmtCapturedV1
#guard hygVerdict hygStmtV2 hygStmtCapturedV1 == 2

-- 46c. Zeta-expanded `let` under a later binder that rebinds a variable its right-hand side
--      mentions: explicit lambda, `match` pattern binders, a transitive chain, and a blocked
--      name that must not fall back to an outer binder of the same name.
private def hygLetLamV2 : V2Module := mustParseV2
  "module HygLetLam\n\
   def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n"

private def hygLetLamV1 : SModule := mustParseV1
  "module HygLetLam\n\
   def f : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard v1ChecksOk hygLetLamV1
#guard hygVerdict hygLetLamV2 hygLetLamV1 == 1

private def hygLetPatV2 : V2Module := mustParseV2
  "module HygLetPat\n\
   def f (k : Nat) (n : Nat) : Nat := let y := k in match n with | zero => zero | succ k => y end\n"

private def hygLetPatV1 : SModule := mustParseV1
  "module HygLetPat\n\
   def f : Pi (k : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (k : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k r. k) n\n"

#guard v1ChecksOk hygLetPatV1
#guard hygVerdict hygLetPatV2 hygLetPatV1 == 1

private def hygLetSumV2 : V2Module := mustParseV2
  "module HygLetSum\n\
   def f (a : Nat) (s : Sum Nat Nat) : Nat := let y := a in match s with | inl a => y | inr b => y end\n"

private def hygLetSumV1 : SModule := mustParseV1
  "module HygLetSum\n\
   def f : Pi (a : Nat) -> Pi (s : Sum Nat Nat) -> Nat :=\n\
     fun (a : Nat) => fun (s : Sum Nat Nat) => sumRec (x. Nat) (a. a) (b. a) s\n"

#guard v1ChecksOk hygLetSumV1
#guard hygVerdict hygLetSumV2 hygLetSumV1 == 1

private def hygLetChainV2 : V2Module := mustParseV2
  "module HygLetChain\n\
   def f (a : Bool) : Bool -> Bool := let z := a in let y := z in fun (a : Bool) => y\n"

private def hygLetChainV1 : SModule := mustParseV1
  "module HygLetChain\n\
   def f : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard v1ChecksOk hygLetChainV1
#guard hygVerdict hygLetChainV2 hygLetChainV1 == 1

private def hygLetBlockedV2 : V2Module := mustParseV2
  "module HygLetBlocked\n\
   def f (y : Bool) (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n"

private def hygLetBlockedV1 : SModule := mustParseV1
  "module HygLetBlocked\n\
   def f : Pi (y : Bool) -> Pi (a : Bool) -> Pi (_ : Bool) -> Bool :=\n\
     fun (y : Bool) => fun (a : Bool) => fun (a : Bool) => y\n"

#guard v1ChecksOk hygLetBlockedV1
#guard hygVerdict hygLetBlockedV2 hygLetBlockedV1 == 1

-- 46d. A zeta-`let` name has no `V1` binder, so it can never match an outer variable by name.
private def hygLetNameV2 : V2Module := mustParseV2
  "module HygLetName\n\
   def f (x : Nat) : Nat := let x := zero in x\n"

private def hygLetNameV1 : SModule := mustParseV1
  "module HygLetName\n\
   def f : Pi (x : Nat) -> Nat := fun (x : Nat) => x\n"

#guard v1ChecksOk hygLetNameV1
#guard hygVerdict hygLetNameV2 hygLetNameV1 == 1

-- 46e. A `let` that rebinds the enclosing function inside a recursive branch is not a self-call.
private def hygLetRecV2 : V2Module := mustParseV2
  "module HygLetRec\n\
   def f (n : Nat) : Nat :=\n\
     match n with | zero => zero | succ k => let f := (fun (m : Nat) => succ zero) in f k end\n"

private def hygLetRecV1 : SModule := mustParseV1
  "module HygLetRec\n\
   def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (x. Nat) zero (k ih. ih) n\n"

#guard v1ChecksOk hygLetRecV1
#guard hygVerdict hygLetRecV2 hygLetRecV1 == 1

-- 46f. Dimension binders block a zeta-`let` whose right-hand side mentions the rebound dimension.
private def hygLetDimV2 : V2Module := mustParseV2
  "module HygLetDim\n\
   def g (p : Path Nat zero zero) : Path Nat zero zero := <i> let y := p @ i in ((<i> y) @ i)\n"

private def hygLetDimV1 : SModule := mustParseV1
  "module HygLetDim\n\
   def g : Pi (p : PathP (_. Nat) zero zero) -> PathP (_. Nat) zero zero :=\n\
     fun (p : PathP (_. Nat) zero zero) => <i> ((<i> p @ i) @ i)\n"

#guard hygLetDimV2.decls.length == 1 && hygLetDimV1.decls.length == 1
#guard hygVerdict hygLetDimV2 hygLetDimV1 == 1

-- 46g. Positive controls: zeta-`let` stays usable when no later binder rebinds what it mentions.
private def hygLetOkV2 : V2Module := mustParseV2
  "module HygLetOk\n\
   def f (a : Bool) : Bool -> Bool := let y := a in fun (b : Bool) => y\n\
   def g (p : Path Nat zero zero) : Path Nat zero zero := <i> let y := p @ i in y\n"

private def hygLetOkV1 : SModule := mustParseV1
  "module HygLetOk\n\
   def f : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (b : Bool) => a\n\
   def g : Pi (p : PathP (_. Nat) zero zero) -> PathP (_. Nat) zero zero :=\n\
     fun (p : PathP (_. Nat) zero zero) => <i> p @ i\n"

#guard v1ChecksOk hygLetOkV1
#guard hygVerdict hygLetOkV2 hygLetOkV1 == 0

-- 46h. End to end through `checkV2Files`: a parameter or global named like a generated binder
--      keeps its written meaning, and a capture the elaborator cannot avoid is an error.
private def hygFile (name src : String) : Except V2FrontErr CheckV2Report :=
  checkV2Files (fun k => if k == name then some src else none) name 128

#guard match hygFile "HygE1"
    "module HygE1\n\
     def pick (_ih2 : Nat) (n : Nat) : Nat := match n with | zero => zero | succ k => _ih2 end\n\
     theorem asWritten : pick (succ (succ zero)) (succ zero) = succ (succ zero) := <i> succ (succ zero)\n" with
  | .ok rep => rep.v1Report.decls.length == 2
  | .error _ => false

#guard match hygFile "HygE2"
    "module HygE2\n\
     def pick (_ih2 : Nat) (n : Nat) : Nat := match n with | zero => zero | succ k => _ih2 end\n\
     theorem captured : pick (succ (succ zero)) (succ zero) = zero := <i> zero\n" with
  | .error (.certErr (.v1Err _)) => true
  | _ => false

#guard match hygFile "HygE3"
    "module HygE3\n\
     def _ih1 : Nat := succ zero\n\
     def useGlobal (n : Nat) : Nat := match n with | zero => zero | succ k => _ih1 end\n\
     theorem asWritten : useGlobal (succ zero) = succ zero := <i> succ zero\n" with
  | .ok rep => rep.v1Report.decls.length == 3
  | .error _ => false

-- Phase 11.2: non-dependent `let` under a shadowing binder lowers to an annotated beta-redex
-- (accepted, computes outer `a`, rejects captured inner `a`), while dependent `let` still refuses
-- with `NAME_CAPTURE`.
#guard match hygFile "HygE4"
    "module HygE4\n\
     def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n\
     theorem ok : f true false = true := <i> true\n" with
  | .ok rep => rep.v1Report.decls.length == 2
  | .error _ => false

#guard match hygFile "HygE4False"
    "module HygE4False\n\
     def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n\
     theorem bogus : f true false = false := <i> false\n" with
  | .error (.certErr (.v1Err _)) => true
  | _ => false

#guard match hygFile "HygE4Dep"
    "module HygE4Dep\n\
     def f (a : Bool) : Bool -> Path Bool a a := let y := a in fun (a : Bool) => <i> y\n" with
  | .error (.elabErr (.nameCapture _ _ _ n)) => n == "a".toList
  | _ => false

#guard match hygFile "HygE5"
    "module HygE5\n\
     def g (p : Path Nat zero zero) : Path Nat zero zero := <i> let y := p @ i in ((<i> y) @ i)\n" with
  | .error (.elabErr (.nameCapture _ _ _ n)) => n == "i".toList
  | _ => false

#guard match hygFile "HygE6"
    "module HygE6\n\
     def f (a : Bool) : Bool -> Bool := let y := a in fun (b : Bool) => y\n\
     theorem asWritten : f true false = true := <i> true\n" with
  | .ok rep => rep.v1Report.decls.length == 2
  | .error _ => false

-- 46i. Transitive zeta-`let` capture via re-`let` under a later binder (Issue #16, Bug A).
--      A flat `blocked` list erased `x` on the inner `let x := zero`, unblocking `y := x` whose
--      outer `x := a` had already been captured by `fun (a : Nat)`. Scoped `LetSlot` keeps the
--      outer `x` blocked in place; in Phase 11.2, the non-dependent surface term lowers to a
--      capture-avoiding beta-redex computing outer `a` while a dependent version still fails with
--      `NAME_CAPTURE`.
private def hygTransZetaV2 : V2Module := mustParseV2
  "module HygTransZeta\n\
   def f (a : Nat) : Nat :=\n\
     let x := a in let y := x in (fun (a : Nat) => let x := zero in y) zero\n"

private def hygTransZetaV1 : SModule := mustParseV1
  "module HygTransZeta\n\
   def f : Pi (a : Nat) -> Nat := fun (a : Nat) => (fun (a : Nat) => a) zero\n"

#guard v1ChecksOk hygTransZetaV1
#guard hygVerdict hygTransZetaV2 hygTransZetaV1 == 1
#guard match hygFile "HygTransZetaE"
    "module HygTransZetaE\n\
     def f (a : Nat) : Nat :=\n\
       let x := a in let y := x in (fun (a : Nat) => let x := zero in y) zero\n\
     theorem ok : f 2 = 2 := <i> 2\n" with
  | .ok rep => rep.v1Report.decls.length == 2
  | .error _ => false
#guard match hygFile "HygTransZetaFalse"
    "module HygTransZetaFalse\n\
     def f (a : Nat) : Nat :=\n\
       let x := a in let y := x in (fun (a : Nat) => let x := zero in y) zero\n\
     theorem bogus : f 2 = 0 := <i> 0\n" with
  | .error (.certErr (.v1Err _)) => true
  | _ => false
#guard match hygFile "HygTransZetaDepE"
    "module HygTransZetaDepE\n\
     def f (a : Nat) : Path Nat a a :=\n\
       let x := a in let y := x in (fun (a : Nat) => let x := zero in <i> y) zero\n" with
  | .error (.elabErr (.nameCapture _ _ _ n)) => n == "a".toList
  | _ => false

-- 46j. Pattern binder shadowing a non-scrutinee parameter in recursive `match` (Issue #16, Bug B).
--      Previously `def f (n m : Nat) := match n with | zero => m | succ m => f m m` compiled `f m m`
--      to the IH (which holds `f m_outer m_outer`, not `f m_inner m_inner`), making `f 2 99 = 99`
--      typecheck even though the author's function returns `0`.
private def hygRecPatNatV2 : V2Module := mustParseV2
  "module HygRecPatNat\n\
   def f (n m : Nat) : Nat := match n with | zero => m | succ m => f m m end\n"

private def hygRecPatNatV1 : SModule := mustParseV1
  "module HygRecPatNat\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => natRec (x. Nat) m (m ih. ih) n\n"

#guard v1ChecksOk hygRecPatNatV1
#guard hygVerdict hygRecPatNatV2 hygRecPatNatV1 == 1

private def hygRecPatListV2 : V2Module := mustParseV2
  "module HygRecPatList\n\
   def f (xs : List Nat) (m : Nat) : Nat := match xs with | nil => m | cons m t => f t m end\n"

private def hygRecPatListV1 : SModule := mustParseV1
  "module HygRecPatList\n\
   def f : Pi (xs : List Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (xs : List Nat) => fun (m : Nat) => listRec (x. Nat) m (m t ih. ih) xs\n"

#guard v1ChecksOk hygRecPatListV1
#guard hygVerdict hygRecPatListV2 hygRecPatListV1 == 1

#guard match hygFile "HygRecPatNatE"
    "module HygRecPatNatE\n\
     def f (n m : Nat) : Nat := match n with | zero => m | succ m => f m m end\n\
     theorem bogus : f 2 99 = 99 := <i> 99\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.patternShadowsParam p))) => p == "m".toList
  | _ => false

#guard match hygFile "HygRecPatListE"
    "module HygRecPatListE\n\
     def f (xs : List Nat) (m : Nat) : Nat := match xs with | nil => m | cons m t => f t m end\n\
     theorem bogus : f (cons 0 nil) 99 = 99 := <i> 99\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.patternShadowsParam p))) => p == "m".toList
  | _ => false

-- 46k. Outer binder shadowing a non-scrutinee parameter or duplicate declaration parameters before
--      a recursive `match` (Issue #16, Bug C).
private def hygRecOuterFunV2 : V2Module := mustParseV2
  "module HygRecOuterFun\n\
   def f (n m : Nat) : Nat -> Nat :=\n\
     fun (m : Nat) => match n with | zero => m | succ k => f k m end\n"

private def hygRecOuterFunV1 : SModule := mustParseV1
  "module HygRecOuterFun\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Pi (_ : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => fun (m : Nat) => natRec (x. Nat) m (k ih. ih) n\n"

#guard v1ChecksOk hygRecOuterFunV1
#guard hygVerdict hygRecOuterFunV2 hygRecOuterFunV1 == 1

private def hygRecDupParamV2 : V2Module := mustParseV2
  "module HygRecDupParam\n\
   def f (n m m : Nat) : Nat := match n with | zero => m | succ k => f k m m end\n"

private def hygRecDupParamV1 : SModule := mustParseV1
  "module HygRecDupParam\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => fun (m : Nat) => natRec (x. Nat) m (k ih. ih) n\n"

#guard v1ChecksOk hygRecDupParamV1
#guard hygVerdict hygRecDupParamV2 hygRecDupParamV1 == 1

private def hygRecSelfParamV2 : V2Module := mustParseV2
  "module HygRecSelfParam\n\
   def f (f n : Nat) : Nat := match n with | zero => f | succ k => f f k end\n"

private def hygRecSelfParamV1 : SModule := mustParseV1
  "module HygRecSelfParam\n\
   def f : Pi (f : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (f : Nat) => fun (n : Nat) => natRec (x. Nat) f (k ih. ih) n\n"

#guard v1ChecksOk hygRecSelfParamV1
#guard hygVerdict hygRecSelfParamV2 hygRecSelfParamV1 == 1

-- 46l. Outer zeta-`let` hijacking an inner `recCtx`, and unqualified self-call when the scrutinee
--      is an implicit parameter (Issue #16, Bug D).
private def hygRecZetaLeakV2 : V2Module := mustParseV2
  "module HygRecZetaLeak\n\
   def f (n : Nat) : Nat :=\n\
     (fun (k : Nat) => let y := f k in match n with | zero => zero | succ k => y end) zero\n"

private def hygRecZetaLeakV1 : SModule := mustParseV1
  "module HygRecZetaLeak\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => (fun (k : Nat) => natRec (x. Nat) zero (k ih. ih) n) zero\n"

#guard v1ChecksOk hygRecZetaLeakV1
#guard hygVerdict hygRecZetaLeakV2 hygRecZetaLeakV1 == 1

private def hygRecImpScrutV2 : V2Module := mustParseV2
  "module HygRecImpScrut\n\
   def f {n : Nat} (m : Nat) : Nat := match n with | zero => m | succ k => f m end\n"

private def hygRecImpScrutV1 : SModule := mustParseV1
  "module HygRecImpScrut\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => natRec (x. Nat) m (k ih. ih) n\n"

#guard v1ChecksOk hygRecImpScrutV1
#guard hygVerdict hygRecImpScrutV2 hygRecImpScrutV1 == 1

#guard match hygFile "HygRecImpScrutE"
    "module HygRecImpScrutE\n\
     def f {n : Nat} (m : Nat) : Nat := match n with | zero => m | succ k => f m end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.implicitScrutinee s))) => s == "n".toList
  | _ => false

-- 46m. Positive controls for recursion hygiene: (1) zeta-`let` defined *inside* a recursive branch
--      expands `recSelfCall`; (2) shadowing the *scrutinee* name itself (`succ n => ... f n m`)
--      remains valid because `scrutName` is replaced by `recVar`; (3) a non-recursive `match`
--      may still reference its scrutinee freely.
#guard match hygFile "HygRecOkE"
    "module HygRecOkE\n\
     def doubleAdd (n m : Nat) : Nat :=\n\
       match n with\n\
       | zero => m\n\
       | succ n => let r := doubleAdd n m in succ (succ r)\n\
       end\n\
     def idViaMatch (n : Nat) : Nat :=\n\
       match n with\n\
       | zero => n\n\
       | succ k => n\n\
       end\n\
     theorem w1 : doubleAdd 2 3 = 7 := <i> 7\n\
     theorem w2 : idViaMatch 2 = 2 := <i> 2\n" with
  | .ok rep => rep.v1Report.decls.length == 4
  | .error _ => false

-- 46n. Negative controls on the `BindingPreserved` / `ParamsBodyBindingPreserved` specifications
--      themselves (Issue #16):
--      (1) `hygD4CaptureRefuted`: a `D4`-class capture where a synthesized `natRec` IH binder `r`
--          shadows an outer `r` referenced inside the `succ` branch is provably refuted.
--      (2) `hygBugBParamsBodyRefuted`: a `Bug B`-class miscompilation where a recursive `match`
--          pattern binder `m` shadows sibling parameter `m` is provably refuted by
--          `ParamsBodyBindingPreserved` because `rb.paramIds` is pinned to the declaration's
--          top-level parameters.
theorem hygD4CaptureRefuted :
    let r : Name := ['r']
    let k : Name := ['k']
    let sc : Name := ['s', 'c']
    let t2 : List (Name × V2Slot) := [(sc, .binder 1), (r, .binder 0)]
    let t1 : List (Name × V1Tag) := [(sc, .shared 1), (r, .shared 0)]
    ¬ BindingPreserved none [] [] t2 t1
        (.matchExpr (.var sc none) none [(.pZero, .leaf .zero), (.pSucc k, .var r none)])
        (.natRec ['_'] .nat .zero k r (.var r []) (.var sc [])) := by
  intro r k sc t2 t1 hBP
  cases hBP with
  | globalApp hC2 _ _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
  | globalAppQual hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
  | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
  | matchNat _ _ hS _ =>
      cases hS with
      | varSame _ h1 =>
          have hnone : resolveV1 ((r, .v1Only) :: (k, .shared t2.length) :: t1) r = none :=
            resolveV1_cons_eq (by decide)
          rw [hnone] at h1; cases h1
      | letVarZeta h2 _ => cases h2
      | globalApp hC2 _ h2 _ _ =>
          simp only [collectV2App, collectV2AppAux, Prod.mk.injEq, V2Expr.var.injEq] at hC2
          rcases hC2 with ⟨⟨rfl, _⟩, _⟩
          cases h2
      | globalAppQual hC2 _ h2 _ =>
          simp only [collectV2App, collectV2AppAux, Prod.mk.injEq, V2Expr.var.injEq] at hC2
          rcases hC2 with ⟨⟨rfl, _⟩, _⟩
          cases h2
      | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2

theorem hygBugBParamsBodyRefuted :
    let f : Name := ['f']
    let n : Name := ['n']
    let m : Name := ['m']
    let ih : Name := ['i', 'h']
    let pn : V2Param := { mode := .explicit, name := n, ty := .leaf .nat }
    let pm : V2Param := { mode := .explicit, name := m, ty := .leaf .nat }
    let body : V2Expr :=
      .matchExpr (.var n none) none
        [(.pZero, .var m none), (.pSucc m, .app (.app (.var f none) (.var m none)) (.var m none))]
    let v1Body : SExpr :=
      .lam n .nat (.lam m .nat (.natRec ['_'] .nat (.var m []) m ih (.var ih []) (.var n [])))
    ¬ ParamsBodyBindingPreserved f [n, m] [n, m] [] [] [] [] [pn, pm] body v1Body := by
  intro f n m ih pn pm body v1Body hPB
  dsimp only [f, n, m, ih, pn, pm, body, v1Body] at hPB
  cases hPB with
  | cons _ hPB1 =>
      cases hPB1 with
      | cons _ hPB2 =>
          cases hPB2 with
          | nil hM =>
              cases hM with
              | globalApp hC2 _ _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | globalAppQual hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | matchNat _ _ hS _ =>
                  cases hS with
                  | globalApp hC2 hC1 _ _ _ =>
                      simp [collectV2App, collectV2AppAux] at hC2
                      simp [collectSApp, collectSAppAux] at hC1
                      exact absurd (hC2.1.1.trans hC1.1.1.symm) (by decide)
                  | globalAppQual _ hC1 _ _ =>
                      simp [collectSApp, collectSAppAux] at hC1
                  | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
          | nilNatRec _ _ _ _ _ _ hS _ =>
              generalize hve : SExpr.var ['i', 'h'] [] = v at hS
              cases hS with
              | elWrap _ | liftWrap _ | annWrap _ | app _ _ => cases hve
              | globalApp hC2 hC1 _ _ _ =>
                  subst hve
                  simp [collectV2App, collectV2AppAux] at hC2
                  simp [collectSApp, collectSAppAux] at hC1
                  exact absurd (hC2.1.1.trans hC1.1.1.symm) (by decide)
              | globalAppQual _ hC1 _ _ =>
                  subst hve
                  simp [collectSApp, collectSAppAux] at hC1
              | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | recSelfCall _ _ hDisj =>
                  rcases hDisj with ⟨hC2, hArgs⟩ | ⟨hC2, _⟩
                  · simp only [collectV2App, collectV2AppAux, Prod.mk.injEq] at hC2
                    rcases hC2 with ⟨_, hEq⟩; subst hEq
                    cases hArgs with
                    | consScrut _ _ hRest =>
                        cases hRest with
                        | consScrut hEq _ _ => cases hEq
                        | consParam _ hPid hRes _ =>
                            simp [lookupParamId, nameEq] at hPid
                            subst hPid
                            simp [scrutSlot, resolveV2Var, nameEq, wildcardName] at hRes
                  · simp [collectV2App, collectV2AppAux] at hC2

-- 46o. Structural-recursion root-only, scrutinee-free, and body-only activation (Issue #16
--      self-review & Bug E):
--      (1) Non-top-level recursive `match` (`succ (match n ...)`) must be rejected (otherwise
--          `f 0 = 1` and `f 1 = 1` both check with `assumptions: []`).
--      (2) Nested recursive `match` (`match m` inside `match n`) must be rejected (otherwise
--          `f 1 0 = 0` and `f 1 1 = 1` both check with `assumptions: []`).
--      (3) A free scrutinee inside a recursive `match` branch (`| zero => n`) must mean the
--          branch's constructor form (`zero` here), not the outer argument (otherwise `f 0 = 0`
--          and `f 1 = 1` both check with `assumptions: []`). Before issue #38 it was refused.
--      (4) Recursion must not activate inside a parameter type annotation (Bug E).
private def hygRecWrapperV2 : V2Module := mustParseV2
  "module HygRecWrapper\n\
   def f (n : Nat) : Nat := succ (match n with | zero => zero | succ k => f k end)\n"

private def hygRecWrapperV1 : SModule := mustParseV1
  "module HygRecWrapper\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => succ (natRec (x. Nat) zero (k ih. ih) n)\n"

#guard v1ChecksOk hygRecWrapperV1
#guard hygVerdict hygRecWrapperV2 hygRecWrapperV1 == 1
#guard match hygFile "HygRecWrapperE"
    "module HygRecWrapperE\n\
     def f (n : Nat) : Nat := succ (match n with | zero => zero | succ k => f k end)\n\
     theorem bogus : f 1 = 1 := <i> 1\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notAtBodyRoot)) => true
  | _ => false

private def hygRecNestedV2 : V2Module := mustParseV2
  "module HygRecNested\n\
   def f (n m : Nat) : Nat :=\n\
     match n with\n\
     | zero => m\n\
     | succ k => match m with | zero => f k m | succ j => f n j end\n\
     end\n"

private def hygRecNestedV1 : SModule := mustParseV1
  "module HygRecNested\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) =>\n\
       natRec (x. Nat) m (k ih0. natRec (x. Nat) ih0 (j ih1. ih1) m) n\n"

#guard v1ChecksOk hygRecNestedV1
#guard hygVerdict hygRecNestedV2 hygRecNestedV1 == 1
#guard match hygFile "HygRecNestedE"
    "module HygRecNestedE\n\
     def f (n m : Nat) : Nat :=\n\
       match n with\n\
       | zero => m\n\
       | succ k => match m with | zero => f k m | succ j => f n j end\n\
       end\n\
     theorem bogus : f 1 1 = 1 := <i> 1\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

private def hygRecScrutFreeV2 : V2Module := mustParseV2
  "module HygRecScrutFree\n\
   def f (n : Nat) : Nat := match n with | zero => n | succ k => f k end\n"

private def hygRecScrutFreeV1 : SModule := mustParseV1
  "module HygRecScrutFree\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Nat) n (k ih. ih) n\n"

#guard v1ChecksOk hygRecScrutFreeV1
#guard hygVerdict hygRecScrutFreeV2 hygRecScrutFreeV1 == 1
private def hygRecScrutFreeFaithfulV1 : SModule := mustParseV1
  "module HygRecScrutFree\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Nat) zero (k ih. ih) n\n"

#guard v1ChecksOk hygRecScrutFreeFaithfulV1
#guard hygVerdict hygRecScrutFreeV2 hygRecScrutFreeFaithfulV1 == 0
#guard match hygFile "HygRecScrutFreeE"
    "module HygRecScrutFreeE\n\
     def f (n : Nat) : Nat := match n with | zero => n | succ k => f k end\n\
     theorem bogus : f 1 = 1 := <i> 1\n" with
  | .error (.certErr (.v1Err _)) => true
  | _ => false
#guard match hygFile "HygRecScrutFreeOk"
    "module HygRecScrutFreeOk\n\
     def f (n : Nat) : Nat := match n with | zero => n | succ k => f k end\n\
     theorem computes : f 1 = 0 := <i> 0\n" with
  | .ok rep => rep.v1Report.decls.length == 2
  | .error _ => false

private def hygRecParamTyV2 : V2Module := mustParseV2
  "module HygRecParamTy\n\
   def f (n : Nat) (p : match n with | zero => zero | succ k => f k p end = zero) : Nat := zero\n"

private def hygRecParamTyV1 : SModule := mustParseV1
  "module HygRecParamTy\n\
   def f : Pi (n : Nat) -> Pi (p : PathP (_. Nat) (natRec (x. Nat) zero (k ih. ih) n) zero) -> Nat :=\n\
     fun (n : Nat) => fun (p : PathP (_. Nat) (natRec (x. Nat) zero (k ih. ih) n) zero) => zero\n"

#guard v1ChecksOk hygRecParamTyV1
#guard hygVerdict hygRecParamTyV2 hygRecParamTyV1 == 2
#guard match hygFile "HygRecParamTyE"
    "module HygRecParamTyE\n\
     def f (n : Nat) (p : match n with | zero => zero | succ k => f k p end = zero) : Nat := zero\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ _)) => true
  | .error (.elabErr (.unknownName _ _ _ _)) => true
  | _ => false

/-! ## 47. Same-head argument rule (`M10.0u`, defect `D12`) -/

-- When comparing two unfoldings gets stuck and both sides apply one transparent global, the
-- unifier unifies the arguments instead (`unifySameHeadArgs?` in `Unify.lean`). Each case below
-- fails on exactly one wrong variant of the rule, measured on 2026-11-26 (research log): no rule
-- (47a), heads compared as written (47b, 47c), an argument result kept although it postponed a
-- constraint (47d), arguments tried before the unfoldings (47e). 47g pins the incompleteness the
-- rule accepts. Every accepting case carries a witness theorem that pins the solution chosen.
private def shFiles (files : List (String × String)) : ModulePath → Option String :=
  fun k => (files.find? (fun p => p.1 == k)).map Prod.snd

private def shCheck (files : List (String × String)) (root : String) :
    Except V2FrontErr CheckV2Report :=
  checkV2Files (shFiles files) root 128

private def shAccepted (files : List (String × String)) (root : String) : Bool :=
  match shCheck files root with
  | .ok rep => rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

/-- The elaborator succeeded and the kernel rejected declaration `decl` with error `e`. A false
    witness fails at its left path boundary; a wrong implicit solution fails as a type mismatch. -/
private def shKernelRejects (files : List (String × String)) (root decl : String)
    (e : Feijoa.Kernel.KernelError) : Bool :=
  match shCheck files root with
  | .error (.certErr (.v1Err (.kernelError _ _ d e'))) => d == decl.toList && e' == e
  | _ => false

private def shAddIsU (m : String) : String :=
  "module " ++ m ++ "\n\
   def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
   def IsU (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x\n\
   def opOf {op : Nat -> Nat -> Nat} (h : IsU op) : Nat -> Nat -> Nat := op\n"

-- 47a. The defect itself: an implicit operation inferred from a hypothesis at a concrete
--      instance. `IsU ?op` against `IsU add` unfolds to `?op zero x` against `x`, which loses
--      `?op`. `fun a b => b` also satisfies `IsU`, so the witness pins the written `add`.
#guard shAccepted [("ShA", shAddIsU "ShA" ++
    "def natU : IsU add := fun x => <i> x\n\
     def useU {op : Nat -> Nat -> Nat} (h : IsU op) : IsU op := h\n\
     def t : IsU add := useU natU\n\
     def two : Nat := opOf natU (succ zero) (succ zero)\n\
     theorem w : two = succ (succ zero) := <i> succ (succ zero)\n")] "ShA"
#guard shKernelRejects [("ShAf", shAddIsU "ShAf" ++
    "def natU : IsU add := fun x => <i> x\n\
     def two : Nat := opOf natU (succ zero) (succ zero)\n\
     theorem w : two = succ zero := <i> succ zero\n")] "ShAf" "w"
    .leftBoundaryMismatch

-- 47b. Heads are resolved before they are compared: `ShB.IsU ShB.add` (qualified, in the hypothesis)
--      against `IsU ?op` (unqualified, in `opOf`). Comparing the heads as written fails here.
#guard shAccepted [("ShB", shAddIsU "ShB" ++
    "def natU : ShB.IsU ShB.add := fun x => <i> x\n\
     def two : Nat := opOf natU (succ zero) (succ zero)\n\
     theorem w : two = succ (succ zero) := <i> succ (succ zero)\n")] "ShB"

-- 47c. The same across modules: the client names the library's definitions with their module.
#guard shAccepted
    [("ShCLib", shAddIsU "ShCLib"),
     ("ShC", "module ShC\n\
       import ShCLib\n\
       def natU : ShCLib.IsU ShCLib.add := fun x => <i> x\n\
       def two : Nat := opOf natU (succ zero) (succ zero)\n\
       theorem w : two = succ (succ zero) := <i> succ (succ zero)\n")] "ShC"

-- 47d. Fallback: the unfoldings get stuck (`match ?m` against `zero`) and the arguments disagree
--      (`zero` against `succ zero`), so the argument attempt is dropped and the stuck constraint
--      is kept. It resolves once `q` fixes `?m := succ zero`. Keeping the partial argument result
--      would have committed `?m := zero` and failed in the kernel.
private def shFallback (m witness : String) : String :=
  "module " ++ m ++ "\n\
   def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n\
   def Q2 (x y : Nat) : U 0 := Path Nat (match x with | zero => zero | succ k => k end) (pred y)\n\
   def useQ2 {m : Nat} (h : Q2 m zero) (p : Path Nat m (succ zero)) : Nat := m\n\
   def t (h0 : Q2 zero (succ zero)) (q : Path Nat (succ zero) (succ zero)) : Nat := useQ2 h0 q\n\
   theorem w (h0 : Q2 zero (succ zero)) (q : Path Nat (succ zero) (succ zero)) : t h0 q = " ++
    witness ++ " := <i> " ++ witness ++ "\n"
#guard shAccepted [("ShD", shFallback "ShD" "succ zero")] "ShD"
#guard shKernelRejects [("ShDf", shFallback "ShDf" "zero")] "ShDf" "w" .leftBoundaryMismatch

-- 47e. Unfolding first: when the unfoldings agree, the arguments are never compared. `K` ignores
--      its argument and `mulZ zero x` computes it away, so `?m := zero` from the arguments would
--      be wrong; `q` fixes `?m := succ zero`. Trying the arguments first rejects both files.
#guard shAccepted [("ShE1", "module ShE1\n\
    def K (x : Nat) : U 0 := Nat\n\
    def useK {m : Nat} (h : K m) (p : Path Nat m (succ zero)) : Nat := m\n\
    def t (n : K zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useK n q\n\
    theorem w (n : K zero) (q : Path Nat (succ zero) (succ zero)) : t n q = succ zero := <i> succ zero\n")] "ShE1"
#guard shAccepted [("ShE2", "module ShE2\n\
    def mulZ (a b : Nat) : Nat := match a with | zero => zero | succ k => b end\n\
    def Q (x : Nat) : U 0 := Path Nat (mulZ zero x) zero\n\
    def useQ {m : Nat} (h : Q m) (p : Path Nat m (succ zero)) : Nat := m\n\
    def t (h : Q zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useQ h q\n\
    theorem w (h : Q zero) (q : Path Nat (succ zero) (succ zero)) : t h q = succ zero := <i> succ zero\n")] "ShE2"

-- 47f. Level arguments that disagree make the argument attempt fail. `KL` is stuck on `x`, so the
--      unfoldings postpone `match ?m` against `zero` and the arguments are tried: they would
--      solve `?m := zero`, but `KL.{1}` against `KL.{0}` postpones a level constraint, so that
--      attempt is discarded and `q` solves `?m := succ zero`. Keeping the attempt (dropping the
--      `postponedLvls` check in `unifySameHeadArgs?`) makes `q` fail. (Until the PR #1 review
--      `KL` ignored `x`, the unfoldings agreed and the rule was never reached.)
#guard shAccepted [("ShF", "module ShF\n\
    def KL.{u} (x : Nat) : U 0 := Path Nat (match x with | zero => zero | succ k => k end) zero\n\
    def useKL {m : Nat} (h : KL.{0} m) (p : Path Nat m (succ zero)) : Nat := m\n\
    def t (n : KL.{1} zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useKL n q\n\
    theorem w (n : KL.{1} zero) (q : Path Nat (succ zero) (succ zero)) : t n q = succ zero := <i> succ zero\n")] "ShF"

-- 47g. Accepted incompleteness, pinned so that a change is noticed. `P` is not injective
--      (`P zero` and `P (succ zero)` agree), the unfoldings get stuck inside `pred ?m`, and the
--      nested argument attempt commits `?m := zero` before `q` asks for `succ zero`. The unifier
--      without the rule accepted this file; `@useP (succ zero)` is the workaround. An ambiguous
--      implicit that nothing determines is still reported, not guessed.
private def shNonInjective (m call : String) : String :=
  "module " ++ m ++ "\n\
   def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n\
   def P (n : Nat) : U 0 := Path Nat (pred n) zero\n\
   def useP {m : Nat} (h : P m) (p : Path Nat m (succ zero)) : Nat := m\n\
   def t (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : Nat := " ++ call ++ "\n"
#guard shKernelRejects [("ShG1", shNonInjective "ShG1" "useP h0 q")] "ShG1" "t" .typeMismatch
#guard shAccepted [("ShG2", shNonInjective "ShG2" "@useP (succ zero) h0 q")] "ShG2"
#guard match shCheck [("ShG3", "module ShG3\n\
    def K (x : Nat) : U 0 := Nat\n\
    def useK {m : Nat} (h : K m) : Nat := m\n\
    def t (n : K zero) : Nat := useK n\n")] "ShG3" with
  | .error (.elabErr (.unsolvedMeta _ d _ _)) => d == "t".toList
  | _ => false

-- 47h. The rule unifies level arguments: `opOfL natU` must solve both `?op := add` and the level
--      `?u := 0` of `IsUL.{?u} ?op` against `IsUL.{0} add`. Nothing else mentions `u`, so without the
--      level fold the file fails with `UNSOLVED_LEVEL_META`; the witness pins `?op := add`.
#guard shAccepted [("ShH", "module ShH\n\
    def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
    def IsUL.{u} (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x\n\
    def natU : IsUL.{0} add := fun x => <i> x\n\
    def opOfL.{u} {op : Nat -> Nat -> Nat} (h : IsUL.{u} op) : Nat -> Nat -> Nat := op\n\
    def two : Nat := opOfL natU (succ zero) (succ zero)\n\
    theorem w : two = succ (succ zero) := <i> succ (succ zero)\n")] "ShH"

-- 47i. Nesting depth costs polynomial time (PR #1 review). `wrap` and `Box` are transparent
--      wrappers nested 30 deep. Each check would take `2^30` steps without the bound on same-head
--      retries (`sameHeadRetries`; the implicit `f` is stuck at the bottom of `ShI1`) or with the
--      eager alternatives `checkV2AppSpine` had (`ShI2`, `ShI3`); either regression makes this
--      section run for hours instead of seconds. A meta-free mismatch at this depth is still
--      exponential in the kernel's conversion (defect `D18`), so it is not tested here.
private def shNest (k : Nat) (x : String) : String :=
  "(" ++ String.join (List.replicate k "wrap (") ++ x ++ String.join (List.replicate k ")") ++ ")"
private def shNestBox (k : Nat) (x : String) : String :=
  "(" ++ String.join (List.replicate k "Box (") ++ x ++ String.join (List.replicate k ")") ++ ")"
#guard match shCheck [("ShI1", "module ShI1\n\
    def wrap (x : Nat) : Nat := succ x\n\
    def useK {f : Nat -> Nat} (q : Path Nat " ++ shNest 30 "f zero" ++ " " ++ shNest 30 "zero" ++ ") : Nat := zero\n\
    def t (q0 : Path Nat " ++ shNest 30 "succ zero" ++ " " ++ shNest 30 "zero" ++ ") : Nat := useK q0\n")] "ShI1" with
  | .error (.elabErr (.unsolvedMeta _ d _ _)) => d == "t".toList
  | _ => false
#guard shAccepted [("ShI2", "module ShI2\n\
    def wrap (x : Nat) : Nat := succ x\n\
    theorem t : Path Nat " ++ shNest 30 "zero" ++ " " ++ shNest 30 "zero" ++ " := <i> " ++ shNest 30 "zero" ++ "\n")] "ShI2"
#guard shAccepted [("ShI3", "module ShI3\n\
    def Box (A : U 0) : U 0 := cSigma (_ : A) * cNat 0\n\
    theorem t : Path (U 0) " ++ shNestBox 30 "cNat 0" ++ " " ++ shNestBox 30 "cNat 0" ++ " := <i> " ++ shNestBox 30 "cNat 0" ++ "\n")] "ShI3"


/-! ## 48. Numeric literals (`M10.0n`, issue #9) -/

-- A decimal numeral in term position is a `Nat` literal (`docs/design/numerals.md`). The kernel
-- evaluates recursion with motive `Nat` over literals when a side of a comparison is a literal, so
-- arithmetic is checked at a fuel that unary numerals of the same values exhaust.
private def litAdd (m : String) : String :=
  "module " ++ m ++ "\n\
   def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
   def mul (m n : Nat) : Nat := match m with | zero => zero | succ k => add n (mul k n) end\n\
   def pow (n m : Nat) : Nat := match m with | zero => 1 | succ k => mul n (pow n k) end\n"

-- 48a. Arithmetic on literals, and 2^10 at fuel 128 (the unary version needs more than 1024).
#guard shAccepted [("LitA", litAdd "LitA" ++
    "theorem t : add 3 4 = 7 := <i> 7\n\
     theorem p : pow 2 10 = 1024 := <i> 1024\n")] "LitA"
-- 48b. A false equation is rejected by the kernel at its left boundary, not accepted by evaluation.
#guard shKernelRejects [("LitB", litAdd "LitB" ++ "theorem t : pow 2 10 = 1023 := <i> 1023\n")] "LitB" "t"
    .leftBoundaryMismatch
-- 48c. A literal equals its unary numeral and `succ` of its predecessor, in both orders.
#guard shAccepted [("LitC", litAdd "LitC" ++
    "theorem u : 3 = succ (succ (succ zero)) := <i> 3\n\
     theorem v : succ (succ (succ zero)) = 3 := <i> succ (succ (succ zero))\n\
     theorem w : succ 9 = 10 := <i> 10\n\
     theorem z : 0 = zero := <i> zero\n")] "LitC"
-- 48d. `natRec` on a literal reduces during elaboration and in the kernel: a dependent motive
--      over a literal computes to `Unit`.
#guard shAccepted [("LitD", litAdd "LitD" ++
    "def leq (n : Nat) : Nat -> U 0 := match n with | zero => fun m => Unit | succ k => fun m => match m return (_. U 0) with | zero => Empty | succ j => leq k j end end\n\
     theorem l : leq 3 5 := tt\n")] "LitD"
-- 48e. Digits in dimension and level slots keep their meaning.
#guard shAccepted [("LitE",
    "module LitE\n\
     theorem ends (p : Path Nat 0 1) : Path Nat (p @ 0) (p @ 1) := <i> p @ i\n\
     def idU (A : U 0) : U 0 := A\n\
     def constN.{u} (A : U u) (n : Nat) : Nat := n\n\
     theorem lvl : constN.{0} Unit 3 = 3 := <i> 3\n")] "LitE"

-- 48f. The validator relates a literal only to the same literal: a `V1` statement whose numeral
--      is written `succ 2` where the source has `3` is a statement mismatch.
private def v2LitMod : V2Module :=
  { name := mkMod "TamperLit"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         params := []
         retTy := .path (.leaf .nat) (.leaf (.natLit 3)) (.leaf (.natLit 3))
         body := some (.plam (mkName "i") (.leaf (.natLit 3))) }] }

private def v1TamperedLitMod : SModule :=
  { name := mkMod "TamperLit"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         ty := .pathP (mkName "_") .nat (.succ (.natLit 2)) (.succ (.natLit 2))
         body := some (.plam (mkName "i") (.natLit 3)) }] }

example :
    checkV2ModMatches 64 [] v2LitMod v1TamperedLitMod =
      .error (.stmtMismatch (mkMod "TamperLit") (mkName "t") ⟨1, 1⟩) := rfl

-- 48g. A numeral ends at a token boundary: `2n` is a lexical error, `2 n` two tokens.
#guard (match lexV2Chars "add 2n 3".toList with | .error (.unexpectedChar _ 'n') => true | _ => false)
#guard (match lexV2Chars "add 2 n 3".toList with | .ok _ => true | _ => false)

/-! ## 49. `V2` Frontend Hardening: `D13`, `D14`, Cofibration `forall` α-Equivalence & Unbounded Fresh Names (Issues #7, #8, #20, #21, #29) -/

-- 49a. Issue #8 (`D14`): `fst p x` and `snd p x` apply projections to arguments without parentheses,
--      and parse errors do not claim "in V1 syntax".
#guard shAccepted [("ProjApp",
    "module ProjApp\n\
     def applyFst (p : (Nat -> Nat) * Nat) (x : Nat) : Nat := fst p x\n\
     def applySnd (p : Nat * (Nat -> Nat)) (x : Nat) : Nat := snd p x\n\
     def applyTwo (p : (Nat -> Nat -> Nat) * Nat) (x y : Nat) : Nat := fst p x y\n\
     def pathFst (p : Path Nat 0 0 * Nat) : Nat := fst p @ 0\n\
     theorem eqFst (p : (Nat -> Nat) * Nat) (x : Nat) : fst p x = (fst p) x := <i> fst p x\n")] "ProjApp"

#guard match checkV2Files (fun m => if m == "BadTok" then some "module BadTok\ndef x : Nat := )\n" else none) "BadTok" 64 with
  | .error e =>
      let msg := (diagnosticOfV2FrontErr e).message
      (msg.splitOn "unexpected token").length >= 2 &&
      (msg.splitOn "in V1 syntax").length == 1
  | .ok _ => false

-- 49b. Issue #7 (`D13`): `a = b` in type-valued (code-position) definitions, plus adversarial controls.
#guard shAccepted [("EqCode",
    "module EqCode\n\
     def IsRefl.{u} (X : U u) (x : X) : U u := x = x\n\
     def IsReflRefl.{u} (X : U u) (x : X) : IsRefl.{u} X x := <i> x\n\
     def AntiSym.{u} (X : U u) (R : X -> X -> U u) : U u := Pi (x y : X) -> R x y -> R y x -> x = y\n\
     def EqNat (a b : Nat) : U 0 := a = b\n\
     theorem eqNatRefl (n : Nat) : EqNat n n := <i> n\n")] "EqCode"

-- Adversarial `D13` control #1: wrong code carrier (`cBool 0` instead of `cNat 0`) rejected by kernel.
private def advEqCodeWrongCarrierV2 : V2Module := mustParseV2
  "module AdvEqCodeCarrier\n\
   def f : U 0 := zero = zero\n"
private def advEqCodeWrongCarrierV1 : SModule := mustParseV1
  "module AdvEqCodeCarrier\n\
   def f : U 0 := cPathP (_. cBool 0) zero zero\n"
#guard match checkV2ValidatedModules 64 [advEqCodeWrongCarrierV2] [advEqCodeWrongCarrierV1] with
  | .error (.v1Err (.kernelError _ _ _ _)) => true
  | _ => false

-- Adversarial `D13` control #2: non-constant code carrier (`i` free in carrier) rejected by validator!
private def advEqCodeFreeDimV2 : V2Module := mustParseV2
  "module AdvEqCodeFreeDim\n\
   def f (A : Path (U 0) (cNat 0) (cNat 0)) : U 0 := zero = zero\n"
private def advEqCodeFreeDimV1 : SModule := mustParseV1
  "module AdvEqCodeFreeDim\n\
   def f : Pi (A : PathP (_. U 0) (cNat 0) (cNat 0)) -> U 0 :=\n\
     fun (A : PathP (_. U 0) (cNat 0) (cNat 0)) => cPathP (i. A @ i) zero zero\n"
#guard v1ChecksOk advEqCodeFreeDimV1
#guard match checkV2ValidatedModules 64 [advEqCodeFreeDimV2] [advEqCodeFreeDimV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 49c. Issues #20 & #29(3, 3b): cofibration `forall`-binder α-equivalence & capture-avoiding emission.
#guard shAccepted [("CofForall",
    "module CofForall\n\
     def f (x : Nat) : Nat := hcom Nat 0 1 [forall j. j = 0 \\/ j = 1 -> k. x] x\n\
     def g (p : Path Nat 0 0) : Path Nat 0 0 :=\n\
       <_q1> hcom Nat 0 1 [forall j. _q1 = 0 \\/ _q1 = 1 -> k. p @ _q1] (p @ _q1)\n\
     def h (p : Path Nat 0 0) : Path Nat 0 0 :=\n\
       <_q1> hcom Nat 0 1 [forall j. j = 0 \\/ _q1 = 0 -> k. p @ _q1] (p @ _q1)\n")] "CofForall"

-- Direct unit check of `ecofToSCof` avoiding outer `_q1` and round-tripping through `scofToECof`.
#guard
  let dNames : List Name := [mkName "_q1"]
  let e : ECof := .all (.eq (.var 1) .zero)
  scofToECof dNames (ecofToSCof dNames e) == some e

-- Adversarial #20 capture control: `forall j. i = 0` vs `forall i. i = 0` MUST be rejected!
#guard scofAlphaEq []
  (.all (mkName "j") (.eq (.var (mkName "i")) .zero))
  (.all (mkName "i") (.eq (.var (mkName "i")) .zero)) == false

-- Adversarial #20 wildcard control: `forall _. _ = 0` vs `forall j. j = 0` MUST be rejected!
#guard scofAlphaEq []
  (.all (mkName "_") (.eq (.var (mkName "_")) .zero))
  (.all (mkName "j") (.eq (.var (mkName "j")) .zero)) == false

-- Adversarial #20 validator control: tampered `forall` body in `hcom` rejected as `bodyMismatch`.
private def advCofCaptureV2 : V2Module := mustParseV2
  "module AdvCofCap\n\
   def f (p : Path Nat zero zero) : Path Nat zero zero :=\n\
     <i> hcom Nat 0 1 [forall j. i = 0 -> k. p @ i] (p @ i)\n"
private def advCofCaptureV1 : SModule := mustParseV1
  "module AdvCofCap\n\
   def f : Pi (p : PathP (_. Nat) zero zero) -> PathP (_. Nat) zero zero :=\n\
     fun (p : PathP (_. Nat) zero zero) => <i> hcom Nat 0 1 [forall i. i = 0 -> k. p @ i] (p @ i)\n"
#guard v1ChecksOk advCofCaptureV1
#guard match checkV2ValidatedModules 64 [advCofCaptureV2] [advCofCaptureV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 49d. Issues #21 & #29(4): unbounded pigeonhole fresh-name search survives >128 colliding globals `_w0`..`_w128`.
private def manyWildGlobalsSrc : String :=
  let defs := (List.range 129).map fun k => s!"def _w{k} : Nat := zero\n"
  "module ManyWild\n" ++ String.join defs ++
  "def useLast : Nat -> Nat := fun _ => _w128\n"

#guard shAccepted [("ManyWild", manyWildGlobalsSrc)] "ManyWild"

-- 49e. Issue #21: V2 elaborator respects caller fuel and returns `.outOfFuel` (never a
-- misleading `.expectedPi` fallback) when an alias chain exceeds the budget.
private def aliasChainSrc (depth : Nat) : String :=
  let chain := (List.range depth).map fun k => s!"def a{k + 1} : U 0 := a{k}\n"
  "module AliasChain\n" ++
  "def a0 : U 0 := Nat -> Nat\n" ++
  String.join chain ++
  s!"def f (x : El a{depth}) : Nat := x zero\n"

#guard match checkV2Files (fun m => if m == "AliasChain" then some (aliasChainSrc 18) else none) "AliasChain" 10 with
  | .error (.elabErr (.outOfFuel _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "AliasChain" then some (aliasChainSrc 18) else none) "AliasChain" 64 with
  | .ok _ => true
  | _ => false

-- 49f. Issue #38: inside a recursive `match`, the scrutinee means the branch's constructor form
--      (`n` is `zero` / `succ k`, `xs` is `nil` / `cons h t`). `fact 4 = 24` checks and
--      `fact 4 = 256` does not; before the fix the definition was refused, and before #26 the
--      scrutinee was read as the outer argument, so `fact 4 = 256` checked.
private def scrutArith : String :=
  "def add (m n : Nat) : Nat := match n with | zero => m | succ k => succ (add m k) end\n\
   def mul (m n : Nat) : Nat := match n with | zero => zero | succ k => add m (mul m k) end\n\
   def fact (n : Nat) : Nat := match n with | zero => 1 | succ k => mul n (fact k) end\n"

private def scrutFile (name body : String) : Except V2FrontErr CheckV2Report :=
  hygFile name ("module " ++ name ++ "\n" ++ scrutArith ++ body)

private def scrutOk (name body : String) : Bool :=
  match scrutFile name body with
  | .ok _ => true
  | .error _ => false

private def scrutKernelRejects (name body : String) : Bool :=
  match scrutFile name body with
  | .error (.certErr (.v1Err _)) => true
  | _ => false

#guard scrutOk "ScrutFact" "theorem t0 : fact 0 = 1 := <i> 1\ntheorem t4 : fact 4 = 24 := <i> 24\n"
#guard scrutKernelRejects "ScrutFactBad" "theorem t : fact 4 = 256 := <i> 256\n"
#guard scrutOk "ScrutTri"
  "def tri (n : Nat) : Nat := match n with | zero => n | succ k => add n (tri k) end\n\
   theorem t : tri 4 = 10 := <i> 10\n"
#guard scrutKernelRejects "ScrutTriBad"
  "def tri (n : Nat) : Nat := match n with | zero => n | succ k => add n (tri k) end\n\
   theorem t : tri 4 = 14 := <i> 14\n"

-- A polymorphic list: `xs` in the `cons` branch is `cons h t`, at the element type of the list.
private def scrutRep : String :=
  "def rep.{u} {A : U u} (xs : List A) : List (List A) :=\n\
     match xs with | nil => nil | cons h t => cons xs (rep t) end\n"
#guard scrutOk "ScrutRep" (scrutRep ++
  "theorem t : rep (cons 1 (cons 2 nil)) = cons (cons 1 (cons 2 nil)) (cons (cons 2 nil) nil) :=\n\
     <i> cons (cons 1 (cons 2 nil)) (cons (cons 2 nil) nil)\n")
#guard scrutKernelRejects "ScrutRepBad" (scrutRep ++
  "theorem t : rep (cons 1 (cons 2 nil)) = cons (cons 1 (cons 2 nil)) (cons (cons 1 (cons 2 nil)) nil) :=\n\
     <i> cons (cons 1 (cons 2 nil)) (cons (cons 1 (cons 2 nil)) nil)\n")

-- A pattern binder that reuses the scrutinee's name shadows it, as before.
#guard scrutOk "ScrutShadow"
  "def g (n : Nat) : Nat := match n with | zero => n | succ n => succ (g n) end\n\
   def s (xs : List Nat) : Nat := match xs with | nil => 0 | cons h xs => succ (s xs) end\n\
   theorem tg : g 3 = 3 := <i> 3\n\
   theorem ts : s (cons 7 (cons 8 nil)) = 2 := <i> 2\n"

-- In a recursive branch, an inner binder named like a pattern binder would capture the
-- constructor form: refused.
#guard match scrutFile "ScrutCapture"
    "def c (n : Nat) : Nat :=\n\
       match n with | zero => 0 | succ k => add ((fun (k : Nat) => n) 7) (c k) end\n" with
  | .error (.elabErr (.nameCapture _ _ _ _)) => true
  | _ => false

-- PR #40 review. A non-recursive `match` keeps reading the scrutinee as the argument, as on `main`:
-- the value is the same there, and another parameter's type may mention it (`p` below). So these
-- definitions, which use the scrutinee next to a dependent parameter or under `_` / repeated
-- pattern binders, still check. The no-self-call `c` from above now computes as written.
#guard scrutOk "ScrutNonRec"
  "def useP (n : Nat) (p : Path Nat n zero) : Sigma (x : Nat) * Path Nat x zero :=\n\
     match n with | zero => (n, p) | succ k => (n, p) end\n\
   def wildScrut (n : Nat) : Nat := match n with | zero => 0 | succ _ => n end\n\
   def wildList (xs : List Nat) : List Nat := match xs with | nil => nil | cons _ _ => xs end\n\
   def dupPats (xs : List Nat) : List Nat := match xs with | nil => nil | cons h h => xs end\n\
   def c (n : Nat) : Nat := match n with | zero => 0 | succ k => (fun (k : Nat) => n) 7 end\n\
   theorem tw : wildScrut 3 = 3 := <i> 3\n\
   theorem tl : wildList (cons 1 nil) = cons 1 nil := <i> cons 1 nil\n\
   theorem td : dupPats (cons 1 nil) = cons 1 nil := <i> cons 1 nil\n\
   theorem tc : c 3 = 3 := <i> 3\n"
#guard scrutKernelRejects "ScrutNonRecBad" "def c (n : Nat) : Nat := match n with | zero => 0 | succ k => (fun (k : Nat) => n) 7 end\n\
   theorem tc : c 3 = 7 := <i> 7\n"

-- In a recursive branch that uses the scrutinee, `_` or a repeated pattern binder cannot name the
-- constructor form: refused with its own diagnostic, not a misleading `UNKNOWN_NAME` or
-- `NAME_CAPTURE`. The same binders are fine when the branch does not use the scrutinee.
#guard match scrutFile "ScrutWildRec"
    "def recWildHead (xs : List Nat) : List (List Nat) :=\n\
       match xs with | nil => nil | cons _ t => cons xs (recWildHead t) end\n" with
  | .error (.elabErr (.scrutNeedsNamedBinders _ _ _ n)) => n == "xs".toList
  | _ => false
#guard match scrutFile "ScrutDupRec"
    "def recDup (xs : List Nat) : List (List Nat) :=\n\
       match xs with | nil => nil | cons h h => cons xs (recDup h) end\n" with
  | .error (.elabErr (.scrutNeedsNamedBinders _ _ _ n)) => n == "xs".toList
  | _ => false
#guard scrutOk "ScrutWildUnused"
  "def len (xs : List Nat) : Nat := match xs with | nil => 0 | cons _ t => succ (len t) end\n\
   theorem t : len (cons 5 (cons 6 nil)) = 2 := <i> 2\n"

-- The verified validator and the binding spec carry the same condition (`scrutBindersOk`).
private def scrutUseXs : V2Expr := .binOp .cons (.var "xs".toList none) (.var "t".toList none)
#guard scrutBindersOk "xs".toList ["h".toList, "t".toList] scrutUseXs
#guard !scrutBindersOk "xs".toList ["_".toList, "t".toList] scrutUseXs
#guard !scrutBindersOk "xs".toList ["h".toList, "h".toList] scrutUseXs
#guard scrutBindersOk "xs".toList ["h".toList, "xs".toList] scrutUseXs
#guard scrutBindersOk "xs".toList ["_".toList, "t".toList] (.var "t".toList none)

-- A self-call on the scrutinee itself (Bug G's `f n j`) is `f (succ k) j`: not structural.
#guard match scrutFile "ScrutSelf"
    "def f (n j : Nat) : Nat := match n with | zero => j | succ k => f n j end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false

-- The validator relates the scrutinee only to the constructor form: a `V1` step that reads `n` as
-- the outer argument is kernel-valid (it computes `fact 4 = 256`) and is a `bodyMismatch`.
private def scrutFactV2 : V2Module := mustParseV2 ("module ScrutFactVal\n" ++ scrutArith)

private def scrutFactV1 (stepHead : String) : SModule := mustParseV1
  ("module ScrutFactVal\n\
    def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
      fun (m : Nat) => fun (n : Nat) => natRec (x. Nat) m (k ih. succ ih) n\n\
    def mul : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
      fun (m : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k ih. add m ih) n\n\
    def fact : Pi (n : Nat) -> Nat :=\n\
      fun (n : Nat) => natRec (x. Nat) 1 (k ih. mul " ++ stepHead ++ " ih) n\n")

#guard v1ChecksOk (scrutFactV1 "(succ k)") && v1ChecksOk (scrutFactV1 "n")
#guard hygVerdict scrutFactV2 (scrutFactV1 "(succ k)") == 0
#guard hygVerdict scrutFactV2 (scrutFactV1 "n") == 1
#guard hygVerdict scrutFactV2 (scrutFactV1 "k") == 1

-- 49g. Issue #35: top-level `let` above a root recursive `match` (zeta-expanded and beta-shared),
--      adversarial scrutinee-smuggling rejections, and specific `NonStructuralReason` diagnostics.
-- Positive controls: zeta-expanded (`q`), beta-shared (`q2`), unused (`q3`), chained (`q4`), and
-- List recursion under top-level `let` (`qL`).
#guard scrutOk "RootLetZeta"
  "def q (n : Nat) : Nat := let z := zero in match n with | zero => z | succ k => q k end\n\
   theorem t : q 3 = 0 := <i> 0\n"
#guard scrutKernelRejects "RootLetZetaBad"
  "def q (n : Nat) : Nat := let z := zero in match n with | zero => z | succ k => q k end\n\
   theorem t : q 3 = 1 := <i> 1\n"
#guard scrutOk "RootLetBeta"
  "def q2 (n : Nat) : Nat := let z := 1 in match n with | zero => z | succ k => add z (q2 k) end\n\
   theorem t : q2 2 = 3 := <i> 3\n"
#guard scrutKernelRejects "RootLetBetaBad"
  "def q2 (n : Nat) : Nat := let z := 1 in match n with | zero => z | succ k => add z (q2 k) end\n\
   theorem t : q2 2 = 2 := <i> 2\n"
#guard scrutOk "RootLetUnused"
  "def q3 (n : Nat) : Nat := let z := zero in match n with | zero => zero | succ k => q3 k end\n\
   theorem t : q3 3 = 0 := <i> 0\n"
#guard scrutOk "RootLetChain"
  "def q4 (n : Nat) : Nat := let a := zero in let b := succ a in match n with | zero => b | succ k => add b (q4 k) end\n\
   theorem t : q4 2 = 3 := <i> 3\n"
#guard scrutOk "RootLetList"
  "def qL (xs : List Nat) : Nat := let z := 1 in match xs with | nil => z | cons h t => add z (qL t) end\n\
   theorem t : qL (cons 0 (cons 0 nil)) = 3 := <i> 3\n"
#guard scrutOk "RootLetImpAt"
  "def f {n : Nat} (m : Nat) : Nat := match n with | zero => m | succ k => @f k m end\n\
   theorem t : @f 2 5 = 5 := <i> 5\n"

-- Adversarial soundness controls: a top-level `let` above a recursive `match` must NOT mention
-- the scrutinee free (directly or transitively), otherwise `qBad 1 = 1` would check with `[]`.
#guard match scrutFile "RootLetScrutDirect"
    "def qBad (n : Nat) : Nat := let z := n in match n with | zero => z | succ k => qBad k end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.outerLetUsesScrutinee s))) => s == "n".toList
  | _ => false
#guard match scrutFile "RootLetScrutChain"
    "def qChain (n : Nat) : Nat := let a := n in let b := succ a in match n with | zero => b | succ k => qChain k end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.outerLetUsesScrutinee s))) => s == "n".toList
  | _ => false
#guard match scrutFile "RootLetShadowParam"
    "def qSh (n : Nat) : Nat := let n := zero in match n with | zero => zero | succ k => qSh k end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.outerLetShadows nm))) => nm == "n".toList
  | _ => false

-- Validator negative controls: kernel-valid `V1` terms that smuggle outer `n` through a root `let`
-- (both zeta and beta forms) are rejected as `bodyMismatch` (`hygVerdict == 1`).
private def rootLetSmuggleV2 : V2Module := mustParseV2
  "module RootLetSmuggle\n\
   def qBad (n : Nat) : Nat := let z := n in match n with | zero => z | succ k => qBad k end\n"
private def rootLetSmuggleZetaV1 : SModule := mustParseV1
  "module RootLetSmuggle\n\
   def qBad : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (x. Nat) n (k ih. ih) n\n"
private def rootLetSmuggleBetaV1 : SModule := mustParseV1
  "module RootLetSmuggle\n\
   def qBad : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => ((fun (z : Nat) => natRec (x. Nat) z (k ih. ih) n) : Pi (z : Nat) -> Nat) n\n"
#guard v1ChecksOk rootLetSmuggleZetaV1 && v1ChecksOk rootLetSmuggleBetaV1
#guard hygVerdict rootLetSmuggleV2 rootLetSmuggleZetaV1 == 1
#guard hygVerdict rootLetSmuggleV2 rootLetSmuggleBetaV1 == 1

-- Static binding-specification refutation: `ParamsBodyBindingPreserved` itself rejects
-- `let z := n in match n with | zero => z | succ k => qBad k end` against `natRec ... n (k ih. ih) n`.
theorem rootLetSmuggleParamsBodyRefuted :
    let q : Name := ['q']
    let n : Name := ['n']
    let z : Name := ['z']
    let k : Name := ['k']
    let ih : Name := ['i', 'h']
    let pn : V2Param := { mode := .explicit, name := n, ty := .leaf .nat }
    let body : V2Expr :=
      .letIn z none (.var n none)
        (.matchExpr (.var n none) none [(.pZero, .var z none), (.pSucc k, .app (.var q none) (.var k none))])
    let v1Body : SExpr :=
      .lam n .nat (.natRec ['_'] .nat (.var n []) k ih (.var ih []) (.var n []))
    ¬ ParamsBodyBindingPreserved q [n] [n] [] [] [] [] [pn] body v1Body := by
  intro q n z k ih pn body v1Body hPB
  dsimp only [q, n, z, k, ih, pn, body, v1Body] at hPB
  cases hPB with
  | cons _ hPB1 =>
      cases hPB1 with
      | nil hM =>
          cases hM with
          | globalApp hC2 _ _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
          | globalAppQual hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
          | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
          | letZeta hMatch =>
              cases hMatch with
              | globalApp hC2 _ _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | globalAppQual hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | matchNat _ _ hS _ =>
                  cases hS with
                  | globalApp hC2 hC1 _ _ _ =>
                      simp [collectV2App, collectV2AppAux] at hC2
                      simp [collectSApp, collectSAppAux] at hC1
                      exact absurd (hC2.1.1.trans hC1.1.1.symm) (by decide)
                  | globalAppQual _ hC1 _ _ =>
                      simp [collectSApp, collectSAppAux] at hC1
                  | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
      | nilLetZeta _ _ _ hPB2 =>
          cases hPB2 with
          | nil hM =>
              cases hM with
              | globalApp hC2 _ _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | globalAppQual hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
              | matchNat _ _ hS _ =>
                  cases hS with
                  | globalApp hC2 hC1 _ _ _ =>
                      simp [collectV2App, collectV2AppAux] at hC2
                      simp [collectSApp, collectSAppAux] at hC1
                      exact absurd (hC2.1.1.trans hC1.1.1.symm) (by decide)
                  | globalAppQual _ hC1 _ _ =>
                      simp [collectSApp, collectSAppAux] at hC1
                  | qualGlobalApp hC2 _ _ => simp [collectV2App, collectV2AppAux] at hC2
          | nilNatRec _ _ _ hOuter _ _ _ _ =>
              simp [letRhsExpr, v2VarFree, V2Expr.anyScoped, nameEq] at hOuter

-- Remaining specific diagnostic reasons (Issue #35): explicit motive using scrutinee, inner
-- binder shadowing a parameter around a recursive call, and duplicate parameter names.
#guard match scrutFile "RecMotiveScrut"
    "def mBad (n : Nat) : Path Nat n n :=\n\
       match n return (x. Path Nat n x) with | zero => <i> zero | succ k => mBad k end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.scrutineeInMotive s))) => s == "n".toList
  | _ => false
#guard match scrutFile "RecInnerShadow"
    "def sh (n m : Nat) : Nat :=\n\
       match n with | zero => m | succ k => (fun (m : Nat) => sh k m) zero end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.binderShadowedInCall nm))) => nm == "m".toList
  | _ => false
#guard match scrutFile "RecDupParams"
    "def dp (n m m : Nat) : Nat := match n with | zero => m | succ k => dp k m m end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ .invalidParamNames)) => true
  | _ => false

-- 49h. Trailing-parameter structural recursion (`D15`, Issue #5): recursive `Nat`/`List` `match`
--      calls may vary trailing explicit parameters (generalized into the recursor motive as
--      `Pi`-binders and branch lambdas), while preserving `evalNatLit` on fixed-parameter functions.
#guard scrutOk "D15NatAcc"
  "def accAdd (n m : Nat) : Nat := match n with | zero => m | succ k => accAdd k (succ m) end\n\
   def accAddPi (n : Nat) : Nat -> Nat := match n with | zero => fun m => m | succ k => fun m => accAddPi k (succ m) end\n\
   theorem t1 : accAdd 3 4 = 7 := <i> 7\n\
   theorem tEq (n m : Nat) : accAdd n m = accAddPi n m := <i> accAdd n m\n"
#guard !scrutOk "D15NatAccFalse"
  "def accAdd (n m : Nat) : Nat := match n with | zero => m | succ k => accAdd k (succ m) end\n\
   theorem bad : accAdd 3 4 = 6 := <i> 6\n"
#guard scrutOk "D15ListRevAcc"
  "def revAcc.{u} {A : U u} (xs acc : List A) : List A :=\n\
     match xs with | nil => acc | cons h t => revAcc.{u} t (cons h acc) end\n\
   def revAccAt.{u} {A : U u} (xs acc : List A) : List A :=\n\
     match xs with | nil => acc | cons h t => @revAccAt.{u} A t (cons h acc) end\n\
   theorem t1 : revAcc.{0} (cons 1 (cons 2 nil)) (cons 3 nil) = cons 2 (cons 1 (cons 3 nil)) :=\n\
     <i> cons 2 (cons 1 (cons 3 nil))\n\
   theorem t2 : revAccAt.{0} (cons 1 (cons 2 nil)) nil = cons 2 (cons 1 nil) :=\n\
     <i> cons 2 (cons 1 nil)\n"
#guard scrutOk "D15NestedCall"
  "def dblAcc (n m : Nat) : Nat :=\n\
     match n with | zero => m | succ k => dblAcc k (dblAcc k (succ m)) end\n\
   theorem t : dblAcc 2 0 = 3 := <i> 3\n"
#guard scrutOk "D15ScrutAndAcc"
  "def sumAcc (n m : Nat) : Nat :=\n\
     match n with | zero => m | succ k => sumAcc k (add n m) end\n\
   theorem t : sumAcc 3 0 = 6 := <i> 6\n"
#guard !scrutOk "D15ScrutAndAccFalse"
  "def sumAcc (n m : Nat) : Nat :=\n\
     match n with | zero => m | succ k => sumAcc k (add n m) end\n\
   theorem bad : sumAcc 3 0 = 5 := <i> 5\n"
#guard scrutOk "D15MultiSuf"
  "def f3 (n a b : Nat) : Nat :=\n\
     match n with | zero => add a b | succ k => f3 k (succ a) (succ b) end\n\
   theorem t : f3 2 1 3 = 8 := <i> 8\n"
#guard scrutOk "D15ExplicitMotive"
  "def fMot (n m : Nat) : Nat :=\n\
     match n return (x. Nat) with | zero => m | succ k => fMot k (succ m) end\n\
   theorem t : fMot 2 5 = 7 := <i> 7\n"
#guard scrutOk "D15ReuseScrutName"
  "def fReuse (n m : Nat) : Nat :=\n\
     match n with | zero => m | succ n => fReuse n (succ m) end\n\
   theorem t : fReuse 2 5 = 7 := <i> 7\n"
#guard scrutOk "D15DepTrailing"
  "def depId (n : Nat) (p : Id Nat n n) : Nat :=\n\
     match n with | zero => zero | succ k => succ (depId k (idIn [0 = 0] (<i> k))) end\n\
   theorem t : depId 2 (idIn [0 = 0] (<i> 2)) = 2 := <i> 2\n"
#guard scrutOk "D15MidImplicit"
  "def iterImp (n : Nat) {A : U 0} (f : A -> A) (x : A) : A :=\n\
     match n with | zero => x | succ k => iterImp k f (f x) end\n\
   theorem t : iterImp 3 (fun (y : Nat) => succ y) 2 = 5 := <i> 5\n"
#guard scrutOk "D15PartialApp"
  "def applyN (g : Nat -> Nat) (x : Nat) : Nat := g x\n\
   def fPart (n m : Nat) : Nat :=\n\
     match n with | zero => m | succ k => applyN (fPart k) (succ m) end\n\
   theorem t : fPart 3 2 = 5 := <i> 5\n"
#guard scrutOk "D15ImpAt"
  "def fImp {n : Nat} (m : Nat) : Nat :=\n\
     match n with | zero => m | succ k => @fImp k (succ m) end\n\
   theorem t : @fImp 3 2 = 5 := <i> 5\n"

-- Negative controls for `D15`: recursing on the original scrutinee while varying `m`, varying a
-- prefix parameter, pattern binder shadowing a trailing parameter, inner binder shadowing a
-- prefix parameter, and implicit scrutinee called without `@f` must all be rejected with their exact reasons.
#guard match scrutFile "D15BadOrigInput"
    "def bad (n m : Nat) : Nat := match n with | zero => m | succ k => bad n (succ m) end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false
#guard match scrutFile "D15BadVaryPrefix"
    "def bad (a n m : Nat) : Nat := match n with | zero => add a m | succ k => bad (succ a) k (succ m) end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true
  | _ => false
#guard match scrutFile "D15BadPatShadowSuf"
    "def bad (n m : Nat) : Nat := match n with | zero => m | succ m => bad m (succ m) end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.patternShadowsParam nm))) => nm == "m".toList
  | _ => false
#guard match scrutFile "D15BadInnerShadowPre"
    "def bad (a n m : Nat) : Nat :=\n\
       match n with | zero => add a m | succ k => (fun (a : Nat) => bad a k (succ m)) zero end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.binderShadowedInCall nm))) => nm == "a".toList
  | _ => false
#guard match scrutFile "D15BadImpNoAt"
    "def bad {n : Nat} (m : Nat) : Nat := match n with | zero => m | succ k => bad (succ m) end\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.implicitScrutinee nm))) => nm == "n".toList
  | _ => false

-- Adversarial validator negative controls for `D15`: kernel-valid `V1` terms that drop an
-- accumulator update, swap trailing parameter binders, rename a trailing binder, or collide an
-- explicit motive binder with a trailing parameter are all rejected as `bodyMismatch` (`hygVerdict == 1`).
private def d15AccV2 : V2Module := mustParseV2
  "module D15Val\n\
   def acc (n m : Nat) : Nat := match n with | zero => m | succ k => acc k (succ m) end\n"
private def d15AccGoodV1 : SModule := mustParseV1
  "module D15Val\n\
   def acc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => ih (succ m)) n\n"
private def d15AccDropUpdV1 : SModule := mustParseV1
  "module D15Val\n\
   def acc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => ih m) n\n"
private def d15AccRenameV1 : SModule := mustParseV1
  "module D15Val\n\
   def acc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (q : Nat) => q) (k ih. fun (q : Nat) => ih (succ q)) n\n"
#guard v1ChecksOk d15AccGoodV1 && v1ChecksOk d15AccDropUpdV1 && v1ChecksOk d15AccRenameV1
#guard hygVerdict d15AccV2 d15AccGoodV1 == 0
#guard hygVerdict d15AccV2 d15AccDropUpdV1 == 1
#guard hygVerdict d15AccV2 d15AccRenameV1 == 1

private def d15SwapV2 : V2Module := mustParseV2
  "module D15Swap\n\
   def f (n a b : Nat) : Nat := match n with | zero => a | succ k => f k (succ a) b end\n"
private def d15SwapBadV1 : SModule := mustParseV1
  "module D15Swap\n\
   def f : Pi (n : Nat) -> Pi (a : Nat) -> Pi (b : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (a : Nat) -> Pi (b : Nat) -> Nat)\n\
       (fun (b : Nat) => fun (a : Nat) => a)\n\
       (k ih. fun (a : Nat) => fun (b : Nat) => ih (succ a) b) n\n"
#guard v1ChecksOk d15SwapBadV1
#guard hygVerdict d15SwapV2 d15SwapBadV1 == 1

private def d15MotClashV2 : V2Module := mustParseV2
  "module D15MotClash\n\
   def f (n m : Nat) : Nat := match n return (m. Nat) with | zero => m | succ k => f k (succ m) end\n"
private def d15MotClashBadV1 : SModule := mustParseV1
  "module D15MotClash\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (m. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => ih (succ m)) n\n"
#guard v1ChecksOk d15MotClashBadV1
#guard hygVerdict d15MotClashV2 d15MotClashBadV1 == 1

-- 50. Indirect-import type-alias unfolding (`Issue #50`):
--     A lambda, pair, path abstraction, or `let` checked against a type alias defined in a
--     transitively imported module (`Client` imports `TB`, `TB` imports `TA`) unfolds cleanly
--     even when `TA`/`TB` used unqualified alias names, when `Client` shadows those names,
--     or when `TB` is supplied via a cached `V1` hint; emitted `V1` rechecks under `--v1-strict`.
private def indTASrc : String :=
  "module IndTA\n\
   def MyNat : U 0 := Nat\n\
   def Fn : U 0 := MyNat -> MyNat\n\
   def Pt : U 0 := Path MyNat zero zero\n\
   def Pr : U 0 := Sigma (n : MyNat) * MyNat\n\
   def mkPr : Pr := (zero, succ zero)\n"

private def indTBSrc : String :=
  "module IndTB\n\
   import IndTA\n\
   def applyF (f : IndTA.Fn) : Nat := f zero\n\
   def applyFUnqual (f : Fn) : Nat := f zero\n\
   def usePt (p : IndTA.Pt) : Nat := zero\n\
   def usePr (p : IndTA.Pr) : Nat := fst p\n\
   def makePr : IndTA.Pr := IndTA.mkPr\n"

private def indClientSrc : String :=
  "module IndClient\n\
   import IndTB\n\
   def MyNat : U 0 := Bool\n\
   def Fn : U 0 := Bool\n\
   def t1 : Nat := IndTB.applyF (fun x => x)\n\
   def t1u : Nat := IndTB.applyFUnqual (fun x => x)\n\
   def t2 : Nat := IndTB.usePt (<i> zero)\n\
   def t3 : Nat := IndTB.usePr (zero, zero)\n\
   def t4 : Nat := let p := IndTB.makePr in fst p\n"

private def indFiles (clientSrc : String) : String → Option String
  | "IndTA" => some indTASrc
  | "IndTB" => some indTBSrc
  | "IndClient" => some clientSrc
  | _ => none

-- Positive check + `--emit-v1` → `--v1-strict` round-trip + cached-hint round-trip.
#guard match checkV2Files (indFiles indClientSrc) "IndClient" 128 with
  | .ok rep =>
      let v1Map : String → Option String := fun m =>
        match rep.v1Report.modules.find? (fun sm => modNameToPath sm.name == m) with
        | some sm => some (prettySModule sm)
        | none => none
      let v1Ok := match checkFiles v1Map "IndClient" 128 with
        | .ok _ => true
        | .error _ => false
      let hintMap : ModName → Option SModule := fun m =>
        if modNameEq m ["IndClient".toList] then none
        else rep.v1Report.modules.find? (fun sm => modNameEq sm.name m)
      let hintOk := match checkV2FilesWithHintsStrict (indFiles indClientSrc) hintMap "IndClient" 128 with
        | .ok _ => true
        | .error _ => false
      v1Ok && hintOk
  | .error _ => false

-- Negative controls: direct visibility still forbids naming `IndTA.Fn`, and false witnesses
-- for `Pi`, `Path`, and `Sigma` are rejected with the exact expected errors.
#guard match checkV2Files (indFiles "module IndClient\nimport IndTB\ndef bad : IndTA.Fn := fun x => x\n") "IndClient" 128 with
  | .error (.elabErr (.unknownQualName _ _ _ m nm)) => m == ["IndTA".toList] && nm == "Fn".toList
  | _ => false
#guard match checkV2Files (indFiles "module IndClient\nimport IndTB\ndef bad : Nat := IndTB.applyF (fun x => true)\n") "IndClient" 128 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .typeMismatch))) => true
  | _ => false
#guard match checkV2Files (indFiles "module IndClient\nimport IndTB\ndef bad : Nat := IndTB.usePt (<i> succ zero)\n") "IndClient" 128 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .leftBoundaryMismatch))) => true
  | _ => false
#guard match checkV2Files (indFiles "module IndClient\nimport IndTB\ndef bad : Nat := IndTB.usePr (true, zero)\n") "IndClient" 128 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .typeMismatch))) => true
  | _ => false

-- 51. Fragment `F6a` (`M10.2`) Set Quotients (`Quot A R`): V2 elaboration, code reification,
--     omitted motive (`quotRec _`), `cases` tactic, `coeQuot`, `--emit-v1` → `--v1-strict`
--     round-trip, negative diagnostics, and adversarial `Validate.lean` binder-hygiene controls.
private def m102QuotV2Src : String :=
  "module M102Quot\n\
   def SetQuot.{u, v} (A : U u) (R : A -> A -> U v) : U (max u v) := Quot A (x y. R x y)\n\
   def Q : U 0 := Quot Bool (x y. Unit)\n\
   def qTrue : Q := quotIn true\n\
   def qFalse : Q := quotIn false\n\
   def qEq : qTrue = qFalse := <i> quotEq true false tt i\n\
   def qSq : Path (qTrue = qFalse) qEq qEq := <i> <j> quotTrunc qTrue qFalse qEq qEq i j\n\
   def qElim (q : Q) : Unit :=\n\
     quotRec _ (_. tt)\n\
       (fun a0 a1 r => <i> tt)\n\
       (fun x y p q2 cx cy cp cq => <i> <j> tt)\n\
       q\n\
   theorem qElimTac (q : Q) : Unit := by {\n\
     cases q;\n\
     exact tt;\n\
     intro a0 a1 r; exact <i> tt;\n\
     intro x y p q2 cx cy cp cq; exact <i> <j> tt\n\
   }\n\
   def qCoe (q : Q) : Q := coeQuot (_. Bool, (x y. Unit)) 0 1 q\n\
   theorem qElimBeta : qElim qTrue = tt := <i> tt\n\
   theorem qCoeRefl (q : Q) : coeQuot (_. Bool, (x y. Unit)) 0 0 q = q := <i> q\n"

-- 51a. Positive V2 check + `--emit-v1` → `--v1-strict` round-trip
#guard match checkV2Files (fun m => if m == "M102Quot" then some m102QuotV2Src else none) "M102Quot" 128 with
  | .ok rep =>
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [sm] =>
          match checkFiles (fun m => if m == "M102Quot" then some (prettySModule sm) else none) "M102Quot" 128 with
          | .ok _ => true
          | .error _ => false
      | _ => false
  | .error _ => false

-- 51b. Negative V2 elaboration (`NOT_QUOT`) and kernel boundary/type diagnostics
#guard match checkV2Files (fun m => if m == "BadQ1" then some "module BadQ1\ndef bad : Nat := quotIn zero\n" else none) "BadQ1" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkV2Files (fun m => if m == "BadQ2" then some "module BadQ2\ndef bad : Nat := quotEq zero zero tt 0\n" else none) "BadQ2" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkV2Files (fun m => if m == "BadQ3" then some "module BadQ3\ndef bad (p : Path Nat zero zero) : Nat := quotTrunc zero zero p p 0 0\n" else none) "BadQ3" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkV2Files (fun m => if m == "BadQ4" then some "module BadQ4\ndef bad (n : Nat) : Unit := quotRec _ (_. tt) (fun a b r => <i> tt) (fun x y p q cx cy cp cq => <i> <j> tt) n\n" else none) "BadQ4" 64 with
  | .error (.elabErr (.expectedQuot _ _ _)) => true
  | _ => false
#guard match checkV2Files (fun m => if m == "BadQ5" then some "module BadQ5\ndef bad : Path (Quot Bool (x y. Unit)) (quotIn true) (quotIn true) := <i> quotEq true false tt i\n" else none) "BadQ5" 64 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 51c. Adversarial kernel-valid `Validate.lean` bypass pairs for `Quot` / `cQuot` / `quotIn` /
--      `quotEq` / `quotTrunc` / `quotRec` / `coeQuot` + zeta-`let` capture under 2-sided binders.
-- 51c.1 Swapped relation binders in `Quot A (x y. R)` (statement tampering)
private def advQuotSwapV2 : V2Module := mustParseV2
  "module AdvQuotSwap\n\
   theorem t (q : Quot Nat (x y. Path Nat x zero)) : Unit := tt\n"
private def advQuotSwapV1 : SModule := mustParseV1
  "module AdvQuotSwap\n\
   theorem t : Pi (q : Quot Nat (x y. PathP (_. Nat) y zero)) -> Unit := fun (q : Quot Nat (x y. PathP (_. Nat) y zero)) => tt\n"
#guard v1ChecksOk advQuotSwapV1
#guard hygVerdict advQuotSwapV2 advQuotSwapV1 == 2

-- 51c.2 Swapped relation binders in `cQuot` (transparent `def` body tampering)
private def advCQuotSwapV2 : V2Module := mustParseV2
  "module AdvCQuotSwap\n\
   def q : U 0 := cQuot (cNat 0) (x y. cPathP (_. cNat 0) x zero)\n"
private def advCQuotSwapV1 : SModule := mustParseV1
  "module AdvCQuotSwap\n\
   def q : U 0 := cQuot (cNat 0) (x y. cPathP (_. cNat 0) y zero)\n"
#guard v1ChecksOk advCQuotSwapV1
#guard hygVerdict advCQuotSwapV2 advCQuotSwapV1 == 1

-- 51c.3 Tampered `quotIn` argument in transparent `def` body
private def advQuotInV2 : V2Module := mustParseV2
  "module AdvQuotIn\n\
   def q : Quot Nat (x y. Unit) := quotIn (succ zero)\n"
private def advQuotInV1 : SModule := mustParseV1
  "module AdvQuotIn\n\
   def q : Quot Nat (x y. Unit) := quotIn zero\n"
#guard v1ChecksOk advQuotInV1
#guard hygVerdict advQuotInV2 advQuotInV1 == 1

-- 51c.4 Tampered `quotEq` dimension (`i` -> `0`) in transparent `def` body
private def advQuotEqDimV2 : V2Module := mustParseV2
  "module AdvQuotEqDim\n\
   def p : Path (Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero) := <i> quotEq zero zero tt i\n"
private def advQuotEqDimV1 : SModule := mustParseV1
  "module AdvQuotEqDim\n\
   def p : PathP (_. Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero) := <i> quotEq zero zero tt 0\n"
#guard v1ChecksOk advQuotEqDimV1
#guard hygVerdict advQuotEqDimV2 advQuotEqDimV1 == 1

-- 51c.5 Swapped `quotTrunc` dimensions (`i j` -> `j i`) in transparent `def` body
private def advQuotTruncDimV2 : V2Module := mustParseV2
  "module AdvQuotTruncDim\n\
   def sq : Path (Path (Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero)) (<i> quotIn zero) (<i> quotIn zero) :=\n\
     <i> <j> quotTrunc (quotIn zero) (quotIn zero) (<k> quotIn zero) (<k> quotIn zero) i j\n"
private def advQuotTruncDimV1 : SModule := mustParseV1
  "module AdvQuotTruncDim\n\
   def sq : PathP (_. PathP (_. Quot Nat (x y. Unit)) (quotIn zero) (quotIn zero)) (<i> quotIn zero) (<i> quotIn zero) :=\n\
     <i> <j> quotTrunc (quotIn zero) (quotIn zero) (<k> quotIn zero) (<k> quotIn zero) j i\n"
#guard v1ChecksOk advQuotTruncDimV1
#guard hygVerdict advQuotTruncDimV2 advQuotTruncDimV1 == 1

-- 51c.6 Tampered `quotRec` branch (dropping `quotRec` or altering `f` under omitted motive `_`)
private def advQuotRecDropV2 : V2Module := mustParseV2
  "module AdvQuotRecDrop\n\
   def f (q : Quot Bool (x y. Unit)) : Unit :=\n\
     quotRec _ (_. tt) (fun a0 a1 r => <i> tt) (fun x y p q2 cx cy cp cq => <i> <j> tt) q\n"
private def advQuotRecDropV1 : SModule := mustParseV1
  "module AdvQuotRecDrop\n\
   def f : Pi (q : Quot Bool (x y. Unit)) -> Unit := fun (q : Quot Bool (x y. Unit)) => tt\n"
#guard v1ChecksOk advQuotRecDropV1
#guard hygVerdict advQuotRecDropV2 advQuotRecDropV1 == 1

-- 51c.7 Tampered `coeQuot` endpoints (`0 1` -> `0 0`) in transparent `def` body
private def advCoeQuotEndV2 : V2Module := mustParseV2
  "module AdvCoeQuotEnd\n\
   def f (q : Quot Nat (x y. Unit)) : Quot Nat (x y. Unit) := coeQuot (i. Nat, (x y. Unit)) 0 1 q\n"
private def advCoeQuotEndV1 : SModule := mustParseV1
  "module AdvCoeQuotEnd\n\
   def f : Pi (q : Quot Nat (x y. Unit)) -> Quot Nat (x y. Unit) :=\n\
     fun (q : Quot Nat (x y. Unit)) => coeQuot (i. Nat, (x y. Unit)) 0 0 q\n"
#guard v1ChecksOk advCoeQuotEndV1
#guard hygVerdict advCoeQuotEndV2 advCoeQuotEndV1 == 1

-- 51c.8 Adversarial zeta-`let` capture under `Quot` 2-binder `(x y. R)` (must be blocked by `bindVar`)
private def advQuotLetCapV2 : V2Module := mustParseV2
  "module AdvQuotLetCap\n\
   def f (a : Nat) : U 0 := let v := a in Quot Nat (x a. Path Nat x v)\n"
private def advQuotLetCapV1 : SModule := mustParseV1
  "module AdvQuotLetCap\n\
   def f : Pi (a : Nat) -> U 0 := fun (a : Nat) => cQuot (cNat 0) (x a. cPathP (_. cNat 0) x a)\n"
#guard v1ChecksOk advQuotLetCapV1
#guard hygVerdict advQuotLetCapV2 advQuotLetCapV1 == 1
#guard match hygFile "AdvQuotLetCapE"
    "module AdvQuotLetCapE\n\
     def f (a : Nat) : U 0 := let v := a in Quot Nat (x a. Path Nat x v)\n" with
  | .error (.elabErr (.nameCapture _ _ _ _)) => true
  | _ => false

-- 51c.9 Adversarial zeta-`let` capture under `quotRec` point-branch binder `(a. f)` (100% kernel-valid!)
private def advQuotRecLetCapV2 : V2Module := mustParseV2
  "module AdvQuotRecLetCap\n\
   def f (a : Nat) (q : Quot Nat (x y. Empty)) : Quot Nat (x y. Empty) :=\n\
     let v := a in\n\
     quotRec (_. Quot Nat (x y. Empty)) (a. quotIn v)\n\
       (fun a0 a1 r => emptyRec _ r)\n\
       (fun x y p q2 cx cy cp cq => <i> <j> quotTrunc cx cy cp cq i j)\n\
       q\n"
private def advQuotRecLetCapV1 : SModule := mustParseV1
  "module AdvQuotRecLetCap\n\
   def f : Pi (a : Nat) -> Pi (q : Quot Nat (x y. Empty)) -> Quot Nat (x y. Empty) :=\n\
     fun (a : Nat) => fun (q : Quot Nat (x y. Empty)) =>\n\
       quotRec (_. Quot Nat (x y. Empty)) (a. quotIn a)\n\
         (fun (a0 : Nat) => fun (a1 : Nat) => fun (r : Empty) =>\n\
           emptyRec (_. PathP (_. Quot Nat (x y. Empty)) (quotIn a0) (quotIn a1)) r)\n\
         (fun (x : Quot Nat (x y. Empty)) => fun (y : Quot Nat (x y. Empty)) =>\n\
          fun (p : PathP (_. Quot Nat (x y. Empty)) x y) =>\n\
          fun (q2 : PathP (_. Quot Nat (x y. Empty)) x y) =>\n\
          fun (cx : Quot Nat (x y. Empty)) => fun (cy : Quot Nat (x y. Empty)) =>\n\
          fun (cp : PathP (_. Quot Nat (x y. Empty)) cx cy) =>\n\
          fun (cq : PathP (_. Quot Nat (x y. Empty)) cx cy) =>\n\
            <i> <j> quotTrunc cx cy cp cq i j)\n\
         q\n"
#guard v1ChecksOk advQuotRecLetCapV1
#guard hygVerdict advQuotRecLetCapV2 advQuotRecLetCapV1 == 1
-- Note: `emptyRec _ r`'s inferred motive `Path _ (quotIn v) (quotIn v)` depends on `v`, so this
-- `let` is genuinely dependent and still refuses with `NAME_CAPTURE`.
#guard match hygFile "AdvQuotRecLetCapE"
    "module AdvQuotRecLetCapE\n\
     def f (a : Nat) (q : Quot Nat (x y. Empty)) : Quot Nat (x y. Empty) :=\n\
       let v := a in\n\
       quotRec (_. Quot Nat (x y. Empty)) (a. quotIn v)\n\
         (fun a0 a1 r => emptyRec _ r)\n\
         (fun x y p q2 cx cy cp cq => <i> <j> quotTrunc cx cy cp cq i j)\n\
         q\n" with
  | .error (.elabErr (.nameCapture _ _ _ n)) => n == "a".toList
  | _ => false

-- 51c.10 Adversarial zeta-`let` capture under `coeQuot` binder `(i. A, (x y. R))` (100% kernel-valid!)
private def advCoeQuotLetCapV2 : V2Module := mustParseV2
  "module AdvCoeQuotLetCap\n\
   def f (a : Nat) (q : Quot Nat (x a. Path Nat x a)) : Quot Nat (x a. Path Nat x a) :=\n\
     let v := a in coeQuot (i. Nat, (x a. Path Nat x v)) 0 0 q\n"
private def advCoeQuotLetCapV1 : SModule := mustParseV1
  "module AdvCoeQuotLetCap\n\
   def f : Pi (a : Nat) -> Pi (q : Quot Nat (x a. PathP (_. Nat) x a)) -> Quot Nat (x a. PathP (_. Nat) x a) :=\n\
     fun (a : Nat) => fun (q : Quot Nat (x a. PathP (_. Nat) x a)) =>\n\
       coeQuot (i. Nat, (x a. PathP (_. Nat) x a)) 0 0 q\n"
#guard v1ChecksOk advCoeQuotLetCapV1
#guard hygVerdict advCoeQuotLetCapV2 advCoeQuotLetCapV1 == 1
#guard match hygFile "AdvCoeQuotLetCapE"
    "module AdvCoeQuotLetCapE\n\
     def f (a : Nat) (q : Quot Nat (x a. Path Nat x a)) : Quot Nat (x a. Path Nat x a) :=\n\
       let v := a in coeQuot (i. Nat, (x a. Path Nat x v)) 0 0 q\n" with
  | .error (.elabErr (.nameCapture _ _ _ _)) => true
  | _ => false

/-! ## 52. Named Structures (`structure` / `extends` / `.field`) & Adversarial Validation (`M10.3`) -/

private def m103StructBaseSrc : String :=
  "module M103Base\n\
   structure EmptyS : U 0 where end\n\
   structure Box (A : U 0) : U 0 where val : A end\n\
   structure Magma.{u} : U (succ u) where\n\
     carrier : U u;\n\
     op : carrier -> carrier -> carrier;\n\
   end\n\
   structure Parent (A : U 0) : U 0 where\n\
     init : A;\n\
     step : A -> A\n\
   end\n\
   structure Child (A : U 0) : U 0 extends Parent A where\n\
     extra : A\n\
   end\n\
   structure Left (A : U 0) : U 0 extends Parent A where ltag : Bool end\n\
   structure Right (A : U 0) : U 0 extends Parent A where rtag : Bool end\n\
   structure Diamond (A : U 0) : U 0 extends Left A, Right A where dtag : Nat end\n\
   structure SelfParam (self : Nat) : U 0 where eq : Path Nat self self end\n"

private def m103StructClientSrc : String :=
  "module M103Client\n\
   import M103Base\n\
   def e0 : EmptyS := EmptyS_mk\n\
   def b0 : Box Nat := Box_mk 42\n\
   theorem box_val : b0.val = 42 := <i> 42\n\
   def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
   def natMagma : Magma.{0} := Magma_mk Nat add\n\
   theorem magma_eval : natMagma.op 2 3 = 5 := <i> 5\n\
   def c0 : Child Nat := Child_mk (Parent_mk 1 (fun n => succ n)) 9\n\
   theorem child_inherited : c0.step c0.init = 2 := <i> 2\n\
   theorem child_parent_proj : (Child_toParent c0).init = 1 := <i> 1\n\
   def d0 : Diamond Nat :=\n\
     Diamond_mk (Left_mk (Parent_mk 1 (fun n => succ n)) true)\n\
                (Right_mk (Parent_mk 2 (fun n => succ n)) false) 7\n\
   theorem diamond_disambig : (d0.toLeft.init = 1) * (d0.toRight.init = 2) := (<i> 1, <i> 2)\n\
   theorem diamond_unique : (d0.ltag = true) * (d0.rtag = false) := (<i> true, <i> false)\n\
   def sp0 : SelfParam 3 := SelfParam_mk (<i> 3)\n\
   theorem sp0_eq : sp0.eq = (<i> 3) := <j> <i> 3\n\
   def localShadowProj (Box_val : Box Nat -> Nat) (b : Box Nat) : Nat := b.val\n\
   theorem localShadowProj_ok : localShadowProj (fun _ => 99) (Box_mk 5) = 5 := <i> 5\n"

-- 52a. Positive cross-module V2 check + `--emit-v1` → `--v1-strict` + strict hint-cache round-trip
private def m103Files : ModulePath → Option String
  | "M103Base" => some m103StructBaseSrc
  | "M103Client" => some m103StructClientSrc
  | _ => none

#guard match checkV2Files m103Files "M103Client" 128 with
  | .ok rep =>
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.v1Report.modules with
       | [smBase, smClient] =>
           let v1Files : ModulePath → Option String
             | "M103Base" => some (prettySModule smBase)
             | "M103Client" => some (prettySModule smClient)
             | _ => none
           let v1Ok := match checkFiles v1Files "M103Client" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkV2FilesWithHintsStrict m103Files
               (fun m => if m == ["M103Base".toList] then some smBase else if m == ["M103Client".toList] then some smClient else none)
               "M103Client" 128 with
             | .ok _ => true | .error _ => false
           v1Ok && hintOk
       | _ => false)
  | .error _ => false

-- 52b. Negative diagnostics: NOT_STRUCT, UNKNOWN_FIELD, AMBIGUOUS_FIELD, UNKNOWN_QUAL_NAME,
--      and parser rejections (wildcard/duplicate params & fields, field colliding with param).
#guard match checkV2Files (fun m => if m == "BadS1" then some
    "module BadS1\ndef bad (n : Nat) : Nat := n.x\n" else none) "BadS1" 64 with
  | .error (.elabErr (.expectedStruct _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadS2" then some
    "module BadS2\ndef NotAStruct : U 0 := Sigma (x : Nat) * Nat\ndef bad (p : NotAStruct) : Nat := p.x\n" else none) "BadS2" 64 with
  | .error (.elabErr (.expectedStruct _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadS3" then some
    "module BadS3\nstructure P : U 0 where a : Nat end\ndef bad (p : P) : Nat := p.nope\n" else none) "BadS3" 64 with
  | .error (.elabErr (.unknownField _ _ _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadS4" then some
    "module BadS4\n\
     structure Base : U 0 where x : Nat end\n\
     structure L : U 0 extends Base where l : Bool end\n\
     structure R : U 0 extends Base where r : Bool end\n\
     structure D : U 0 extends L, R where d : Nat end\n\
     def bad (d : D) : Nat := d.x\n" else none) "BadS4" 64 with
  | .error (.elabErr (.ambiguousField _ _ _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadS5" then some
    "module BadS5\ndef bad : Nat := NoSuchMod.Fn\n" else none) "BadS5" 64 with
  | .error (.elabErr (.unknownQualName _ _ _ _ _)) => true
  | _ => false

#guard match parseV2Chars "module BadP1\nstructure S (_ : Nat) : U 0 where x : Nat end\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseV2Chars "module BadP2\nstructure S (a a : Nat) : U 0 where x : Nat end\n".toList with
  | .error (.duplicateParam _ nm) => nm == "a".toList | _ => false
#guard match parseV2Chars "module BadP3\nstructure S : U 0 where _ : Nat end\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseV2Chars "module BadP4\nstructure S : U 0 where x : Nat; x : Bool end\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseV2Chars "module BadP5\nstructure S (x : Nat) : U 0 where x : Nat end\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false

-- 52c. Adversarial kernel-valid `Validate.lean` bypass pairs for `structure` / `.field`
private def advPairHeaderV2 (m : String) : String :=
  "module " ++ m ++ "\nstructure Pair : U 0 where a : Nat; b : Nat end\n"

private def advPairHeaderV1 (m : String) : String :=
  "module " ++ m ++ "\n\
   def Pair : U 0 := cSigma (a : cNat 0) * cNat 0\n\
   def Pair_mk : Pi (a : Nat) -> Pi (b : Nat) -> El Pair := fun (a : Nat) => fun (b : Nat) => (a, b)\n\
   def Pair_a : Pi (self : El Pair) -> Nat := fun (self : El Pair) => fst self\n\
   def Pair_b : Pi (self : El Pair) -> Nat := fun (self : El Pair) => snd self\n"

-- 52c.1 Forged projection picking the wrong field of the same type (`Pair_b` for `p.a`)
private def advProjWrongFieldV2 : V2Module := mustParseV2
  (advPairHeaderV2 "AdvProjWrongField" ++ "def f (p : Pair) : Nat := p.a\n")
private def advProjWrongFieldV1 : SModule := mustParseV1
  (advPairHeaderV1 "AdvProjWrongField" ++ "def f : Pi (p : El Pair) -> Nat := fun (p : El Pair) => AdvProjWrongField.Pair_b p\n")
#guard v1ChecksOk advProjWrongFieldV1
#guard hygVerdict advProjWrongFieldV2 advProjWrongFieldV1 == 1

-- 52c.2 Forged projection dropping `.field` and returning another variable of the same type
private def advProjDropV2 : V2Module := mustParseV2
  (advPairHeaderV2 "AdvProjDrop" ++ "def f (p : Pair) (n : Nat) : Nat := p.a\n")
private def advProjDropV1 : SModule := mustParseV1
  (advPairHeaderV1 "AdvProjDrop" ++ "def f : Pi (p : El Pair) -> Pi (n : Nat) -> Nat := fun (p : El Pair) => fun (n : Nat) => n\n")
#guard v1ChecksOk advProjDropV1
#guard hygVerdict advProjDropV2 advProjDropV1 == 1

-- 52c.3 Forged ambiguous diamond projection bypassing `AMBIGUOUS_FIELD`
private def advProjDiamondV2 : V2Module := mustParseV2
  "module AdvProjDiamond\n\
   structure Base : U 0 where x : Nat end\n\
   structure L : U 0 extends Base where l : Bool end\n\
   structure R : U 0 extends Base where r : Bool end\n\
   structure D : U 0 extends L, R where d : Nat end\n\
   def f (d : D) : Nat := d.x\n"
private def advProjDiamondV1 : SModule := mustParseV1
  "module AdvProjDiamond\n\
   def Base : U 0 := cNat 0\n\
   def Base_mk : Pi (x : Nat) -> El Base := fun (x : Nat) => x\n\
   def Base_x : Pi (self : El Base) -> Nat := fun (self : El Base) => self\n\
   def L : U 0 := cSigma (toBase : Base) * cBool 0\n\
   def L_mk : Pi (toBase : El Base) -> Pi (l : Bool) -> El L := fun (toBase : El Base) => fun (l : Bool) => (toBase, l)\n\
   def L_toBase : Pi (self : El L) -> El Base := fun (self : El L) => fst self\n\
   def L_l : Pi (self : El L) -> Bool := fun (self : El L) => snd self\n\
   def R : U 0 := cSigma (toBase : Base) * cBool 0\n\
   def R_mk : Pi (toBase : El Base) -> Pi (r : Bool) -> El R := fun (toBase : El Base) => fun (r : Bool) => (toBase, r)\n\
   def R_toBase : Pi (self : El R) -> El Base := fun (self : El R) => fst self\n\
   def R_r : Pi (self : El R) -> Bool := fun (self : El R) => snd self\n\
   def D : U 0 := cSigma (toL : L) * cSigma (toR : R) * cNat 0\n\
   def D_mk : Pi (toL : El L) -> Pi (toR : El R) -> Pi (d : Nat) -> El D := fun (toL : El L) => fun (toR : El R) => fun (d : Nat) => (toL, (toR, d))\n\
   def D_toL : Pi (self : El D) -> El L := fun (self : El D) => fst self\n\
   def D_toR : Pi (self : El D) -> El R := fun (self : El D) => fst (snd self)\n\
   def D_d : Pi (self : El D) -> Nat := fun (self : El D) => snd (snd self)\n\
   def f : Pi (d : El D) -> Nat := fun (d : El D) => AdvProjDiamond.Base_x (AdvProjDiamond.L_toBase (AdvProjDiamond.D_toL d))\n"
#guard v1ChecksOk advProjDiamondV1
#guard hygVerdict advProjDiamondV2 advProjDiamondV1 == 1

-- 52c.4 Forged raw `fst p` instead of declared qualified projection `Pair_a p`
private def advProjRawFstV2 : V2Module := mustParseV2
  (advPairHeaderV2 "AdvProjRawFst" ++ "def f (p : Pair) : Nat := p.a\n")
private def advProjRawFstV1 : SModule := mustParseV1
  (advPairHeaderV1 "AdvProjRawFst" ++ "def f : Pi (p : El Pair) -> Nat := fun (p : El Pair) => fst p\n")
#guard v1ChecksOk advProjRawFstV1
#guard hygVerdict advProjRawFstV2 advProjRawFstV1 == 1

-- 52c.5 Forged wrong receiver (`q` instead of `p`) on `.a`
private def advProjWrongRecvV2 : V2Module := mustParseV2
  (advPairHeaderV2 "AdvProjWrongRecv" ++ "def f (p q : Pair) : Nat := p.a\n")
private def advProjWrongRecvV1 : SModule := mustParseV1
  (advPairHeaderV1 "AdvProjWrongRecv" ++ "def f : Pi (p : El Pair) -> Pi (q : El Pair) -> Nat := fun (p : El Pair) => fun (q : El Pair) => AdvProjWrongRecv.Pair_a q\n")
#guard v1ChecksOk advProjWrongRecvV1
#guard hygVerdict advProjWrongRecvV2 advProjWrongRecvV1 == 1

-- 52c.6 Forged statement tampering on `.field` (`p.a` swapped to `p.b` in theorem type)
private def advProjStmtSwapV2 : V2Module := mustParseV2
  (advPairHeaderV2 "AdvProjStmtSwap" ++ "theorem t (p : Pair) : Path Nat p.a p.a := <i> p.a\n")
private def advProjStmtSwapV1 : SModule := mustParseV1
  (advPairHeaderV1 "AdvProjStmtSwap" ++
   "theorem t : Pi (p : El Pair) -> PathP (_. Nat) (AdvProjStmtSwap.Pair_b p) (AdvProjStmtSwap.Pair_b p) :=\n\
    fun (p : El Pair) => <i> AdvProjStmtSwap.Pair_b p\n")
#guard v1ChecksOk advProjStmtSwapV1
#guard hygVerdict advProjStmtSwapV2 advProjStmtSwapV1 == 2

-- 52c.7 Forged swapped projection body in expanded `structure` declaration (`Pair_a` returning `snd self`)
private def advStructBodySwapV2 : V2Module := mustParseV2 (advPairHeaderV2 "AdvStructBodySwap")
private def advStructBodySwapV1 : SModule := mustParseV1
  "module AdvStructBodySwap\n\
   def Pair : U 0 := cSigma (a : cNat 0) * cNat 0\n\
   def Pair_mk : Pi (a : Nat) -> Pi (b : Nat) -> El Pair := fun (a : Nat) => fun (b : Nat) => (a, b)\n\
   def Pair_a : Pi (self : El Pair) -> Nat := fun (self : El Pair) => snd self\n\
   def Pair_b : Pi (self : El Pair) -> Nat := fun (self : El Pair) => snd self\n"
#guard v1ChecksOk advStructBodySwapV1
#guard hygVerdict advStructBodySwapV2 advStructBodySwapV1 == 1

-- 52c.8 Adversarial zeta-`let` capture under `.proj` receiver (100% kernel-valid forged `V1`!)
private def advProjLetCapV2 : V2Module := mustParseV2
  (advPairHeaderV2 "AdvProjLetCap" ++ "def f (p : Pair) : Pair -> Nat := let v := p in fun (p : Pair) => v.a\n")
private def advProjLetCapV1 : SModule := mustParseV1
  (advPairHeaderV1 "AdvProjLetCap" ++ "def f : Pi (p : El Pair) -> Pi (p : El Pair) -> Nat := fun (p : El Pair) => fun (p : El Pair) => AdvProjLetCap.Pair_a p\n")
#guard v1ChecksOk advProjLetCapV1
#guard hygVerdict advProjLetCapV2 advProjLetCapV1 == 1
#guard match hygFile "AdvProjLetCapE"
    (advPairHeaderV2 "AdvProjLetCapE" ++
     "def f (p : Pair) : Pair -> Nat := let v := p in fun (p : Pair) => v.a\n\
      theorem ok : f (Pair_mk 2 0) (Pair_mk 0 0) = 2 := <i> 2\n") with
  | .ok rep => rep.v1Report.decls.length == 6
  | .error _ => false
#guard match hygFile "AdvProjLetCapFalse"
    (advPairHeaderV2 "AdvProjLetCapFalse" ++
     "def f (p : Pair) : Pair -> Nat := let v := p in fun (p : Pair) => v.a\n\
      theorem bogus : f (Pair_mk 2 0) (Pair_mk 0 0) = 0 := <i> 0\n") with
  | .error (.certErr (.v1Err _)) => true
  | _ => false
#guard match hygFile "AdvProjLetCapDepE"
    (advPairHeaderV2 "AdvProjLetCapDepE" ++
     "def f (p : Pair) : Pair -> Path Nat p.a p.a := let v := p in fun (p : Pair) => <i> v.a\n") with
  | .error (.elabErr (.nameCapture _ _ _ n)) => n == "p".toList
  | _ => false

-- 52c.9 Adversarial local variable shadowing `Pair_a` (forged unqualified `Pair_a p` captured by param!)
private def advProjLocalCapV2 : V2Module := mustParseV2
  (advPairHeaderV2 "AdvProjLocalCap" ++ "def f (Pair_a : Pair -> Nat) (p : Pair) : Nat := p.a\n")
private def advProjLocalCapV1 : SModule := mustParseV1
  (advPairHeaderV1 "AdvProjLocalCap" ++
   "def f : Pi (Pair_a : Pi (_ : El Pair) -> Nat) -> Pi (p : El Pair) -> Nat :=\n\
    fun (Pair_a : Pi (_ : El Pair) -> Nat) => fun (p : El Pair) => Pair_a p\n")
#guard v1ChecksOk advProjLocalCapV1
#guard hygVerdict advProjLocalCapV2 advProjLocalCapV1 == 1

-- 52c.10 Forged wrong chain step on inherited `.field` (bypassing `Child_toParent c` with another `Parent`)
private def advProjChainSkipV2 : V2Module := mustParseV2
  "module AdvProjChainSkip\n\
   structure Parent : U 0 where x : Nat end\n\
   structure Child : U 0 extends Parent where y : Nat end\n\
   def f (c : Child) (p : Parent) : Nat := c.x\n"
private def advProjChainSkipV1 : SModule := mustParseV1
  "module AdvProjChainSkip\n\
   def Parent : U 0 := cNat 0\n\
   def Parent_mk : Pi (x : Nat) -> El Parent := fun (x : Nat) => x\n\
   def Parent_x : Pi (self : El Parent) -> Nat := fun (self : El Parent) => self\n\
   def Child : U 0 := cSigma (toParent : Parent) * cNat 0\n\
   def Child_mk : Pi (toParent : El Parent) -> Pi (y : Nat) -> El Child := fun (toParent : El Parent) => fun (y : Nat) => (toParent, y)\n\
   def Child_toParent : Pi (self : El Child) -> El Parent := fun (self : El Child) => fst self\n\
   def Child_y : Pi (self : El Child) -> Nat := fun (self : El Child) => snd self\n\
   def f : Pi (c : El Child) -> Pi (p : El Parent) -> Nat := fun (c : El Child) => fun (p : El Parent) => AdvProjChainSkip.Parent_x p\n"
#guard v1ChecksOk advProjChainSkipV1
#guard hygVerdict advProjChainSkipV2 advProjChainSkipV1 == 1

-- 52c.11 Issue #154: a projection swapped between two structures whose fields have the same types
-- in the same order. Both elaborate to the same transparent `Σ`, so the kernel accepts the swap,
-- and `V2Matches.proj` does not tie a projection to its receiver's structure. The `hygVerdict`
-- guard records that gap and flips when the validator checks projections against their receiver;
-- the `v1ChecksOk` guard shows the kernel accepts the forged module. The
-- `feijoa check --cache-dir` path reads no hints, so a forged cache object cannot use it
-- (`[#154, #225]` in `tests/boundaries.sh`).
private def i154V1 : SModule := mustParseV1
  "module I154\n\
   def Pair1 : U 0 := cSigma (val : cNat 0) * cNat 0\n\
   def Pair1_mk : Pi (val : Nat) -> Pi (other1 : Nat) -> El Pair1 := fun (val : Nat) => fun (other1 : Nat) => (val, other1)\n\
   def Pair1_val : Pi (self : El Pair1) -> Nat := fun (self : El Pair1) => fst self\n\
   def Pair1_other1 : Pi (self : El Pair1) -> Nat := fun (self : El Pair1) => snd self\n\
   def Pair2 : U 0 := cSigma (other2 : cNat 0) * cNat 0\n\
   def Pair2_mk : Pi (other2 : Nat) -> Pi (val : Nat) -> El Pair2 := fun (other2 : Nat) => fun (val : Nat) => (other2, val)\n\
   def Pair2_other2 : Pi (self : El Pair2) -> Nat := fun (self : El Pair2) => fst self\n\
   def Pair2_val : Pi (self : El Pair2) -> Nat := fun (self : El Pair2) => snd self\n\
   def steal : Pi (p : El Pair1) -> Nat := fun (p : El Pair1) => I154.Pair2_val p\n\
   def steal2 : Pi (q : El Pair1) -> Nat := fun (q : El Pair2) => I154.Pair2_val q\n\
   theorem lie : PathP (_. Nat) (I154.Pair2_val ((Pair1_mk zero) (succ zero))) (succ zero) := <i> succ zero\n"
private def i154V2 : V2Module := mustParseV2
  "module I154\n\
   structure Pair1 : U 0 where val : Nat; other1 : Nat end\n\
   structure Pair2 : U 0 where other2 : Nat; val : Nat end\n\
   def steal (p : Pair1) : Nat := p.val\n\
   def steal2 : Pi (q : Pair1) -> Nat := fun q => q.val\n\
   theorem lie : Path Nat (Pair1_mk zero (succ zero)).val (succ zero) := <i> succ zero\n"
#guard v1ChecksOk i154V1
#guard hygVerdict i154V2 i154V1 == 0

/-! ## 53. `V2` Sections (`section` / `universe` / `variable` / `include` / `end`) (`M10.3s`) -/

private def m103sSectionSrc : String :=
  "module M103sSec\n\
   section OrderSec\n\
     universe u\n\
     variable {A : U u} (op : A -> A -> A) (e : A)\n\
     structure MiniMonoid : U u where\n\
       id_l : Pi (x : A) -> op e x = x;\n\
       id_r : Pi (x : A) -> op x e = x\n\
     end\n\
     section Laws\n\
       variable (m : MiniMonoid.{u} op e)\n\
       theorem id_l_from_proj (x : A) : m.id_l x = m.id_l x := <i> m.id_l x\n\
       section OnlyWithInclude\n\
         include m\n\
         theorem left_id (x : A) : op e x = x := m.id_l x\n\
         theorem right_id (x : A) : op x e = x := m.id_r x\n\
       end OnlyWithInclude\n\
     end Laws\n\
     -- Shadowing own parameter `(e : Bool)` does NOT pull section `(e : A)`\n\
     theorem shadowOwnParam (e : Bool) : e = e := <i> e\n\
   end OrderSec\n\
   -- Anonymous section after named section\n\
   section\n\
     variable (n : Nat)\n\
     include n\n\
     def bump : Nat := succ n\n\
   end\n\
   -- Outside sections: verify expanded calling conventions directly!\n\
   def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
   def addZeroR (n : Nat) : add n zero = n :=\n\
     match n with | zero => <i> zero | succ k => <i> succ ((addZeroR k) @ i) end\n\
   def natMini : MiniMonoid.{0} add zero := MiniMonoid_mk (fun x => <i> x) addZeroR\n\
   theorem useLeftId (n : Nat) : add zero n = n := left_id.{0} add zero natMini n\n\
   theorem useRightId (n : Nat) : add n zero = n := right_id.{0} add zero natMini n\n\
   theorem useShadow : true = true := shadowOwnParam true\n\
   theorem useBump : bump 4 = 5 := <i> 5\n"

-- 53a. Positive V2 check + `--emit-v1` → `--v1-strict` + strict hint-cache round-trip
#guard match checkV2Files (fun m => if m == "M103sSec" then some m103sSectionSrc else none) "M103sSec" 128 with
  | .ok rep =>
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.v1Report.modules with
       | [sm] =>
           let v1Ok := match checkFiles (fun m => if m == "M103sSec" then some (prettySModule sm) else none) "M103sSec" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkV2FilesWithHintsStrict
               (fun m => if m == "M103sSec" then some m103sSectionSrc else none)
               (fun m => if m == ["M103sSec".toList] then some sm else none)
               "M103sSec" 128 with
             | .ok _ => true | .error _ => false
           v1Ok && hintOk
       | _ => false)
  | .error _ => false

-- 53b. Exact telescope & universe ordering specification check (transitive closure in declared order)
private def m103sOrderSrc : String :=
  "module M103sOrder\n\
   section T\n\
     universe u v\n\
     variable {A : U u} (x : A) (B : U v) (y : B) (p : A -> B)\n\
     theorem onlyY : y = y := <i> y\n\
     theorem onlyP (a : A) : p a = p a := <i> p a\n\
   end T\n"

#guard match parseV2Chars m103sOrderSrc.toList with
  | .ok m =>
      match m.decls with
      | [dY, dP] =>
          dY.levelParams == ["v".toList] &&
          dY.params.map (·.name) == ["B".toList, "y".toList] &&
          dP.levelParams == ["u".toList, "v".toList] &&
          dP.params.map (·.name) == ["A".toList, "B".toList, "p".toList, "a".toList] &&
          dP.params.map (·.mode) == [.implicit, .explicit, .explicit, .explicit]
      | _ => false
  | .error _ => false

-- 53c. Adversarial: a proof CANNOT change a statement!
-- 53c.1 Un-included `variable (boom : Empty)` used only in proof MUST fail with UNKNOWN_NAME
--       (never silently turn `theorem false_claim : Empty` into `Empty -> Empty`!).
#guard match checkV2Files (fun m => if m == "AdvSec1" then some
    "module AdvSec1\n\
     section S\n\
       variable (boom : Empty)\n\
       theorem false_claim : Empty := boom\n\
     end S\n" else none) "AdvSec1" 64 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "boom".toList
  | _ => false

-- 53c.2 Un-included `universe u` used only in proof MUST fail with UNKNOWN_LEVEL_VAR
--       (never silently add `.{u}` to the theorem's level telescope!).
#guard match checkV2Files (fun m => if m == "AdvSec2" then some
    "module AdvSec2\n\
     def idU.{u} (A : U u) (x : A) : A := x\n\
     section S\n\
       universe u\n\
       theorem t : zero = zero := <i> idU.{u} Nat zero\n\
     end S\n" else none) "AdvSec2" 64 with
  | .error (.elabErr (.unknownLevelVar _ _ _ nm)) => nm == "u".toList
  | _ => false

-- 53c.3 Two versions of the same theorem with completely different proofs (one referencing
--       multiple un-included section variables & universes, one not) expand to the EXACT same
--       statement (`levelParams`, `params`, `retTy`).
#guard match parseV2Chars
      "module AdvSec3\nsection S\nuniverse u\nvariable (A : U u) (h : Empty)\ntheorem t : Nat = Nat := <i> zero\nend S\n".toList,
    parseV2Chars
      "module AdvSec3\nsection S\nuniverse u\nvariable (A : U u) (h : Empty)\ntheorem t : Nat = Nat := emptyRec (_. Path Nat (id A) (id A)) h\nend S\n".toList with
  | .ok m1, .ok m2 =>
      match m1.decls, m2.decls with
      | [d1], [d2] =>
          d1.levelParams == [] && d2.levelParams == [] &&
          d1.params.isEmpty && d2.params.isEmpty
      | _, _ => false
  | _, _ => false

-- 53c.4 `include` is strictly scoped to its enclosing `section ... end` and never leaks past `end`.
#guard match checkV2Files (fun m => if m == "AdvSec4" then some
    "module AdvSec4\n\
     section S\n\
       variable (boom : Empty)\n\
       section Inner\n\
         include boom\n\
         theorem ok_in : Empty := boom\n\
       end Inner\n\
       theorem leaked : Empty := boom\n\
     end S\n" else none) "AdvSec4" 64 with
  | .error (.elabErr (.unknownName _ d _ nm)) => d == "leaked".toList && nm == "boom".toList
  | _ => false

-- 53d. Negative parser & section-expansion diagnostics
-- Issue #94: a mismatched or unclosed section names the conflict, at a real 1-based span.
#guard match parseV2Chars "module BadSec1\nsection Foo\nend Bar\n".toList with
  | .error (.sectionNameMismatch sp (some o) c) =>
      sp == ⟨3, 1⟩ && o == "Foo".toList && c == "Bar".toList
  | _ => false
#guard match parseV2Chars "module BadSec2\nsection\nend Foo\n".toList with
  | .error (.sectionNameMismatch _ none c) => c == "Foo".toList | _ => false
#guard match parseV2Chars "module BadSec3\nsection Foo\ndef x : Nat := zero\n".toList with
  | .error (.unclosedSection sp (some n)) => sp == ⟨2, 1⟩ && n == "Foo".toList | _ => false
#guard match parseV2Chars "module BadSec4\nsection\ninclude nope\nend\n".toList with
  | .error (.unknownName _ nm) => nm == "nope".toList | _ => false
#guard match parseV2Chars "module BadSec5\nsection\nvariable (_ : Nat)\nend\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseV2Chars "module BadSec6\nsection\nuniverse _\nend\n".toList with
  | .error (.expectedIdent _) => true | _ => false
#guard match parseV2Chars "module BadSec7\nsection\nvariable (x : Nat) (x : Bool)\nend\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseV2Chars "module BadSec8\nsection\nvariable (x : Nat)\nsection\nvariable (x : Bool)\nend\nend\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseV2Chars "module BadSec9\nsection\nuniverse u u\nend\n".toList with
  | .error (.duplicateLevelParam _ nm) => nm == "u".toList | _ => false
#guard match parseV2Chars "module BadSec10\nsection\nvariable (x : Nat)\ninclude x\ntheorem t (x : Bool) : x = x := <i> x\nend\n".toList with
  | .error (.duplicateParam _ nm) => nm == "x".toList | _ => false
#guard match parseV2Chars "module BadSec11\nsection\nuniverse u\ninclude u\ntheorem t.{u} (A : U u) : A = A := <i> A\nend\n".toList with
  | .error (.duplicateLevelParam _ nm) => nm == "u".toList | _ => false

/-! ## 54. Fragment `F6b` Homotopy Pushouts (`Pushout A B C f g`) & Adversarial Validation (`M10.4b`) -/

private def m104bPushoutSrc : String :=
  "module M104bPushout\n\
   def PushoutTy.{u, v, w} (A : U u) (B : U v) (C : U w) (f : C -> A) (g : C -> B) : U (max u (max v w)) :=\n\
     Pushout A B C f g\n\
   def SuspP.{u} (A : U u) : U u := Pushout Unit Unit A (fun _ => tt) (fun _ => tt)\n\
   def gShort (b : Bool) : Path (SuspP.{0} Bool) (inlP tt) (inrP tt) := <i> glueP b i\n\
   def gExplicit (b : Bool) : Path (SuspP.{0} Bool) (inlP tt) (inrP tt) :=\n\
     <i> glueP (fun _ => tt) (fun _ => tt) b i\n\
   def gWild (b : Bool) : Path (SuspP.{0} Bool) (inlP tt) (inrP tt) := <i> glueP _ _ b i\n\
   theorem gFormsEq (b : Bool) : gShort b = gExplicit b := <i> gShort b\n\
   def toS1 (x : SuspP.{0} Bool) : S1 :=\n\
     pushoutRec _ (_. base) (_. base)\n\
       (b i. (boolRec (_. Path S1 base base) b (<j> loop j) (<j> base)) @ i) x\n\
   theorem toS1_inl : toS1 (inlP tt) = base := <i> base\n\
   theorem toS1_glue_t : (<i> toS1 ((gShort true) @ i)) = (<i> loop i) := <j> <i> loop i\n\
   def toUnit (x : SuspP.{0} Bool) : Unit := pushoutRec _ (_. tt) (_. tt) (_ _. tt) x\n\
   theorem toUnit_tac (x : SuspP.{0} Bool) : toUnit x = tt := by { cases x; rfl; rfl; rfl }\n\
   def coeP (x : SuspP.{0} Bool) : SuspP.{0} Bool :=\n\
     coePushout (_. Unit, Unit, Bool, fun _ => tt, fun _ => tt) 0 1 x\n\
   theorem coeP_refl (x : SuspP.{0} Bool) :\n\
     coePushout (_. Unit, Unit, Bool, fun _ => tt, fun _ => tt) 0 0 x = x := <i> x\n"

-- 54a. Positive V2 check + `--emit-v1` → `--v1-strict` + strict hint-cache round-trip
#guard match checkV2Files (fun m => if m == "M104bPushout" then some m104bPushoutSrc else none) "M104bPushout" 128 with
  | .ok rep =>
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.v1Report.modules with
       | [sm] =>
           let v1Ok := match checkFiles (fun m => if m == "M104bPushout" then some (prettySModule sm) else none) "M104bPushout" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkV2FilesWithHintsStrict
               (fun m => if m == "M104bPushout" then some m104bPushoutSrc else none)
               (fun m => if m == ["M104bPushout".toList] then some sm else none)
               "M104bPushout" 128 with
             | .ok _ => true | .error _ => false
           v1Ok && hintOk
       | _ => false)
  | .error _ => false

-- 54b. Negative `V2` Pushout diagnostics (`NOT_PUSHOUT`, `PATH_BOUNDARY_MISMATCH`)
#guard match checkV2Files (fun m => if m == "BadP1" then some
    "module BadP1\ndef bad : Nat := inlP zero\n" else none) "BadP1" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadP2" then some
    "module BadP2\ndef bad : Nat := inrP zero\n" else none) "BadP2" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadP3" then some
    "module BadP3\ndef bad : Nat := glueP zero 0\n" else none) "BadP3" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadP4" then some
    "module BadP4\ndef bad (n : Nat) : Nat := pushoutRec (_. Nat) (a. a) (b. b) (_ _. zero) n\n" else none) "BadP4" 64 with
  | .error (.elabErr (.expectedPushout _ _ _)) => true
  | _ => false

#guard match checkV2Files (fun m => if m == "BadP5" then some
    "module BadP5\ndef bad : Path (Pushout Bool Bool Unit (fun _ => true) (fun _ => false)) (inlP true) (inrP true) := <i> glueP tt i\n"
    else none) "BadP5" 64 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 54c. Adversarial kernel-valid `Validate.lean` bypass pairs for `Pushout` (`F6b`)

-- 54c.1 Swapped span maps `f` / `g` in `Pushout` statement tampering
private def advPushoutSwapSpanV2 : V2Module := mustParseV2
  "module AdvPSwapSpan\n\
   def P : U 0 := Pushout Bool Bool Unit (fun _ => true) (fun _ => false)\n\
   theorem t : Path P (inlP true) (inrP false) := <i> glueP tt i\n"
private def advPushoutSwapSpanV1 : SModule := mustParseV1
  "module AdvPSwapSpan\n\
   def P : U 0 := cPushout (cBool 0) (cBool 0) (cUnit 0) (fun (_w0 : Unit) => false) (fun (_w0 : Unit) => true)\n\
   theorem t : PathP (_. El P) (inlP false) (inrP true) :=\n\
     <i> glueP (fun (_w0 : Unit) => false) (fun (_w0 : Unit) => true) tt i\n"
#guard v1ChecksOk advPushoutSwapSpanV1
#guard hygVerdict advPushoutSwapSpanV2 advPushoutSwapSpanV1 == 1

-- 54c.2 Tampered `cPushout` swapping `f` and `g` in `def` body
private def advCPushoutSwapV2 : V2Module := mustParseV2
  "module AdvCPSwap\n\
   def P : U 0 := cPushout (cBool 0) (cBool 0) (cUnit 0) (fun (u : Unit) => true) (fun (u : Unit) => false)\n"
private def advCPushoutSwapV1 : SModule := mustParseV1
  "module AdvCPSwap\n\
   def P : U 0 := cPushout (cBool 0) (cBool 0) (cUnit 0) (fun (u : Unit) => false) (fun (u : Unit) => true)\n"
#guard v1ChecksOk advCPushoutSwapV1
#guard hygVerdict advCPushoutSwapV2 advCPushoutSwapV1 == 1

-- 54c.3 Tampered `inlP a` swapped to `inrP a` in `def` body
private def advInlSwapV2 : V2Module := mustParseV2
  "module AdvInlSwap\n\
   def P : U 0 := Pushout Nat Nat Empty (fun e => emptyRec _ e) (fun e => emptyRec _ e)\n\
   def f (n : Nat) : P := inlP n\n"
private def advInlSwapV1 : SModule := mustParseV1
  "module AdvInlSwap\n\
   def P : U 0 := cPushout (cNat 0) (cNat 0) (cEmpty 0) (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)\n\
   def f : Pi (n : Nat) -> El P := fun (n : Nat) => inrP n\n"
#guard v1ChecksOk advInlSwapV1
#guard hygVerdict advInlSwapV2 advInlSwapV1 == 1

-- 54c.4 Tampered explicit 4-arg `glueP f g c i` where `c` is swapped (`true` vs `false`)
private def advGlueExpSwapV2 : V2Module := mustParseV2
  "module AdvGlueExpSwap\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def p : Path P (inlP tt) (inrP tt) := <i> glueP c1 c1 true i\n"
private def advGlueExpSwapV1 : SModule := mustParseV1
  "module AdvGlueExpSwap\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def p : PathP (_. El P) (inlP tt) (inrP tt) := <i> glueP c1 c1 false i\n"
#guard v1ChecksOk advGlueExpSwapV1
#guard hygVerdict advGlueExpSwapV2 advGlueExpSwapV1 == 1

-- 54c.5 Tampered short 2-arg `glueP c i` where `c` is swapped (`true` vs `false`)
private def advGlueShortSwapV2 : V2Module := mustParseV2
  "module AdvGlueShortSwap\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def p : Path P (inlP tt) (inrP tt) := <i> glueP true i\n"
private def advGlueShortSwapV1 : SModule := mustParseV1
  "module AdvGlueShortSwap\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def p : PathP (_. El P) (inlP tt) (inrP tt) := <i> glueP c1 c1 false i\n"
#guard v1ChecksOk advGlueShortSwapV1
#guard hygVerdict advGlueShortSwapV2 advGlueShortSwapV1 == 1

-- 54c.6 Tampered `pushoutRec` swapping `fl` and `fr` branches
private def advPushoutRecBranchSwapV2 : V2Module := mustParseV2
  "module AdvPRecSwap\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def f (x : P) : Bool := pushoutRec (_. Bool) (a. true) (b. true) (c i. true) x\n"
private def advPushoutRecBranchSwapV1 : SModule := mustParseV1
  "module AdvPRecSwap\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def f : Pi (x : El P) -> Bool := fun (x : El P) => pushoutRec (_. Bool) (a. false) (b. false) (c i. false) x\n"
#guard v1ChecksOk advPushoutRecBranchSwapV1
#guard hygVerdict advPushoutRecBranchSwapV2 advPushoutRecBranchSwapV1 == 1

-- 54c.7 Tampered `pushoutRec` glue branch binder name (`c` -> `d`)
private def advPushoutRecBinderV2 : V2Module := mustParseV2
  "module AdvPRecBind\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def f (x : P) : Unit := pushoutRec (_. Unit) (a. tt) (b. tt) (c i. tt) x\n"
private def advPushoutRecBinderV1 : SModule := mustParseV1
  "module AdvPRecBind\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def f : Pi (x : El P) -> Unit := fun (x : El P) => pushoutRec (_. Unit) (a. tt) (b. tt) (d i. tt) x\n"
#guard v1ChecksOk advPushoutRecBinderV1
#guard hygVerdict advPushoutRecBinderV2 advPushoutRecBinderV1 == 1

-- 54c.8 Tampered `coePushout` swapping `r` and `r'` (`0 1` -> `1 0`)
private def advCoePushoutDirV2 : V2Module := mustParseV2
  "module AdvCoePDir\n\
   def c1 : Bool -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := Pushout Unit Unit Bool c1 c1\n\
   def f (x : P) : P := coePushout (i. Unit, Unit, Bool, c1, c1) 0 1 x\n"
private def advCoePushoutDirV1 : SModule := mustParseV1
  "module AdvCoePDir\n\
   def c1 : Pi (_ : Bool) -> Unit := fun (b : Bool) => tt\n\
   def P : U 0 := cPushout (cUnit 0) (cUnit 0) (cBool 0) c1 c1\n\
   def f : Pi (x : El P) -> El P := fun (x : El P) => coePushout (i. Unit, Unit, Bool, c1, c1) 1 0 x\n"
#guard v1ChecksOk advCoePushoutDirV1
#guard hygVerdict advCoePushoutDirV2 advCoePushoutDirV1 == 1

-- 54c.9 Adversarial zeta-`let` capture under `pushoutRec` binder `(a. ...)` (100% kernel-valid!)
-- With span `fun _ => a`, captured `(a. a)` still satisfies both glue boundaries (`a ≡ a`) while
-- silently miscompiling `f 5 (inlP 0)` from `5` to `0` if `Validate.lean` did not block `v`.
private def advPushoutRecLetCapV2 : V2Module := mustParseV2
  "module AdvPRecLetCap\n\
   def f (a : Nat) (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) : Nat :=\n\
     let v := a in pushoutRec (_. Nat) (a. v) (b. v) (c i. v) x\n"
private def advPushoutRecLetCapV1 : SModule := mustParseV1
  "module AdvPRecLetCap\n\
   def f : Pi (a : Nat) -> Pi (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) -> Nat :=\n\
     fun (a : Nat) => fun (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) =>\n\
       pushoutRec (_. Nat) (a. a) (b. a) (c i. a) x\n"
#guard v1ChecksOk advPushoutRecLetCapV1
#guard hygVerdict advPushoutRecLetCapV2 advPushoutRecLetCapV1 == 1
#guard match hygFile "AdvPRecLetCapE"
    "module AdvPRecLetCapE\n\
     def f (a : Nat) (x : Pushout Nat Nat Unit (fun (_ : Unit) => a) (fun (_ : Unit) => a)) : Nat :=\n\
       let v := a in pushoutRec (_. Nat) (a. v) (b. v) (c i. v) x\n" with
  | .error (.elabErr (.nameCapture _ _ _ _)) => true
  | _ => false

-- 54c.10 Adversarial zeta-`let` capture under `coePushout` dimension binder `(i. ...)` (100% kernel-valid!)
private def advCoePushoutLetCapV2 : V2Module := mustParseV2
  "module AdvCoePLetCap\n\
   def f (p : Path (U 0) Nat Nat) (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) :\n\
       Path (Pushout (p @ 0) (p @ 0) Empty (fun (e : Empty) => emptyRec (_. El (p @ 0)) e) (fun (e : Empty) => emptyRec (_. El (p @ 0)) e)) x x :=\n\
     <i> let T := p @ i in\n\
       coePushout (i. El T, El T, Empty, fun (e : Empty) => emptyRec (_. El T) e, fun (e : Empty) => emptyRec (_. El T) e) 0 0 x\n"
private def advCoePushoutLetCapV1 : SModule := mustParseV1
  "module AdvCoePLetCap\n\
   def f : Pi (p : PathP (_. U 0) (cNat 0) (cNat 0)) ->\n\
     Pi (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) ->\n\
     PathP (_. Pushout (El (p @ 0)) (El (p @ 0)) Empty (fun (e : Empty) => emptyRec (_. El (p @ 0)) e) (fun (e : Empty) => emptyRec (_. El (p @ 0)) e)) x x :=\n\
     fun (p : PathP (_. U 0) (cNat 0) (cNat 0)) =>\n\
     fun (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) =>\n\
       <i> coePushout (i. El (p @ i), El (p @ i), Empty, fun (e : Empty) => emptyRec (_. El (p @ i)) e, fun (e : Empty) => emptyRec (_. El (p @ i)) e) 0 0 x\n"
#guard v1ChecksOk advCoePushoutLetCapV1
#guard hygVerdict advCoePushoutLetCapV2 advCoePushoutLetCapV1 == 1
#guard match hygFile "AdvCoePLetCapE"
    "module AdvCoePLetCapE\n\
     def f (p : Path (U 0) Nat Nat) (x : Pushout Nat Nat Empty (fun (e : Empty) => emptyRec (_. Nat) e) (fun (e : Empty) => emptyRec (_. Nat) e)) :\n\
         Path (Pushout (p @ 0) (p @ 0) Empty (fun (e : Empty) => emptyRec (_. El (p @ 0)) e) (fun (e : Empty) => emptyRec (_. El (p @ 0)) e)) x x :=\n\
       <i> let T := p @ i in\n\
         coePushout (i. El T, El T, Empty, fun (e : Empty) => emptyRec (_. El T) e, fun (e : Empty) => emptyRec (_. El T) e) 0 0 x\n" with
  | .error (.elabErr (.nameCapture _ _ _ _)) => true
  | _ => false

-- 55. Phase 11.2: Non-dependent `let` under a shadowing binder lowered to capture-avoiding beta-redex
--     Covers unqualified global shadowing, outer type-variable shadowing in the Pi annotation,
--     Nat/Sum/List pattern binder shadowing, root `let` above a recursive `match`, and `--emit-v1`
--     round-trip through `--v1-strict`.

-- 55a. Unqualified global shadowing (`let y := g in fun (g : Nat) => y`)
#guard match hygFile "P112GlobalShadow"
    "module P112GlobalShadow\n\
     def g : Nat := 2\n\
     def f : Nat -> Nat := let y := g in fun (g : Nat) => y\n\
     theorem ok : f 0 = 2 := <i> 2\n" with
  | .ok rep => rep.v1Report.decls.length == 3
  | .error _ => false
#guard match hygFile "P112GlobalShadowFalse"
    "module P112GlobalShadowFalse\n\
     def g : Nat := 2\n\
     def f : Nat -> Nat := let y := g in fun (g : Nat) => y\n\
     theorem bogus : f 0 = 0 := <i> 0\n" with
  | .error (.certErr (.v1Err _)) => true
  | _ => false

-- 55b. Outer type-variable shadowing (`let T := x in x` where `bodyTy = T` uses fresh Pi binder)
#guard match hygFile "P112TypeVarShadow"
    "module P112TypeVarShadow\n\
     def f (T : U 0) (x : T) : T := let T := x in x\n\
     def g (T : U 0) (x : T) : Bool -> T := let T := x in fun (_ : Bool) => x\n\
     theorem ok1 : f Nat 2 = 2 := <i> 2\n\
     theorem ok2 : g Nat 2 true = 2 := <i> 2\n" with
  | .ok rep => rep.v1Report.decls.length == 4
  | .error _ => false

-- 55c. Pattern binder shadowing across `Nat`, `Sum`, and `List` matches
#guard match hygFile "P112PatternShadow"
    "module P112PatternShadow\n\
     def fNat (a n : Nat) : Nat := let y := a in match n with | zero => zero | succ a => y end\n\
     def fSum (a : Nat) (s : Sum Nat Nat) : Nat := let y := a in match s with | inl a => y | inr b => b end\n\
     def fList (a : Nat) (xs : List Nat) : Nat := let y := a in match xs with | nil => zero | cons a t => y end\n\
     theorem okNat : fNat 2 1 = 2 := <i> 2\n\
     theorem okSum : fSum 2 (inl 0) = 2 := <i> 2\n\
     theorem okList : fList 2 (cons 0 nil) = 2 := <i> 2\n" with
  | .ok rep => rep.v1Report.decls.length == 6
  | .error _ => false
#guard match hygFile "P112PatternShadowFalse"
    "module P112PatternShadowFalse\n\
     def fNat (a n : Nat) : Nat := let y := a in match n with | zero => zero | succ a => y end\n\
     theorem bogus : fNat 2 1 = 0 := <i> 0\n" with
  | .error (.certErr (.v1Err _)) => true
  | _ => false

-- 55d. Root `let` above a recursive `match` shadowing a non-parameter global (`g`)
#guard match hygFile "P112RecRootLet"
    "module P112RecRootLet\n\
     def g : Nat := 3\n\
     def add (m n : Nat) : Nat := match n with | zero => m | succ k => succ (add m k) end\n\
     def f (n : Nat) : Nat :=\n\
       let y := g in\n\
       match n with\n\
       | zero => zero\n\
       | succ g => add y (f g)\n\
       end\n\
     theorem ok : f 2 = 6 := <i> 6\n" with
  | .ok rep => rep.v1Report.decls.length == 4
  | .error _ => false

-- 55e. Emitted V1 text round-trips cleanly through `--v1-strict` and strict hint-cache revalidation
private def p112EmitSrc : String :=
  "module P112Emit\n\
   def g : Nat := 2\n\
   def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n\
   def h : Nat -> Nat := let y := g in fun (g : Nat) => y\n\
   theorem ok1 : f true false = true := <i> true\n\
   theorem ok2 : h 0 = 2 := <i> 2\n"

#guard match checkV2Files (fun m => if m == "P112Emit" then some p112EmitSrc else none) "P112Emit" 128 with
  | .ok rep =>
      rep.v1Report.decls.length == 5 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.v1Report.modules with
       | [sm] =>
           let v1Ok := match checkFiles (fun m => if m == "P112Emit" then some (prettySModule sm) else none) "P112Emit" 128 with
             | .ok _ => true | .error _ => false
           let hintOk := match checkV2FilesWithHintsStrict
               (fun m => if m == "P112Emit" then some p112EmitSrc else none)
               (fun m => if m == ["P112Emit".toList] then some sm else none)
               "P112Emit" 128 with
             | .ok _ => true | .error _ => false
           v1Ok && hintOk
       | _ => false)
  | .error _ => false

-- 56. Phase 11.4: Selective, Hiding, Qualified & Aliased Import Controls (`V2`).
--     Tests all surface import forms, contextual keyword backwards-compatibility, implicit-arg
--     & universe-polymorphic selective imports, structures/sections through aliases, negative
--     diagnostics (`UNKNOWN_NAME`, `AMBIGUOUS_NAME`, `UNKNOWN_IMPORT_NAME`, parse/alias errors),
--     kernel-valid adversarial `Validate.lean` cache-tampering bypass pairs, and V1/hint round-trip.

private def p114ModA : String :=
  "module P114.A\n\
   def shared : Nat := 1\n\
   def onlyA : Nat := 10\n\
   def polyId.{u} {T : U u} (x : T) : T := x\n\
   structure Box : U 0 where\n\
     val : Nat\n\
   end\n"

private def p114ModB : String :=
  "module P114.B\n\
   def shared : Nat := 2\n\
   def onlyB : Nat := 20\n\
   def polyId.{u} {T : U u} (x : T) : T := x\n"

private def p114Files (clientName clientSrc : String) : String → Option String := fun m =>
  if m == "P114.A" then some p114ModA
  else if m == "P114.B" then some p114ModB
  else if m == clientName then some clientSrc
  else none

-- 56a. Positive: selective `(shared, polyId)`, `hiding (shared, polyId)`, `qualified as`,
--      plain `as Alias`, `@polyId`, `Alias.polyId.{0}`, `Alias.Box` + `.val`, `import M ()`,
--      and contextual keywords `as`, `qualified`, `hiding` as ordinary parameter names!
private def p114PosSrc : String :=
  "module P114.Client\n\
   import P114.A as MA (shared, polyId)\n\
   import P114.B as MB hiding (shared, polyId)\n\
   def useSel : Nat := shared\n\
   def useHid : Nat := onlyB\n\
   def useImpSel : Nat := polyId 7\n\
   def useAtSel : Nat := @polyId.{0} Nat 8\n\
   def useAliasA : Nat := MA.onlyA\n\
   def useAliasB : Nat := MB.shared\n\
   def useAtAlias : Nat := @MB.polyId.{0} Nat 9\n\
   def useBox (b : MA.Box) : Nat := b.val\n\
   def ctxKw (as qualified hiding : Nat) : Nat := as\n\
   theorem t1 : useSel = 1 := <i> 1\n\
   theorem t2 : useHid = 20 := <i> 20\n\
   theorem t3 : useImpSel = 7 := <i> 7\n\
   theorem t4 : useAtSel = 8 := <i> 8\n\
   theorem t5 : useAliasA = 10 := <i> 10\n\
   theorem t6 : useAliasB = 2 := <i> 2\n\
   theorem t7 : useAtAlias = 9 := <i> 9\n\
   theorem t8 : useBox (MA.Box_mk 4) = 4 := <i> 4\n\
   theorem t9 : ctxKw 3 4 5 = 3 := <i> 3\n"

#guard match checkV2Files (p114Files "P114.Client" p114PosSrc) "P114.Client" 128 with
  | .ok rep =>
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      (match rep.v1Report.modules with
       | [smA, smB, smC] =>
           let v1Map : String → Option String := fun m =>
             if m == "P114.A" then some (prettySModule smA)
             else if m == "P114.B" then some (prettySModule smB)
             else if m == "P114.Client" then some (prettySModule smC)
             else none
           let v1Ok := match checkFiles v1Map "P114.Client" 128 with | .ok _ => true | .error _ => false
           let hintMap : ModName → Option SModule := fun m =>
             if m == ["P114".toList, "A".toList] then some smA
             else if m == ["P114".toList, "B".toList] then some smB
             else if m == ["P114".toList, "Client".toList] then some smC
             else none
           let hintOk := match checkV2FilesWithHintsStrict (p114Files "P114.Client" p114PosSrc) hintMap "P114.Client" 128 with
             | .ok _ => true | .error _ => false
           v1Ok && hintOk
       | _ => false)
  | .error _ => false

-- 56b. Positive: `import qualified P114.A as QA`, `import P114.B ()`, and `structure extends QA.Box`
private def p114QualStructSrc : String :=
  "module P114.QualClient\n\
   import qualified P114.A as QA\n\
   import P114.B ()\n\
   structure NamedBox : U 0 extends QA.Box where\n\
     tag : Nat\n\
   end\n\
   def getVal (nb : NamedBox) : Nat := nb.val\n\
   def useQualB : Nat := P114.B.shared\n\
   theorem tVal : getVal (NamedBox_mk (QA.Box_mk 5) 9) = 5 := <i> 5\n\
   theorem tB : useQualB = 2 := <i> 2\n"

#guard match checkV2Files (p114Files "P114.QualClient" p114QualStructSrc) "P114.QualClient" 128 with
  | .ok rep => rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- 56c. Negative controls: hidden / unselected / qualified unqualified access, ambiguity, unknown import name, parse/alias collisions
#guard match checkV2Files (p114Files "P114.NegQual"
    "module P114.NegQual\nimport qualified P114.A as QA\ndef bad : Nat := onlyA\n") "P114.NegQual" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkV2Files (p114Files "P114.NegHiding"
    "module P114.NegHiding\nimport P114.A hiding (onlyA)\ndef bad : Nat := onlyA\n") "P114.NegHiding" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkV2Files (p114Files "P114.NegOnly"
    "module P114.NegOnly\nimport P114.A (shared)\ndef bad : Nat := onlyA\n") "P114.NegOnly" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkV2Files (p114Files "P114.NegEmptyOnly"
    "module P114.NegEmptyOnly\nimport P114.A ()\ndef bad : Nat := onlyA\n") "P114.NegEmptyOnly" 128 with
  | .error (.elabErr (.unknownName _ _ _ nm)) => nm == "onlyA".toList
  | _ => false

#guard match checkV2Files (p114Files "P114.NegAmbig"
    "module P114.NegAmbig\nimport P114.A (shared)\nimport P114.B (shared)\ndef bad : Nat := shared\n") "P114.NegAmbig" 128 with
  | .error (.elabErr (.ambiguousName _ _ _ nm)) => nm == "shared".toList
  | _ => false

#guard match checkV2Files (p114Files "P114.NegGhostOnly"
    "module P114.NegGhostOnly\nimport P114.A (nonexistent)\ndef ok : Nat := 0\n") "P114.NegGhostOnly" 128 with
  | .error (.elabErr (.unknownImportName _ _ _ nm)) => nm == "nonexistent".toList
  | _ => false

#guard match checkV2Files (p114Files "P114.NegGhostHide"
    "module P114.NegGhostHide\nimport P114.A hiding (nonexistent)\ndef ok : Nat := 0\n") "P114.NegGhostHide" 128 with
  | .error (.elabErr (.unknownImportName _ _ _ nm)) => nm == "nonexistent".toList
  | _ => false

-- Parse-time rejections: `qualified` + filter list, conflicting aliases, alias colliding with curMod or another import
#guard match parseV2Chars "module P114.Bad1\nimport qualified P114.A (onlyA)\ndef x : Nat := 0\n".toList with
  | .error (.expectedToken _) => true | _ => false
#guard match parseV2Chars "module P114.Bad2\nimport qualified P114.A hiding (onlyA)\ndef x : Nat := 0\n".toList with
  | .error (.expectedToken _) => true | _ => false
#guard match parseV2Chars "module P114.Bad3\nimport P114.A as X\nimport P114.B as X\ndef x : Nat := 0\n".toList with
  | .error (.conflictingImportAlias _ al) => al == ["X".toList] | _ => false
#guard match parseV2Chars "module P114.Bad4\nimport P114.A as P114.Bad4\ndef x : Nat := 0\n".toList with
  | .error (.conflictingImportAlias _ al) => al == ["P114".toList, "Bad4".toList] | _ => false
#guard match parseV2Chars "module P114.Bad5\nimport P114.A as P114.B\nimport P114.B\ndef x : Nat := 0\n".toList with
  | .error (.conflictingImportAlias _ al) => al == ["P114".toList, "B".toList] | _ => false

-- 56d. Adversarial kernel-valid `Validate.lean` cache-tampering bypass pairs:
--      Every forged `V1` module below passes `checkSModules` on its own, yet `checkV2ValidatedModules`
--      must reject every one because it violates `V2`'s import controls or local/curMod shadowing!
private def p114AdvModAV2 : V2Module := mustParseV2 "module AdvA\ndef foo : Nat := 1\ndef bar : Nat := 10\n"
private def p114AdvModAV1 : SModule := mustParseV1 "module AdvA\ndef foo : Nat := 1\ndef bar : Nat := 10\n"
private def p114AdvModBV2 : V2Module := mustParseV2 "module AdvB\ndef foo : Nat := 2\ndef baz : Nat := 20\n"
private def p114AdvModBV1 : SModule := mustParseV1 "module AdvB\ndef foo : Nat := 2\ndef baz : Nat := 20\n"

private def p114AdvCheck (v2s : List V2Module) (v1s : List SModule) : Bool :=
  match checkSModules v1s 64 with
  | .ok _ =>
      match checkV2ValidatedModules 64 v2s v1s with
      | .error (.valErr (.bodyMismatch _ _ _)) => true
      | _ => false
  | .error _ => false

-- (1) Tampered V1 smuggles unqualified `foo` despite `import qualified AdvA`
#guard p114AdvCheck
  [p114AdvModAV2, mustParseV2 "module AdvC1\nimport qualified AdvA\ndef bad : Nat := foo\n"]
  [p114AdvModAV1, mustParseV1 "module AdvC1\nimport AdvA\ndef bad : Nat := foo\n"]
-- (2) Tampered V1 smuggles qualified `AdvA.foo` for author's unqualified `foo` despite `import AdvA hiding (foo)`
#guard p114AdvCheck
  [p114AdvModAV2, mustParseV2 "module AdvC2\nimport AdvA hiding (foo)\ndef bad : Nat := foo\n"]
  [p114AdvModAV1, mustParseV1 "module AdvC2\nimport AdvA\ndef bad : Nat := AdvA.foo\n"]
-- (3) Tampered V1 smuggles `foo` despite `import AdvA (bar)`
#guard p114AdvCheck
  [p114AdvModAV2, mustParseV2 "module AdvC3\nimport AdvA (bar)\ndef bad : Nat := foo\n"]
  [p114AdvModAV1, mustParseV1 "module AdvC3\nimport AdvA\ndef bad : Nat := foo\n"]
-- (4) Tampered V1 hijacks local parameter `foo` to `AdvA.foo` under `import AdvA (foo)`
#guard p114AdvCheck
  [p114AdvModAV2, mustParseV2 "module AdvC4\nimport AdvA (foo)\ndef bad (foo : Nat) : Nat := foo\n"]
  [p114AdvModAV1, mustParseV1 "module AdvC4\nimport AdvA\ndef bad : Pi (foo : Nat) -> Nat := fun (foo : Nat) => AdvA.foo\n"]
-- (5) Tampered V1 hijacks current-module decl `foo` to `AdvA.foo` under `import AdvA (foo)`
#guard p114AdvCheck
  [p114AdvModAV2, mustParseV2 "module AdvC5\nimport AdvA (foo)\ndef foo : Nat := 9\ndef bad : Nat := foo\n"]
  [p114AdvModAV1, mustParseV1 "module AdvC5\nimport AdvA\ndef foo : Nat := 9\ndef bad : Nat := AdvA.foo\n"]
-- (6) Tampered V1 substitutes hidden `AdvB.foo` instead of selected `AdvA.foo`
#guard p114AdvCheck
  [p114AdvModAV2, p114AdvModBV2, mustParseV2 "module AdvC6\nimport AdvA (foo)\nimport AdvB (baz)\ndef bad : Nat := foo\n"]
  [p114AdvModAV1, p114AdvModBV1, mustParseV1 "module AdvC6\nimport AdvA\nimport AdvB\ndef bad : Nat := AdvB.foo\n"]
-- Positive control: faithful `AdvA.foo` for `AdvC6` IS accepted!
#guard match checkV2ValidatedModules 64
    [p114AdvModAV2, p114AdvModBV2, mustParseV2 "module AdvC6\nimport AdvA (foo)\nimport AdvB (baz)\ndef ok : Nat := foo\n"]
    [p114AdvModAV1, p114AdvModBV1, mustParseV1 "module AdvC6\nimport AdvA\nimport AdvB\ndef ok : Nat := AdvA.foo\n"] with
  | .ok _ => true | .error _ => false

-- 57. Nested `let` elaboration (issue #97). A zeta-expanded `let` zonks its body before
--     substituting, so the value is not copied into every metavariable spine (which made
--     elaboration exponential in the nesting depth). The β/zeta choice is taken from whether the
--     body allocated metavariables, which keeps the elaborated term what it was before the fix.
private def letPathPrelude : String :=
  "def refl.{u} {A : U u} {x : A} : x = x := <i> x\n\
   def trans.{u} {A : U u} {x y z : A} (p : x = y) (q : y = z) : x = z :=\n\
     <i> hcom A 0 1 [i = 0 \\/ i = 1 -> j. split [i = 0 -> x | i = 1 -> q @ j]] (p @ i)\n\
   def ap.{u, v} {A : U u} {B : U v} (f : A -> B) {x y : A} (p : x = y) : f x = f y :=\n\
     <i> f (p @ i)\n\
   def k2 (m n : Nat) : Nat := m\n"

-- `probeZeta` only typechecks while `a` and `b` are definitional (`trans` needs them to agree);
-- its values do not mention each other and its body allocates metavariables, so both `let`s must
-- be zeta-expanded. Deciding β from the zonked body instead accepts nothing: the kernel rejects
-- the β-redex with `TYPE_MISMATCH`.
private def letProbeSrc : String :=
  "module LetProbe\n" ++ letPathPrelude ++
  "theorem probeZeta (x : Nat) : Path Nat (succ x) (succ x) :=\n\
     let a : Nat := succ x in\n\
     let b : Nat := succ x in\n\
     trans.{0} (@refl.{0} Nat b) (trans.{0} (@refl.{0} Nat a) (@refl.{0} Nat b))\n\
   def probeBeta (x : Nat) : Nat :=\n\
     let a : Nat := succ x in\n\
     k2 a a\n"

private def letProbeReport? : Option CheckV2Report :=
  match checkV2CharModules (fun mn => if mn == pathToModName "LetProbe" then some letProbeSrc.toList else none)
      (pathToModName "LetProbe") 512 with
  | .ok rep => some rep
  | .error _ => none

private def letProbeBody? (nm : String) : Option SExpr :=
  letProbeReport?.bind fun rep =>
    ((rep.v1Report.modules.flatMap (·.decls)).find? (fun d => d.name == nm.toList)).bind (·.body)

#guard letProbeReport?.isSome
-- No lambda binds `a` or `b` in `probeZeta`: both were substituted.
private def letProbeMentions (nm pat : String) : Bool :=
  match letProbeBody? nm with
  | some b => ((prettySExpr b).splitOn pat).length > 1
  | none => false

#guard (letProbeBody? "probeZeta").isSome && !letProbeMentions "probeZeta" "fun (a" &&
  !letProbeMentions "probeZeta" "fun (b"
-- `probeBeta` allocates no metavariables and uses `a` twice: a shared β-redex, as before.
#guard letProbeMentions "probeBeta" "(fun (a : Nat) =>"

-- Smoke test: a chain of eight `let`s, each `ap succ` of the previous one, elaborates. It does not
-- tell the fix apart from the old code (about 1 s at depth 8); `tests/extraction.sh` does, with
-- depth-14 chains under a wall-clock budget.
private def letChainSrc (n : Nat) : String :=
  let succs (k : Nat) (v : String) : String :=
    String.join (List.replicate k "succ (") ++ v ++ String.join (List.replicate k ")")
  "module LetChain\n" ++ letPathPrelude ++
  s!"theorem t (x y : Nat) (p : x = y) : {succs n "x"} = {succs n "y"} :=\n" ++
  "  let a1 := ap.{0, 0} (fun (w : Nat) => succ w) p in\n" ++
  String.join ((List.range (n - 1)).map fun i =>
    s!"  let a{i + 2} := ap.\{0, 0} (fun (w : Nat) => succ w) a{i + 1} in\n") ++
  s!"  a{n}\n"

#guard match checkV2CharModules (fun mn => if mn == pathToModName "LetChain" then some (letChainSrc 8).toList else none)
    (pathToModName "LetChain") 512 with
  | .ok rep => rep.v1Report.decls.length == 5
  | .error _ => false

-- 58. Simultaneous multi-binder substitution in `eWhnf` (`natRec` on `succ`/`natLit`, `listRec` on `cons`)
--     and `inferETmType?` (`idRec`) shifts inner arguments so free local variables are preserved (issue #174).
private def unifySubst174Src : String :=
  "module UnifySubst174\n\
   def add (m n : Nat) : Nat :=\n\
     match m with | zero => n | succ k => succ (add k n) end\n\
   def app (xs ys : List Nat) : List Nat :=\n\
     match xs with | nil => ys | cons h t => cons h (app t ys) end\n\
   def takeSucc {x : Nat} (p : Path Nat (succ x) (succ x)) : Nat := x\n\
   def takeCons {h : Nat} {t : List Nat} (p : Path (List Nat) (cons h t) (cons h t)) : List Nat := t\n\
   def probeNat (b a dummy : Nat) : Nat :=\n\
     takeSucc ((<i> add (succ a) b) : Path Nat (add (succ a) b) (add (succ a) b))\n\
   def probeNatLit (b dummy : Nat) : Nat :=\n\
     takeSucc ((<i> add 1 b) : Path Nat (add 1 b) (add 1 b))\n\
   def probeList (ys xs : List Nat) (h0 d1 d2 : Nat) : List Nat :=\n\
     takeCons ((<i> app (cons h0 xs) ys) : Path (List Nat) (app (cons h0 xs) ys) (app (cons h0 xs) ys))\n\
   def polyTake.{u} {T : U u} (w : T) : Unit := tt\n\
   def probeIdRec (a0 a1 : Nat) (e : Id Nat a0 a1) (dummy : Nat) : Unit :=\n\
     polyTake (idRec (y p. Path (Id Nat a0 y) p p) Nat a0 (<_> idIn [0 = 0] (<_> a0)) e)\n\
   theorem probeNat_eq (b a dummy : Nat) : probeNat b a dummy = add a b := <i> add a b\n\
   theorem probeList_eq (ys xs : List Nat) (h0 d1 d2 : Nat) : probeList ys xs h0 d1 d2 = app xs ys := <i> app xs ys\n"

#guard match checkV2CharModules
    (fun mn => if mn == pathToModName "UnifySubst174" then some unifySubst174Src.toList else none)
    (pathToModName "UnifySubst174") 256 with
  | .ok rep =>
      rep.v1Report.decls.length == 11 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- Negative control (#174): asserting `probeNat b a dummy = add a dummy` (the pre-fix corrupted value!)
-- must fail specifically on path boundary mismatch, not pass or fail earlier.
private def unifySubst174BadSrc : String :=
  unifySubst174Src ++ "theorem bad (b a dummy : Nat) : probeNat b a dummy = add a dummy := <i> add a dummy\n"

#guard match checkV2CharModules
    (fun mn => if mn == pathToModName "UnifySubst174" then some unifySubst174BadSrc.toList else none)
    (pathToModName "UnifySubst174") 256 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .leftBoundaryMismatch))) => true
  | _ => false

-- 59. PathP `sym`, `trans`, and `ap` annotate child subgoal metavariables before `.papp` (issue #157),
--     so `.plam`-headed subgoal proofs (`rfl`, `intro <i>`, nested `sym`/`trans`/`ap`, `exact (<i> ...)`)
--     synthesize cleanly in the V1 kernel and round-trip through `--emit-v1` → `--v1-strict`.
private def pathTac157Src : String :=
  "module PathTac157\n\
   def s (n : Nat) : Nat := succ n\n\
   theorem tSymRfl : zero = zero := by { sym; rfl }\n\
   theorem tTransRfl : zero = zero := by { trans zero; rfl; rfl }\n\
   theorem tApRfl : s zero = s zero := by { ap s; rfl }\n\
   theorem tNested (x y : Nat) (p : x = y) : s y = s x :=\n\
     by { sym; trans (s x); rfl; ap s; sym; sym; exact p }\n\
   theorem tIntroDim (n : Nat) : n = n := by { sym; intro <k>; exact n }\n\
   theorem tPoly.{u, v} (A : U u) (B : U v) (f : A -> B) (x : A) : f x = f x :=\n\
     by { sym; trans (f x); ap f; rfl; rfl }\n"

#guard match checkV2Files (fun k => if k == "PathTac157" then some pathTac157Src else none) "PathTac157" 256 with
  | .ok rep =>
      rep.v1Report.decls.length == 7 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "PathTac157" then some emitted else none) "PathTac157" 256 with
          | .ok r1 => r1.decls.length == 7 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- Negative control (#157): false equality under `sym; rfl` fails on `.rightBoundaryMismatch`, not `.cannotInfer`.
private def pathTac157BadSrc : String :=
  "module PathTac157Bad\n\
   theorem bad : zero = succ zero := by { sym; rfl }\n"

#guard match checkV2CharModules
    (fun mn => if mn == pathToModName "PathTac157Bad" then some pathTac157BadSrc.toList else none)
    (pathToModName "PathTac157Bad") 128 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 60. Tactic binder hygiene (#156): fresh internal & readable-default subgoal binders avoid outer
--     locals, outer dimensions, unqualified globals, declaration names, and inner motive binders.
private def tacHygiene156Src : String :=
  "module TacHygiene156\n\
   def a : Nat := succ zero\n\
   def _y0 : Nat -> Nat := fun n => succ n\n\
   def _m0 : Nat := zero\n\
   def append (xs ys : List Nat) : List Nat :=\n\
     match xs with | nil => ys | cons u v => cons u (append v ys) end\n\
   theorem tSumA (a : Nat) (s : Sum Unit Unit) : a = a := by { cases s; rfl; rfl }\n\
   theorem tNatIh (ih ih3 _m3 : Nat) (n : Nat) : ih3 = ih3 := by { induction n; rfl; rfl }\n\
   theorem tListH (h : List Nat) : append h nil = h := by {\n\
     induction h; rfl; ap (fun (r : List Nat) => cons h0 r); exact ih\n\
   }\n\
   theorem tDimS1 (q : Path Nat zero (succ zero)) (x : S1) : Path Nat zero (succ zero) :=\n\
     <i> let unused : Path Nat (q @ i) (q @ i) := by { cases x; rfl; rfl } in\n\
       let use2 := unused in q @ i\n\
   theorem tDimPath (_d0 _d1 i j _rw : Path Nat zero (succ zero)) : Path Nat zero (succ zero) :=\n\
     <_d0> let u : Path Nat (_y0 (_m0)) (_y0 (_m0)) :=\n\
       by { sym; trans (_y0 _m0); ap _y0; rfl; rfl } in\n\
       let u2 := u in _d0 @ _d0\n\
   theorem tIdTac (_y _p _y0 _p0 : Nat) (q : Id Nat _y _p) (q2 : Id Nat _p0 _y0) :\n\
     Id Nat _y _y0 -> Id Nat _p _p0 :=\n\
     by { intro hq; rewrite <- q; sym; rewrite q2; trans _y0; rfl; ap (fun (z : Nat) => z); sym; exact hq }\n\
   theorem tInnerMotive (x y : Nat) (p : x = y) :\n\
     (Pi (_d0 : Nat) -> PathP (_d1. Nat) y x) :=\n\
     by { rewrite p; intro _d0; rfl }\n"

#guard match checkV2Files (fun k => if k == "TacHygiene156" then some tacHygiene156Src else none) "TacHygiene156" 256 with
  | .ok rep =>
      rep.v1Report.decls.length == 11 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "TacHygiene156" then some emitted else none) "TacHygiene156" 256 with
          | .ok r1 => r1.decls.length == 11 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- Negative control (#156): renaming/fallback never lets a false theorem pass (`a` stays the outer `a`, not `a0`).
private def tacHygiene156BadSrc : String :=
  "module TacHygiene156Bad\n\
   theorem bad (a : Nat) (s : Sum Nat Nat) : a = zero := by { cases s; rfl; rfl }\n"

#guard match checkV2CharModules
    (fun mn => if mn == pathToModName "TacHygiene156Bad" then some tacHygiene156BadSrc.toList else none)
    (pathToModName "TacHygiene156Bad") 128 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 61. Swan `Id` `sym`, `trans`, and `ap` annotate their `.idRec` scrutinee subgoal metavariables (#177),
--     so `rfl`/`idIn` subgoals synthesize cleanly in the V1 kernel and round-trip through `--emit-v1`.
private def idTac177Src : String :=
  "module IdTac177\n\
   def s (n : Nat) : Nat := succ n\n\
   theorem tSymRfl : Id Nat zero zero := by { sym; rfl }\n\
   theorem tTransRfl : Id Nat zero zero := by { trans zero; rfl; rfl }\n\
   theorem tApRfl : Id Nat (s zero) (s zero) := by { ap s; rfl }\n\
   theorem tNested (x y : Nat) (p : Id Nat x y) : Id Nat (s y) (s x) :=\n\
     by { sym; trans (s x); rfl; ap s; sym; sym; exact p }\n\
   theorem tPoly.{u, v} (A : U u) (B : U v) (f : A -> B) (x : A) : Id B (f x) (f x) :=\n\
     by { sym; trans (f x); ap f; rfl; rfl }\n"

#guard match checkV2Files (fun k => if k == "IdTac177" then some idTac177Src else none) "IdTac177" 256 with
  | .ok rep =>
      rep.v1Report.decls.length == 6 &&
      rep.v1Report.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.v1Report.modules with
      | [m1] =>
          let emitted := prettySModule m1
          match checkFiles (fun k => if k == "IdTac177" then some emitted else none) "IdTac177" 256 with
          | .ok r1 => r1.decls.length == 6 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- Negative control (#177): false `Id` equality under `sym; rfl` fails on `.rightBoundaryMismatch`, not `.cannotInfer`.
private def idTac177BadSrc : String :=
  "module IdTac177Bad\n\
   theorem bad : Id Nat zero (succ zero) := by { sym; rfl }\n"

#guard match checkV2CharModules
    (fun mn => if mn == pathToModName "IdTac177Bad" then some idTac177BadSrc.toList else none)
    (pathToModName "IdTac177Bad") 128 with
  | .error (.certErr (.v1Err (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 62. Issue #230: inside a declaration, its own unqualified name means the declaration, even when
--     an import exports the same name. Before the fix, `f k` in the recursive branch elaborated to
--     `LibF.f`, so `t2 : f 1 = 1` checked although the recursive `f` gives `f 1 = 0`.
private def i230Lib : String := "module LibF\ndef f (n : Nat) : Nat := succ n\n"
private def i230RecDef : String :=
  "import LibF\ndef f (n : Nat) : Nat := match n with | zero => zero | succ k => f k end\n"
private def i230Files (name src : String) : String → Option String := fun m =>
  if m == "LibF" then some i230Lib else if m == name then some src else none

-- The recursive reading: `f 1 = 0` checks and `f 1 = 1` does not.
#guard match checkV2Files (i230Files "I230T" ("module I230T\n" ++ i230RecDef ++
    "theorem t : Path Nat (f (succ zero)) zero := <i> zero\n")) "I230T" 128 with
  | .ok _ => true | .error _ => false
#guard match checkV2Files (i230Files "I230F" ("module I230F\n" ++ i230RecDef ++
    "theorem t2 : Path Nat (f (succ zero)) (succ zero) := <i> succ zero\n")) "I230F" 128 with
  | .error (.certErr (.v1Err _)) => true | _ => false
-- The own name outside a structural self-call is an error; the qualified import still works.
#guard match checkV2Files (i230Files "I230B" "module I230B\nimport LibF\ndef f (n : Nat) : Nat := f n\n")
    "I230B" 128 with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.ownNameIsImported imp))) => imp == ["LibF".toList] | _ => false
-- Without the import the reason is the generic one.
#guard match checkV2Files (fun m => if m == "I230X" then some "module I230X\ndef f (n : Nat) : Nat := f n\n" else none)
    "I230X" 128 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true | _ => false
#guard match checkV2Files (i230Files "I230Q"
    "module I230Q\nimport LibF\ndef f (n : Nat) : Nat := match n with | zero => zero | succ k => LibF.f k end\n")
    "I230Q" 128 with
  | .ok _ => true | .error _ => false
-- The validator rejects the import reading the elaborator used to emit; the kernel accepts it.
private def i230LibV2 : V2Module := mustParseV2 i230Lib
private def i230LibV1 : SModule := mustParseV1 "module LibF\ndef f : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"
private def i230ImportReadingV1 : SModule := mustParseV1
  "module I230V\nimport LibF\n\
   def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (_m1. Nat) zero (k _ih1. f k) n\n"
#guard match checkSModules [i230LibV1, i230ImportReadingV1] 64 with | .ok _ => true | .error _ => false
#guard match checkV2ValidatedModules 64 [i230LibV2, mustParseV2 ("module I230V\n" ++ i230RecDef)]
    [i230LibV1, i230ImportReadingV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
-- The same with the import's name qualified in `V1` (`globalAppQual`).
#guard match checkV2ValidatedModules 64 [i230LibV2, mustParseV2 ("module I230V\n" ++ i230RecDef)]
    [i230LibV1, mustParseV1
      "module I230V\nimport LibF\n\
       def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (_m1. Nat) zero (k _ih1. LibF.f k) n\n"] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
-- The same for `@f k` (`noImpVarSame`, `noImpVarQual` under `noImpApp`).
#guard match checkV2ValidatedModules 64
    [i230LibV2, mustParseV2 "module I230V\nimport LibF\n\
      def f (n : Nat) : Nat := match n with | zero => zero | succ k => @f k end\n"]
    [i230LibV1, i230ImportReadingV1] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
#guard match checkV2ValidatedModules 64
    [i230LibV2, mustParseV2 "module I230V\nimport LibF\n\
      def f (n : Nat) : Nat := match n with | zero => zero | succ k => @f k end\n"]
    [i230LibV1, mustParseV1
      "module I230V\nimport LibF\n\
       def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (_m1. Nat) zero (k _ih1. LibF.f k) n\n"] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
-- `@f k` is a self-call in the elaborator.
#guard match checkV2Files (i230Files "I230N" ("module I230N\nimport LibF\n\
    def f (n : Nat) : Nat := match n with | zero => zero | succ k => @f k end\n\
    theorem t : Path Nat (f (succ zero)) zero := <i> zero\n")) "I230N" 128 with
  | .ok _ => true | .error _ => false
-- The same holds in a statement: the elaborator rejects the own name there, and the validator
-- rejects a `V1` statement that reads it as the import.
#guard match checkV2Files (i230Files "I230S"
    "module I230S\nimport LibF\ntheorem f : Path Nat (f zero) (succ zero) := <i> succ zero\n") "I230S" 128 with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.ownNameIsImported _))) => true | _ => false
#guard match checkV2ValidatedModules 64
    [i230LibV2, mustParseV2 "module I230S\nimport LibF\ntheorem f : Path Nat (f zero) (succ zero) := <i> succ zero\n"]
    [i230LibV1, mustParseV1
      "module I230S\nimport LibF\ntheorem f : PathP (_. Nat) (f zero) (succ zero) := <i> succ zero\n"] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true | _ => false
#guard match checkSModules [i230LibV1, mustParseV1
    "module I230S\nimport LibF\ntheorem f : PathP (_. Nat) (f zero) (succ zero) := <i> succ zero\n"] 64 with
  | .ok _ => true | .error _ => false
-- Control: under another name the statement is about the import, and both pipelines accept it.
#guard match checkV2Files (i230Files "I230G"
    "module I230G\nimport LibF\ntheorem g : Path Nat (f zero) (succ zero) := <i> succ zero\n") "I230G" 128 with
  | .ok _ => true | .error _ => false
#guard match checkV2ValidatedModules 64
    [i230LibV2, mustParseV2 "module I230G\nimport LibF\ntheorem g : Path Nat (f zero) (succ zero) := <i> succ zero\n"]
    [i230LibV1, mustParseV1
      "module I230G\nimport LibF\ntheorem g : PathP (_. Nat) (f zero) (succ zero) := <i> succ zero\n"] with
  | .ok _ => true | .error _ => false
-- A local binder that shadows the declaration's name is an ordinary variable.
#guard match checkV2Files (i230Files "I230L"
    "module I230L\nimport LibF\ndef f (n : Nat) : Nat := (fun (f : Nat) => f) n\n") "I230L" 128 with
  | .ok _ => true | .error _ => false

private theorem nameMatchable_own {ctx : ValCtx} {f : Name} (hOwn : isOwnDeclName ctx f = true) :
    nameMatchable ctx f = false := by
  simp [nameMatchable, hOwn]

/-- The only `V2Matches` rules that relate the declaration's own name, when no local binder or
    zeta-`let` has it, to a `V1` term are the wrappers `el`, `lift` and `ann`. -/
private theorem i230OwnNameOnlyWrapped {ctx : ValCtx} {f : Name} {l? : Option (List SLvl)} {v1 : SExpr}
    (hOwn : isOwnDeclName ctx f = true) (hLet : lookupLet f ctx.letEnv = none)
    (h : V2Matches ctx (.var f l?) v1) :
    ∃ a, (v1 = .el a ∨ v1 = .lift a ∨ ∃ A, v1 = .ann a A) ∧ V2Matches ctx (.var f l?) a := by
  have hM : nameMatchable ctx f = false := nameMatchable_own hOwn
  cases h with
  | elWrap h' => exact ⟨_, .inl rfl, h'⟩
  | liftWrap h' => exact ⟨_, .inr (.inl rfl), h'⟩
  | annWrap h' => exact ⟨_, .inr (.inr ⟨_, rfl⟩), h'⟩
  | varSame hN _ _ => rw [hM] at hN; cases hN
  | varQual _ hN _ _ => rw [hM] at hN; cases hN
  | letVarZeta hL _ => rw [hLet] at hL; cases hL
  | globalApp hC2 _ _ hN _ _ _ =>
      simp only [collectV2App, collectV2AppAux, Prod.mk.injEq, V2Expr.var.injEq] at hC2
      rcases hC2 with ⟨⟨rfl, _⟩, _⟩
      rw [hM] at hN; cases hN
  | globalAppQual hC2 _ _ hN _ _ _ =>
      simp only [collectV2App, collectV2AppAux, Prod.mk.injEq, V2Expr.var.injEq] at hC2
      rcases hC2 with ⟨⟨rfl, _⟩, _⟩
      rw [hM] at hN; cases hN
  | qualGlobalApp hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2
  | @recSelfCall _ rc _ _ _ _ _ hArgs =>
      -- A bare name has no arguments, and a structural self-call needs the scrutinee among them.
      rcases hArgs with ⟨hC2, hMem, hArgs⟩ | ⟨hC2, _⟩
      · simp only [collectV2App, collectV2AppAux, Prod.mk.injEq] at hC2
        obtain ⟨_, rfl⟩ := hC2
        revert hMem hArgs
        cases rc.expParams with
        | nil => intro hMem; simp [memName] at hMem
        | cons _ _ => intro _ hArgs; simp [matchRecArgs] at hArgs
      · simp [collectV2App, collectV2AppAux] at hC2

/-- `V2Matches` itself, not only its checker, relates the declaration's own name, when no local
    binder or zeta-`let` has it, to no `V1` term at all, so in particular to no global. -/
theorem i230OwnNameMatchesNothing (ctx : ValCtx) (f : Name) (l? : Option (List SLvl))
    (hOwn : isOwnDeclName ctx f = true) (hLet : lookupLet f ctx.letEnv = none) :
    ∀ v1, ¬ V2Matches ctx (.var f l?) v1 := by
  intro v1
  induction v1 with
  | el a ih =>
      intro h; obtain ⟨a', he, h'⟩ := i230OwnNameOnlyWrapped hOwn hLet h
      rcases he with he | he | ⟨_, he⟩ <;> cases he; exact ih h'
  | lift a ih =>
      intro h; obtain ⟨a', he, h'⟩ := i230OwnNameOnlyWrapped hOwn hLet h
      rcases he with he | he | ⟨_, he⟩ <;> cases he; exact ih h'
  | ann a A iha _ =>
      intro h; obtain ⟨a', he, h'⟩ := i230OwnNameOnlyWrapped hOwn hLet h
      rcases he with he | he | ⟨_, he⟩ <;> cases he; exact iha h'
  | _ =>
      intro h; obtain ⟨_, he, _⟩ := i230OwnNameOnlyWrapped hOwn hLet h
      rcases he with he | he | ⟨_, he⟩ <;> cases he

/-- A call `f u` headed by the declaration's own name matches no `V1` application, so not the
    issue's import reading `f k` or `LibF.f k`. Its only reading is the induction hypothesis,
    through `recSelfCall`. -/
theorem i230OwnCallMatchesNoApp (ctx : ValCtx) (f : Name) (l? : Option (List SLvl)) (u : V2Expr)
    (hOwn : isOwnDeclName ctx f = true) (hLet : lookupLet f ctx.letEnv = none) :
    ∀ hd u', ¬ V2Matches ctx (.app (.var f l?) u) (.app hd u') := by
  have hM : nameMatchable ctx f = false := nameMatchable_own hOwn
  intro hd u' h
  cases h with
  | noImpApp _ hf _ => exact i230OwnNameMatchesNothing ctx f l? hOwn hLet hd hf
  | globalApp hC2 _ _ hN _ _ _ =>
      simp only [collectV2App, collectV2AppAux, Prod.mk.injEq, V2Expr.var.injEq] at hC2
      rcases hC2 with ⟨⟨rfl, _⟩, _⟩
      rw [hM] at hN; cases hN
  | globalAppQual hC2 _ _ hN _ _ _ =>
      simp only [collectV2App, collectV2AppAux, Prod.mk.injEq, V2Expr.var.injEq] at hC2
      rcases hC2 with ⟨⟨rfl, _⟩, _⟩
      rw [hM] at hN; cases hN
  | qualGlobalApp hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2

-- 63. Issue #231: `noImpApp` does not apply to an application headed by a global with an implicit
--     parameter, so there an explicit argument cannot fill the implicit slot. Before the fix the
--     `V1` `constN true` (with `true` as `b`) matched the source `constN true` of type
--     `Bool -> Bool`. The same reading through a bare global, a `let` or an annotation remains
--     (#235; recorded below).
private def i231Src : String :=
  "module PB\ndef constN {b : Bool} (c : Bool) : Bool := b\ndef h : Bool -> Bool := constN true\n"
private def i231ConstV1 : String :=
  "def constN : Pi (b : Bool) -> Pi (c : Bool) -> Bool := fun (b : Bool) => fun (c : Bool) => b\n"
private def i231ReadingV1 : SModule :=
  mustParseV1 ("module PB\n" ++ i231ConstV1 ++ "def h : Pi (_x : Bool) -> Bool := constN true\n")
-- Batch rejects the source; the kernel accepts the reading; the validator now rejects it.
#guard match checkV2Files (fun m => if m == "PB" then some i231Src else none) "PB" 128 with
  | .error (.elabErr (.unsolvedMeta _ _ _ _)) => true | _ => false
#guard v1ChecksOk i231ReadingV1
#guard match checkV2ModsMatches 64 [] [mustParseV2 i231Src] [i231ReadingV1] with
  | .error (.bodyMismatch _ _ _) => true | _ => false
-- The same through a qualified head, `PB.constN true`.
private def i231LibSrc : String := "module PB\ndef constN {b : Bool} (c : Bool) : Bool := b\n"
#guard match checkV2ModsMatches 64 []
    [mustParseV2 i231LibSrc, mustParseV2 "module PC\nimport PB\ndef h : Bool -> Bool := PB.constN true\n"]
    [mustParseV1 ("module PB\n" ++ i231ConstV1),
     mustParseV1 "module PC\nimport PB\ndef h : Pi (_x : Bool) -> Bool := PB.constN true\n"] with
  | .error (.bodyMismatch _ _ _) => true | _ => false
#guard match checkSModules [mustParseV1 ("module PB\n" ++ i231ConstV1),
    mustParseV1 "module PC\nimport PB\ndef h : Pi (_x : Bool) -> Bool := PB.constN true\n"] 64 with
  | .ok _ => true | .error _ => false
-- Controls. `noImpApp` still applies to an `@constN` head and to a parameter or zeta-`let` named
-- `constN`; an inferred implicit goes through `globalApp`.
private def i231Ok (body : String) : Bool :=
  match checkV2Files (fun m => if m == "PD" then some ("module PD\n\
      def constN {b : Bool} (c : Bool) : Bool := b\n" ++ body) else none) "PD" 128 with
  | .ok _ => true | .error _ => false
#guard i231Ok "def h : Bool := @constN false true\n"
#guard i231Ok "def h (constN : Bool -> Bool) : Bool := constN true\n"
#guard i231Ok "def h : Bool := let constN := fun (c : Bool) => c in constN true\n"
#guard i231Ok "def idT {A : U 0} (x : El A) : El A := x\ndef h : Bool := idT true\n"

-- The declaration's own name is not such a head, even when an import exports it with an implicit
-- parameter: a recursive call with trailing arguments goes through `recSelfCall` under `noImpApp`.
private def i231LibF : String := "module LibF\ndef f {A : U 0} (x : El A) : El A := x\n"
private def i231RecOk (name src : String) : Bool :=
  match checkV2Files (fun m => if m == "LibF" then some i231LibF else if m == name then some src else none)
      name 128 with
  | .ok _ => true | .error _ => false
#guard i231RecOk "UseH" "module UseH\nimport LibF\n\
  def f (n : Nat) (m : Nat) : Nat := match n with | zero => m | succ k => f k (succ m) end\n\
  theorem t : Path Nat (f (succ zero) zero) (succ zero) := <i> succ zero\n"
#guard i231RecOk "UseF" "module UseF\nimport LibF\n\
  def f (n : Nat) : Nat -> Nat := match n with | zero => fun (m : Nat) => m | succ k => fun (m : Nat) => f k m end\n"
-- Still open (#235): a bare global matches with no implicit inserted, and the kernel then lets an
-- explicit argument of `h` fill `b`. These flip when #235 is fixed.
private def i235Src : String := "module PB\ndef constN {b : Bool} (c : Bool) : Bool := b\ndef h : Bool -> Bool -> Bool := constN\n"
private def i235V1 : SModule :=
  mustParseV1 ("module PB\n" ++ i231ConstV1 ++ "def h : Pi (_x : Bool) -> Pi (_y : Bool) -> Bool := constN\n")
#guard match checkV2Files (fun m => if m == "PB" then some i235Src else none) "PB" 128 with
  | .error (.elabErr _) => true | _ => false
#guard v1ChecksOk i235V1
#guard match checkV2ModsMatches 64 [] [mustParseV2 i235Src] [i235V1] with
  | .ok _ => true | .error _ => false

/-- In `V2Matches` itself, an application headed by an unqualified global for which
    `implicitGlobalHead` holds has its arguments matched by binder mode (`V2ArgsMatch`), against
    the global's modes in the current module or in an import it resolves to: an explicit argument
    fills only an explicit slot. `i231ArgsByModeQual` covers a qualified head. -/
theorem i231ArgsByMode (ctx : ValCtx) (f u : V2Expr) (f' u' : SExpr) (g : Name)
    (l? : Option (List SLvl)) (args : List V2Expr)
    (hHead : collectV2App (.app f u) = (.var g l?, args))
    (hImp : implicitGlobalHead ctx (.app f u) = true)
    (h : V2Matches ctx (.app f u) (.app f' u')) :
    V2ArgsMatch ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) args
        (collectSApp (.app f' u')).2 ∨
      ∃ m, varResolvesToImport ctx m g = true ∧
        V2ArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) args (collectSApp (.app f' u')).2 := by
  cases h with
  | noImpApp hN _ _ => rw [hImp] at hN; cases hN
  | globalApp hC2 hC1 _ _ _ _ hArgs =>
      rw [hHead] at hC2; simp only [Prod.mk.injEq, V2Expr.var.injEq] at hC2
      obtain ⟨⟨rfl, _⟩, rfl⟩ := hC2
      exact .inl (by rw [hC1]; exact hArgs)
  | globalAppQual hC2 hC1 _ _ hRes _ hArgs =>
      rw [hHead] at hC2; simp only [Prod.mk.injEq, V2Expr.var.injEq] at hC2
      obtain ⟨⟨rfl, _⟩, rfl⟩ := hC2
      exact .inr ⟨_, hRes, by rw [hC1]; exact hArgs⟩
  | qualGlobalApp hC2 _ _ _ => rw [hHead] at hC2; simp at hC2

/-- The same for a qualified head `m.g`: its arguments are matched against `m.g`'s binder modes. -/
theorem i231ArgsByModeQual (ctx : ValCtx) (f u : V2Expr) (f' u' : SExpr) (m : ModName) (g : Name)
    (l? : Option (List SLvl)) (args : List V2Expr)
    (hHead : collectV2App (.app f u) = (.qvar m g l?, args))
    (hImp : implicitGlobalHead ctx (.app f u) = true)
    (h : V2Matches ctx (.app f u) (.app f' u')) :
    V2ArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) args (collectSApp (.app f' u')).2 := by
  cases h with
  | noImpApp hN _ _ => rw [hImp] at hN; cases hN
  | globalApp hC2 _ _ _ _ _ _ => rw [hHead] at hC2; simp at hC2
  | globalAppQual hC2 _ _ _ _ _ _ => rw [hHead] at hC2; simp at hC2
  | qualGlobalApp hC2 hC1 _ hArgs =>
      rw [hHead] at hC2; simp only [Prod.mk.injEq, V2Expr.qvar.injEq] at hC2
      obtain ⟨⟨rfl, rfl, _⟩, rfl⟩ := hC2
      rw [hC1]; exact hArgs

/-- The issue's reading: with modes `{b} (c)`, `c a` matches no `V1` `c a'`, since `a'` would
    have to fill the implicit slot `b`. -/
theorem i231ExplicitNotInImplicitSlot (ctx : ValCtx) (c : Name) (a : V2Expr) (ls : List SLvl)
    (a' : SExpr)
    (hImp : implicitGlobalHead ctx (.app (.var c none) a) = true)
    (hModes : lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs c = [.implicit, .explicit]) :
    ¬ V2Matches ctx (.app (.var c none) a) (.app (.var c ls) a') := by
  intro h
  cases h with
  | noImpApp hN _ _ => rw [hImp] at hN; cases hN
  | globalApp hC2 hC1 _ _ _ _ hArgs =>
      simp only [collectV2App, collectV2AppAux, Prod.mk.injEq, V2Expr.var.injEq] at hC2
      obtain ⟨⟨rfl, _⟩, rfl⟩ := hC2
      simp only [collectSApp, collectSAppAux, Prod.mk.injEq] at hC1
      obtain ⟨_, rfl⟩ := hC1
      rw [hModes] at hArgs
      cases hArgs with
      | skipImp hRest => cases hRest
  | globalAppQual _ hC1 _ _ _ _ _ => simp [collectSApp, collectSAppAux] at hC1
  | qualGlobalApp hC2 _ _ _ => simp [collectV2App, collectV2AppAux] at hC2

-- 64. Issue #150, step 1: printed `V1` is checked to parse back before it is emitted or cached.
-- Every module of the smoke example round-trips. A binder named like a `V1` keyword does not parse
-- back, and a variable named `a.b` parses back as a different module; the check refuses both.
#guard match checkV2Files v2SmokeFiles "Examples.V2Smoke" 128 with
  | .ok rep => rep.v1Report.modules.all fun m =>
      match prettySModuleChecked m with
      | .ok _ => true
      | .error _ => false
  | .error _ => false
private def i150KeywordBinder : SModule :=
  { name := ["M150".toList], imports := []
    decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "f".toList
                ty := .pi "fun".toList .nat .nat
                body := some (.lam "fun".toList .nat (.var "fun".toList [])) }] }
#guard match prettySModuleChecked i150KeywordBinder with
  | .error _ => true
  | .ok _ => false
#guard match prettySModuleChecked
    { i150KeywordBinder with
      decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "f".toList
                  ty := .pi "x".toList .nat .nat
                  body := some (.lam "x".toList .nat (.var "a.b".toList [])) }] } with
  | .error msg => (msg.splitOn "parses to a different module").length == 2
  | .ok _ => false
-- The same module with an ordinary binder name passes.
#guard match prettySModuleChecked
    { i150KeywordBinder with
      decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "f".toList
                  ty := .pi "x".toList .nat .nat
                  body := some (.lam "x".toList .nat (.var "x".toList [])) }] } with
  | .ok _ => true
  | .error _ => false

-- 65. Issue #148: shared parametric LookupOutcome visibility & V2Expr combinator regressions.
section Issue148Tests
private def gA1 : GlobalInfo :=
  { mod := ["LibA".toList], name := "op".toList, levelParams := [], ty := .leaf .nat, modes := [], body? := none }
private def gA2 : GlobalInfo :=
  { mod := ["LibA".toList], name := "op".toList, levelParams := [], ty := .leaf .nat, modes := [], body? := none }
private def gB1 : GlobalInfo :=
  { mod := ["LibB".toList], name := "op".toList, levelParams := [], ty := .leaf .nat, modes := [], body? := none }
private def gCur : GlobalInfo :=
  { mod := ["Cur".toList], name := "op".toList, levelParams := [], ty := .leaf .nat, modes := [], body? := none }

private def outcomeMod (o : LookupOutcome GlobalInfo) : LookupOutcome ModName :=
  match o with
  | .localHit g => .localHit g.mod
  | .importedHit g => .importedHit g.mod
  | .ambiguous => .ambiguous
  | .notFound => .notFound

-- Duplicate entries from the same imported module deduplicate to `.importedHit` (fixing pre-#148
-- `lookupGlobalUnqual` `List.filter` inconsistency), while distinct imported modules yield `.ambiguous`
-- and `curMod` shadows both.
#guard outcomeMod (lookupGlobalUnqual [gA1, gA2] ["Cur".toList] [["LibA".toList]] "op".toList) ==
  .importedHit ["LibA".toList]
#guard outcomeMod (lookupGlobalUnqual [gA1, gB1] ["Cur".toList] [["LibA".toList], ["LibB".toList]] "op".toList) ==
  .ambiguous
#guard outcomeMod (lookupGlobalUnqual [gA1, gB1, gCur] ["Cur".toList] [["LibA".toList], ["LibB".toList]] "op".toList) ==
  .localHit ["Cur".toList]
#guard outcomeMod (lookupGlobalUnqual [gA1] ["Cur".toList] [["Other".toList]] "op".toList) ==
  .notFound

-- `v2SubstFields` (`V2Expr.mapScoped`) substitutes free field references while stopping under binders.
private def i148FieldEnv : List (Name × V2Expr) :=
  [("fld".toList, .unOp .fst (.var "_self".toList none))]
#guard (v2SubstFields i148FieldEnv
    (.pi .explicit "fld".toList (.var "fld".toList none) (.var "fld".toList none))) ==
  .pi .explicit "fld".toList (.unOp .fst (.var "_self".toList none)) (.var "fld".toList none)

-- `V2Expr.hasNamedHole` (`V2Expr.anyScoped`) finds `?h` inside `refine` tactics and `match` branches.
#guard (V2Expr.byTactics [.refine (.hole (some "h".toList)), .rfl]).hasNamedHole == true
#guard (V2Expr.byTactics [.refine (.hole none), .rfl]).hasNamedHole == false

-- Curried tail-recursive self-calls (`iterAdd k (succ acc)` and partial `let step := iterAdd k`)
-- exercise `hasVaryingSelfCall`'s `V2Expr.anyScoped` spine-root state (`inAppHead`).
private def i148TailRecSrc : List Char :=
  ("module Issue148TailRec\n" ++
   "def iterAdd (n acc : Nat) : Nat :=\n" ++
   "  match n with\n" ++
   "  | zero => acc\n" ++
   "  | succ k => iterAdd k (succ acc)\n" ++
   "  end\n" ++
   "def iterAddPartial (n acc : Nat) : Nat :=\n" ++
   "  match n with\n" ++
   "  | zero => acc\n" ++
   "  | succ k => let step : Nat -> Nat := iterAddPartial k in step (succ acc)\n" ++
   "  end\n" ++
   "theorem iterAdd_two : iterAdd 2 3 = 5 := by { rfl }\n" ++
   "theorem iterAddPartial_two : iterAddPartial 2 3 = 5 := by { rfl }\n").toList
#guard match checkV2CharModules
    (fun mn => if mn == ["Issue148TailRec".toList] then some i148TailRecSrc else none)
    ["Issue148TailRec".toList] 128 with
  | .ok _ => true
  | .error _ => false
end Issue148Tests

-- 66. Issue #150: PrettyV1 `PrettyWf` / `parseChars` corner cases & `etmToSExpr` `idxCaptureErr` controls.
section Issue150Tests
-- 66a. Level parameter named `"max"` (not a V1 reserved keyword, only contextual in `max l1 l2`
--      with `inMax = true` parenthesization) satisfies `PrettyWf = true`, round-trips through
--      `prettySModuleCheckedChars` + `parseChars`, and checks cleanly under `V1` `checkCharModules`.
private def i150LvlParamMaxMod : SModule :=
  { name := ["M150Max".toList], imports := []
    decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "idMax".toList
                levelParams := ["max".toList]
                ty := .pi "A".toList (.u (.lmax (.var "max".toList) (.nat 0)))
                        (.pi "x".toList (.el (.var "A".toList [])) (.el (.var "A".toList [])))
                body := some (.lam "A".toList (.u (.lmax (.var "max".toList) (.nat 0)))
                          (.lam "x".toList (.el (.var "A".toList [])) (.var "x".toList []))) }] }

#guard PrettyWf i150LvlParamMaxMod == true
#guard match prettySModuleCheckedChars i150LvlParamMaxMod with
  | .ok cs =>
      match parseChars cs with
      | .ok m' =>
          eraseModSpans m' == eraseModSpans i150LvlParamMaxMod &&
          match checkCharModules (fun mn => if mn == ["M150Max".toList] then some cs else none)
              ["M150Max".toList] 64 with
          | .ok rep => rep.decls.length == 1
          | .error _ => false
      | .error _ => false
  | .error _ => false

-- 66b. Deeply left-nested application spine `((...(f x) x) ... x)` (depth 24, where `ppSExprItemsAux true`
--      parenthesizes every inner `.app` with `(` `)` adding 2 tokens per level) satisfies `PrettyWf = true`
--      and round-trips through `parseChars` within `4 * toks.length + 8` fuel.
private def mkLeftAppChain : Nat → SExpr → SExpr → SExpr
  | 0, acc, _ => acc
  | n + 1, acc, arg => mkLeftAppChain n (.app acc arg) arg

private def i150DeepAppMod : SModule :=
  { name := ["M150Deep".toList], imports := []
    decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "deep".toList, levelParams := []
                ty := .pi "f".toList (.pi "_x".toList .nat .nat) (.pi "x".toList .nat .nat)
                body := some (.lam "f".toList (.pi "_x".toList .nat .nat)
                          (.lam "x".toList .nat
                            (mkLeftAppChain 24 (.var "f".toList []) (.var "x".toList [])))) }] }

#guard PrettyWf i150DeepAppMod == true
#guard match parseChars (prettySModuleChars i150DeepAppMod) with
  | .ok m' => eraseModSpans m' == eraseModSpans i150DeepAppMod
  | .error _ => false

-- 66c. Reason-checked negative controls for `#150` Bug A: out-of-bounds `.lvar` / `EDim.var`
--      must fail with `.nameCapture _ _ _ ['_', 'v']` (resp. `['_', 'd']`) rather than silently
--      retargeting to local index `0` under a `['_', 'v']` / `['_', 'd']` binder or to a global.
#guard match etmToSExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] ["_v".toList] (.lvar 3) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_', 'v']
  | _ => false
#guard match etmToSExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] [] (.lvar 0) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_', 'v']
  | _ => false
#guard match etmToSExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) ["_d".toList] ["p".toList]
    (.papp (.lvar 0) (.var 3)) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_', 'd']
  | _ => false

-- 66d. Reason-checked negative & positive controls for `#150` Bug B: a referenced `wildcardName`
--      (`_`) binder is rejected by `etmToSExpr` with `.nameCapture _ _ _ ['_']` (since `V1`
--      `lookupLocal` and `sexprToETm` never resolve `_`), whereas an unreferenced `_` binder
--      succeeds and round-trips via `sexprToETm` to the exact outer de Bruijn index.
#guard match etmToSExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] ["_".toList] (.lvar 0) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_']
  | _ => false
#guard match etmToSExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) ["_".toList] [] (.loop (.var 0)) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_']
  | _ => false
#guard match etmToSExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] ["_".toList, "x".toList] (.lvar 1) with
  | .ok s => sexprToETm [] ["_".toList, "x".toList] s == some (.lvar 1)
  | .error _ => false
end Issue150Tests

end Feijoa.V2.Tests
