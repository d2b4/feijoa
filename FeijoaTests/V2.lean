import Feijoa.Frontend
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
   - Named hole `?h` rejected by BOTH elaborator (`V2ElabErr.unsolvedHole`) AND validator (`bodyMismatch` / `stmtMismatch`).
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
      .error (.bodyMismatch (mkMod "BadHole") (mkName "h") ⟨2, 1⟩) := rfl

end Feijoa.V2.Tests
