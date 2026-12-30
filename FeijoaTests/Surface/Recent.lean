import Lean.Elab.Command
import FeijoaTests.Surface.Base
import Feijoa.Frontend.Surface.Binding.Defs

/-! # Surface Tactic Hygiene, Self-Call/Implicit Determinacy (`#230`/`#231`), `#148` & `#150` Tests (§58–§66) -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI
open Feijoa.CoreText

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

#guard match checkSurfaceCharModules
    (fun mn => if mn == pathToModName "UnifySubst174" then some unifySubst174Src.toList else none)
    (pathToModName "UnifySubst174") 256 with
  | .ok rep =>
      rep.coreReport.decls.length == 11 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

-- Negative control (#174): asserting `probeNat b a dummy = add a dummy` (the pre-fix corrupted value!)
-- must fail specifically on path boundary mismatch, not pass or fail earlier.
private def unifySubst174BadSrc : String :=
  unifySubst174Src ++ "theorem bad (b a dummy : Nat) : probeNat b a dummy = add a dummy := <i> add a dummy\n"

#guard match checkSurfaceCharModules
    (fun mn => if mn == pathToModName "UnifySubst174" then some unifySubst174BadSrc.toList else none)
    (pathToModName "UnifySubst174") 256 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .leftBoundaryMismatch))) => true
  | _ => false

-- 59. PathP `sym`, `trans`, and `ap` annotate child subgoal metavariables before `.papp` (issue #157),
--     so `.plam`-headed subgoal proofs (`rfl`, `intro <i>`, nested `sym`/`trans`/`ap`, `exact (<i> ...)`)
--     synthesize cleanly in the core kernel and round-trip through `--emit-core`.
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

#guard match checkSurfaceFiles (fun k => if k == "PathTac157" then some pathTac157Src else none) "PathTac157" 256 with
  | .ok rep =>
      rep.coreReport.decls.length == 7 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "PathTac157" then some emitted else none) "PathTac157" 256 with
          | .ok r1 => r1.decls.length == 7 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- Negative control (#157): false equality under `sym; rfl` fails on `.rightBoundaryMismatch`, not `.cannotInfer`.
private def pathTac157BadSrc : String :=
  "module PathTac157Bad\n\
   theorem bad : zero = succ zero := by { sym; rfl }\n"

#guard match checkSurfaceCharModules
    (fun mn => if mn == pathToModName "PathTac157Bad" then some pathTac157BadSrc.toList else none)
    (pathToModName "PathTac157Bad") 128 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .rightBoundaryMismatch))) => true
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

#guard match checkSurfaceFiles (fun k => if k == "TacHygiene156" then some tacHygiene156Src else none) "TacHygiene156" 256 with
  | .ok rep =>
      rep.coreReport.decls.length == 11 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "TacHygiene156" then some emitted else none) "TacHygiene156" 256 with
          | .ok r1 => r1.decls.length == 11 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- Negative control (#156): renaming/fallback never lets a false theorem pass (`a` stays the outer `a`, not `a0`).
private def tacHygiene156BadSrc : String :=
  "module TacHygiene156Bad\n\
   theorem bad (a : Nat) (s : Sum Nat Nat) : a = zero := by { cases s; rfl; rfl }\n"

#guard match checkSurfaceCharModules
    (fun mn => if mn == pathToModName "TacHygiene156Bad" then some tacHygiene156BadSrc.toList else none)
    (pathToModName "TacHygiene156Bad") 128 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .rightBoundaryMismatch))) => true
  | _ => false

-- 61. Swan `Id` `sym`, `trans`, and `ap` annotate their `.idRec` scrutinee subgoal metavariables (#177),
--     so `rfl`/`idIn` subgoals synthesize cleanly in the core kernel and round-trip through `--emit-core`.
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

#guard match checkSurfaceFiles (fun k => if k == "IdTac177" then some idTac177Src else none) "IdTac177" 256 with
  | .ok rep =>
      rep.coreReport.decls.length == 6 &&
      rep.coreReport.decls.all (fun d => d.assumptions.isEmpty) &&
      match rep.coreReport.modules with
      | [m1] =>
          let emitted := prettyCoreModule m1
          match checkCoreFiles (fun k => if k == "IdTac177" then some emitted else none) "IdTac177" 256 with
          | .ok r1 => r1.decls.length == 6 && r1.decls.all (fun d => d.assumptions.isEmpty)
          | .error _ => false
      | _ => false
  | .error _ => false

-- Negative control (#177): false `Id` equality under `sym; rfl` fails on `.rightBoundaryMismatch`, not `.cannotInfer`.
private def idTac177BadSrc : String :=
  "module IdTac177Bad\n\
   theorem bad : Id Nat zero (succ zero) := by { sym; rfl }\n"

#guard match checkSurfaceCharModules
    (fun mn => if mn == pathToModName "IdTac177Bad" then some idTac177BadSrc.toList else none)
    (pathToModName "IdTac177Bad") 128 with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .rightBoundaryMismatch))) => true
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
#guard match checkSurfaceFiles (i230Files "I230T" ("module I230T\n" ++ i230RecDef ++
    "theorem t : Path Nat (f (succ zero)) zero := <i> zero\n")) "I230T" 128 with
  | .ok _ => true | .error _ => false
#guard match checkSurfaceFiles (i230Files "I230F" ("module I230F\n" ++ i230RecDef ++
    "theorem t2 : Path Nat (f (succ zero)) (succ zero) := <i> succ zero\n")) "I230F" 128 with
  | .error (.certErr (.coreErr _)) => true | _ => false
-- The own name outside a structural self-call is an error; the qualified import still works.
#guard match checkSurfaceFiles (i230Files "I230B" "module I230B\nimport LibF\ndef f (n : Nat) : Nat := f n\n")
    "I230B" 128 with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.ownNameIsImported imp))) => imp == ["LibF".toList] | _ => false
-- Without the import the reason is the generic one.
#guard match checkSurfaceFiles (fun m => if m == "I230X" then some "module I230X\ndef f (n : Nat) : Nat := f n\n" else none)
    "I230X" 128 with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notPredecessor)) => true | _ => false
#guard match checkSurfaceFiles (i230Files "I230Q"
    "module I230Q\nimport LibF\ndef f (n : Nat) : Nat := match n with | zero => zero | succ k => LibF.f k end\n")
    "I230Q" 128 with
  | .ok _ => true | .error _ => false
-- The validator rejects the import reading the elaborator used to emit; the kernel accepts it.
private def i230LibSurface : SurfaceModule := mustParseSurface i230Lib
private def i230LibCore : CoreModule := mustParseCore "module LibF\ndef f : Pi (n : Nat) -> Nat := fun (n : Nat) => succ n\n"
private def i230ImportReadingCore : CoreModule := mustParseCore
  "module I230V\nimport LibF\n\
   def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (_m1. Nat) zero (k _ih1. f k) n\n"
#guard match checkCoreModules [i230LibCore, i230ImportReadingCore] 64 with | .ok _ => true | .error _ => false
#guard match checkSurfaceValidatedModules 64 [i230LibSurface, mustParseSurface ("module I230V\n" ++ i230RecDef)]
    [i230LibCore, i230ImportReadingCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
-- The same with the import's name qualified in core (`globalAppQual`).
#guard match checkSurfaceValidatedModules 64 [i230LibSurface, mustParseSurface ("module I230V\n" ++ i230RecDef)]
    [i230LibCore, mustParseCore
      "module I230V\nimport LibF\n\
       def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (_m1. Nat) zero (k _ih1. LibF.f k) n\n"] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
-- The same for `@f k` (`noImpVarSame`, `noImpVarQual` under `noImpApp`).
#guard match checkSurfaceValidatedModules 64
    [i230LibSurface, mustParseSurface "module I230V\nimport LibF\n\
      def f (n : Nat) : Nat := match n with | zero => zero | succ k => @f k end\n"]
    [i230LibCore, i230ImportReadingCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
#guard match checkSurfaceValidatedModules 64
    [i230LibSurface, mustParseSurface "module I230V\nimport LibF\n\
      def f (n : Nat) : Nat := match n with | zero => zero | succ k => @f k end\n"]
    [i230LibCore, mustParseCore
      "module I230V\nimport LibF\n\
       def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (_m1. Nat) zero (k _ih1. LibF.f k) n\n"] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true | _ => false
-- `@f k` is a self-call in the elaborator.
#guard match checkSurfaceFiles (i230Files "I230N" ("module I230N\nimport LibF\n\
    def f (n : Nat) : Nat := match n with | zero => zero | succ k => @f k end\n\
    theorem t : Path Nat (f (succ zero)) zero := <i> zero\n")) "I230N" 128 with
  | .ok _ => true | .error _ => false
-- The same holds in a statement: the elaborator rejects the own name there, and the validator
-- rejects a core statement that reads it as the import.
#guard match checkSurfaceFiles (i230Files "I230S"
    "module I230S\nimport LibF\ntheorem f : Path Nat (f zero) (succ zero) := <i> succ zero\n") "I230S" 128 with
  | .error (.elabErr (.nonStructuralRec _ _ _ (.ownNameIsImported _))) => true | _ => false
#guard match checkSurfaceValidatedModules 64
    [i230LibSurface, mustParseSurface "module I230S\nimport LibF\ntheorem f : Path Nat (f zero) (succ zero) := <i> succ zero\n"]
    [i230LibCore, mustParseCore
      "module I230S\nimport LibF\ntheorem f : PathP (_. Nat) (f zero) (succ zero) := <i> succ zero\n"] with
  | .error (.valErr (.stmtMismatch _ _ _)) => true | _ => false
#guard match checkCoreModules [i230LibCore, mustParseCore
    "module I230S\nimport LibF\ntheorem f : PathP (_. Nat) (f zero) (succ zero) := <i> succ zero\n"] 64 with
  | .ok _ => true | .error _ => false
-- Control: under another name the statement is about the import, and both pipelines accept it.
#guard match checkSurfaceFiles (i230Files "I230G"
    "module I230G\nimport LibF\ntheorem g : Path Nat (f zero) (succ zero) := <i> succ zero\n") "I230G" 128 with
  | .ok _ => true | .error _ => false
#guard match checkSurfaceValidatedModules 64
    [i230LibSurface, mustParseSurface "module I230G\nimport LibF\ntheorem g : Path Nat (f zero) (succ zero) := <i> succ zero\n"]
    [i230LibCore, mustParseCore
      "module I230G\nimport LibF\ntheorem g : PathP (_. Nat) (f zero) (succ zero) := <i> succ zero\n"] with
  | .ok _ => true | .error _ => false
-- A local binder that shadows the declaration's name is an ordinary variable.
#guard match checkSurfaceFiles (i230Files "I230L"
    "module I230L\nimport LibF\ndef f (n : Nat) : Nat := (fun (f : Nat) => f) n\n") "I230L" 128 with
  | .ok _ => true | .error _ => false

private theorem nameMatchable_own {ctx : ValCtx} {f : Name} (hOwn : isOwnDeclName ctx f = true) :
    nameMatchable ctx f = false := by
  simp [nameMatchable, hOwn]

/-- The only `SurfaceMatches` rules that relate the declaration's own name, when no local binder or
    zeta-`let` has it, to a core term are the wrappers `el`, `lift` and `ann`. -/
private theorem i230OwnNameOnlyWrapped {ctx : ValCtx} {f : Name} {l? : Option (List SLvl)} {v1 : CoreExpr}
    (hOwn : isOwnDeclName ctx f = true) (hLet : lookupLet f ctx.letEnv = none)
    (h : SurfaceMatches ctx (.var f l?) v1) :
    ∃ a, (v1 = .el a ∨ v1 = .lift a ∨ ∃ A, v1 = .ann a A) ∧ SurfaceMatches ctx (.var f l?) a := by
  have hM : nameMatchable ctx f = false := nameMatchable_own hOwn
  cases h with
  | elWrap h' => exact ⟨_, .inl rfl, h'⟩
  | liftWrap h' => exact ⟨_, .inr (.inl rfl), h'⟩
  | annWrap h' => exact ⟨_, .inr (.inr ⟨_, rfl⟩), h'⟩
  | varSame hN _ _ => rw [hM] at hN; cases hN
  | varQual _ hN _ _ => rw [hM] at hN; cases hN
  | letVarZeta hL _ => rw [hLet] at hL; cases hL
  | globalApp hC2 _ _ hN _ _ _ =>
      cases hC2
      rw [hM] at hN; cases hN
  | globalAppQual hC2 _ _ hN _ _ _ =>
      cases hC2
      rw [hM] at hN; cases hN
  | methodApp hC2 _ _ hN _ _ _ _ _ _ =>
      cases hC2
      rw [hM] at hN; cases hN
  | qualGlobalApp hC2 _ _ _ => cases hC2
  | @recSelfCall _ rc _ _ _ _ _ hArgs =>
      -- A bare name has no arguments, and a structural self-call needs the scrutinee among them.
      rcases hArgs with ⟨hC2, hMem, hArgs⟩ | ⟨hC2, _⟩
      · cases hC2
        revert hMem hArgs
        cases rc.expParams with
        | nil => intro hMem; cases hMem
        | cons _ _ => intro _ hArgs; cases hArgs
      · cases hC2

/-- `SurfaceMatches` itself, not only its checker, relates the declaration's own name, when no local
    binder or zeta-`let` has it, to no core term at all, so in particular to no global. -/
theorem i230OwnNameMatchesNothing (ctx : ValCtx) (f : Name) (l? : Option (List SLvl))
    (hOwn : isOwnDeclName ctx f = true) (hLet : lookupLet f ctx.letEnv = none) :
    ∀ v1, ¬ SurfaceMatches ctx (.var f l?) v1 := by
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

/-- A call `f u` headed by the declaration's own name matches no core application, so not the
    issue's import reading `f k` or `LibF.f k`. Its only reading is the induction hypothesis,
    through `recSelfCall`. -/
theorem i230OwnCallMatchesNoApp (ctx : ValCtx) (f : Name) (l? : Option (List SLvl)) (u : SurfaceExpr)
    (hOwn : isOwnDeclName ctx f = true) (hLet : lookupLet f ctx.letEnv = none) :
    ∀ hd u', ¬ SurfaceMatches ctx (.app (.var f l?) u) (.app hd u') := by
  have hM : nameMatchable ctx f = false := nameMatchable_own hOwn
  intro hd u' h
  cases h with
  | noImpApp _ hf _ => exact i230OwnNameMatchesNothing ctx f l? hOwn hLet hd hf
  | globalApp hC2 _ _ hN _ _ _ =>
      cases hC2
      rw [hM] at hN; cases hN
  | globalAppQual hC2 _ _ hN _ _ _ =>
      cases hC2
      rw [hM] at hN; cases hN
  | methodApp hC2 _ _ hN _ _ _ _ _ _ =>
      cases hC2
      rw [hM] at hN; cases hN
  | qualGlobalApp hC2 _ _ _ => cases hC2

-- 63. Issue #231: `noImpApp` does not apply to an application headed by a global with an implicit
--     parameter, so there an explicit argument cannot fill the implicit slot. Before the fix the
--     core `constN true` (with `true` as `b`) matched the source `constN true` of type
--     `Bool -> Bool`. The same reading through a bare global, a `let` or an annotation remains
--     (#235; recorded below).
private def i231Src : String :=
  "module PB\ndef constN {b : Bool} (c : Bool) : Bool := b\ndef h : Bool -> Bool := constN true\n"
private def i231ConstCore : String :=
  "def constN : Pi (b : Bool) -> Pi (c : Bool) -> Bool := fun (b : Bool) => fun (c : Bool) => b\n"
private def i231ReadingCore : CoreModule :=
  mustParseCore ("module PB\n" ++ i231ConstCore ++ "def h : Pi (_x : Bool) -> Bool := constN true\n")
-- Batch rejects the source; the kernel accepts the reading; the validator now rejects it.
#guard match checkSurfaceFiles (fun m => if m == "PB" then some i231Src else none) "PB" 128 with
  | .error (.elabErr (.unsolvedMeta _ _ _ _)) => true | _ => false
#guard coreChecksOk i231ReadingCore
#guard match checkSurfaceModsMatches 64 [] [mustParseSurface i231Src] [i231ReadingCore] with
  | .error (.bodyMismatch _ _ _) => true | _ => false
-- The same through a qualified head, `PB.constN true`.
private def i231LibSrc : String := "module PB\ndef constN {b : Bool} (c : Bool) : Bool := b\n"
#guard match checkSurfaceModsMatches 64 []
    [mustParseSurface i231LibSrc, mustParseSurface "module PC\nimport PB\ndef h : Bool -> Bool := PB.constN true\n"]
    [mustParseCore ("module PB\n" ++ i231ConstCore),
     mustParseCore "module PC\nimport PB\ndef h : Pi (_x : Bool) -> Bool := PB.constN true\n"] with
  | .error (.bodyMismatch _ _ _) => true | _ => false
#guard match checkCoreModules [mustParseCore ("module PB\n" ++ i231ConstCore),
    mustParseCore "module PC\nimport PB\ndef h : Pi (_x : Bool) -> Bool := PB.constN true\n"] 64 with
  | .ok _ => true | .error _ => false
-- Controls. `noImpApp` still applies to an `@constN` head and to a parameter or zeta-`let` named
-- `constN`; an inferred implicit goes through `globalApp`.
private def i231Ok (body : String) : Bool :=
  match checkSurfaceFiles (fun m => if m == "PD" then some ("module PD\n\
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
  match checkSurfaceFiles (fun m => if m == "LibF" then some i231LibF else if m == name then some src else none)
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
private def i235Core : CoreModule :=
  mustParseCore ("module PB\n" ++ i231ConstCore ++ "def h : Pi (_x : Bool) -> Pi (_y : Bool) -> Bool := constN\n")
#guard match checkSurfaceFiles (fun m => if m == "PB" then some i235Src else none) "PB" 128 with
  | .error (.elabErr _) => true | _ => false
#guard coreChecksOk i235Core
#guard match checkSurfaceModsMatches 64 [] [mustParseSurface i235Src] [i235Core] with
  | .ok _ => true | .error _ => false

/-- In `SurfaceMatches` itself, an application headed by an unqualified global for which
    `implicitGlobalHead` holds has its arguments matched by binder mode (`SurfaceArgsMatch`), against
    the global's modes in the current module or in an import it resolves to: an explicit argument
    fills only an explicit slot. `i231ArgsByModeQual` covers a qualified head. -/
theorem i231ArgsByMode (ctx : ValCtx) (f u : SurfaceExpr) (f' u' : CoreExpr) (g : Name)
    (l? : Option (List SLvl)) (args : List SurfaceExpr)
    (hHead : collectSurfaceApp (.app f u) = (.var g l?, args))
    (hImp : implicitGlobalHead ctx (.app f u) = true)
    (h : SurfaceMatches ctx (.app f u) (.app f' u')) :
    SurfaceArgsMatch ctx (lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g) args
        (collectSApp (.app f' u')).2 ∨
      ∃ m, varResolvesToImport ctx m g = true ∧
        SurfaceArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) args (collectSApp (.app f' u')).2 := by
  cases h with
  | noImpApp hN _ _ => rw [hImp] at hN; cases hN
  | globalApp hC2 hC1 _ _ _ _ hArgs =>
      rw [hHead] at hC2; simp only [Prod.mk.injEq, SurfaceExpr.var.injEq] at hC2
      obtain ⟨⟨rfl, _⟩, rfl⟩ := hC2
      exact .inl (by rw [hC1]; exact hArgs)
  | globalAppQual hC2 hC1 _ _ hRes _ hArgs =>
      rw [hHead] at hC2; simp only [Prod.mk.injEq, SurfaceExpr.var.injEq] at hC2
      obtain ⟨⟨rfl, _⟩, rfl⟩ := hC2
      exact .inr ⟨_, hRes, by rw [hC1]; exact hArgs⟩
  | methodApp hC2 _ _ _ hNG _ _ _ _ _ =>
      -- A method's head names no global, so it is no implicit global head.
      rw [hHead] at hC2; simp only [Prod.mk.injEq, SurfaceExpr.var.injEq] at hC2
      obtain ⟨⟨rfl, _⟩, rfl⟩ := hC2
      rw [implicitGlobalHead_eq, hHead] at hImp
      have hModes : lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs g = [] := by
        unfold noGlobalUnqual at hNG
        unfold lookupMetaModesSpecs
        split at hNG
        · rename_i hR; rw [hR]; rfl
        · cases hNG
      simp only [hModes, hasImplicitMode, Bool.and_false] at hImp
      cases hImp
  | qualGlobalApp hC2 _ _ _ => rw [hHead] at hC2; simp at hC2

/-- The same for a qualified head `m.g`: its arguments are matched against `m.g`'s binder modes. -/
theorem i231ArgsByModeQual (ctx : ValCtx) (f u : SurfaceExpr) (f' u' : CoreExpr) (m : ModName) (g : Name)
    (l? : Option (List SLvl)) (args : List SurfaceExpr)
    (hHead : collectSurfaceApp (.app f u) = (.qvar m g l?, args))
    (hImp : implicitGlobalHead ctx (.app f u) = true)
    (h : SurfaceMatches ctx (.app f u) (.app f' u')) :
    SurfaceArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) args (collectSApp (.app f' u')).2 := by
  cases h with
  | noImpApp hN _ _ => rw [hImp] at hN; cases hN
  | globalApp hC2 _ _ _ _ _ _ => rw [hHead] at hC2; simp at hC2
  | globalAppQual hC2 _ _ _ _ _ _ => rw [hHead] at hC2; simp at hC2
  | methodApp hC2 _ _ _ _ _ _ _ _ _ => rw [hHead] at hC2; simp at hC2
  | qualGlobalApp hC2 hC1 _ hArgs =>
      rw [hHead] at hC2; simp only [Prod.mk.injEq, SurfaceExpr.qvar.injEq] at hC2
      obtain ⟨⟨rfl, rfl, _⟩, rfl⟩ := hC2
      rw [hC1]; exact hArgs

/-- The issue's reading: with modes `{b} (c)`, `c a` matches no core `c a'`, since `a'` would
    have to fill the implicit slot `b`. -/
theorem i231ExplicitNotInImplicitSlot (ctx : ValCtx) (c : Name) (a : SurfaceExpr) (ls : List SLvl)
    (a' : CoreExpr)
    (hImp : implicitGlobalHead ctx (.app (.var c none) a) = true)
    (hModes : lookupMetaModesSpecs ctx.metaEnv ctx.curMod ctx.impSpecs c = [.implicit, .explicit]) :
    ¬ SurfaceMatches ctx (.app (.var c none) a) (.app (.var c ls) a') := by
  intro h
  cases h with
  | noImpApp hN _ _ => rw [hImp] at hN; cases hN
  | globalApp hC2 hC1 _ _ _ _ hArgs =>
      cases hC2
      cases hC1
      rw [hModes] at hArgs
      cases hArgs with
      | skipImp hRest => cases hRest
  | globalAppQual _ hC1 _ _ _ _ _ => cases hC1
  | methodApp _ hC1 _ _ _ _ _ _ _ _ => cases hC1
  | qualGlobalApp hC2 _ _ _ => cases hC2

-- 64. Printed core shows the module it was printed from (issue #150): the tests' core reader reads
-- every module of the smoke example back unchanged, up to source positions. Nothing proves this
-- for all modules, so 64b adds a module that uses every form of core expression.
private def readsBack (m : CoreModule) : Bool :=
  match prettyCoreModuleChecked m with
  | .ok s =>
      match parseCoreChars s.toList with
      | .ok m' => eraseModSpans m' == eraseModSpans m
      | .error _ => false
  | .error _ => false
#guard match checkSurfaceFiles surfaceSmokeFiles "Examples.SurfaceSmoke" 128 with
  | .ok rep => !rep.coreReport.modules.isEmpty && rep.coreReport.modules.all readsBack
  | .error _ => false

-- 64b. One expression per constructor of `CoreExpr`, with arguments that need parentheses. The two
-- checks after it fail when a constructor is added to `CoreExpr` without a line here.
private def everyCoreForm : List CoreExpr :=
  let v (s : String) : CoreExpr := .var s.toList []
  let a := .app (v "f") (v "x")
  let b := .lam "y".toList (.pi "_".toList .nat .nat) (.app (v "y") .zero)
  let c := .plam "k".toList (.papp (v "p") (.var "k".toList))
  let d := .fst (.pair .tt (.ann .nil (.list .nat)))
  let i := SDim.var "i".toList
  let j := SDim.var "j".toList
  let φ := SCof.or (.eq i .zero) (.and (.eq i j) (.all "k".toList (.eq (.var "k".toList) .one)))
  let ψ := SCof.eq i .one
  let l := SLvl.lmax (.succ (.var "u".toList)) (.nat 2)
  let x := "x0".toList; let y := "y0".toList; let z := "z0".toList; let w := "w0".toList
  [.empty, .unit, .bool, .nat, .sum a b, .pi x a b, .sigma x a b, .pathP x a b c,
   .var x [l, .nat 0], .qvar ["M".toList, "N".toList] x [l], .emptyRec x a b, .tt, .true, .false,
   .boolRec x a b c d, .zero, .succ a, .natLit 7, .natRec x a b y z c d, .inl a, .inr b,
   .sumRec x a y b z c d, .lam x a b, .app a b, .pair a b, .fst a, .snd b, .plam x a,
   .papp a i, .abort, .split φ a ψ b, .com x a i .one φ y b c, .fhcom a .zero j φ y b c,
   .coe x a .zero .one b, .hcom a i j ψ y b c, .ann a b, .u l, .el a, .glue φ a b c, .cEmpty l,
   .cUnit l, .cBool l, .cNat l, .cU l (.nat 3), .cSum a b, .cPi x a b, .cSigma x a b,
   .cPathP x a b c, .cGlue φ a b c, .lift a, .glueTm φ a b c d a, .unglue φ a b c, .list a,
   .cList a, .nil, .cons a b, .listRec x a b y z w c d, .s1, .cS1 l, .base, .loop i,
   .s1Rec x a b y c d, .susp a, .cSusp a, .north, .south, .merid a i, .suspRec x a b c y z d a,
   .coeSusp x a i j b, .trunc a, .cTrunc a, .inTrunc a, .squash a b i, .truncRec x a y b c d,
   .coeTrunc x a i j b, .id a b c, .cId a b c, .idIn φ a, .idRec x y a b c d a,
   .coeId x a b c i j d, .quot a x y b, .cQuot a x y b, .quotIn a, .quotEq a b c i,
   .quotTrunc a b c d i j, .quotRec x a y b c d a, .coeQuot x a y z b i j c, .pushout a b c d a,
   .cPushout a b c d a, .inlP a, .inrP b, .glueP a b c i, .pushoutRec x a y b z c w "v0".toList d a,
   .coePushout x a b c d a i j b]
open Lean in
run_cmd do
  let .inductInfo info ← getConstInfo ``CoreExpr | throwError "CoreExpr is not an inductive type"
  let n := info.ctors.length
  Lean.Elab.Command.elabCommand
    (← `(#guard (List.range $(quote n)).all fun k => everyCoreForm.any (·.ctorIdx == k)))
#guard everyCoreForm.all fun e => readsBack
  { name := ["M150".toList], imports := []
    decls := [{ span := ⟨1, 1⟩, kind := .axiomDecl, name := "form".toList
                levelParams := ["u".toList], ty := core (.plam "i".toList (.plam "j".toList e)), body := none }] }

-- 64c. A binder named like a keyword and a variable named `a.b` would show a reader something
-- else, so the printer refuses both.
private def i150KeywordBinder : CoreModule :=
  { name := ["M150".toList], imports := []
    decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "f".toList
                ty := core (.pi "fun".toList .nat .nat)
                body := some (core (.lam "fun".toList .nat (.var "fun".toList []))) }] }
#guard match prettyCoreModuleChecked i150KeywordBinder with
  | .error _ => true
  | .ok _ => false
#guard match prettyCoreModuleChecked
    { i150KeywordBinder with
      decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "f".toList
                  ty := core (.pi "x".toList .nat .nat)
                  body := some (core (.lam "x".toList .nat (.var "a.b".toList []))) }] } with
  | .error msg => (msg.splitOn "cannot be printed faithfully").length == 2
  | .ok _ => false
-- The same module with an ordinary binder name passes.
#guard match prettyCoreModuleChecked
    { i150KeywordBinder with
      decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "f".toList
                  ty := core (.pi "x".toList .nat .nat)
                  body := some (core (.lam "x".toList .nat (.var "x".toList []))) }] } with
  | .ok _ => true
  | .error _ => false

-- 65. Issue #148: shared parametric LookupOutcome visibility & SurfaceExpr combinator regressions.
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

-- `surfaceSubstFields` (`SurfaceExpr.mapScoped`) substitutes free field references while stopping under binders.
private def i148FieldEnv : List (Name × SurfaceExpr) :=
  [("fld".toList, .unOp .fst (.var "_self".toList none))]
#guard (surfaceSubstFields i148FieldEnv
    (.pi .explicit "fld".toList (.var "fld".toList none) (.var "fld".toList none))) ==
  .pi .explicit "fld".toList (.unOp .fst (.var "_self".toList none)) (.var "fld".toList none)

-- `SurfaceExpr.hasNamedHole` (`SurfaceExpr.anyScoped`) finds `?h` inside `refine` tactics and `match` branches.
#guard (SurfaceExpr.byTactics [.refine (.hole (some "h".toList)), .rfl]).hasNamedHole == true
#guard (SurfaceExpr.byTactics [.refine (.hole none), .rfl]).hasNamedHole == false

-- Curried tail-recursive self-calls (`iterAdd k (succ acc)` and partial `let step := iterAdd k`)
-- exercise `hasVaryingSelfCall`'s `SurfaceExpr.anyScoped` spine-root state (`inAppHead`).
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
#guard match checkSurfaceCharModules
    (fun mn => if mn == ["Issue148TailRec".toList] then some i148TailRecSrc else none)
    ["Issue148TailRec".toList] 128 with
  | .ok _ => true
  | .error _ => false
end Issue148Tests

-- 66. Issue #150: PrettyCore `PrettyWf` / `parseCoreChars` corner cases & `etmToCoreExpr` `idxCaptureErr` controls.
section Issue150Tests
-- 66a. Level parameter named `"max"` (not a core reserved keyword, only contextual in `max l1 l2`
--      with `inMax = true` parenthesization) satisfies `PrettyWf = true`, round-trips through
--      `prettyCoreModuleChecked` + `parseCoreChars`, and checks cleanly under `checkCoreCharModules`.
private def i150LvlParamMaxMod : CoreModule :=
  { name := ["M150Max".toList], imports := []
    decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "idMax".toList
                levelParams := ["max".toList]
                ty := core (.pi "A".toList (.u (.lmax (.var "max".toList) (.nat 0)))
                        (.pi "x".toList (.el (.var "A".toList [])) (.el (.var "A".toList []))))
                body := some (core (.lam "A".toList (.u (.lmax (.var "max".toList) (.nat 0)))
                          (.lam "x".toList (.el (.var "A".toList [])) (.var "x".toList [])))) }] }

#guard PrettyWf i150LvlParamMaxMod == true
#guard match prettyCoreModuleChecked i150LvlParamMaxMod with
  | .ok s =>
      let cs := s.toList
      match parseCoreChars cs with
      | .ok m' =>
          eraseModSpans m' == eraseModSpans i150LvlParamMaxMod &&
          match checkCoreCharModules (fun mn => if mn == ["M150Max".toList] then some cs else none)
              ["M150Max".toList] 64 with
          | .ok rep => rep.decls.length == 1
          | .error _ => false
      | .error _ => false
  | .error _ => false

-- 66b. Deeply left-nested application spine `((...(f x) x) ... x)` (depth 24, where `ppCoreExprItemsAux true`
--      parenthesizes every inner `.app` with `(` `)` adding 2 tokens per level) satisfies `PrettyWf = true`
--      and round-trips through `parseCoreChars`.
private def mkLeftAppChain : Nat → CoreExpr → CoreExpr → CoreExpr
  | 0, acc, _ => acc
  | n + 1, acc, arg => mkLeftAppChain n (.app acc arg) arg

private def i150DeepAppMod : CoreModule :=
  { name := ["M150Deep".toList], imports := []
    decls := [{ span := ⟨1, 1⟩, kind := .defDecl, name := "deep".toList, levelParams := []
                ty := core (.pi "f".toList (.pi "_x".toList .nat .nat) (.pi "x".toList .nat .nat))
                body := some (core (.lam "f".toList (.pi "_x".toList .nat .nat)
                          (.lam "x".toList .nat
                            (mkLeftAppChain 24 (.var "f".toList []) (.var "x".toList []))))) }] }

#guard PrettyWf i150DeepAppMod == true
#guard match parseCoreChars (prettyCoreModuleChars i150DeepAppMod) with
  | .ok m' => eraseModSpans m' == eraseModSpans i150DeepAppMod
  | .error _ => false

-- 66c. Reason-checked negative controls for `#150` Bug A: out-of-bounds `.lvar` / `EDim.var`
--      must fail with `.nameCapture _ _ _ ['_', 'v']` (resp. `['_', 'd']`) rather than silently
--      retargeting to local index `0` under a `['_', 'v']` / `['_', 'd']` binder or to a global.
#guard match etmToCoreExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] ["_v".toList] (.lvar 3) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_', 'v']
  | _ => false
#guard match etmToCoreExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] [] (.lvar 0) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_', 'v']
  | _ => false
#guard match etmToCoreExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) ["_d".toList] ["p".toList]
    (.papp (.lvar 0) (.var 3)) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_', 'd']
  | _ => false

-- 66d. Reason-checked negative & positive controls for `#150` Bug B: a referenced `wildcardName`
--      (`_`) binder is rejected by `etmToCoreExpr` with `.nameCapture _ _ _ ['_']` (since core
--      `lookupLocal` and `coreExprToETm` never resolve `_`), whereas an unreferenced `_` binder
--      succeeds and round-trips via `coreExprToETm` to the exact outer de Bruijn index.
#guard match etmToCoreExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] ["_".toList] (.lvar 0) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_']
  | _ => false
#guard match etmToCoreExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) ["_".toList] [] (.loop (.var 0)) with
  | .error (.nameCapture _ _ _ nm) => nm == ['_']
  | _ => false
#guard match etmToCoreExpr 16 ["M".toList] "f".toList ⟨1, 1⟩ ({} : ElabState) [] ["_".toList, "x".toList] (.lvar 1) with
  | .ok s => coreExprToETm [] ["_".toList, "x".toList] s == some (.lvar 1)
  | .error _ => false
end Issue150Tests

-- 67. Issue #236: an annotated global with an implicit parameter, applied directly, through a typed
--     `let`, or through an import alias. The elaborator inserts the implicit after the annotation,
--     `((idT : T) (cBool 0)) true`, and `SurfaceMatches.annImplicits` relates that to the source.
private def i236Lib : String := "module LibP\ndef idT {A : U 0} (x : El A) : El A := x\n"
private def i236Ok (name src : String) : Bool :=
  match checkSurfaceFiles (fun m => if m == "LibP" then some i236Lib else if m == name then some src else none)
      name 128 with
  | .ok _ => true | .error _ => false
#guard i236Ok "UseO3" "module UseO3\nimport LibP\ndef b3 : Bool := (idT : Pi {A : U 0} -> El A -> El A) true\n"
#guard i236Ok "UseO2"
  "module UseO2\nimport LibP\ndef b2 : Bool := let c : Pi {A : U 0} -> El A -> El A := idT in c true\n"
#guard i236Ok "UseO1"
  "module UseO1\nimport LibP as Q\ndef b1 : Bool := (Q.idT : Pi {A : U 0} -> El A -> El A) true\n"
-- Two leading implicits, and a typed `let` whose right-hand side is used with nothing applied.
#guard i236Ok "UseK2" "module UseK2\nimport LibP\n\
  def k2 {A : U 0} {B : U 0} (x : El A) (y : El B) : El A := x\n\
  def b4 : Bool := (k2 : Pi {A : U 0} -> Pi {B : U 0} -> El A -> El B -> El A) true zero\n"
#guard i236Ok "UseL0"
  "module UseL0\nimport LibP\ndef b5 : Bool -> Bool := let c : Pi {A : U 0} -> El A -> El A := idT in c\n"
-- The count comes from the source annotation. Annotated with an explicit `A`, the source is
-- rejected by batch; the kernel accepts a core that inserts `cBool 0`, and the validator refuses
-- it, since the annotation declares no implicit binder.
private def i236ExplicitSrc : String :=
  "module UseX\nimport LibP\ndef bx : Bool := (idT : Pi (A : U 0) -> El A -> El A) true\n"
private def i236LibCore : CoreModule := mustParseCore
  "module LibP\ndef idT : Pi (A : U 0) -> Pi (x : El A) -> El A := fun (A : U 0) => fun (x : El A) => x\n"
private def i236ExplicitCore : CoreModule := mustParseCore
  "module UseX\nimport LibP\ndef bx : Bool := ((idT : Pi (A : U 0) -> Pi (_ : El A) -> El A) (cBool 0)) true\n"
#guard match checkSurfaceFiles (fun m => if m == "LibP" then some i236Lib else if m == "UseX" then some i236ExplicitSrc else none)
    "UseX" 128 with
  | .error _ => true | .ok _ => false
#guard match checkCoreModules [i236LibCore, i236ExplicitCore] 64 with | .ok _ => true | .error _ => false
#guard match checkSurfaceModsMatches 64 [] [mustParseSurface i236Lib, mustParseSurface i236ExplicitSrc] [i236LibCore, i236ExplicitCore] with
  | .error (.bodyMismatch _ _ _) => true | _ => false

-- 68. Issue #395: a `let` whose body never names its variable, over a body with a metavariable still
--     open when the `let` is finished (`nl`'s implicit, solved later from `k`'s other argument). The
--     elaborator keeps the β-redex, so the kernel checks the value, and the validator accepts it.
private def i395Src (body : String) : String :=
  "module P395\ndef k {A : U 0} (x y : A) : Nat := zero\ndef nl {A : U 0} : List A := nil\n\
  def f (n : Nat) : Nat := " ++ body ++ "\n"
private def i395Check (body : String) : Except SurfaceFrontErr CheckSurfaceReport :=
  checkSurfaceFiles (fun m => if m == "P395" then some (i395Src body) else none) "P395" 128
private def i395Ok (body : String) : Bool :=
  match i395Check body with | .ok _ => true | .error _ => false
#guard i395Ok "k nl (cons zero nil)"
#guard i395Ok "k (let Y := n in nl) (cons zero nil)"
#guard i395Ok "k (let Y := n in nil) (cons zero nil)"
#guard i395Ok "k (let Y : Nat := n in nl) (cons zero nil)"
#guard i395Ok "k (let _ := n in nl) (cons zero nil)"
#guard i395Ok "k (let Y := n in let Z := Y in nl) (cons zero nil)"
-- An unused `let` still has its value checked: the elaborator passes `true : Nat` through, and the
-- kernel refuses the value in the redex (on `main` the validator refused the `let` first).
#guard match i395Check "k (let Y : Nat := true in nl) (cons zero nil)" with
  | .error (.certErr (.coreErr (.kernelError _ _ _ .typeMismatch))) => true | _ => false
-- Why the redex is needed: the core that drops the value is kernel-valid, and the validator refuses
-- it, since its zeta rule needs a use of `Y`. The core the elaborator now emits passes both.
private def i395Core (fBody : String) : CoreModule := mustParseCore ("module P395\n\
  def k : Pi (A : U 0) -> Pi (x : El A) -> Pi (y : El A) -> Nat :=\n\
  fun (A : U 0) => fun (x : El A) => fun (y : El A) => zero\n\
  def nl : Pi (A : U 0) -> List (El A) := fun (A : U 0) => nil\n\
  def f : Pi (n : Nat) -> Nat := fun (n : Nat) => " ++ fBody ++ "\n")
private def i395Dropped : CoreModule := i395Core "((k (cList (cNat 0))) (nl (cNat 0))) (cons zero nil)"
private def i395Redex : CoreModule := i395Core
  "((k (cList (cNat 0))) ((fun (Y : Nat) => nl (cNat 0) : Pi (_m1 : Nat) -> El (cList (cNat 0))) n)) (cons zero nil)"
#guard match checkCoreModules [i395Dropped] 64 with | .ok _ => true | .error _ => false
#guard match checkSurfaceModsMatches 64 [] [mustParseSurface (i395Src "k (let Y := n in nl) (cons zero nil)")] [i395Dropped] with
  | .error (.bodyMismatch _ _ _) => true | _ => false
#guard match checkCoreModules [i395Redex] 64 with | .ok _ => true | .error _ => false
#guard match checkSurfaceModsMatches 64 [] [mustParseSurface (i395Src "k (let Y := n in nl) (cons zero nil)")] [i395Redex] with
  | .ok _ => true | .error _ => false

end Feijoa.Surface.Tests
