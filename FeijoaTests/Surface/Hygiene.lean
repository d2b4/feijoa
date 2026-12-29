import FeijoaTests.Surface.Base
import Feijoa.Frontend.Surface.Binding.Defs

/-! # Surface Binder-Hygiene Red Team (`D4`/`D5`), `D12` First-Order Approximation, Literals & Freshness (§46–§49) -/

namespace Feijoa.Surface.Tests

open Feijoa.Frontend
open Feijoa.Frontend.Surface
open Feijoa.CLI

-- 46. Binder-hygiene red team (2026-11-26 full-repository review, defects `D4`/`D5`).
--     Every pair below is kernel-valid core that computes or states something different from the
--     surface text. Before the fix `checkSurfaceValidatedModules` accepted all of them.
-- 46a. Core-only induction-hypothesis binder capturing an outer parameter (`Nat` and `List`).
private def hygIhSurface : SurfaceModule := mustParseSurface
  "module HygIh\n\
   def pick (r : Nat) (n : Nat) : Nat := match n with | zero => zero | succ k => r end\n"

private def hygIhFaithfulCore : CoreModule := mustParseCore
  "module HygIh\n\
   def pick : Pi (r : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (r : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k ih. r) n\n"

private def hygIhCapturedCore : CoreModule := mustParseCore
  "module HygIh\n\
   def pick : Pi (r : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (r : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k r. r) n\n"

#guard coreChecksOk hygIhFaithfulCore && coreChecksOk hygIhCapturedCore
#guard hygVerdict hygIhSurface hygIhFaithfulCore == 0
#guard hygVerdict hygIhSurface hygIhCapturedCore == 1

private def hygIhListSurface : SurfaceModule := mustParseSurface
  "module HygIhList\n\
   def pickL (r : Nat) (xs : List Nat) : Nat := match xs with | nil => zero | cons h t => r end\n"

private def hygIhListCapturedCore : CoreModule := mustParseCore
  "module HygIhList\n\
   def pickL : Pi (r : Nat) -> Pi (xs : List Nat) -> Nat :=\n\
     fun (r : Nat) => fun (xs : List Nat) => listRec (x. Nat) zero (h t r. r) xs\n"

#guard coreChecksOk hygIhListCapturedCore
#guard hygVerdict hygIhListSurface hygIhListCapturedCore == 1

-- 46b. The same capture inside a theorem *statement*: as written the statement is false.
private def hygStmtSurface : SurfaceModule := mustParseSurface
  "module HygStmt\n\
   theorem st (r : Nat) (n : Nat) : (match n with | zero => zero | succ k => r end) = zero := <i> zero\n"

private def hygStmtCapturedCore : CoreModule := mustParseCore
  "module HygStmt\n\
   theorem st : Pi (r : Nat) -> Pi (n : Nat) -> PathP (_. Nat) (natRec (x. Nat) zero (k r. r) n) zero :=\n\
     fun (r : Nat) => fun (n : Nat) =>\n\
       natRec (m. PathP (_. Nat) (natRec (x. Nat) zero (k r. r) m) zero) (<i> zero) (k ih. ih) n\n"

#guard coreChecksOk hygStmtCapturedCore
#guard hygVerdict hygStmtSurface hygStmtCapturedCore == 2

-- 46c. Zeta-expanded `let` under a later binder that rebinds a variable its right-hand side
--      mentions: explicit lambda, `match` pattern binders, a transitive chain, and a blocked
--      name that must not fall back to an outer binder of the same name.
private def hygLetLamSurface : SurfaceModule := mustParseSurface
  "module HygLetLam\n\
   def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n"

private def hygLetLamCore : CoreModule := mustParseCore
  "module HygLetLam\n\
   def f : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard coreChecksOk hygLetLamCore
#guard hygVerdict hygLetLamSurface hygLetLamCore == 1

private def hygLetPatSurface : SurfaceModule := mustParseSurface
  "module HygLetPat\n\
   def f (k : Nat) (n : Nat) : Nat := let y := k in match n with | zero => zero | succ k => y end\n"

private def hygLetPatCore : CoreModule := mustParseCore
  "module HygLetPat\n\
   def f : Pi (k : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (k : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k r. k) n\n"

#guard coreChecksOk hygLetPatCore
#guard hygVerdict hygLetPatSurface hygLetPatCore == 1

private def hygLetSumSurface : SurfaceModule := mustParseSurface
  "module HygLetSum\n\
   def f (a : Nat) (s : Sum Nat Nat) : Nat := let y := a in match s with | inl a => y | inr b => y end\n"

private def hygLetSumCore : CoreModule := mustParseCore
  "module HygLetSum\n\
   def f : Pi (a : Nat) -> Pi (s : Sum Nat Nat) -> Nat :=\n\
     fun (a : Nat) => fun (s : Sum Nat Nat) => sumRec (x. Nat) (a. a) (b. a) s\n"

#guard coreChecksOk hygLetSumCore
#guard hygVerdict hygLetSumSurface hygLetSumCore == 1

private def hygLetChainSurface : SurfaceModule := mustParseSurface
  "module HygLetChain\n\
   def f (a : Bool) : Bool -> Bool := let z := a in let y := z in fun (a : Bool) => y\n"

private def hygLetChainCore : CoreModule := mustParseCore
  "module HygLetChain\n\
   def f : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (a : Bool) => a\n"

#guard coreChecksOk hygLetChainCore
#guard hygVerdict hygLetChainSurface hygLetChainCore == 1

private def hygLetBlockedSurface : SurfaceModule := mustParseSurface
  "module HygLetBlocked\n\
   def f (y : Bool) (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n"

private def hygLetBlockedCore : CoreModule := mustParseCore
  "module HygLetBlocked\n\
   def f : Pi (y : Bool) -> Pi (a : Bool) -> Pi (_ : Bool) -> Bool :=\n\
     fun (y : Bool) => fun (a : Bool) => fun (a : Bool) => y\n"

#guard coreChecksOk hygLetBlockedCore
#guard hygVerdict hygLetBlockedSurface hygLetBlockedCore == 1

-- 46d. A zeta-`let` name has no core binder, so it can never match an outer variable by name.
private def hygLetNameSurface : SurfaceModule := mustParseSurface
  "module HygLetName\n\
   def f (x : Nat) : Nat := let x := zero in x\n"

private def hygLetNameCore : CoreModule := mustParseCore
  "module HygLetName\n\
   def f : Pi (x : Nat) -> Nat := fun (x : Nat) => x\n"

#guard coreChecksOk hygLetNameCore
#guard hygVerdict hygLetNameSurface hygLetNameCore == 1

-- 46e. A `let` that rebinds the enclosing function inside a recursive branch is not a self-call.
private def hygLetRecSurface : SurfaceModule := mustParseSurface
  "module HygLetRec\n\
   def f (n : Nat) : Nat :=\n\
     match n with | zero => zero | succ k => let f := (fun (m : Nat) => succ zero) in f k end\n"

private def hygLetRecCore : CoreModule := mustParseCore
  "module HygLetRec\n\
   def f : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (x. Nat) zero (k ih. ih) n\n"

#guard coreChecksOk hygLetRecCore
#guard hygVerdict hygLetRecSurface hygLetRecCore == 1

-- 46f. Dimension binders block a zeta-`let` whose right-hand side mentions the rebound dimension.
private def hygLetDimSurface : SurfaceModule := mustParseSurface
  "module HygLetDim\n\
   def g (p : Path Nat zero zero) : Path Nat zero zero := <i> let y := p @ i in ((<i> y) @ i)\n"

private def hygLetDimCore : CoreModule := mustParseCore
  "module HygLetDim\n\
   def g : Pi (p : PathP (_. Nat) zero zero) -> PathP (_. Nat) zero zero :=\n\
     fun (p : PathP (_. Nat) zero zero) => <i> ((<i> p @ i) @ i)\n"

#guard hygLetDimSurface.decls.length == 1 && hygLetDimCore.decls.length == 1
#guard hygVerdict hygLetDimSurface hygLetDimCore == 1

-- 46g. Positive controls: zeta-`let` stays usable when no later binder rebinds what it mentions.
private def hygLetOkSurface : SurfaceModule := mustParseSurface
  "module HygLetOk\n\
   def f (a : Bool) : Bool -> Bool := let y := a in fun (b : Bool) => y\n\
   def g (p : Path Nat zero zero) : Path Nat zero zero := <i> let y := p @ i in y\n"

private def hygLetOkCore : CoreModule := mustParseCore
  "module HygLetOk\n\
   def f : Pi (a : Bool) -> Pi (_ : Bool) -> Bool := fun (a : Bool) => fun (b : Bool) => a\n\
   def g : Pi (p : PathP (_. Nat) zero zero) -> PathP (_. Nat) zero zero :=\n\
     fun (p : PathP (_. Nat) zero zero) => <i> p @ i\n"

#guard coreChecksOk hygLetOkCore
#guard hygVerdict hygLetOkSurface hygLetOkCore == 0

-- 46h. End to end through `checkSurfaceFiles`: a parameter or global named like a generated binder
--      keeps its written meaning, and a capture the elaborator cannot avoid is an error.

#guard match hygFile "HygE1"
    "module HygE1\n\
     def pick (_ih2 : Nat) (n : Nat) : Nat := match n with | zero => zero | succ k => _ih2 end\n\
     theorem asWritten : pick (succ (succ zero)) (succ zero) = succ (succ zero) := <i> succ (succ zero)\n" with
  | .ok rep => rep.coreReport.decls.length == 2
  | .error _ => false

#guard match hygFile "HygE2"
    "module HygE2\n\
     def pick (_ih2 : Nat) (n : Nat) : Nat := match n with | zero => zero | succ k => _ih2 end\n\
     theorem captured : pick (succ (succ zero)) (succ zero) = zero := <i> zero\n" with
  | .error (.certErr (.coreErr _)) => true
  | _ => false

#guard match hygFile "HygE3"
    "module HygE3\n\
     def _ih1 : Nat := succ zero\n\
     def useGlobal (n : Nat) : Nat := match n with | zero => zero | succ k => _ih1 end\n\
     theorem asWritten : useGlobal (succ zero) = succ zero := <i> succ zero\n" with
  | .ok rep => rep.coreReport.decls.length == 3
  | .error _ => false

-- Phase 11.2: non-dependent `let` under a shadowing binder lowers to an annotated beta-redex
-- (accepted, computes outer `a`, rejects captured inner `a`), while dependent `let` still refuses
-- with `NAME_CAPTURE`.
#guard match hygFile "HygE4"
    "module HygE4\n\
     def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n\
     theorem ok : f true false = true := <i> true\n" with
  | .ok rep => rep.coreReport.decls.length == 2
  | .error _ => false

#guard match hygFile "HygE4False"
    "module HygE4False\n\
     def f (a : Bool) : Bool -> Bool := let y := a in fun (a : Bool) => y\n\
     theorem bogus : f true false = false := <i> false\n" with
  | .error (.certErr (.coreErr _)) => true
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
  | .ok rep => rep.coreReport.decls.length == 2
  | .error _ => false

-- 46i. Transitive zeta-`let` capture via re-`let` under a later binder (Issue #16, Bug A).
--      A flat `blocked` list erased `x` on the inner `let x := zero`, unblocking `y := x` whose
--      outer `x := a` had already been captured by `fun (a : Nat)`. Scoped `LetSlot` keeps the
--      outer `x` blocked in place; in Phase 11.2, the non-dependent surface term lowers to a
--      capture-avoiding beta-redex computing outer `a` while a dependent version still fails with
--      `NAME_CAPTURE`.
private def hygTransZetaSurface : SurfaceModule := mustParseSurface
  "module HygTransZeta\n\
   def f (a : Nat) : Nat :=\n\
     let x := a in let y := x in (fun (a : Nat) => let x := zero in y) zero\n"

private def hygTransZetaCore : CoreModule := mustParseCore
  "module HygTransZeta\n\
   def f : Pi (a : Nat) -> Nat := fun (a : Nat) => (fun (a : Nat) => a) zero\n"

#guard coreChecksOk hygTransZetaCore
#guard hygVerdict hygTransZetaSurface hygTransZetaCore == 1
#guard match hygFile "HygTransZetaE"
    "module HygTransZetaE\n\
     def f (a : Nat) : Nat :=\n\
       let x := a in let y := x in (fun (a : Nat) => let x := zero in y) zero\n\
     theorem ok : f 2 = 2 := <i> 2\n" with
  | .ok rep => rep.coreReport.decls.length == 2
  | .error _ => false
#guard match hygFile "HygTransZetaFalse"
    "module HygTransZetaFalse\n\
     def f (a : Nat) : Nat :=\n\
       let x := a in let y := x in (fun (a : Nat) => let x := zero in y) zero\n\
     theorem bogus : f 2 = 0 := <i> 0\n" with
  | .error (.certErr (.coreErr _)) => true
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
private def hygRecPatNatSurface : SurfaceModule := mustParseSurface
  "module HygRecPatNat\n\
   def f (n m : Nat) : Nat := match n with | zero => m | succ m => f m m end\n"

private def hygRecPatNatCore : CoreModule := mustParseCore
  "module HygRecPatNat\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => natRec (x. Nat) m (m ih. ih) n\n"

#guard coreChecksOk hygRecPatNatCore
#guard hygVerdict hygRecPatNatSurface hygRecPatNatCore == 1

private def hygRecPatListSurface : SurfaceModule := mustParseSurface
  "module HygRecPatList\n\
   def f (xs : List Nat) (m : Nat) : Nat := match xs with | nil => m | cons m t => f t m end\n"

private def hygRecPatListCore : CoreModule := mustParseCore
  "module HygRecPatList\n\
   def f : Pi (xs : List Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (xs : List Nat) => fun (m : Nat) => listRec (x. Nat) m (m t ih. ih) xs\n"

#guard coreChecksOk hygRecPatListCore
#guard hygVerdict hygRecPatListSurface hygRecPatListCore == 1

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
private def hygRecOuterFunSurface : SurfaceModule := mustParseSurface
  "module HygRecOuterFun\n\
   def f (n m : Nat) : Nat -> Nat :=\n\
     fun (m : Nat) => match n with | zero => m | succ k => f k m end\n"

private def hygRecOuterFunCore : CoreModule := mustParseCore
  "module HygRecOuterFun\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Pi (_ : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => fun (m : Nat) => natRec (x. Nat) m (k ih. ih) n\n"

#guard coreChecksOk hygRecOuterFunCore
#guard hygVerdict hygRecOuterFunSurface hygRecOuterFunCore == 1

private def hygRecDupParamSurface : SurfaceModule := mustParseSurface
  "module HygRecDupParam\n\
   def f (n m m : Nat) : Nat := match n with | zero => m | succ k => f k m m end\n"

private def hygRecDupParamCore : CoreModule := mustParseCore
  "module HygRecDupParam\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => fun (m : Nat) => natRec (x. Nat) m (k ih. ih) n\n"

#guard coreChecksOk hygRecDupParamCore
#guard hygVerdict hygRecDupParamSurface hygRecDupParamCore == 1

private def hygRecSelfParamSurface : SurfaceModule := mustParseSurface
  "module HygRecSelfParam\n\
   def f (f n : Nat) : Nat := match n with | zero => f | succ k => f f k end\n"

private def hygRecSelfParamCore : CoreModule := mustParseCore
  "module HygRecSelfParam\n\
   def f : Pi (f : Nat) -> Pi (n : Nat) -> Nat :=\n\
     fun (f : Nat) => fun (n : Nat) => natRec (x. Nat) f (k ih. ih) n\n"

#guard coreChecksOk hygRecSelfParamCore
#guard hygVerdict hygRecSelfParamSurface hygRecSelfParamCore == 1

-- 46l. Outer zeta-`let` hijacking an inner `recCtx`, and unqualified self-call when the scrutinee
--      is an implicit parameter (Issue #16, Bug D).
private def hygRecZetaLeakSurface : SurfaceModule := mustParseSurface
  "module HygRecZetaLeak\n\
   def f (n : Nat) : Nat :=\n\
     (fun (k : Nat) => let y := f k in match n with | zero => zero | succ k => y end) zero\n"

private def hygRecZetaLeakCore : CoreModule := mustParseCore
  "module HygRecZetaLeak\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => (fun (k : Nat) => natRec (x. Nat) zero (k ih. ih) n) zero\n"

#guard coreChecksOk hygRecZetaLeakCore
#guard hygVerdict hygRecZetaLeakSurface hygRecZetaLeakCore == 1

private def hygRecImpScrutSurface : SurfaceModule := mustParseSurface
  "module HygRecImpScrut\n\
   def f {n : Nat} (m : Nat) : Nat := match n with | zero => m | succ k => f m end\n"

private def hygRecImpScrutCore : CoreModule := mustParseCore
  "module HygRecImpScrut\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) => natRec (x. Nat) m (k ih. ih) n\n"

#guard coreChecksOk hygRecImpScrutCore
#guard hygVerdict hygRecImpScrutSurface hygRecImpScrutCore == 1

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
  | .ok rep => rep.coreReport.decls.length == 4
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
    let t2 : List (Name × SurfaceSlot) := [(sc, .binder 1), (r, .binder 0)]
    let t1 : List (Name × CoreTag) := [(sc, .shared 1), (r, .shared 0)]
    ¬ BindingPreserved none [] [] t2 t1
        (.matchExpr (.var sc none) none [(.pZero, .leaf .zero), (.pSucc k, .var r none)])
        (.natRec ['_'] .nat .zero k r (.var r []) (.var sc [])) := by
  intro r k sc t2 t1 hBP
  cases hBP with
  | globalApp hC2 _ _ _ _ => cases hC2
  | globalAppQual hC2 _ _ _ => cases hC2
  | methodApp hC2 _ _ _ => cases hC2
  | qualGlobalApp hC2 _ _ => cases hC2
  | matchNat _ _ hS _ =>
      cases hS with
      | varSame _ h1 =>
          have hnone : resolveCore ((r, .coreOnly) :: (k, .shared t2.length) :: t1) r = none :=
            resolveCore_cons_eq (by decide)
          rw [hnone] at h1; cases h1
      | letVarZeta h2 _ => cases h2
      | globalApp hC2 _ h2 _ _ =>
          cases hC2
          cases h2
      | globalAppQual hC2 _ h2 _ =>
          cases hC2
          cases h2
      | methodApp hC2 _ h2 _ =>
          cases hC2
          cases h2
      | qualGlobalApp hC2 _ _ => cases hC2

theorem hygBugBParamsBodyRefuted :
    let f : Name := ['f']
    let n : Name := ['n']
    let m : Name := ['m']
    let ih : Name := ['i', 'h']
    let pn : SurfaceParam := { mode := .explicit, name := n, ty := .leaf .nat }
    let pm : SurfaceParam := { mode := .explicit, name := m, ty := .leaf .nat }
    let body : SurfaceExpr :=
      .matchExpr (.var n none) none
        [(.pZero, .var m none), (.pSucc m, .app (.app (.var f none) (.var m none)) (.var m none))]
    let coreBody : CoreExpr :=
      .lam n .nat (.lam m .nat (.natRec ['_'] .nat (.var m []) m ih (.var ih []) (.var n [])))
    ¬ ParamsBodyBindingPreserved f [n, m] [n, m] [] [] [] [] [pn, pm] body coreBody := by
  intro f n m ih pn pm body coreBody hPB
  dsimp only [f, n, m, ih, pn, pm, body, coreBody] at hPB
  cases hPB with
  | cons _ hPB1 =>
      cases hPB1 with
      | cons _ hPB2 =>
          cases hPB2 with
          | nil hM =>
              cases hM with
              | globalApp hC2 _ _ _ _ => cases hC2
              | globalAppQual hC2 _ _ _ => cases hC2
              | methodApp hC2 _ _ _ => cases hC2
              | qualGlobalApp hC2 _ _ => cases hC2
              | matchNat _ _ hS _ =>
                  cases hS with
                  | globalApp hC2 hC1 _ _ _ =>
                      cases hC2
                      cases hC1
                  | globalAppQual _ hC1 _ _ =>
                      cases hC1
                  | methodApp _ hC1 _ _ =>
                      cases hC1
                  | qualGlobalApp hC2 _ _ => cases hC2
          | nilNatRec _ _ _ _ _ _ hS _ =>
              generalize hve : CoreExpr.var ['i', 'h'] [] = v at hS
              cases hS with
              | elWrap _ | liftWrap _ | annWrap _ | app _ _ => cases hve
              | globalApp hC2 hC1 _ _ _ =>
                  subst hve
                  cases hC2
                  cases hC1
              | globalAppQual _ hC1 _ _ =>
                  subst hve
                  cases hC1
              | methodApp _ hC1 _ _ =>
                  subst hve
                  cases hC1
              | qualGlobalApp hC2 _ _ => cases hC2
              | recSelfCall _ _ hDisj =>
                  rcases hDisj with ⟨hC2, hArgs⟩ | ⟨hC2, _⟩
                  · cases hC2
                    cases hArgs with
                    | consScrut _ _ hRest =>
                        cases hRest with
                        | consScrut hEq _ _ => cases hEq
                        | consParam _ hPid hRes _ =>
                            cases hPid
                            cases hRes
                  · cases hC2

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
private def hygRecWrapperSurface : SurfaceModule := mustParseSurface
  "module HygRecWrapper\n\
   def f (n : Nat) : Nat := succ (match n with | zero => zero | succ k => f k end)\n"

private def hygRecWrapperCore : CoreModule := mustParseCore
  "module HygRecWrapper\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => succ (natRec (x. Nat) zero (k ih. ih) n)\n"

#guard coreChecksOk hygRecWrapperCore
#guard hygVerdict hygRecWrapperSurface hygRecWrapperCore == 1
#guard match hygFile "HygRecWrapperE"
    "module HygRecWrapperE\n\
     def f (n : Nat) : Nat := succ (match n with | zero => zero | succ k => f k end)\n\
     theorem bogus : f 1 = 1 := <i> 1\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ .notAtBodyRoot)) => true
  | _ => false

private def hygRecNestedSurface : SurfaceModule := mustParseSurface
  "module HygRecNested\n\
   def f (n m : Nat) : Nat :=\n\
     match n with\n\
     | zero => m\n\
     | succ k => match m with | zero => f k m | succ j => f n j end\n\
     end\n"

private def hygRecNestedCore : CoreModule := mustParseCore
  "module HygRecNested\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => fun (m : Nat) =>\n\
       natRec (x. Nat) m (k ih0. natRec (x. Nat) ih0 (j ih1. ih1) m) n\n"

#guard coreChecksOk hygRecNestedCore
#guard hygVerdict hygRecNestedSurface hygRecNestedCore == 1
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

private def hygRecScrutFreeSurface : SurfaceModule := mustParseSurface
  "module HygRecScrutFree\n\
   def f (n : Nat) : Nat := match n with | zero => n | succ k => f k end\n"

private def hygRecScrutFreeCore : CoreModule := mustParseCore
  "module HygRecScrutFree\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Nat) n (k ih. ih) n\n"

#guard coreChecksOk hygRecScrutFreeCore
#guard hygVerdict hygRecScrutFreeSurface hygRecScrutFreeCore == 1
private def hygRecScrutFreeFaithfulCore : CoreModule := mustParseCore
  "module HygRecScrutFree\n\
   def f : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Nat) zero (k ih. ih) n\n"

#guard coreChecksOk hygRecScrutFreeFaithfulCore
#guard hygVerdict hygRecScrutFreeSurface hygRecScrutFreeFaithfulCore == 0
#guard match hygFile "HygRecScrutFreeE"
    "module HygRecScrutFreeE\n\
     def f (n : Nat) : Nat := match n with | zero => n | succ k => f k end\n\
     theorem bogus : f 1 = 1 := <i> 1\n" with
  | .error (.certErr (.coreErr _)) => true
  | _ => false
#guard match hygFile "HygRecScrutFreeOk"
    "module HygRecScrutFreeOk\n\
     def f (n : Nat) : Nat := match n with | zero => n | succ k => f k end\n\
     theorem computes : f 1 = 0 := <i> 0\n" with
  | .ok rep => rep.coreReport.decls.length == 2
  | .error _ => false

private def hygRecParamTySurface : SurfaceModule := mustParseSurface
  "module HygRecParamTy\n\
   def f (n : Nat) (p : match n with | zero => zero | succ k => f k p end = zero) : Nat := zero\n"

private def hygRecParamTyCore : CoreModule := mustParseCore
  "module HygRecParamTy\n\
   def f : Pi (n : Nat) -> Pi (p : PathP (_. Nat) (natRec (x. Nat) zero (k ih. ih) n) zero) -> Nat :=\n\
     fun (n : Nat) => fun (p : PathP (_. Nat) (natRec (x. Nat) zero (k ih. ih) n) zero) => zero\n"

#guard coreChecksOk hygRecParamTyCore
#guard hygVerdict hygRecParamTySurface hygRecParamTyCore == 2
#guard match hygFile "HygRecParamTyE"
    "module HygRecParamTyE\n\
     def f (n : Nat) (p : match n with | zero => zero | succ k => f k p end = zero) : Nat := zero\n" with
  | .error (.elabErr (.nonStructuralRec _ _ _ _)) => true
  | .error (.elabErr (.unknownName _ _ _ _)) => true
  | _ => false

/-! ## 47. First-order approximation (`M10.0u`, defect `D12`) -/

-- When comparing two unfoldings gets stuck and both sides apply one transparent global, the
-- unifier unifies the arguments instead (`unifySameHeadArgs?` in `Unify.lean`). Each case below
-- fails on exactly one wrong variant of the rule, measured on 2026-11-26 (research log): no rule
-- (47a), heads compared as written (47b, 47c), an argument result kept although it postponed a
-- constraint (47d), arguments tried before the unfoldings (47e). 47g and 47j fail if the guess is
-- made as soon as the unfoldings postpone instead of being deferred (Issue #12); 47k fails if it is
-- deferred to the end of the declaration; 47n covers the same in tactic blocks. Every accepting
-- case of 47a–47l carries a witness theorem that pins the solution chosen.
private def shFiles (files : List (String × String)) : ModulePath → Option String :=
  fun k => (files.find? (fun p => p.1 == k)).map Prod.snd

private def shCheck (files : List (String × String)) (root : String) :
    Except SurfaceFrontErr CheckSurfaceReport :=
  checkSurfaceFiles (shFiles files) root 128

private def shAccepted (files : List (String × String)) (root : String) : Bool :=
  match shCheck files root with
  | .ok rep => rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
  | .error _ => false

/-- `elabSurfaceDecls` without the eager fallback (`elabSurfaceDecl`): every declaration is elaborated with
    the first-order approximation deferred only. The fallback rescues any declaration the eager rule accepts,
    so a case that `main` also accepts tests the deferred machinery only in this mode. -/
private def shElabDeclsDeferred (fuel : Nat) (mod : ModName) (impSpecs : List SurfaceImportSpec) :
    List GlobalInfo → List SurfaceDecl → Except SurfaceElabErr (List CoreDecl × List GlobalInfo)
  | globals, [] => .ok ([], globals)
  | globals, d :: ds => do
      let (sd, gi) ← elabSurfaceDeclCore fuel mod impSpecs globals d false
      let (more, globals') ← shElabDeclsDeferred fuel mod impSpecs (gi :: globals) ds
      .ok (sd :: more, globals')

private def shElabModsDeferred (fuel : Nat) :
    List GlobalInfo → List SurfaceModule → Except SurfaceElabErr (List CoreModule)
  | _, [] => .ok []
  | globals, m :: ms => do
      let impSpecs := m.effectiveImportSpecs
      checkImportSpecNames m.name globals impSpecs
      let (sdecls, globals') ← shElabDeclsDeferred fuel m.name impSpecs globals m.decls
      let rest ← shElabModsDeferred fuel globals' ms
      .ok ({ name := m.name, imports := m.imports, decls := sdecls } :: rest)

/-- `shCheck` with deferred-only elaboration; the kernel still checks the result. -/
private def shCheckDeferred (files : List (String × String)) (root : String) :
    Except SurfaceFrontErr CheckSurfaceReport := do
  let fm := filesToCharMap (shFiles files)
  let surfaceMods ← (loadSurfaceModuleGraph (128 + 64) fm (pathToModName root)).mapError SurfaceFrontErr.parseOrGraph
  let coreMods ← (shElabModsDeferred 128 [] surfaceMods).mapError SurfaceFrontErr.elabErr
  let (env, rep) ← (checkSurfaceValidatedModules 128 surfaceMods coreMods).mapError SurfaceFrontErr.certErr
  .ok { surfaceModules := surfaceMods, metaEnv := env, coreReport := rep }

/-- Accepted by the checker, and by the deferred machinery alone (`shCheckDeferred`). -/
private def shAcceptedBoth (files : List (String × String)) (root : String) : Bool :=
  shAccepted files root &&
    match shCheckDeferred files root with
    | .ok rep => rep.coreReport.decls.all (fun d => d.assumptions.isEmpty)
    | .error _ => false

/-- The elaborator succeeded and the kernel rejected declaration `decl` with error `e`. A false
    witness fails at its left path boundary; a wrong implicit solution fails as a type mismatch. -/
private def shKernelRejects (files : List (String × String)) (root decl : String)
    (e : Feijoa.Kernel.KernelError) : Bool :=
  match shCheck files root with
  | .error (.certErr (.coreErr (.kernelError _ _ d e'))) => d == decl.toList && e' == e
  | _ => false

private def shAddIsU (m : String) : String :=
  "module " ++ m ++ "\n\
   def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
   def IsU (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x\n\
   def opOf {op : Nat -> Nat -> Nat} (h : IsU op) : Nat -> Nat -> Nat := op\n"

-- 47a. The defect itself: an implicit operation inferred from a hypothesis at a concrete
--      instance. `IsU ?op` against `IsU add` unfolds to `?op zero x` against `x`, which loses
--      `?op`. `fun a b => b` also satisfies `IsU`, so the witness pins the written `add`.
#guard shAcceptedBoth [("ShA", shAddIsU "ShA" ++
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
#guard shAcceptedBoth [("ShB", shAddIsU "ShB" ++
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
#guard shAcceptedBoth [("ShD", shFallback "ShD" "succ zero")] "ShD"
#guard shKernelRejects [("ShDf", shFallback "ShDf" "zero")] "ShDf" "w" .leftBoundaryMismatch

-- 47e. Unfolding first: when the unfoldings agree, the arguments are never compared. `K` ignores
--      its argument and `mulZ zero x` computes it away, so `?m := zero` from the arguments would
--      be wrong; `q` fixes `?m := succ zero`. Trying the arguments first rejects both files.
#guard shAcceptedBoth [("ShE1", "module ShE1\n\
    def K (x : Nat) : U 0 := Nat\n\
    def useK {m : Nat} (h : K m) (p : Path Nat m (succ zero)) : Nat := m\n\
    def t (n : K zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useK n q\n\
    theorem w (n : K zero) (q : Path Nat (succ zero) (succ zero)) : t n q = succ zero := <i> succ zero\n")] "ShE1"
#guard shAcceptedBoth [("ShE2", "module ShE2\n\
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
#guard shAcceptedBoth [("ShF", "module ShF\n\
    def KL.{u} (x : Nat) : U 0 := Path Nat (match x with | zero => zero | succ k => k end) zero\n\
    def useKL {m : Nat} (h : KL.{0} m) (p : Path Nat m (succ zero)) : Nat := m\n\
    def t (n : KL.{1} zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useKL n q\n\
    theorem w (n : KL.{1} zero) (q : Path Nat (succ zero) (succ zero)) : t n q = succ zero := <i> succ zero\n")] "ShF"

-- 47g. A head that is not injective (Issue #12). `P zero` and `P (succ zero)` agree, so the
--      unfoldings of `P ?m` against `P zero` get stuck inside `pred ?m`. The pair is deferred, `q`
--      solves `?m := succ zero`, and the deferred pair is then meta-free. Guessing at once commits
--      `?m := zero`, and the kernel rejects `t` (`TYPE_MISMATCH`); the false witness pins that
--      `succ zero` was chosen. An ambiguous implicit that nothing determines is still reported,
--      not guessed.
private def shNonInjective (m call : String) : String :=
  "module " ++ m ++ "\n\
   def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n\
   def P (n : Nat) : U 0 := Path Nat (pred n) zero\n\
   def useP {m : Nat} (h : P m) (p : Path Nat m (succ zero)) : Nat := m\n\
   def t (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : Nat := " ++ call ++ "\n"
private def shNonInjWitness (w : String) : String :=
  "theorem w (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : t h0 q = " ++ w ++ " := <i> " ++
    w ++ "\n"
#guard shAcceptedBoth [("ShG1", shNonInjective "ShG1" "useP h0 q" ++ shNonInjWitness "succ zero")] "ShG1"
#guard shKernelRejects [("ShG1f", shNonInjective "ShG1f" "useP h0 q" ++ shNonInjWitness "zero")]
    "ShG1f" "w" .leftBoundaryMismatch
#guard shAcceptedBoth [("ShG2", shNonInjective "ShG2" "@useP (succ zero) h0 q")] "ShG2"
#guard match shCheck [("ShG3", "module ShG3\n\
    def K (x : Nat) : U 0 := Nat\n\
    def useK {m : Nat} (h : K m) : Nat := m\n\
    def t (n : K zero) : Nat := useK n\n")] "ShG3" with
  | .error (.elabErr (.unsolvedMeta _ d _ _)) => d == "t".toList
  | _ => false

-- 47h. The rule unifies level arguments: `opOfL natU` must solve both `?op := add` and the level
--      `?u := 0` of `IsUL.{?u} ?op` against `IsUL.{0} add`. Nothing else mentions `u`, so without the
--      level fold the file fails with `UNSOLVED_LEVEL_META`; the witness pins `?op := add`.
#guard shAcceptedBoth [("ShH", "module ShH\n\
    def add (m n : Nat) : Nat := match m with | zero => n | succ k => succ (add k n) end\n\
    def IsUL.{u} (op : Nat -> Nat -> Nat) : U 0 := Pi (x : Nat) -> Path Nat (op zero x) x\n\
    def natU : IsUL.{0} add := fun x => <i> x\n\
    def opOfL.{u} {op : Nat -> Nat -> Nat} (h : IsUL.{u} op) : Nat -> Nat -> Nat := op\n\
    def two : Nat := opOfL natU (succ zero) (succ zero)\n\
    theorem w : two = succ (succ zero) := <i> succ (succ zero)\n")] "ShH"

-- 47i. Nesting depth costs polynomial time (PR #1 review). `wrap` and `Box` are transparent
--      wrappers nested 30 deep. Each check would take `2^30` steps without the bound on same-head
--      retries (`sameHeadRetries`; the implicit `f` is stuck at the bottom of `ShI1`) or with the
--      eager alternatives `checkSurfaceAppSpine` had (`ShI2`, `ShI3`); either regression makes this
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
#guard shAcceptedBoth [("ShI2", "module ShI2\n\
    def wrap (x : Nat) : Nat := succ x\n\
    theorem t : Path Nat " ++ shNest 30 "zero" ++ " " ++ shNest 30 "zero" ++ " := <i> " ++ shNest 30 "zero" ++ "\n")] "ShI2"
#guard shAcceptedBoth [("ShI3", "module ShI3\n\
    def Box (A : U 0) : U 0 := cSigma (_ : A) * cNat 0\n\
    theorem t : Path (U 0) " ++ shNestBox 30 "cNat 0" ++ " " ++ shNestBox 30 "cNat 0" ++ " := <i> " ++ shNestBox 30 "cNat 0" ++ "\n")] "ShI3"


-- 47i'. Issue #258: a rejected nested application of an explicit-only global costs linear time.
--       Branch 1 of `checkSurfaceAppSpine` fails on the argument, and the `noImpApp` fallback used to
--       re-check the same argument through the spine prefix, so the rejection below took `2^40`
--       steps (`~4x` per two levels before the fix). The accepted twin at the
--       same depth shows that the fuel suffices, so the rejection is for the planted `succ zero`.
private def shNestSurface : Nat → SurfaceExpr → SurfaceExpr
  | 0, x => x
  | k + 1, x => .app (.var (mkName "w")) (shNestSurface k x)
private def shNestCore : Nat → CoreExpr → CoreExpr
  | 0, x => x
  | k + 1, x => .app (.var (mkName "w") []) (shNestCore k x)
private def shDeepSurface (k : Nat) : SurfaceModule :=
  { name := mkMod "Deep258", imports := [], decls :=
    [{ span := ⟨1, 1⟩, kind := .defDecl, name := mkName "w",
       params := [{ mode := .explicit, name := mkName "x", ty := .leaf .nat }],
       retTy := .leaf .nat, body := some (.var (mkName "x")) },
     { span := ⟨2, 1⟩, kind := .defDecl, name := mkName "t", params := [], retTy := .leaf .nat,
       body := some (shNestSurface k (.leaf .zero)) }] }
private def shDeepCore (k : Nat) (bottom : CoreExpr) : CoreModule :=
  { name := mkMod "Deep258", imports := [], decls :=
    [{ span := ⟨1, 1⟩, kind := .defDecl, name := mkName "w", ty := .pi (mkName "x") .nat .nat,
       body := some (.lam (mkName "x") .nat (.var (mkName "x") [])) },
     { span := ⟨2, 1⟩, kind := .defDecl, name := mkName "t", ty := .nat,
       body := some (shNestCore k bottom) }] }
#guard match checkSurfaceModMatches 128 [] (shDeepSurface 40) (shDeepCore 40 (.succ .zero)) with
  | .error (.bodyMismatch _ d _) => d == mkName "t"
  | _ => false
#guard match checkSurfaceModMatches 128 [] (shDeepSurface 40) (shDeepCore 40 .zero) with
  | .ok _ => true
  | _ => false
-- A core head wrapped in `.ann` is not peeled by Branch 1, so the guard leaves the `noImpApp`
-- fallback (with `annR`) in place and this hand-written spine is still accepted.
#guard match checkSurfaceModMatches 128 [] (shDeepSurface 1)
    (shDeepCore 0 (.app (.ann (.var (mkName "w") []) (.pi (mkName "x") .nat .nat)) .zero)) with
  | .ok _ => true
  | _ => false

-- 47j. 47g and 47a in one module: a fallback to the unifier without the rule for the whole file
--      does not accept it, since `opOf natU` needs the rule and `useP h0 q` needs the late guess.
#guard shAcceptedBoth [("ShJ", shAddIsU "ShJ" ++
    "def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n\
     def P (n : Nat) : U 0 := Path Nat (pred n) zero\n\
     def useP {m : Nat} (h : P m) (p : Path Nat m (succ zero)) : Nat := m\n\
     def t (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : Nat := useP h0 q\n\
     def natU : IsU add := fun x => <i> x\n\
     def two : Nat := opOf natU (succ zero) (succ zero)\n\
     theorem w (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : t h0 q = succ zero := <i> succ zero\n\
     theorem w2 : two = succ (succ zero) := <i> succ (succ zero)\n")] "ShJ"

-- 47k. The guess is needed before the declaration ends. `IsB ?b` against `IsB true` gets stuck in
--      `notB ?b`, and the result type `Ret ?b` must be a function type before `zero` (ShK1) or the
--      lambda (ShK2) can be checked. Elaboration drains the deferred pair at that point
--      (`onDemandDrain`); deferring it to the end of the declaration fails with `NOT_PI`.
private def shNeededEarly (m : String) : String :=
  "module " ++ m ++ "\n\
   def notB (b : Bool) : Bool := match b with | true => false | false => true end\n\
   def IsB (b : Bool) : U 0 := Path Bool (notB b) false\n\
   def Ret (b : Bool) : U 0 := match b with | true => Nat -> Nat | false => Nat end\n\
   def hT : IsB true := <i> false\n"
#guard shAcceptedBoth [("ShK1", shNeededEarly "ShK1" ++
    "def mk {b : Bool} (h : IsB b) : Ret b := match b return (c. Ret c) with | true => fun x => x | false => zero end\n\
     def t : Nat := mk hT zero\n\
     theorem w : t = zero := <i> zero\n")] "ShK1"
#guard shAcceptedBoth [("ShK2", shNeededEarly "ShK2" ++
    "def mk2 {b : Bool} (h : IsB b) (f : Ret b) : Bool := b\n\
     def t : Bool := mk2 hT (fun x => x)\n\
     theorem w : t = true := <i> true\n")] "ShK2"

-- 47l. The residue: the implicit is needed early and only a later argument decides it. `Ret2 ?m`
--      must be a function type before `q` is seen, so the guess `?m := zero` is made and gives
--      `Nat`. Every variant measured, the unifier without the rule included, rejects this file;
--      `@useP3 (succ zero)` is the workaround.
private def shResidue (m call : String) : String :=
  "module " ++ m ++ "\n\
   def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n\
   def P (n : Nat) : U 0 := Path Nat (pred n) zero\n\
   def Ret2 (n : Nat) : U 0 := match n with | zero => Nat | succ k => Path Nat n (succ zero) -> Nat end\n\
   axiom useP3 {m : Nat} (h : P m) : Ret2 m\n\
   def t (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : Nat := " ++ call ++ "\n"
#guard match shCheck [("ShL1", shResidue "ShL1" "useP3 h0 q")] "ShL1" with
  | .error (.elabErr (.expectedPi _ d _)) => d == "t".toList
  | _ => false
#guard match shCheck [("ShL2", shResidue "ShL2" "@useP3 (succ zero) h0 q")] "ShL2" with
  | .ok _ => true
  | .error _ => false

-- 47m. The drain unifies `El ?A` against a type again although it zonks to itself. `?A : U (succ ?u)`:
--      `El ?A` against `U 1` needs `1 < succ ?u`, unknown until `k` solves `?u := 1`, so the pair
--      is postponed with nothing in it to change. Skipping it as unchanged leaves `?A` unsolved.
#guard shAcceptedBoth [("ShM", "module ShM\n\
    def g.{u} {A : U (succ u)} (x : A) (B : U u) : Nat := zero\n\
    def t (h : U 1) (k : U 1) : Nat := g h k\n")] "ShM"

-- 47n. Tactics (Issue #12). A drain inside `apply`, `refine` or `exact` leaves the deferred pairs
--      alone, since a later tactic may supply the deciding argument; guessing there commits
--      `?m := zero` before `exact q` (ShN1–ShN3 fail with `TYPE_MISMATCH`, as under the eager
--      rule). A tactic that needs the goal's shape drains on demand: `intro x` on `Ret ?b` (ShN4).
--      The `D12` guess is still made, at the end of the block (ShN5). `apply` resolves a function
--      type stuck on a deferred pair before it decides how many arguments to peel (ShN6), and a
--      goal that a deferred pair decides is closed before the next tactic is aimed at it, so
--      `exact h` meets the goal `--goals` reports (ShN7; `tests/extraction.sh` checks the report).
private def shTac (m tacs : String) : String :=
  shNonInjective m "zero" ++
    "theorem s (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : Nat := by { " ++ tacs ++ " }\n"
#guard shAcceptedBoth [("ShN1", shTac "ShN1" "apply useP h0; exact q")] "ShN1"
#guard shAcceptedBoth [("ShN2", shTac "ShN2" "refine useP h0 _; exact q")] "ShN2"
#guard shAcceptedBoth [("ShN3", shTac "ShN3" "apply useP; exact h0; exact q")] "ShN3"
#guard shAcceptedBoth [("ShN4", shNeededEarly "ShN4" ++
    "def mk2 {b : Bool} (h : IsB b) (f : Ret b) : Nat := zero\n\
     theorem s : Nat := by { apply mk2 hT; intro x; exact x }\n")] "ShN4"
#guard shAcceptedBoth [("ShN5", shAddIsU "ShN5" ++
    "def natU : IsU add := fun x => <i> x\n\
     def useU {op : Nat -> Nat -> Nat} (h : IsU op) : IsU op := h\n\
     theorem s : IsU add := by { apply useU natU }\n")] "ShN5"
#guard shAcceptedBoth [("ShN6", shNeededEarly "ShN6" ++
    "def mk {b : Bool} (h : IsB b) : Ret b := match b return (c. Ret c) with | true => fun x => x | false => zero end\n\
     theorem s : Nat := by { apply mk hT; exact zero }\n")] "ShN6"
#guard shAcceptedBoth [("ShN7", "module ShN7\n\
    def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n\
    def P (n : Nat) : U 0 := Path Nat (pred n) zero\n\
    def foo (n : Nat) (h : P n) : P n := h\n\
    theorem s (h : P zero) : P zero := by { apply foo; exact h }\n")] "ShN7"

-- 47o. Every shape check drains on demand, not only the function type (PR #277 review). `Ret ?b`
--      must show a path type, a `Sigma`, a sum or a list before the argument can be checked, or a
--      `Sigma` before `fst` applies. Without the drain each fails with `NOT_PATH`, `NOT_SIGMA`,
--      `NOT_SUM` or `NOT_LIST`; the unifier before this change guessed at once and accepted them.
private def shShape (m retTrue rest : String) : String :=
  "module " ++ m ++ "\n\
   def notB (b : Bool) : Bool := match b with | true => false | false => true end\n\
   def IsB (b : Bool) : U 0 := Path Bool (notB b) false\n\
   def Ret (b : Bool) : U 0 := match b with | true => " ++ retTrue ++ " | false => Nat end\n\
   def hT : IsB true := <i> false\n\
   def mk2 {b : Bool} (h : IsB b) (f : Ret b) : Nat := zero\n" ++ rest
#guard shAcceptedBoth [("ShO1", shShape "ShO1" "Path Nat zero zero" "def t : Nat := mk2 hT (<i> zero)\n")] "ShO1"
#guard shAcceptedBoth [("ShO2", shShape "ShO2" "Sigma (x : Nat) * Nat" "def t : Nat := mk2 hT (zero, zero)\n")] "ShO2"
#guard shAcceptedBoth [("ShO3", shShape "ShO3" "Sum Nat Nat" "def t : Nat := mk2 hT (inl zero)\n")] "ShO3"
#guard shAcceptedBoth [("ShO4", shShape "ShO4" "List Nat" "def t : Nat := mk2 hT nil\n")] "ShO4"
#guard shAcceptedBoth [("ShO5", shShape "ShO5" "Sigma (x : Nat) * Nat"
    "def mk {b : Bool} (h : IsB b) : Ret b := match b return (c. Ret c) with | true => (succ zero, zero) | false => zero end\n\
     def t : Nat := fst (mk hT)\n\
     theorem w : t = succ zero := <i> succ zero\n")] "ShO5"

-- 47p. An on-demand drain guesses only the pairs that touch the stuck type (PR #277 review).
--      `mk hT zero` needs `Ret ?b` to be a function type, which decides `?b`; the pair for `?m`
--      (47g) stays deferred until `q` decides `?m := succ zero`. Draining every pair there commits
--      `?m := zero`, and the kernel rejects `t`.
#guard shAcceptedBoth [("ShP", shNeededEarly "ShP" ++
    "def mk {b : Bool} (h : IsB b) : Ret b := match b return (c. Ret c) with | true => fun x => x | false => zero end\n\
     def pred (n : Nat) : Nat := match n with | zero => zero | succ k => k end\n\
     def P (n : Nat) : U 0 := Path Nat (pred n) zero\n\
     def pass {m : Nat} (h : P m) (x : Nat) (p : Path Nat m (succ zero)) : Nat := m\n\
     def t (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : Nat := pass h0 (mk hT zero) q\n\
     theorem w (h0 : P zero) (q : Path Nat (succ zero) (succ zero)) : t h0 q = succ zero := <i> succ zero\n")] "ShP"

-- 47q. Every tactic that inspects a shape resolves it first (PR #277, second review round). Each
--      case passes on the eager rule and failed with `TACTIC_FAILED` before the fix: `intro x y`
--      resolves each binder's target (ShQ1); `ap` resolves the function's type, for a path and an
--      identity goal (ShQ2, ShQ3); `cases` and `induction` resolve the scrutinee's type (ShQ4,
--      ShQ5); `rewrite` resolves the proof's type (ShQ6). One pair can solve two goals at once:
--      `exact h` then meets `h`, with `apply` and with `refine` (ShQ7, ShQ8).
#guard shAcceptedBoth [("ShQ1", shNeededEarly "ShQ1" ++
    "def use {b : Bool} (h : IsB b) (f : Nat -> Ret b) : Nat := zero\n\
     theorem t : Nat := by { apply use hT; intro x y; exact y }\n")] "ShQ1"
private def shQAp (m goal : String) : String :=
  shNeededEarly m ++
    "def mk {b : Bool} (h : IsB b) : Ret b := match b return (c. Ret c) with | true => fun x => x | false => zero end\n\
     theorem t : " ++ goal ++ " := by { ap (mk hT); rfl }\n"
#guard shAcceptedBoth [("ShQ2", shQAp "ShQ2" "Path Nat zero zero")] "ShQ2"
#guard shAcceptedBoth [("ShQ3", shQAp "ShQ3" "Id Nat zero zero")] "ShQ3"
private def shQCases (m tac : String) : String :=
  "module " ++ m ++ "\n\
   def notB (b : Bool) : Bool := match b with | true => false | false => true end\n\
   def IsB (b : Bool) : U 0 := Path Bool (notB b) false\n\
   def Ret (b : Bool) : U 0 := match b with | true => Bool | false => Nat end\n\
   def hT : IsB true := <i> false\n\
   def mk2 {b : Bool} (h : IsB b) (f : Ret b -> Nat) : Nat := zero\n\
   theorem t : Nat := by { apply mk2 hT; intro x; " ++ tac ++ " x; exact zero; exact zero }\n"
#guard shAcceptedBoth [("ShQ4", shQCases "ShQ4" "cases")] "ShQ4"
#guard shAcceptedBoth [("ShQ5", shQCases "ShQ5" "induction")] "ShQ5"
#guard shAcceptedBoth [("ShQ6", "module ShQ6\n\
    def notB (b : Bool) : Bool := match b with | true => false | false => true end\n\
    def IsB (b : Bool) : U 0 := Path Bool (notB b) false\n\
    def Ret (b : Bool) : U 0 := match b with | true => Path Nat zero zero | false => Nat end\n\
    def hT : IsB true := <i> false\n\
    def mk {b : Bool} (h : IsB b) : Ret b := match b return (c. Ret c) with | true => <i> zero | false => zero end\n\
    theorem t : Path Nat zero zero := by { rewrite (mk hT); rfl }\n")] "ShQ6"
private def shQTwo (m tac : String) : String :=
  "module " ++ m ++ "\n\
   def P (n m : Nat) : U 0 := Path Nat (match n with | zero => zero | succ k => k end) (match m with | zero => zero | succ k => k end)\n\
   def foo (n m : Nat) (h : P n m) : P n m := h\n\
   theorem s (h : P zero zero) : P zero zero := by { " ++ tac ++ "; exact h }\n"
#guard shAcceptedBoth [("ShQ7", shQTwo "ShQ7" "apply foo")] "ShQ7"
#guard shAcceptedBoth [("ShQ8", shQTwo "ShQ8" "refine foo _ _ _")] "ShQ8"

-- 47r. A term whose check fails on shape against an unsolved type metavariable is retried after
--      the deferred pairs that mention it (`ElabEnv.shapeRetry`). `fun x => x` against `El ?A`
--      cannot solve `?A`; the pair `Ret ?b ?A` against `Ret true (Nat -> Nat)` does. Before the
--      fix this failed with `NOT_PI` (ShR1) and, as tactics, `TACTIC_FAILED` (ShR2).
private def shRShape (m : String) : String :=
  "module " ++ m ++ "\n\
   def Ret (b : Bool) (A : U 0) : U 0 := match b with | true => A | false => Nat end\n\
   def hT : Ret true (Nat -> Nat) := fun x => x\n\
   def mk {b : Bool} {A : U 0} (h : Ret b A) (f : A) : Nat := zero\n"
#guard shAcceptedBoth [("ShR1", shRShape "ShR1" ++ "def t : Nat := mk hT (fun x => x)\n")] "ShR1"
#guard shAcceptedBoth [("ShR2", shRShape "ShR2" ++ "theorem t : Nat := by { apply mk hT; intro x; exact x }\n")] "ShR2"

-- 47s. A declaration that fails with the guess deferred is elaborated again with the guess made at
--      once, as before #12 (`elabSurfaceDecl`, `ElabState.eagerSameHead`), so the deferral never costs a
--      declaration the eager rule accepts (PR #277, third review round). Each case passes on the
--      eager rule and failed on the previous head: the shape of an operand's type (ShS2-ShS5, as
--      a term and with tactics), a lambda inside a list or a pair (ShS6, ShS7), and a universe
--      (ShS8). Inside a guess a nested same-head pair is tried at once, so `neg (neg ?b)` against
--      `neg (neg true)` is solved by the deferred guess itself (ShS1). Every §47 case from 47a to
--      ShS1 also passes with the fallback off (`shAcceptedBoth`), so each tests the deferred
--      machinery and not the fallback; ShS2-ShS8 pin the fallback.
#guard shAcceptedBoth [("ShS1", "module ShS1\n\
    def neg (b : Bool) : Bool := match b with | true => false | false => true end\n\
    def read {b : Bool} (h : Path Bool (neg (neg b)) true) : Bool := b\n\
    def t (h : Path Bool (neg (neg true)) true) : Bool := read h\n")] "ShS1"
private def shSUse (m hTy hVal rest : String) : String :=
  "module " ++ m ++ "\n\
   def Ret (b : Bool) (A : U 0) : U 0 := match b with | true => A | false => Nat end\n\
   def hT : Ret true (" ++ hTy ++ ") := " ++ hVal ++ "\n\
   def use {b : Bool} {A : U 0} (h : Ret b A) (k : A -> Nat) : Nat := zero\n\
   def mk {b : Bool} {A : U 0} (h : Ret b A) (f : A) : Nat := zero\n" ++ rest
#guard shAccepted [("ShS2", shSUse "ShS2" "Nat -> Nat" "fun x => x" "def t : Nat := use hT (fun f => f zero)\n")] "ShS2"
#guard shAccepted [("ShS3", shSUse "ShS3" "Nat -> Nat" "fun x => x"
    "theorem t : Nat := by { apply use hT; intro f; apply f; exact zero }\n")] "ShS3"
#guard shAccepted [("ShS4", shSUse "ShS4" "Sigma (x : Nat) * Nat" "(zero, zero)" "def t : Nat := use hT (fun p => fst p)\n")] "ShS4"
#guard shAccepted [("ShS5", shSUse "ShS5" "Sigma (x : Nat) * Nat" "(zero, zero)" "def t : Nat := use hT (fun p => snd p)\n")] "ShS5"
#guard shAccepted [("ShS6", shSUse "ShS6" "List (Nat -> Nat)" "nil" "def t : Nat := mk hT (cons (fun x => x) nil)\n")] "ShS6"
#guard shAccepted [("ShS7", shSUse "ShS7" "Sigma (x : Nat) * (Nat -> Nat)" "(zero, fun x => x)" "def t : Nat := mk hT (zero, fun x => x)\n")] "ShS7"
#guard shAccepted [("ShS8", "module ShS8\n\
    def Ret (b : Bool) (A : U 1) : U 1 := match b with | true => A | false => U 0 end\n\
    def hT : Ret true (U 0) := Nat\n\
    def mk {b : Bool} {A : U 1} (h : Ret b A) (f : A) : Nat := zero\n\
    def t : Nat := mk hT Nat\n")] "ShS8"

-- 47t. A same-head pair whose unfoldings fail outright is deferred too (Issue #282): `W ?m`
--      against `W (succ ?m)` fails its unfoldings on the occurs check, so it is recorded for
--      `trySameHeadCands` and postponed instead of guessed at once. The occurs-check diagnostic
--      survives, with the fallback (`shCheck`) and without it (`shCheckDeferred`).
private def shOccurs : List (String × String) := [("ShT", "module ShT\n\
    def W (n : Nat) : U 0 := Path Nat n n\n\
    def refW {n : Nat} : W n := <i> n\n\
    def bad : Nat := let m : Nat := _ in let r : W (succ m) := (refW : W m) in zero\n")]
#guard match shCheck shOccurs "ShT" with
  | .error (.elabErr (.metaScopeEscape _ _ _ _)) => true
  | _ => false
#guard match shCheckDeferred shOccurs "ShT" with
  | .error (.elabErr (.metaScopeEscape _ _ _ _)) => true
  | _ => false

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

-- 48f. The validator relates a literal only to the same literal: a core statement whose numeral
--      is written `succ 2` where the source has `3` is a statement mismatch.
private def surfaceLitMod : SurfaceModule :=
  { name := mkMod "TamperLit"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         params := []
         retTy := .path (.leaf .nat) (.leaf (.natLit 3)) (.leaf (.natLit 3))
         body := some (.plam (mkName "i") (.leaf (.natLit 3))) }] }

private def coreTamperedLitMod : CoreModule :=
  { name := mkMod "TamperLit"
    imports := []
    decls :=
      [{ span := ⟨1, 1⟩
         kind := .theoremDecl
         name := mkName "t"
         ty := .pathP (mkName "_") .nat (.succ (.natLit 2)) (.succ (.natLit 2))
         body := some (.plam (mkName "i") (.natLit 3)) }] }

example :
    checkSurfaceModMatches 64 [] surfaceLitMod coreTamperedLitMod =
      .error (.stmtMismatch (mkMod "TamperLit") (mkName "t") ⟨1, 1⟩) := rfl

-- 48g. A numeral ends at a token boundary: `2n` is a lexical error, `2 n` two tokens.
#guard (match lexSurfaceChars "add 2n 3".toList with | .error (.unexpectedChar _ 'n') => true | _ => false)
#guard (match lexSurfaceChars "add 2 n 3".toList with | .ok _ => true | _ => false)

/-! ## 49. Surface Frontend Hardening: `D13`, `D14`, Cofibration `forall` α-Equivalence & Unbounded Fresh Names (Issues #7, #8, #20, #21, #29) -/

-- 49a. Issue #8 (`D14`): `fst p x` and `snd p x` apply projections to arguments without parentheses,
--      and parse errors do not claim "in core syntax".
#guard shAccepted [("ProjApp",
    "module ProjApp\n\
     def applyFst (p : (Nat -> Nat) * Nat) (x : Nat) : Nat := fst p x\n\
     def applySnd (p : Nat * (Nat -> Nat)) (x : Nat) : Nat := snd p x\n\
     def applyTwo (p : (Nat -> Nat -> Nat) * Nat) (x y : Nat) : Nat := fst p x y\n\
     def pathFst (p : Path Nat 0 0 * Nat) : Nat := fst p @ 0\n\
     theorem eqFst (p : (Nat -> Nat) * Nat) (x : Nat) : fst p x = (fst p) x := <i> fst p x\n")] "ProjApp"

#guard match checkSurfaceFiles (fun m => if m == "BadTok" then some "module BadTok\ndef x : Nat := )\n" else none) "BadTok" 64 with
  | .error e =>
      let msg := (diagnosticOfSurfaceFrontErr e).message
      (msg.splitOn "unexpected token").length >= 2 &&
      (msg.splitOn "in core syntax").length == 1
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
private def advEqCodeWrongCarrierSurface : SurfaceModule := mustParseSurface
  "module AdvEqCodeCarrier\n\
   def f : U 0 := zero = zero\n"
private def advEqCodeWrongCarrierCore : CoreModule := mustParseCore
  "module AdvEqCodeCarrier\n\
   def f : U 0 := cPathP (_. cBool 0) zero zero\n"
#guard match checkSurfaceValidatedModules 64 [advEqCodeWrongCarrierSurface] [advEqCodeWrongCarrierCore] with
  | .error (.coreErr (.kernelError _ _ _ _)) => true
  | _ => false

-- Adversarial `D13` control #2: non-constant code carrier (`i` free in carrier) rejected by validator!
private def advEqCodeFreeDimSurface : SurfaceModule := mustParseSurface
  "module AdvEqCodeFreeDim\n\
   def f (A : Path (U 0) (cNat 0) (cNat 0)) : U 0 := zero = zero\n"
private def advEqCodeFreeDimCore : CoreModule := mustParseCore
  "module AdvEqCodeFreeDim\n\
   def f : Pi (A : PathP (_. U 0) (cNat 0) (cNat 0)) -> U 0 :=\n\
     fun (A : PathP (_. U 0) (cNat 0) (cNat 0)) => cPathP (i. A @ i) zero zero\n"
#guard coreChecksOk advEqCodeFreeDimCore
#guard match checkSurfaceValidatedModules 64 [advEqCodeFreeDimSurface] [advEqCodeFreeDimCore] with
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
private def advCofCaptureSurface : SurfaceModule := mustParseSurface
  "module AdvCofCap\n\
   def f (p : Path Nat zero zero) : Path Nat zero zero :=\n\
     <i> hcom Nat 0 1 [forall j. i = 0 -> k. p @ i] (p @ i)\n"
private def advCofCaptureCore : CoreModule := mustParseCore
  "module AdvCofCap\n\
   def f : Pi (p : PathP (_. Nat) zero zero) -> PathP (_. Nat) zero zero :=\n\
     fun (p : PathP (_. Nat) zero zero) => <i> hcom Nat 0 1 [forall i. i = 0 -> k. p @ i] (p @ i)\n"
#guard coreChecksOk advCofCaptureCore
#guard match checkSurfaceValidatedModules 64 [advCofCaptureSurface] [advCofCaptureCore] with
  | .error (.valErr (.bodyMismatch _ _ _)) => true
  | _ => false

-- 49d. Issues #21 & #29(4): unbounded pigeonhole fresh-name search survives >128 colliding globals `_w0`..`_w128`.
private def manyWildGlobalsSrc : String :=
  let defs := (List.range 129).map fun k => s!"def _w{k} : Nat := zero\n"
  "module ManyWild\n" ++ String.join defs ++
  "def useLast : Nat -> Nat := fun _ => _w128\n"

#guard shAccepted [("ManyWild", manyWildGlobalsSrc)] "ManyWild"

-- 49e. Issue #21: surface elaborator respects caller fuel and returns `.outOfFuel` (never a
-- misleading `.expectedPi` fallback) when an alias chain exceeds the budget.
private def aliasChainSrc (depth : Nat) : String :=
  let chain := (List.range depth).map fun k => s!"def a{k + 1} : U 0 := a{k}\n"
  "module AliasChain\n" ++
  "def a0 : U 0 := Nat -> Nat\n" ++
  String.join chain ++
  s!"def f (x : El a{depth}) : Nat := x zero\n"

#guard match checkSurfaceFiles (fun m => if m == "AliasChain" then some (aliasChainSrc 18) else none) "AliasChain" 10 with
  | .error (.elabErr (.outOfFuel _ _ _)) => true
  | _ => false

#guard match checkSurfaceFiles (fun m => if m == "AliasChain" then some (aliasChainSrc 18) else none) "AliasChain" 64 with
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

private def scrutFile (name body : String) : Except SurfaceFrontErr CheckSurfaceReport :=
  hygFile name ("module " ++ name ++ "\n" ++ scrutArith ++ body)

private def scrutOk (name body : String) : Bool :=
  match scrutFile name body with
  | .ok _ => true
  | .error _ => false

private def scrutKernelRejects (name body : String) : Bool :=
  match scrutFile name body with
  | .error (.certErr (.coreErr _)) => true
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
private def scrutUseXs : SurfaceExpr := .binOp .cons (.var "xs".toList none) (.var "t".toList none)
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

-- The validator relates the scrutinee only to the constructor form: a core step that reads `n` as
-- the outer argument is kernel-valid (it computes `fact 4 = 256`) and is a `bodyMismatch`.
private def scrutFactSurface : SurfaceModule := mustParseSurface ("module ScrutFactVal\n" ++ scrutArith)

private def scrutFactCore (stepHead : String) : CoreModule := mustParseCore
  ("module ScrutFactVal\n\
    def add : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
      fun (m : Nat) => fun (n : Nat) => natRec (x. Nat) m (k ih. succ ih) n\n\
    def mul : Pi (m : Nat) -> Pi (n : Nat) -> Nat :=\n\
      fun (m : Nat) => fun (n : Nat) => natRec (x. Nat) zero (k ih. add m ih) n\n\
    def fact : Pi (n : Nat) -> Nat :=\n\
      fun (n : Nat) => natRec (x. Nat) 1 (k ih. mul " ++ stepHead ++ " ih) n\n")

#guard coreChecksOk (scrutFactCore "(succ k)") && coreChecksOk (scrutFactCore "n")
#guard hygVerdict scrutFactSurface (scrutFactCore "(succ k)") == 0
#guard hygVerdict scrutFactSurface (scrutFactCore "n") == 1
#guard hygVerdict scrutFactSurface (scrutFactCore "k") == 1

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

-- Validator negative controls: kernel-valid core terms that smuggle outer `n` through a root `let`
-- (both zeta and beta forms) are rejected as `bodyMismatch` (`hygVerdict == 1`).
private def rootLetSmuggleSurface : SurfaceModule := mustParseSurface
  "module RootLetSmuggle\n\
   def qBad (n : Nat) : Nat := let z := n in match n with | zero => z | succ k => qBad k end\n"
private def rootLetSmuggleZetaCore : CoreModule := mustParseCore
  "module RootLetSmuggle\n\
   def qBad : Pi (n : Nat) -> Nat := fun (n : Nat) => natRec (x. Nat) n (k ih. ih) n\n"
private def rootLetSmuggleBetaCore : CoreModule := mustParseCore
  "module RootLetSmuggle\n\
   def qBad : Pi (n : Nat) -> Nat :=\n\
     fun (n : Nat) => ((fun (z : Nat) => natRec (x. Nat) z (k ih. ih) n) : Pi (z : Nat) -> Nat) n\n"
#guard coreChecksOk rootLetSmuggleZetaCore && coreChecksOk rootLetSmuggleBetaCore
#guard hygVerdict rootLetSmuggleSurface rootLetSmuggleZetaCore == 1
#guard hygVerdict rootLetSmuggleSurface rootLetSmuggleBetaCore == 1

-- Static binding-specification refutation: `ParamsBodyBindingPreserved` itself rejects
-- `let z := n in match n with | zero => z | succ k => qBad k end` against `natRec ... n (k ih. ih) n`.
theorem rootLetSmuggleParamsBodyRefuted :
    let q : Name := ['q']
    let n : Name := ['n']
    let z : Name := ['z']
    let k : Name := ['k']
    let ih : Name := ['i', 'h']
    let pn : SurfaceParam := { mode := .explicit, name := n, ty := .leaf .nat }
    let body : SurfaceExpr :=
      .letIn z none (.var n none)
        (.matchExpr (.var n none) none [(.pZero, .var z none), (.pSucc k, .app (.var q none) (.var k none))])
    let coreBody : CoreExpr :=
      .lam n .nat (.natRec ['_'] .nat (.var n []) k ih (.var ih []) (.var n []))
    ¬ ParamsBodyBindingPreserved q [n] [n] [] [] [] [] [pn] body coreBody := by
  intro q n z k ih pn body coreBody hPB
  dsimp only [q, n, z, k, ih, pn, body, coreBody] at hPB
  cases hPB with
  | cons _ hPB1 =>
      cases hPB1 with
      | nil hM =>
          cases hM with
          | globalApp hC2 _ _ _ _ => cases hC2
          | globalAppQual hC2 _ _ _ => cases hC2
          | methodApp hC2 _ _ _ => cases hC2
          | qualGlobalApp hC2 _ _ => cases hC2
          | letZeta hMatch =>
              cases hMatch with
              | globalApp hC2 _ _ _ _ => cases hC2
              | globalAppQual hC2 _ _ _ => cases hC2
              | methodApp hC2 _ _ _ => cases hC2
              | qualGlobalApp hC2 _ _ => cases hC2
              | matchNat _ _ hS _ =>
                  cases hS with
                  | globalApp hC2 hC1 _ _ _ =>
                      cases hC2
                      cases hC1
                  | globalAppQual _ hC1 _ _ =>
                      cases hC1
                  | methodApp _ hC1 _ _ =>
                      cases hC1
                  | qualGlobalApp hC2 _ _ => cases hC2
      | nilLetZeta _ _ _ hPB2 =>
          cases hPB2 with
          | nil hM =>
              cases hM with
              | globalApp hC2 _ _ _ _ => cases hC2
              | globalAppQual hC2 _ _ _ => cases hC2
              | methodApp hC2 _ _ _ => cases hC2
              | qualGlobalApp hC2 _ _ => cases hC2
              | matchNat _ _ hS _ =>
                  cases hS with
                  | globalApp hC2 hC1 _ _ _ =>
                      cases hC2
                      cases hC1
                  | globalAppQual _ hC1 _ _ =>
                      cases hC1
                  | methodApp _ hC1 _ _ =>
                      cases hC1
                  | qualGlobalApp hC2 _ _ => cases hC2
          | nilNatRec _ _ _ hOuter _ _ _ _ =>
              cases hOuter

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

-- Adversarial validator negative controls for `D15`: kernel-valid core terms that drop an
-- accumulator update, swap trailing parameter binders, rename a trailing binder, or collide an
-- explicit motive binder with a trailing parameter are all rejected as `bodyMismatch` (`hygVerdict == 1`).
private def d15AccSurface : SurfaceModule := mustParseSurface
  "module D15Val\n\
   def acc (n m : Nat) : Nat := match n with | zero => m | succ k => acc k (succ m) end\n"
private def d15AccGoodCore : CoreModule := mustParseCore
  "module D15Val\n\
   def acc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => ih (succ m)) n\n"
private def d15AccDropUpdCore : CoreModule := mustParseCore
  "module D15Val\n\
   def acc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => ih m) n\n"
private def d15AccRenameCore : CoreModule := mustParseCore
  "module D15Val\n\
   def acc : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (m : Nat) -> Nat) (fun (q : Nat) => q) (k ih. fun (q : Nat) => ih (succ q)) n\n"
#guard coreChecksOk d15AccGoodCore && coreChecksOk d15AccDropUpdCore && coreChecksOk d15AccRenameCore
#guard hygVerdict d15AccSurface d15AccGoodCore == 0
#guard hygVerdict d15AccSurface d15AccDropUpdCore == 1
#guard onlyBinderNamesDiffer d15AccSurface d15AccRenameCore

private def d15SwapSurface : SurfaceModule := mustParseSurface
  "module D15Swap\n\
   def f (n a b : Nat) : Nat := match n with | zero => a | succ k => f k (succ a) b end\n"
private def d15SwapBadCore : CoreModule := mustParseCore
  "module D15Swap\n\
   def f : Pi (n : Nat) -> Pi (a : Nat) -> Pi (b : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (x. Pi (a : Nat) -> Pi (b : Nat) -> Nat)\n\
       (fun (b : Nat) => fun (a : Nat) => a)\n\
       (k ih. fun (a : Nat) => fun (b : Nat) => ih (succ a) b) n\n"
#guard coreChecksOk d15SwapBadCore
#guard hygVerdict d15SwapSurface d15SwapBadCore == 1

private def d15MotClashSurface : SurfaceModule := mustParseSurface
  "module D15MotClash\n\
   def f (n m : Nat) : Nat := match n return (m. Nat) with | zero => m | succ k => f k (succ m) end\n"
private def d15MotClashBadCore : CoreModule := mustParseCore
  "module D15MotClash\n\
   def f : Pi (n : Nat) -> Pi (m : Nat) -> Nat :=\n\
     fun (n : Nat) => natRec (m. Pi (m : Nat) -> Nat) (fun (m : Nat) => m) (k ih. fun (m : Nat) => ih (succ m)) n\n"
#guard coreChecksOk d15MotClashBadCore
#guard onlyBinderNamesDiffer d15MotClashSurface d15MotClashBadCore

end Feijoa.Surface.Tests
