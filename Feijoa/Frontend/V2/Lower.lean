import Feijoa.Frontend.V2.Validate
import Feijoa.Frontend.V2.Parser
import Feijoa.Frontend.V2.PrettyV1

/-!
# `V2` Certifying Front-End Entry Point (`Feijoa.Frontend.V2.Lower`)

`M5.1` structural desugaring + verified certifying check entry point (`checkV2CharModules`):
1. Loads the acyclic `V2Module` graph via `loadV2ModuleGraph`.
2. Runs the untrusted total `V2 → V1` lowerer (`lowerV2Modules` — handling 100% of `V1`
   plus `M5.1` telescopes, `A -> B`, `A * B`, `Path A a0 a1`, and multi-binders; `M5.2`–`M5.4`
   upgrade this untrusted pass with scoped metas, Miller unification, `El`/`lift`, `let`,
   `match`, and `by { ... }` tactics without touching `Validate.lean` or `checkV2CharModules_sound`!).
3. Passes `(v2Mods, v1Mods)` through the verified gate `checkV2ValidatedModules`, proving
   **`checkV2CharModules_sound`** strictly within **`[propext, Quot.sound]`**!
-/

namespace Feijoa.Frontend.V2

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Frontend

/-- Structured `V2` elaboration errors (extended in `M5.2`–`M5.4`). -/
inductive V2ElabErr where
  | unsolvedHole (mod : ModName) (decl : Name) (span : Span) (hole : Name)
  | tacticInTransparentDef (mod : ModName) (decl : Name) (span : Span)
  | needsTypeDirectedElab (mod : ModName) (decl : Name) (span : Span)
  deriving DecidableEq, Repr

/-- Unified `V2` front-end error type. -/
inductive V2FrontErr where
  | parseOrGraph (err : FrontErr)
  | elabErr (err : V2ElabErr)
  | certErr (err : V2CertErr)
  deriving DecidableEq, Repr

/-- Verified report returned by `checkV2CharModules`. -/
structure CheckV2Report where
  v2Modules : List V2Module
  metaEnv : V2MetaEnv
  v1Report : CheckCharReport
  deriving Repr

/-- Lower a `V2Leaf` directly to canonical `V1` `SExpr`. -/
def lowerLeaf : V2Leaf → SExpr
  | .empty => .empty | .unit => .unit | .bool => .bool | .nat => .nat | .s1 => .s1
  | .u l => .u l
  | .cEmpty l => .cEmpty l | .cUnit l => .cUnit l | .cBool l => .cBool l
  | .cNat l => .cNat l | .cS1 l => .cS1 l | .cU l j => .cU l j
  | .tt => .tt | .true => .true | .false => .false | .zero => .zero
  | .nil => .nil | .base => .base | .abort => .abort | .loop r => .loop r

def lowerUnOp : V2UnOp → SExpr → SExpr
  | .el, a => .el a | .lift, a => .lift a | .list, a => .list a | .cList, a => .cList a
  | .succ, a => .succ a | .inl, a => .inl a | .inr, a => .inr a
  | .fst, a => .fst a | .snd, a => .snd a | .papp r, p => .papp p r

def lowerBinOp : V2BinOp → SExpr → SExpr → SExpr
  | .sum, a, b => .sum a b | .cSum, a, b => .cSum a b
  | .cons, a, b => .cons a b | .pair, a, b => .pair a b | .ann, a, b => .ann a b

/-- `M5.1` structural desugaring of non-meta `V2Expr` into canonical `V1` `SExpr`
    (upgraded in `M5.2`–`M5.4` by full bidirectional metavariable/match/tactic elaboration). -/
def lowerV2Expr (mod : ModName) (decl : Name) (sp : Span) : V2Expr → Except V2ElabErr SExpr
  | .leaf k => .ok (lowerLeaf k)
  | .unOp op a => do return lowerUnOp op (← lowerV2Expr mod decl sp a)
  | .binOp op a b => do return lowerBinOp op (← lowerV2Expr mod decl sp a) (← lowerV2Expr mod decl sp b)
  | .var x => .ok (.var x)
  | .qvar m x => .ok (.qvar m x)
  | .noImpVar x => .ok (.var x)
  | .noImpQVar m x => .ok (.qvar m x)
  | .pi _ x A B => do return .pi x (← lowerV2Expr mod decl sp A) (← lowerV2Expr mod decl sp B)
  | .sigma x A B => do return .sigma x (← lowerV2Expr mod decl sp A) (← lowerV2Expr mod decl sp B)
  | .pathP i A a0 a1 => do
      return .pathP i (← lowerV2Expr mod decl sp A) (← lowerV2Expr mod decl sp a0) (← lowerV2Expr mod decl sp a1)
  | .cPi x a b => do return .cPi x (← lowerV2Expr mod decl sp a) (← lowerV2Expr mod decl sp b)
  | .cSigma x a b => do return .cSigma x (← lowerV2Expr mod decl sp a) (← lowerV2Expr mod decl sp b)
  | .cPathP i a a0 a1 => do
      return .cPathP i (← lowerV2Expr mod decl sp a) (← lowerV2Expr mod decl sp a0) (← lowerV2Expr mod decl sp a1)
  | .arrow A B => do return .pi ['_'] (← lowerV2Expr mod decl sp A) (← lowerV2Expr mod decl sp B)
  | .prod A B => do return .sigma ['_'] (← lowerV2Expr mod decl sp A) (← lowerV2Expr mod decl sp B)
  | .path A a0 a1 => do
      return .pathP ['_'] (← lowerV2Expr mod decl sp A) (← lowerV2Expr mod decl sp a0) (← lowerV2Expr mod decl sp a1)
  | .lam x (some A) body => do return .lam x (← lowerV2Expr mod decl sp A) (← lowerV2Expr mod decl sp body)
  | .app f u => do return .app (← lowerV2Expr mod decl sp f) (← lowerV2Expr mod decl sp u)
  | .plam i b => do return .plam i (← lowerV2Expr mod decl sp b)
  | .split φ t ψ u => do return .split φ (← lowerV2Expr mod decl sp t) ψ (← lowerV2Expr mod decl sp u)
  | .glue φ T e B => do
      return .glue φ (← lowerV2Expr mod decl sp T) (← lowerV2Expr mod decl sp e) (← lowerV2Expr mod decl sp B)
  | .cGlue φ t e b => do
      return .cGlue φ (← lowerV2Expr mod decl sp t) (← lowerV2Expr mod decl sp e) (← lowerV2Expr mod decl sp b)
  | .glueTm φ T e t B a => do
      return .glueTm φ (← lowerV2Expr mod decl sp T) (← lowerV2Expr mod decl sp e)
        (← lowerV2Expr mod decl sp t) (← lowerV2Expr mod decl sp B) (← lowerV2Expr mod decl sp a)
  | .unglue φ e B g => do
      return .unglue φ (← lowerV2Expr mod decl sp e) (← lowerV2Expr mod decl sp B) (← lowerV2Expr mod decl sp g)
  | .com i A r r' φ j t b => do
      return .com i (← lowerV2Expr mod decl sp A) r r' φ j (← lowerV2Expr mod decl sp t) (← lowerV2Expr mod decl sp b)
  | .fhcom A r r' φ j t b => do
      return .fhcom (← lowerV2Expr mod decl sp A) r r' φ j (← lowerV2Expr mod decl sp t) (← lowerV2Expr mod decl sp b)
  | .coe i A r r' b => do
      return .coe i (← lowerV2Expr mod decl sp A) r r' (← lowerV2Expr mod decl sp b)
  | .hcom A r r' φ j t b => do
      return .hcom (← lowerV2Expr mod decl sp A) r r' φ j (← lowerV2Expr mod decl sp t) (← lowerV2Expr mod decl sp b)
  | .emptyRec (some (x, C)) t => do
      return .emptyRec x (← lowerV2Expr mod decl sp C) (← lowerV2Expr mod decl sp t)
  | .boolRec (some (x, C)) t u0 u1 => do
      return .boolRec x (← lowerV2Expr mod decl sp C) (← lowerV2Expr mod decl sp t)
        (← lowerV2Expr mod decl sp u0) (← lowerV2Expr mod decl sp u1)
  | .natRec (some (x, C)) z k r s t => do
      return .natRec x (← lowerV2Expr mod decl sp C) (← lowerV2Expr mod decl sp z) k r
        (← lowerV2Expr mod decl sp s) (← lowerV2Expr mod decl sp t)
  | .sumRec (some (x, C)) a u b v t => do
      return .sumRec x (← lowerV2Expr mod decl sp C) a (← lowerV2Expr mod decl sp u)
        b (← lowerV2Expr mod decl sp v) (← lowerV2Expr mod decl sp t)
  | .listRec (some (x, C)) z h t r c xs => do
      return .listRec x (← lowerV2Expr mod decl sp C) (← lowerV2Expr mod decl sp z) h t r
        (← lowerV2Expr mod decl sp c) (← lowerV2Expr mod decl sp xs)
  | .s1Rec (some (x, C)) b i l sc => do
      return .s1Rec x (← lowerV2Expr mod decl sp C) (← lowerV2Expr mod decl sp b) i
        (← lowerV2Expr mod decl sp l) (← lowerV2Expr mod decl sp sc)
  | .hole (some h) => .error (.unsolvedHole mod decl sp h)
  | _ => .error (.needsTypeDirectedElab mod decl sp)

def lowerV2Decl (mod : ModName) (d : V2Decl) : Except V2ElabErr SDecl := do
  let v1Params ← d.params.mapM fun p => do
    let ty ← lowerV2Expr mod d.name d.span p.ty
    .ok (p.name, ty)
  let retTy ← lowerV2Expr mod d.name d.span d.retTy
  let fullTy := v1Params.foldr (fun (x, A) acc => .pi x A acc) retTy
  let body? ←
    match d.body with
    | none => .ok none
    | some b =>
        if d.kind == .defDecl && b.isByTactics then
          .error (.tacticInTransparentDef mod d.name d.span)
        else do
          let b1 ← lowerV2Expr mod d.name d.span b
          .ok (some (v1Params.foldr (fun (x, A) acc => .lam x A acc) b1))
  .ok { span := d.span, kind := d.kind, name := d.name, ty := fullTy, body := body? }

def lowerV2Module (m : V2Module) : Except V2ElabErr SModule := do
  let ds ← m.decls.mapM (lowerV2Decl m.name)
  .ok { name := m.name, imports := m.imports, decls := ds }

def lowerV2Modules (ms : List V2Module) : Except V2ElabErr (List SModule) :=
  ms.mapM lowerV2Module

/-- Top-level pure character-stream `V2` certifying checker (`[propext, Quot.sound]`):
    loads acyclic `V2` module graph → runs untrusted `V2 → V1` elaboration → verifies
    every module through `checkV2ValidatedModules` (`checkV2ModsMatches` + verified `checkSModules`). -/
def checkV2CharModules (files : ModName → Option (List Char)) (root : ModName) (fuel : Nat) :
    Except V2FrontErr CheckV2Report := do
  let v2Mods ← (loadV2ModuleGraph (fuel + 64) files root).mapError V2FrontErr.parseOrGraph
  let v1Mods ← (lowerV2Modules v2Mods).mapError V2FrontErr.elabErr
  let (env, rep) ← (checkV2ValidatedModules fuel v2Mods v1Mods).mapError V2FrontErr.certErr
  .ok { v2Modules := v2Mods, metaEnv := env, v1Report := rep }

/-- **End-to-End Constructive `V2` File-Checking Soundness (strictly `[propext, Quot.sound]`):**
    Whenever `checkV2CharModules files root fuel = .ok report`:
    1. Every declaration type skeleton AND every term-bodied transparent `def` body skeleton
       in `report.v2Modules` matches `report.v1Report.modules` (`V2ModsMatch`), with zero `?h` holes.
    2. Exact 1-to-1 declaration coverage (`allSourceDecls`) and `ElaboratesDecl` into `report.v1Report.sig`.
    3. Core cubical signature validity `Feijoa.Rules.SigWf report.v1Report.sig`.
    4. Sound transitive assumption ledger `AssumptionsSound`. -/
theorem checkV2CharModules_sound {files : ModName → Option (List Char)} {root : ModName}
    {fuel : Nat} {report : CheckV2Report}
    (h : checkV2CharModules files root fuel = .ok report) :
    V2ModsMatch [] report.v2Modules report.v1Report.modules report.metaEnv ∧
    (report.v1Report.decls.map (fun cd => (cd.mod, cd.source)) = allSourceDecls report.v1Report.modules ∧
     report.v1Report.sig.len = report.v1Report.decls.length) ∧
    (∀ cd ∈ report.v1Report.decls,
      report.v1Report.sig.lookup cd.declId = some cd.core ∧
      ElaboratesDecl cd.symsBefore cd.mod cd.impMods cd.source cd.core ∧
      (∃ m ∈ report.v1Report.modules, m.name = cd.mod ∧ cd.impMods = m.imports.map Prod.snd)) ∧
    SigWf report.v1Report.sig ∧
    (AssumptionsSound report.v1Report.sig report.v1Report.ledger ∧
     ∀ cd ∈ report.v1Report.decls, cd.assumptions = lookupAssumptions report.v1Report.ledger cd.declId) := by
  unfold checkV2CharModules at h
  obtain ⟨v2Mods, _, h1⟩ := except_bind_ok h
  obtain ⟨v1Mods, _, h2⟩ := except_bind_ok h1
  obtain ⟨res, hCert, h3⟩ := except_bind_ok h2
  rcases res with ⟨env, rep⟩
  simp only [Except.ok.injEq] at h3
  subst h3
  cases hC : checkV2ValidatedModules fuel v2Mods v1Mods with
  | error _ => rw [hC] at hCert; cases hCert
  | ok p =>
      rw [hC] at hCert; simp only [Except.mapError, Except.ok.injEq] at hCert; subst hCert
      obtain ⟨hMatch, hModsEq, hCov, hElab, hSig, hAssump⟩ := checkV2ValidatedModules_sound hC
      rw [← hModsEq] at hMatch hCov hElab
      exact ⟨hMatch, hCov, hElab, hSig, hAssump⟩

end Feijoa.Frontend.V2
