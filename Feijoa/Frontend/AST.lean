import Feijoa.Frontend.Lexer

/-!
# Core language AST (`Feijoa.Frontend.AST`)

Abstract syntax tree of the core language, with names instead of indices and nothing left to infer
(`docs/design/language.md`). The elaborator builds it from a surface module, and `Resolve/` turns it
into kernel terms. It is parameterized over `Name := List Char`
so all syntax operations stay strictly within `[propext]`.

The surface language (`Feijoa.Frontend.Surface.AST`) uses `SLvl`, `SDim`, `SCof` and `SDeclKind` too.
-/

namespace Feijoa.Frontend

/-- Core universe level expression (`0`, `1`, `u`, `succ l`, `max l1 l2`). -/
inductive SLvl where
  | nat (n : Nat)
  | var (name : Name)
  | succ (l : SLvl)
  | lmax (a b : SLvl)
  deriving DecidableEq, Repr

instance (n : Nat) : OfNat SLvl n where
  ofNat := .nat n

/-- Core dimension expression (`0`, `1`, or dimension binder name). -/
inductive SDim where
  | zero
  | one
  | var (name : Name)
  deriving DecidableEq, Repr

/-- Core Cartesian cofibration formula (`r = s`, `φ \/ ψ`, `φ /\ ψ`, `forall i. φ`). -/
inductive SCof where
  | eq (r s : SDim)
  | or (a b : SCof)
  | and (a b : SCof)
  | all (i : Name) (a : SCof)
  deriving DecidableEq, Repr

/-- Unified core expression, with names, covering all `F1`/`F2` type formers and term constructors. -/
inductive CoreExpr where
  | empty
  | unit
  | bool
  | nat
  | sum (A B : CoreExpr)
  | pi (x : Name) (A B : CoreExpr)
  | sigma (x : Name) (A B : CoreExpr)
  | pathP (i : Name) (A a0 a1 : CoreExpr)
  | var (name : Name) (lvls : List SLvl := [])
  | qvar (mod : ModName) (name : Name) (lvls : List SLvl := [])
  | emptyRec (x : Name) (C t : CoreExpr)
  | tt
  | true
  | false
  | boolRec (x : Name) (C t u0 u1 : CoreExpr)
  | zero
  | succ (t : CoreExpr)
  /-- Decimal numeral (`M10.0n`). -/
  | natLit (k : Nat)
  | natRec (x : Name) (C z : CoreExpr) (k r : Name) (s t : CoreExpr)
  | inl (t : CoreExpr)
  | inr (t : CoreExpr)
  | sumRec (x : Name) (C : CoreExpr) (a : Name) (u : CoreExpr) (b : Name) (v : CoreExpr) (t : CoreExpr)
  | lam (x : Name) (A t : CoreExpr)
  | app (f u : CoreExpr)
  | pair (t u : CoreExpr)
  | fst (p : CoreExpr)
  | snd (p : CoreExpr)
  | plam (i : Name) (t : CoreExpr)
  | papp (p : CoreExpr) (r : SDim)
  | abort
  | split (φ : SCof) (t : CoreExpr) (ψ : SCof) (u : CoreExpr)
  | com (i : Name) (A : CoreExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : CoreExpr)
  | fhcom (A : CoreExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : CoreExpr)
  | coe (i : Name) (A : CoreExpr) (r r' : SDim) (b : CoreExpr)
  | hcom (A : CoreExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : CoreExpr)
  | ann (t A : CoreExpr)
  | u (l : SLvl)
  | el (a : CoreExpr)
  | glue (φ : SCof) (T e B : CoreExpr)
  | cEmpty (l : SLvl)
  | cUnit (l : SLvl)
  | cBool (l : SLvl)
  | cNat (l : SLvl)
  | cU (l j : SLvl)
  | cSum (a b : CoreExpr)
  | cPi (x : Name) (a b : CoreExpr)
  | cSigma (x : Name) (a b : CoreExpr)
  | cPathP (i : Name) (a a0 a1 : CoreExpr)
  | cGlue (φ : SCof) (t e b : CoreExpr)
  | lift (a : CoreExpr)
  | glueTm (φ : SCof) (T e t B a : CoreExpr)
  | unglue (φ : SCof) (e B g : CoreExpr)
  | list (A : CoreExpr)
  | cList (a : CoreExpr)
  | nil
  | cons (h t : CoreExpr)
  | listRec (x : Name) (C z : CoreExpr) (h t r : Name) (c xs : CoreExpr)
  | s1
  | cS1 (l : SLvl)
  | base
  | loop (r : SDim)
  | s1Rec (x : Name) (C b : CoreExpr) (i : Name) (l scrut : CoreExpr)
  | susp (A : CoreExpr)
  | cSusp (a : CoreExpr)
  | north
  | south
  | merid (a : CoreExpr) (r : SDim)
  | suspRec (x : Name) (C nTerm sTerm : CoreExpr) (a i : Name) (m scrut : CoreExpr)
  | coeSusp (i : Name) (A : CoreExpr) (r r' : SDim) (b : CoreExpr)
  | trunc (A : CoreExpr)
  | cTrunc (a : CoreExpr)
  | inTrunc (a : CoreExpr)
  | squash (x y : CoreExpr) (r : SDim)
  | truncRec (x : Name) (C : CoreExpr) (a : Name) (f sq scrut : CoreExpr)
  | coeTrunc (i : Name) (A : CoreExpr) (r r' : SDim) (b : CoreExpr)
  | id (A a0 a1 : CoreExpr)
  | cId (a a0 a1 : CoreExpr)
  | idIn (φ : SCof) (p : CoreExpr)
  | idRec (y p : Name) (C A a0 d e : CoreExpr)
  | coeId (i : Name) (A a0 a1 : CoreExpr) (r r' : SDim) (b : CoreExpr)
  | quot (A : CoreExpr) (x y : Name) (R : CoreExpr)
  | cQuot (a : CoreExpr) (x y : Name) (r : CoreExpr)
  | quotIn (a : CoreExpr)
  | quotEq (a0 a1 rel : CoreExpr) (r : SDim)
  | quotTrunc (x y p q : CoreExpr) (r s : SDim)
  | quotRec (x : Name) (C : CoreExpr) (a : Name) (f eq tr scrut : CoreExpr)
  | coeQuot (i : Name) (A : CoreExpr) (x y : Name) (R : CoreExpr) (r r' : SDim) (b : CoreExpr)
  | pushout (A B C f g : CoreExpr)
  | cPushout (a b c f g : CoreExpr)
  | inlP (a : CoreExpr)
  | inrP (b : CoreExpr)
  | glueP (f g c : CoreExpr) (r : SDim)
  | pushoutRec (x : Name) (M : CoreExpr) (a : Name) (fl : CoreExpr) (b : Name) (fr : CoreExpr)
      (c i : Name) (fg scrut : CoreExpr)
  | coePushout (i : Name) (A B C f g : CoreExpr) (r r' : SDim) (b : CoreExpr)
  deriving DecidableEq, Repr

/-- Helper building `.var x lvls` or `.qvar mod x lvls` from a first segment and dot-separated tail. -/
def mkQualExprAux (revMod : List Name) (curr : Name) (lvls : List SLvl) : List Name → CoreExpr
  | [] =>
      match revMod with
      | [] => .var curr lvls
      | _ => .qvar revMod.reverse curr lvls
  | next :: rest => mkQualExprAux (curr :: revMod) next lvls rest

def mkQualExpr (first : Name) (rest : List Name) (lvls : List SLvl := []) : CoreExpr :=
  mkQualExprAux [] first lvls rest

/-- Core declaration kinds (`def`, `opaque`, `theorem`, `axiom`). -/
inductive SDeclKind where
  | defDecl
  | opaqueDecl
  | theoremDecl
  | axiomDecl
  deriving DecidableEq, Repr

/-- Core top-level declaration, with names, a source span and optional universe level parameters. -/
structure CoreDecl where
  span : Span
  kind : SDeclKind
  name : Name
  levelParams : List Name := []
  ty : CoreExpr
  body : Option CoreExpr
  deriving DecidableEq, Repr

/-- Core module, with names. -/
structure CoreModule where
  name : ModName
  imports : List (Span × ModName)
  decls : List CoreDecl
  deriving DecidableEq, Repr

end Feijoa.Frontend
