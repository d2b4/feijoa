import Feijoa.Frontend.Lexer

/-!
# Core language AST (`Feijoa.Frontend.AST`)

Abstract syntax tree of the core language, with names instead of indices and nothing left to infer
(`docs/design/language.md`). The elaborator builds it from a surface module, and `Resolve/` turns it
into kernel terms. It is parameterized over `Name := List Char`
so all syntax operations stay strictly within `[propext]`.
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
inductive SExpr where
  | empty
  | unit
  | bool
  | nat
  | sum (A B : SExpr)
  | pi (x : Name) (A B : SExpr)
  | sigma (x : Name) (A B : SExpr)
  | pathP (i : Name) (A a0 a1 : SExpr)
  | var (name : Name) (lvls : List SLvl := [])
  | qvar (mod : ModName) (name : Name) (lvls : List SLvl := [])
  | emptyRec (x : Name) (C t : SExpr)
  | tt
  | true
  | false
  | boolRec (x : Name) (C t u0 u1 : SExpr)
  | zero
  | succ (t : SExpr)
  /-- Decimal numeral (`M10.0n`). -/
  | natLit (k : Nat)
  | natRec (x : Name) (C z : SExpr) (k r : Name) (s t : SExpr)
  | inl (t : SExpr)
  | inr (t : SExpr)
  | sumRec (x : Name) (C : SExpr) (a : Name) (u : SExpr) (b : Name) (v : SExpr) (t : SExpr)
  | lam (x : Name) (A t : SExpr)
  | app (f u : SExpr)
  | pair (t u : SExpr)
  | fst (p : SExpr)
  | snd (p : SExpr)
  | plam (i : Name) (t : SExpr)
  | papp (p : SExpr) (r : SDim)
  | abort
  | split (φ : SCof) (t : SExpr) (ψ : SCof) (u : SExpr)
  | com (i : Name) (A : SExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : SExpr)
  | fhcom (A : SExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : SExpr)
  | coe (i : Name) (A : SExpr) (r r' : SDim) (b : SExpr)
  | hcom (A : SExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : SExpr)
  | ann (t A : SExpr)
  | u (l : SLvl)
  | el (a : SExpr)
  | glue (φ : SCof) (T e B : SExpr)
  | cEmpty (l : SLvl)
  | cUnit (l : SLvl)
  | cBool (l : SLvl)
  | cNat (l : SLvl)
  | cU (l j : SLvl)
  | cSum (a b : SExpr)
  | cPi (x : Name) (a b : SExpr)
  | cSigma (x : Name) (a b : SExpr)
  | cPathP (i : Name) (a a0 a1 : SExpr)
  | cGlue (φ : SCof) (t e b : SExpr)
  | lift (a : SExpr)
  | glueTm (φ : SCof) (T e t B a : SExpr)
  | unglue (φ : SCof) (e B g : SExpr)
  | list (A : SExpr)
  | cList (a : SExpr)
  | nil
  | cons (h t : SExpr)
  | listRec (x : Name) (C z : SExpr) (h t r : Name) (c xs : SExpr)
  | s1
  | cS1 (l : SLvl)
  | base
  | loop (r : SDim)
  | s1Rec (x : Name) (C b : SExpr) (i : Name) (l scrut : SExpr)
  | susp (A : SExpr)
  | cSusp (a : SExpr)
  | north
  | south
  | merid (a : SExpr) (r : SDim)
  | suspRec (x : Name) (C nTerm sTerm : SExpr) (a i : Name) (m scrut : SExpr)
  | coeSusp (i : Name) (A : SExpr) (r r' : SDim) (b : SExpr)
  | trunc (A : SExpr)
  | cTrunc (a : SExpr)
  | inTrunc (a : SExpr)
  | squash (x y : SExpr) (r : SDim)
  | truncRec (x : Name) (C : SExpr) (a : Name) (f sq scrut : SExpr)
  | coeTrunc (i : Name) (A : SExpr) (r r' : SDim) (b : SExpr)
  | id (A a0 a1 : SExpr)
  | cId (a a0 a1 : SExpr)
  | idIn (φ : SCof) (p : SExpr)
  | idRec (y p : Name) (C A a0 d e : SExpr)
  | coeId (i : Name) (A a0 a1 : SExpr) (r r' : SDim) (b : SExpr)
  | quot (A : SExpr) (x y : Name) (R : SExpr)
  | cQuot (a : SExpr) (x y : Name) (r : SExpr)
  | quotIn (a : SExpr)
  | quotEq (a0 a1 rel : SExpr) (r : SDim)
  | quotTrunc (x y p q : SExpr) (r s : SDim)
  | quotRec (x : Name) (C : SExpr) (a : Name) (f eq tr scrut : SExpr)
  | coeQuot (i : Name) (A : SExpr) (x y : Name) (R : SExpr) (r r' : SDim) (b : SExpr)
  | pushout (A B C f g : SExpr)
  | cPushout (a b c f g : SExpr)
  | inlP (a : SExpr)
  | inrP (b : SExpr)
  | glueP (f g c : SExpr) (r : SDim)
  | pushoutRec (x : Name) (M : SExpr) (a : Name) (fl : SExpr) (b : Name) (fr : SExpr)
      (c i : Name) (fg scrut : SExpr)
  | coePushout (i : Name) (A B C f g : SExpr) (r r' : SDim) (b : SExpr)
  deriving DecidableEq, Repr

/-- Helper building `.var x lvls` or `.qvar mod x lvls` from a first segment and dot-separated tail. -/
def mkQualExprAux (revMod : List Name) (curr : Name) (lvls : List SLvl) : List Name → SExpr
  | [] =>
      match revMod with
      | [] => .var curr lvls
      | _ => .qvar revMod.reverse curr lvls
  | next :: rest => mkQualExprAux (curr :: revMod) next lvls rest

def mkQualExpr (first : Name) (rest : List Name) (lvls : List SLvl := []) : SExpr :=
  mkQualExprAux [] first lvls rest

/-- Core declaration kinds (`def`, `opaque`, `theorem`, `axiom`). -/
inductive SDeclKind where
  | defDecl
  | opaqueDecl
  | theoremDecl
  | axiomDecl
  deriving DecidableEq, Repr

/-- Core top-level declaration, with names, a source span and optional universe level parameters. -/
structure SDecl where
  span : Span
  kind : SDeclKind
  name : Name
  levelParams : List Name := []
  ty : SExpr
  body : Option SExpr
  deriving DecidableEq, Repr

/-- Core module, with names. -/
structure SModule where
  name : ModName
  imports : List (Span × ModName)
  decls : List SDecl
  deriving DecidableEq, Repr

end Feijoa.Frontend
