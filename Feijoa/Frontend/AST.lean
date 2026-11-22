import Feijoa.Frontend.Lexer

/-!
# Surface `V1` AST (`Feijoa.Frontend.AST`)

Concrete surface abstract syntax tree for Fragment `F1` (`V1` annotated `.fj`
files matching `docs/design/language.md`), parameterized over `Name := List Char`
so all syntax operations stay strictly within `[propext]`.
-/

namespace Feijoa.Frontend

/-- Surface dimension expression (`0`, `1`, or dimension binder name). -/
inductive SDim where
  | zero
  | one
  | var (name : Name)
  deriving DecidableEq, Repr

/-- Unified surface expression covering all `F1` type formers and term constructors. -/
inductive SExpr where
  | empty
  | unit
  | bool
  | nat
  | sum (A B : SExpr)
  | pi (x : Name) (A B : SExpr)
  | sigma (x : Name) (A B : SExpr)
  | pathP (i : Name) (A a0 a1 : SExpr)
  | var (name : Name)
  | qvar (mod : ModName) (name : Name)
  | emptyRec (x : Name) (C t : SExpr)
  | tt
  | true
  | false
  | boolRec (x : Name) (C t u0 u1 : SExpr)
  | zero
  | succ (t : SExpr)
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
  | ann (t A : SExpr)
  deriving DecidableEq, Repr

/-- Helper building `.var x` or `.qvar mod x` from a first segment and dot-separated tail. -/
def mkQualExprAux (revMod : List Name) (curr : Name) : List Name → SExpr
  | [] =>
      match revMod with
      | [] => .var curr
      | _ => .qvar revMod.reverse curr
  | next :: rest => mkQualExprAux (curr :: revMod) next rest

def mkQualExpr (first : Name) (rest : List Name) : SExpr :=
  mkQualExprAux [] first rest

/-- Surface declaration kinds (`def`, `opaque`, `theorem`, `axiom`). -/
inductive SDeclKind where
  | defDecl
  | opaqueDecl
  | theoremDecl
  | axiomDecl
  deriving DecidableEq, Repr

/-- Surface top-level declaration with source span. -/
structure SDecl where
  span : Span
  kind : SDeclKind
  name : Name
  ty : SExpr
  body : Option SExpr
  deriving DecidableEq, Repr

/-- Parsed surface module. -/
structure SModule where
  name : ModName
  imports : List (Span × ModName)
  decls : List SDecl
  deriving DecidableEq, Repr

end Feijoa.Frontend
