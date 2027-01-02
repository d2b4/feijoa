import Feijoa.Frontend.Surface.Validate.Levels
import Feijoa.Frontend.Surface.Validate.Size
import Feijoa.Frontend.Surface.ElabIR.Ops

/-!
# Comparing the author's text with core that has numbered variables (`Feijoa.Frontend.Surface.Numbered`)

The rules of ADR-31. `Validate/Decls.lean` uses them for whole declarations and modules.

The kernel checks core. This file says when core is what the author wrote: `Matches` for expressions and
`Body` for the body of a declaration. Core is the elaborator's `ETm`, in which a bound variable is the
number of binders between it and its own (a de Bruijn index).

- **The rules are the tables** `same`, `branches`, `args`, `callModes`, `call`, `selfCall`, `projs`,
  `other`, `inner`, `ways`, `recursion` and `bodyWays`. `ways G c e t` lists the ways in which the core term `t` can say the text
  `e`. A way is a list of smaller comparisons that must all hold.
- **`Matches` has one rule:** some way holds. `check` (`Validate/Check.lean`) tries the ways, so the two
  share the tables, and `check_iff` proves that they agree. A mistake in a table is a mistake in both. Read the tables.
- **Names** are looked up in `Ctx.scope`, a list of what the author's names stand for. A core binder that
  the author did not write only moves the numbers (`Ctx.skip`), so it cannot capture a name.
-/

namespace Feijoa.Frontend.Surface.Numbered
open Feijoa.Frontend Feijoa.Frontend.Surface

/-- What a name in the author's text stands for. -/
inductive Entry where
  /-- A binder of core. `lvl` counts the term binders outside it. -/
  | var (x : Name) (lvl : Nat)
  /-- The same for a dimension. -/
  | dim (i : Name) (lvl : Nat)
  /-- A `let` that core replaced by its value. `e` is read in the scope after this entry. -/
  | val (x : Name) (e : SurfaceExpr)
  /-- The name of what a `match` is on, inside a branch: there it is `t`, such as `succ k`. `vars` is the
      number of term binders around `t`. -/
  | con (x : Name) (t : ETm) (vars : Nat)
  /-- Inside a recursive `match`: the declaration applied to exactly the variables `exp` (or, written
      `@f`, `all`) is the induction hypothesis `ih`. -/
  | self (exp : Option (List Nat)) (all : List Nat) (ih : Nat)
  /-- Follows the `var` of a `let` that core keeps. `n` is the size of its value in the text (`letMark`). -/
  | kept (n : Nat)

/-- Where a comparison stands: the names in scope, and how many term and dimension binders core has here. -/
structure Ctx where
  scope : List Entry := []
  vars : Nat := 0
  dims : Nat := 0

/-- The declaration being checked, and what it can see. -/
structure Globals where
  self : Name
  lvls : List Name
  mod : ModName
  specs : List SurfaceImportSpec
  env : SurfaceMetaEnv

/-- One smaller comparison: text and core, in a scope. -/
abbrev Goal := Ctx × SurfaceExpr × ETm

namespace Ctx
def bind (c : Ctx) (x : Name) : Ctx := { c with scope := .var x c.vars :: c.scope, vars := c.vars + 1 }
def bindDim (c : Ctx) (i : Name) : Ctx := { c with scope := .dim i c.dims :: c.scope, dims := c.dims + 1 }
/-- The binder of a `let` that core keeps, with a value of size `n`. -/
def bindLet (c : Ctx) (x : Name) (n : Nat) : Ctx :=
  { c with scope := .var x c.vars :: .kept n :: c.scope, vars := c.vars + 1 }
/-- A core binder that the author did not write. -/
def skip (c : Ctx) : Ctx := { c with vars := c.vars + 1 }
def skipDim (c : Ctx) : Ctx := { c with dims := c.dims + 1 }
def add (c : Ctx) (e : Entry) : Ctx := { c with scope := e :: c.scope }
def back (c : Ctx) (s : List Entry) : Ctx := { c with scope := s }
end Ctx

/-! ## Names -/

/-- The innermost entry for a term name, and the scope after it. `_` names nothing. -/
def find (x : Name) : List Entry → Option (Entry × List Entry)
  | [] => none
  | e :: s =>
      let hit := match e with | .var y _ | .val y _ | .con y _ _ => nameEq x y && !nameEq x wildcardName | _ => false
      if hit then some (e, s) else find x s

/-- The innermost dimension binder of that name. -/
def findDim (i : Name) : List Entry → Option Nat
  | [] => none
  | .dim j l :: s => if nameEq i j && !nameEq i wildcardName then some l else findDim i s
  | _ :: s => findDim i s

/-- The recursion that the nearest enclosing `match` allows. -/
def findSelf : List Entry → Option (Option (List Nat) × List Nat × Nat)
  | [] => none
  | .self e a ih :: _ => some (e, a, ih)
  | _ :: s => findSelf s

/-- The binder that a plain name stands for. -/
def levelOf (c : Ctx) : SurfaceExpr → Option Nat
  | .var x none | .noImpVar x none => match find x c.scope with | some (.var _ l, _) => some l | _ => none
  | _ => none

/-- The name `x` stands for the variable `n` of core. -/
def varOk (c : Ctx) (x : Name) (n : Nat) : Bool :=
  match find x c.scope with | some (.var _ l, _) => n < c.vars && l == c.vars - 1 - n | _ => false

/-- The head of an application in core, and its arguments. -/
def spine : ETm → List ETm → ETm × List ETm
  | .binOp .app f u, acc => spine f (u :: acc)
  | t, acc => (t, acc)

/-- The two levels are equal for every value of their parameters (`lvlOk_elabLvl`). -/
def lvlOk (l : SLvl) (l' : ELvl) : Bool := sLvlEqv l l'.toText
/-- The levels that an author writes after a name, if any, are those of core, and core has `arity` of them. -/
def lvlsOk (arity : Nat) (ls? : Option (List SLvl)) (ls' : List ELvl) : Bool :=
  let ls' := ls'.map (·.toText)
  sLvlListLenEq ls' arity && match ls? with | some ls => sLvlListEqv ls ls' | none => true

def visible (G : Globals) (g : Name) : LookupOutcome SurfaceMetaEntry :=
  resolveVisibleUnqual (·.mod) (·.name) G.env G.mod G.specs g

/-- The declaration that a name in the text stands for, if no binder in scope has that name. The
    declaration itself is not one: it is reached only through `Entry.self`. -/
def global (G : Globals) (c : Ctx) : SurfaceExpr → Option (SurfaceMetaEntry × Option (List SLvl) × List BinderMode)
  | .var g ls? | .noImpVar g ls? =>
      if (find g c.scope).isSome || nameEq g G.self then none else
      (visible G g).hit?.map fun e => (e, ls?, e.modes)
  | .qvar m g ls? | .noImpQVar m g ls? =>
      (findEntryModName (·.mod) (·.name) m g G.env).map fun e => (e, ls?, e.modes)
  | _ => none

def noImp : SurfaceExpr → Bool | .noImpVar .. | .noImpQVar .. => true | _ => false

/-- The core reference `m? g` is to the declaration `e`. Without a module it means what `g` means here. -/
def refersTo (G : Globals) (m? : Option ModName) (g : Name) (e : SurfaceMetaEntry) : Bool :=
  nameEq g e.name && match m? with
    | some m => modNameEq m e.mod
    | none => (visible G g).hit?.any (modNameEq ·.mod e.mod)

/-! ## Dimensions, faces and constants -/

def dimOk (c : Ctx) : SDim → EDim → Bool
  | .zero, .zero | .one, .one => true
  | .var i, .var n => findDim i c.scope == some (c.dims - 1 - n) && n < c.dims
  | _, _ => false

def cofOk (c : Ctx) : SCof → ECof → Bool
  | .eq r s, .eq r' s' => dimOk c r r' && dimOk c s s'
  | .or a b, .or a' b' | .and a b, .and a' b' => cofOk c a a' && cofOk c b b'
  | .all i a, .all a' => cofOk (c.bindDim i) a a'
  | _, _ => false

def leafOk (c : Ctx) : SurfaceLeaf → ETm → Bool
  | .loop r, .loop r' => dimOk c r r'
  | k, .leaf k' => match k, k' with
    | .empty, .empty | .unit, .unit | .bool, .bool | .nat, .nat | .s1, .s1 | .tt, .tt | .true, .true
    | .false, .false | .zero, .zero | .nil, .nil | .base, .base | .abort, .abort | .empty, .cEmpty _ | .unit, .cUnit _ | .bool, .cBool _ | .nat, .cNat _ | .s1, .cS1 _ => true
    | .u l, .u l' | .u l, .cU _ l' | .cEmpty l, .cEmpty l' | .cUnit l, .cUnit l' | .cBool l, .cBool l'
    | .cNat l, .cNat l' | .cS1 l, .cS1 l' => lvlOk l l'
    | .cU l j, .cU l' j' => lvlOk l l' && lvlOk j j'
    | .natLit a, .natLit b => a == b
    | _, _ => false
  | _, _ => false

def unOk : SurfaceUnOp → EUnOp → Bool
  | .el, .el | .lift, .lift | .list, .list | .list, .cList | .cList, .cList | .trunc, .trunc | .trunc, .cTrunc | .cTrunc, .cTrunc | .inTrunc, .inTrunc
  | .quotIn, .quotIn | .inlP, .inlP | .inrP, .inrP | .succ, .succ | .inl, .inl | .inr, .inr | .fst, .fst
  | .snd, .snd => true
  | _, _ => false

def binOk : SurfaceBinOp → EBinOp → Bool
  | .sum, .sum | .sum, .cSum | .cSum, .cSum | .cons, .cons | .pair, .pair | .ann, .ann => true
  | _, _ => false

/-- The line `A` does not use its dimension. -/
def dimUnused (A : ETm) : Bool := ((A.dsubst1 0 .zero).dshift 0).beq A

/-- The sizes of the values of all `let`s in scope, whether core keeps them or not. -/
def letsAround : List Entry → Nat
  | [] => 0
  | .val _ e :: s => e.size + letsAround s
  | .kept n :: s => n + letsAround s
  | _ :: s => letsAround s

/-- The mark that says which `let` of the text this is: its size, with those of the values of the `let`s around it.
    It gets smaller with each `let` that is replaced, so at one place of core no two that can stand there share it. -/
def letMark (c : Ctx) (x : Name) (T? : Option SurfaceExpr) (e b : SurfaceExpr) : Name :=
  letName ((SurfaceExpr.letIn x T? e b).size + letsAround c.scope)

/-- Core keeps the `let` with the mark `l` here, as a function applied to its value, perhaps under what only core has.
    The elaborator wrote the mark in the name of the unused binder (`letName`, issues #673 and #685). -/
def keeps (l : Name) : ETm → Bool
  | .unOp .el t | .unOp .lift t | .binOp .ann t _ => keeps l t
  | .binOp .app (.binOp .ann (.lam ..) (.pi _ m _ _)) _ => nameEq m l
  | _ => false

/-! ## The same form on both sides -/

def given (b : Bool) (gs : List Goal) : Option (List Goal) := if b then some gs else none

/-- A part that the author may leave out. -/
def opt (c : Ctx) (A? : Option SurfaceExpr) (A' : ETm) : List Goal := A?.toList.map (c, ·, A')
/-- A motive that the author may leave out. -/
def mot (c : Ctx) (m? : Option (Name × SurfaceExpr)) (C' : ETm) : List Goal :=
  m?.toList.map fun m => (c.bind m.1, m.2, C')

/-- `match`: the branches against the parts of the recursor. The author does not name the induction
    hypothesis, so it is skipped. -/
def branches (c : Ctx) (n : SurfaceExpr) (m? : Option (Name × SurfaceExpr)) :
    List (SurfacePat × SurfaceExpr) → ETm → Option (List Goal)
  | [], .emptyRec _ C n' => some (mot c m? C ++ [(c, n, n')])
  | [(.pTrue, t), (.pFalse, f)], .boolRec _ C n' t' f' => some (mot c m? C ++ [(c, n, n'), (c, t, t'), (c, f, f')])
  | [(.pZero, z), (.pSucc k, s)], .natRec _ C z' _ _ s' n' =>
      some (mot c m? C ++ [(c, n, n'), (c, z, z'), ((c.bind k).skip, s, s')])
  | [(.pInl a, u), (.pInr b, v)], .sumRec _ C _ u' _ v' n' =>
      some (mot c m? C ++ [(c, n, n'), (c.bind a, u, u'), (c.bind b, v, v')])
  | [(.pNil, z), (.pCons h t, s)], .listRec _ C z' _ _ _ s' n' =>
      some (mot c m? C ++ [(c, n, n'), (c, z, z'), (((c.bind h).bind t).skip, s, s')])
  | [(.pBase, b), (.pLoop i, l)], .s1Rec _ C b' _ l' n' =>
      some (mot c m? C ++ [(c, n, n'), (c, b, b'), (c.bindDim i, l, l')])
  | [(.pInTrunc a, f), (.pSquash, q)], .truncRec _ C _ f' q' n' =>
      some (mot c m? C ++ [(c, n, n'), (c.bind a, f, f'), (c, q, q')])
  | _, _ => none

/-- The text and the core have the same form at the top: what is left to compare. -/
def same (c : Ctx) : SurfaceExpr → ETm → Option (List Goal)
  | .hole none => fun _ => some []
  | .leaf k => fun t => given (leafOk c k t) []
  | .unOp (.papp r) a => fun | .papp a' r' => given (dimOk c r r') [(c, a, a')] | _ => none
  | .unOp (.idIn φ) a => fun | .idIn φ' a' => given (cofOk c φ φ') [(c, a, a')] | _ => none
  | .unOp o a => fun | .unOp o' a' => given (unOk o o') [(c, a, a')] | _ => none
  | .binOp (.squash r) a b => fun | .squash a' b' r' => given (dimOk c r r') [(c, a, a'), (c, b, b')] | _ => none
  | .binOp o a b => fun | .binOp o' a' b' => given (binOk o o') [(c, a, a'), (c, b, b')] | _ => none
  | .var x none | .noImpVar x none => fun | .lvar n => given (varOk c x n) [] | _ => none
  -- Types
  | .pi _ x A B => fun | .pi _ _ A' B' | .cPi _ A' B' => some [(c, A, A'), (c.bind x, B, B')] | _ => none
  | .cPi x A B => fun | .cPi _ A' B' => some [(c, A, A'), (c.bind x, B, B')] | _ => none
  | .sigma x A B => fun | .sigma _ A' B' | .cSigma _ A' B' => some [(c, A, A'), (c.bind x, B, B')] | _ => none
  | .cSigma x A B => fun | .cSigma _ A' B' => some [(c, A, A'), (c.bind x, B, B')] | _ => none
  | .arrow A B => fun
    | .pi _ _ A' B' | .cPi _ A' B' => given (B'.countVar 0 == 0) [(c, A, A'), (c.skip, B, B')] | _ => none
  | .prod A B => fun
    | .sigma _ A' B' | .cSigma _ A' B' => given (B'.countVar 0 == 0) [(c, A, A'), (c.skip, B, B')] | _ => none
  | .pathP i A a b => fun
    | .pathP _ A' a' b' | .cPathP _ A' a' b' => some [(c.bindDim i, A, A'), (c, a, a'), (c, b, b')] | _ => none
  | .cPathP i A a b => fun | .cPathP _ A' a' b' => some [(c.bindDim i, A, A'), (c, a, a'), (c, b, b')] | _ => none
  | .path A a b => fun
    | .pathP _ A' a' b' | .cPathP _ A' a' b' => given (dimUnused A') [(c.skipDim, A, A'), (c, a, a'), (c, b, b')]
    | _ => none
  | .eqPath a b => fun
    | .pathP _ A' a' b' | .cPathP _ A' a' b' => given (dimUnused A') [(c, a, a'), (c, b, b')] | _ => none
  | .id A a b => fun | .id A' a' b' | .cId A' a' b' => some [(c, A, A'), (c, a, a'), (c, b, b')] | _ => none
  | .cId A a b => fun | .cId A' a' b' => some [(c, A, A'), (c, a, a'), (c, b, b')] | _ => none
  | .quot A x y R => fun
    | .quot A' _ _ R' | .cQuot A' _ _ R' => some [(c, A, A'), ((c.bind x).bind y, R, R')] | _ => none
  | .cQuot A x y R => fun | .cQuot A' _ _ R' => some [(c, A, A'), ((c.bind x).bind y, R, R')] | _ => none
  | .pushout A B C f g => fun
    | .pushout A' B' C' f' g' | .cPushout A' B' C' f' g' =>
        some [(c, A, A'), (c, B, B'), (c, C, C'), (c, f, f'), (c, g, g')]
    | _ => none
  | .cPushout A B C f g => fun
    | .cPushout A' B' C' f' g' => some [(c, A, A'), (c, B, B'), (c, C, C'), (c, f, f'), (c, g, g')] | _ => none
  | .glue φ T e B => fun
    | .glue φ' T' e' B' => given (cofOk c φ φ') [(c, T, T'), (c, e, e'), (c, B, B')] | _ => none
  | .cGlue φ T e B => fun
    | .cGlue φ' T' e' B' => given (cofOk c φ φ') [(c, T, T'), (c, e, e'), (c, B, B')] | _ => none
  -- Terms
  | .lam x A? b => fun | .lam _ A' b' => some (opt c A? A' ++ [(c.bind x, b, b')]) | _ => none
  | .plam i b => fun | .plam _ b' => some [(c.bindDim i, b, b')] | _ => none
  | .letIn x T? e b => fun
    | t@(.binOp .app (.binOp .ann (.lam _ A' b') (.pi ..)) e') =>
        given (keeps (letMark c x T? e b) t)
          (opt c T? A' ++ [(c, e, e'), (c.bindLet x (letRhsExpr T? e).size, b, b')])
    | _ => none
  | .quotEq a b s r => fun
    | .quotEq a' b' s' r' => given (dimOk c r r') [(c, a, a'), (c, b, b'), (c, s, s')] | _ => none
  | .quotTrunc a b p q r s => fun
    | .quotTrunc a' b' p' q' r' s' =>
        given (dimOk c r r' && dimOk c s s') [(c, a, a'), (c, b, b'), (c, p, p'), (c, q, q')]
    | _ => none
  | .glueP f? g? a r => fun
    | .glueP f' g' a' r' => given (dimOk c r r') (opt c f? f' ++ opt c g? g' ++ [(c, a, a')]) | _ => none
  | .glueTm φ T e t B a => fun
    | .glueTm φ' T' e' t' B' a' =>
        given (cofOk c φ φ') [(c, T, T'), (c, e, e'), (c, t, t'), (c, B, B'), (c, a, a')]
    | _ => none
  | .unglue φ e B g => fun
    | .unglue φ' e' B' g' => given (cofOk c φ φ') [(c, e, e'), (c, B, B'), (c, g, g')] | _ => none
  | .split φ t ψ u => fun
    | .split φ' t' ψ' u' => given (cofOk c φ φ' && cofOk c ψ ψ') [(c, t, t'), (c, u, u')] | _ => none
  -- Moving along a line
  | .com i A r s φ j t b => fun
    | .com _ A' r' s' φ' _ t' b' =>
        given (dimOk c r r' && dimOk c s s' && cofOk c φ φ') [(c.bindDim i, A, A'), (c.bindDim j, t, t'), (c, b, b')]
    | _ => none
  | .hcom A r s φ j t b => fun
    | .hcom A' r' s' φ' _ t' b' =>
        given (dimOk c r r' && dimOk c s s' && cofOk c φ φ') [(c, A, A'), (c.bindDim j, t, t'), (c, b, b')]
    | _ => none
  | .fhcom A r s φ j t b => fun
    | .fhcom A' r' s' φ' _ t' b' =>
        given (dimOk c r r' && dimOk c s s' && cofOk c φ φ') [(c, A, A'), (c.bindDim j, t, t'), (c, b, b')]
    | _ => none
  | .coe i A r s b => fun
    | .coe _ A' r' s' b' => given (dimOk c r r' && dimOk c s s') [(c.bindDim i, A, A'), (c, b, b')] | _ => none
  | .coeTrunc i A r s b => fun
    | .coeTrunc _ A' r' s' b' => given (dimOk c r r' && dimOk c s s') [(c.bindDim i, A, A'), (c, b, b')] | _ => none
  | .coeId i A x y r s b => fun
    | .coeId _ A' x' y' r' s' b' => let d := c.bindDim i
        given (dimOk c r r' && dimOk c s s') [(d, A, A'), (d, x, x'), (d, y, y'), (c, b, b')]
    | _ => none
  | .coeQuot i A x y R r s b => fun
    | .coeQuot _ A' _ _ R' r' s' b' => let d := c.bindDim i
        given (dimOk c r r' && dimOk c s s') [(d, A, A'), ((d.bind x).bind y, R, R'), (c, b, b')]
    | _ => none
  | .coePushout i A B C f g r s b => fun
    | .coePushout _ A' B' C' f' g' r' s' b' => let d := c.bindDim i
        given (dimOk c r r' && dimOk c s s')
          [(d, A, A'), (d, B, B'), (d, C, C'), (d, f, f'), (d, g, g'), (c, b, b')]
    | _ => none
  -- Recursors
  | .emptyRec m? n => fun | .emptyRec _ C n' => some (mot c m? C ++ [(c, n, n')]) | _ => none
  | .boolRec m? n t f => fun
    | .boolRec _ C n' t' f' => some (mot c m? C ++ [(c, n, n'), (c, t, t'), (c, f, f')]) | _ => none
  | .natRec m? z k r s n => fun
    | .natRec _ C z' _ _ s' n' => some (mot c m? C ++ [(c, z, z'), ((c.bind k).bind r, s, s'), (c, n, n')])
    | _ => none
  | .sumRec m? a u b v n => fun
    | .sumRec _ C _ u' _ v' n' => some (mot c m? C ++ [(c.bind a, u, u'), (c.bind b, v, v'), (c, n, n')])
    | _ => none
  | .listRec m? z h t r s n => fun
    | .listRec _ C z' _ _ _ s' n' =>
        some (mot c m? C ++ [(c, z, z'), (((c.bind h).bind t).bind r, s, s'), (c, n, n')])
    | _ => none
  | .s1Rec m? b i l n => fun
    | .s1Rec _ C b' _ l' n' => some (mot c m? C ++ [(c, b, b'), (c.bindDim i, l, l'), (c, n, n')]) | _ => none
  | .truncRec m? a f q n => fun
    | .truncRec _ C _ f' q' n' => some (mot c m? C ++ [(c.bind a, f, f'), (c, q, q'), (c, n, n')]) | _ => none
  | .idRec y p C A a d n => fun
    | .idRec _ _ C' A' a' d' n' =>
        some [((c.bind y).bind p, C, C'), (c, A, A'), (c, a, a'), (c, d, d'), (c, n, n')]
    | _ => none
  | .quotRec m? a f q s n => fun
    | .quotRec _ C _ f' q' s' n' =>
        some (mot c m? C ++ [(c.bind a, f, f'), (c, q, q'), (c, s, s'), (c, n, n')])
    | _ => none
  | .pushoutRec m? a u b v k i w n => fun
    | .pushoutRec _ C _ u' _ v' _ _ w' n' =>
        some (mot c m? C ++ [(c.bind a, u, u'), (c.bind b, v, v'), ((c.bind k).bindDim i, w, w'), (c, n, n')])
    | _ => none
  | .matchExpr n m? bs => branches c n m? bs
  | _ => fun _ => none

/-! ## Arguments that the author leaves out -/

/-- Whether the declaration's module is `m` or imports it. -/
def sees (G : Globals) (m : ModName) : Bool := modNameEq m G.mod || memMod m (G.specs.map (·.mod))

/-- Check that a projection declaration's leading `k + 1` binder modes are `k` `.implicit`
    structure parameters followed by one `.explicit` receiver (`self`), ignoring any trailing
    function-type parameters of the projected field itself. -/
def hasProjPrefixModes : Nat → List BinderMode → Bool
  | 0, .explicit :: _ => true
  | k + 1, .implicit :: rest => hasProjPrefixModes k rest
  | _, _ => false

/-- Expected total argument count (`paramCount + 1`: implicit structure params + explicit `self`)
    for a declared structure projection `(pMod, pName)`, checking its leading binder modes. -/
def projStepArity? (env : SurfaceMetaEnv) (pMod : ModName) (pName : Name) : Option Nat :=
  match findStructOfProj env pMod pName with
  | none => none
  | some (sMod, sName) =>
      match lookupStructMeta env sMod sName with
      | none => none
      | some sm =>
          if hasProjPrefixModes sm.paramCount (lookupQualMetaModes env pMod pName) then
            some (sm.paramCount + 1)
          else none

/-- The projection of a structure from a module in sight, applied to its parameters and a structure: its
    name, and the structure. -/
def projStep (G : Globals) (t : ETm) : Option (ModName × Name × ETm) :=
  match spine t [] with
  | (.leaf (.gvar m? p _), ts) =>
      let m := m?.getD G.mod
      if sees G m && projStepArity? G.env m p == some ts.length then ts.getLast?.map (m, p, ·) else none
  | _ => none

/-- Fuel for `instOk`: the longest chain of projections and instances that an instance argument may hold.
    The elaborator's search stops at `instSearchDepth`, below it. -/
def instFillFuel : Nat := 64

/-- `t` may fill an instance argument that the author left out: a variable that the author bound, a
    projection of such a term, or an instance declared in a module in sight and applied to such terms. The kernel checks its type. -/
def instOk (G : Globals) (c : Ctx) : Nat → ETm → Bool
  | 0, _ => false
  | _ + 1, .lvar n => n < c.vars && c.scope.any fun | .var _ l => l == c.vars - 1 - n | _ => false
  | fuel + 1, t =>
      match projStep G t, spine t [] with
      | some (_, _, s), _ => instOk G c fuel s
      | none, (.leaf (.gvar m? g _), ts) =>
          let m := m?.getD G.mod
          match findEntryModName (·.mod) (·.name) m g G.env with
          | some e => sees G m && e.isInstance && e.modes.length == ts.length && (e.modes.zip ts).all fun
              | (.implicit, _) => true | (.inst, a) => instOk G c fuel a | (.explicit, _) => false
          | none => false
      | _, _ => false

/-- The author's arguments against the arguments in core, for binders of the given modes. -/
def args (G : Globals) (c : Ctx) : List BinderMode → List SurfaceExpr → List ETm → Option (List Goal)
  | _, [], [] => some []
  | .implicit :: ms, as, _ :: ts => args G c ms as ts
  | .inst :: ms, .unOp .instArg a :: as, t :: ts => ((c, a, t) :: ·) <$> args G c ms as ts
  | .inst :: ms, as, t :: ts => if instOk G c instFillFuel t then args G c ms as ts else none
  | .explicit :: ms, a :: as, t :: ts => ((c, a, t) :: ·) <$> args G c ms as ts
  | [], a :: as, t :: ts => ((c, a, t) :: ·) <$> args G c [] as ts
  | _, _, _ => none

/-- The binder modes by which the author's `f`, applied to arguments, is the declaration `m? g` of core with the
    levels `ls'` and `n` arguments. A name that nothing claims may be a method: a field of one structure. -/
def callModes (G : Globals) (c : Ctx) (f : SurfaceExpr) (m? : Option ModName) (g : Name) (ls' : List ELvl) (n : Nat) :
    Option (List BinderMode) :=
  match global G c f with
  | some (d, ls?, ms) =>
      if refersTo G m? g d && lvlsOk d.levelArity ls? ls' then some (if noImp f then [] else ms) else none
  | none => match f with
    | .var x ls? =>
        if (find x c.scope).isSome || nameEq x G.self ||
          (visible G x).isPresent then none else do
        let (m, s) ← resolveMethod G.env G.mod (G.specs.map (·.mod)) x
        let d ← findEntryModName (·.mod) (·.name) m (structProjName s x) G.env
        let k ← projStepArity? G.env m d.name
        if refersTo G m? g d && k ≤ n && lvlsOk d.levelArity ls? ls' then some (methodModes (k - 1) d.modes) else none
    | _ => none

/-- A name applied to arguments. -/
def call (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) : Option (List Goal) :=
  let (f, as) := collectSurfaceApp e
  match spine t [] with
  | (.leaf (.gvar m? g ls'), ts) => (callModes G c f m? g ls' ts.length).bind fun ms => args G c ms as ts
  | _ => none

/-- The recursive call that the induction hypothesis answers. -/
def selfCall (G : Globals) (c : Ctx) (e : SurfaceExpr) : ETm → Option (List Goal)
  | .lvar n =>
      let (f, as) := collectSurfaceApp e
      let is := fun g ls? (want : List Nat) ih => nameEq g G.self && (find g c.scope).isNone &&
        recLvlsMatch G.lvls ls? && n < c.vars && ih == c.vars - 1 - n && as.map (levelOf c) == want.map some
      match f, findSelf c.scope with
      | .var g ls?, some (some want, _, ih) => given (is g ls? want ih) []
      | .noImpVar g ls?, some (_, want, ih) => given (is g ls? want ih) []
      | _, _ => none
  | _ => none

/-- `e.f`, against each projection that `t` ends in. `done` lists the projections passed so far. -/
def projs (G : Globals) (c : Ctx) (e : SurfaceExpr) (f : Name) :
    Nat → List (ModName × Name) → ETm → List (List Goal)
  | 0, _, _ => []
  | fuel + 1, done, t =>
      match projStep G t with
      | none => []
      | some (m, p, s) =>
          let path := (m, p) :: done
          let here : Bool := match findStructOfProj G.env m p with
            | some (sm, sn) => resolveStructField G.env G.mod (G.specs.map (·.mod)) sm sn f = .ok path
            | none => false
          (if here then [[(c, e, s)]] else []) ++ projs G c e f fuel path s

/-! ## The comparison -/

/-- The projections that `t` ends in, from the inside, in front of `acc`. `step` takes the last one off (`projStep`). -/
def projNames (step : ETm → Option (ModName × Name × ETm)) :
    Nat → ETm → List (ModName × Name) → List (ModName × Name)
  | 0, _, acc => acc
  | fuel + 1, t, acc => match step t with
    | some (m, p, s) => projNames step fuel s ((m, p) :: acc)
    | none => acc

/-- The declaration that the text names as a function, also if it is a method that stands for a projection. -/
def named (G : Globals) (c : Ctx) (f : SurfaceExpr) : Option (ModName × Name) :=
  match global G c f, f with
  | some (d, _), _ => some (d.mod, d.name)
  | none, .var x _ => if (find x c.scope).isSome then none else
      (resolveMethod G.env G.mod (G.specs.map (·.mod)) x).map fun (m, s) => (m, structProjName s x)
  | none, _ => none

/-- What is around the text that `writes` asks about: nothing that counts, a projection to a field, or a call of the
    declaration `m p`. -/
inductive Around where
  | same
  | field (f : Name)
  | call (m : ModName) (p : Name)

/-- A step of `writes`: the answer, or the text to ask about first, and what is around it. -/
inductive Writes where
  | done (n? : Option Nat)
  | ask (c : Ctx) (e : SurfaceExpr) (around : Around)

/-- Whether two declarations are the same. -/
def sameDecl (p q : ModName × Name) : Bool := modNameEq p.1 q.1 && nameEq p.2 q.2

/-- The first step for the text `e`. -/
def writesStep (G : Globals) (ps : List (ModName × Name)) (c : Ctx) (e : SurfaceExpr) : Writes :=
  match e with
  | .hole _ => .done none
  | .proj e f => .ask c e (.field f)
  | .letIn x T? e b => .ask (c.add (.val x (letRhsExpr T? e))) b .same
  | e =>
    match e, (match e with | .var x none => find x c.scope | _ => none) with
    | _, some (.val _ v, s) => .ask (c.back s) v .same
    | e, _ =>
      let (f, as) := collectSurfaceApp e
      match named G c f with
      | none => .done (some 0)
      | some (m, p) => match as.getLast? with
        | none => .done (some ((ps.findIdx? (sameDecl · (m, p))).elim 0 (· + 1)))
        | some a => .ask c a (.call m p)

/-- The answer, if it is `n` for the text inside. -/
def writesAround (G : Globals) (ps : List (ModName × Name)) : Around → Nat → Option Nat
  | .same, n => some n
  | .field f, n => do
      let (m, p) ← ps[n]?
      let (sm, sn) ← findStructOfProj G.env m p
      match resolveStructField G.env G.mod (G.specs.map (·.mod)) sm sn f with
      | .ok path => some (n + path.length)
      | _ => none
  | .call m p, n => match ps[n]? with
      | some q => some (if sameDecl q (m, p) then n + 1 else 0)
      | none => some 0

/-- How many of the projections that core ends in, from the inside, the text `e` writes itself, so that the ones after
    them belong to what is around `e`. `none` if the text does not say, as a hole does not. `step` and `around` are
    `writesStep` and `writesAround`. -/
def writes (step : Ctx → SurfaceExpr → Writes) (around : Around → Nat → Option Nat) :
    Nat → Ctx → SurfaceExpr → Option Nat
  | 0, _, _ => none
  | fuel + 1, c, e => match step c e with
    | .done n? => n?
    | .ask c e a => match writes step around fuel c e with
      | some n => around a n
      | none => none

/-- The number of leading implicit binders in a list of binder modes. -/
def leadingImplicits : List BinderMode → Nat
  | .implicit :: ms => leadingImplicits ms + 1
  | _ => 0

/-- What is not visible in the form of the text, other than calls. -/
def other (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) : List (List Goal) :=
  match e, t with
  -- An application of anything but a declaration that leaves arguments out
  | .app f u, .binOp .app f' u' =>
      if (call G c e t).isNone && (global G c (collectSurfaceApp f).1).all fun d =>
          noImp (collectSurfaceApp f).1 || d.2.2.all (· == .explicit)
      then [[(c, f, f'), (c, u, u')]] else []
  -- `(a : T)` applied to arguments that `T` leaves out
  | .binOp .ann a T, t => match spine t [] with
      | (.binOp .ann a' T', ts) =>
          if ts.length == leadingImplicits (extractRetModes T) && !ts.isEmpty then [[(c, a, a'), (c, T, T')]] else []
      | _ => []
  | .proj e f, t =>
      -- `e` may agree with several places in a chain of projections. It is the one that `e` itself writes.
      let len := G.env.length + 2
      match projs G c e f len [] t with
      | [] => []
      | gs :: more =>
          let ps := projNames (projStep G) len t []
          let n? := writes (writesStep G ps) (writesAround G ps) (e.size + letsAround c.scope) c e
          let fits := fun gs => match gs, n? with
            | [(_, _, s)], some n => Nat.beq (projNames (projStep G) len s []).length n
            | _, _ => false
          [((gs :: more).find? fits).getD gs]
  -- `El a` in the place of a code. The elaborator writes `(a : U l)` there, which the kernel checks, so `a` is a code.
  | .unOp .el a, .binOp .ann t (.leaf (.u _)) => [[(c, a, t)]]
  -- A `let` that core replaced by its value
  | .letIn x T? e b, t =>
      if surfaceVarFree x b && !keeps (letMark c x T? e b) t then [[(c.add (.val x (letRhsExpr T? e)), b, t)]] else []
  | .var x none, t => match find x c.scope with
      | some (.val _ e, s) => [[(c.back s, e, t)]]
      | some (.con _ t' v, _) => if v ≤ c.vars && (t'.tshift 0 (c.vars - v)).beq t then [[]] else []
      | _ => []
  | _, _ => []

/-- What only core has. -/
def inner (c : Ctx) (e : SurfaceExpr) : ETm → List (List Goal)
  | .unOp .el t | .unOp .lift t | .binOp .ann t _ => [[(c, e, t)]]
  | _ => []

/-- The ways in which `t` can say `e`. -/
def ways (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) : List (List Goal) :=
  (same c e t).toList ++ (call G c e t).toList ++ (selfCall G c e t).toList ++ other G c e t ++ inner c e t

/-- The one way that counts. Core and text always say which it is, so nothing has to be searched for (issue #685). -/
def way (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) : Option (List Goal) :=
  same c e t <|> call G c e t <|> selfCall G c e t <|> (other G c e t).head? <|> (inner c e t).head?

/-- The core term `t` says what the author wrote as `e`, in scope `c`. -/
inductive Matches (G : Globals) : Ctx → SurfaceExpr → ETm → Prop where
  | way {c e t gs} : way G c e t = some gs → (∀ g ∈ gs, Matches G g.1 g.2.1 g.2.2) → Matches G c e t

private theorem first_or {α : Type} {a b : Option α} {x : α} (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact .inr h
  | some _ => exact .inl h

theorem way_mem {G : Globals} {c e t gs} (h : way G c e t = some gs) : gs ∈ ways G c e t := by
  simp only [ways, List.mem_append, Option.mem_toList]
  rcases first_or h with h | h
  · exact .inl (.inl (.inl (.inl h)))
  rcases first_or h with h | h
  · exact .inl (.inl (.inl (.inr h)))
  rcases first_or h with h | h
  · exact .inl (.inl (.inr h))
  rcases first_or h with h | h
  · exact .inl (.inr (List.mem_of_mem_head? h))
  · exact .inr (List.mem_of_mem_head? h)

/-! ## Bodies: parameters, and recursion by `match` -/

/-- Where the comparison of a body stands: the parameters passed, those to come, and the values of the
    `let`s kept as redexes, each with the number of binders around it. -/
structure At where
  c : Ctx
  done : List (BinderMode × Nat) := []
  vals : List (Nat × ETm) := []
  left : List SurfaceParam

/-- What is under `n` binders: function types if `ty`, else functions. -/
def under (ty : Bool) : Nat → ETm → Option ETm
  | 0, t => some t
  | n + 1, .pi _ _ _ t => if ty then under ty n t else none
  | n + 1, .lam _ _ t => if ty then none else under ty n t
  | _, _ => none

/-- The entries of parameters whose first core binder has level `v`, innermost first. -/
def tele (v : Nat) : List SurfaceParam → List Entry
  | [] => []
  | p :: ps => tele (v + 1) ps ++ [.var p.name v]

/-- The motive, which core takes over the parameters `ps` after the scrutinee. In core its variable is
    outside `ps`; in the text it is inside, so its entry comes first. -/
def sufMot (c : Ctx) (ps : List SurfaceParam) (m? : Option (Name × SurfaceExpr)) (C' : ETm) : Option (List Goal) :=
  match m? with
  | none => some []
  | some (x, C) => (under true ps.length C').map fun C' =>
      [({ c with scope := .var x c.vars :: tele (c.vars + 1) ps ++ c.scope, vars := c.vars + 1 + ps.length }, C, C')]

/-- A branch over `k` new binders, before the parameters `ps`. `es` are the names that the branch adds, and
    in it `n` means `t`, which has `v` binders around it. -/
def branch (c : Ctx) (ps : List SurfaceParam) (n : Name) (k : Nat) (t : ETm) (v : Nat) (es : List Entry)
    (b : SurfaceExpr) (b' : ETm) : Option Goal :=
  (under false ps.length b').map fun b' =>
    ({ c with scope := es ++ .con n t v :: tele (c.vars + k) ps ++ c.scope, vars := c.vars + k + ps.length }, b, b')

/-- The induction hypothesis `ih` answers the call in which `r` takes the place of the parameter `l`. -/
def selfEntry (done : List (BinderMode × Nat)) (l r ih : Nat) : Entry :=
  let at' := fun (qs : List (BinderMode × Nat)) => qs.map fun p => if p.2 == l then r else p.2
  let exp := done.filter (·.1 == .explicit)
  .self (if exp.any (·.2 == l) then some (at' exp) else none) (at' done) ih

/-- The parameter `l` that the `match` is on occurs in none of these terms, each under the given number
    of binders. Otherwise the induction hypothesis is not the recursive call. -/
def avoids (l : Nat) (ts : List (Nat × ETm)) : Bool := ts.all fun t => t.1 ≤ l || t.2.countVar (t.1 - 1 - l) == 0

/-- A body that is a `match` on a parameter, with recursive calls. -/
def recursion (a : At) : SurfaceExpr → ETm → Option (List Goal)
  | .matchExpr (.var n none) m? bs, t => do
      let c := a.c; let v := c.vars; let ps := a.left
      let l ← levelOf (c.back (tele v ps ++ c.scope)) (.var n none)
      if !(ps.all (·.mode == .explicit) && a.done.any (·.2 == l)) then none else
      match bs, t with
      | [(.pZero, z), (.pSucc k, s)], .natRec _ C z' _ _ s' n' =>
          if !avoids l ((v + 1, C) :: (v, z') :: (v + 2, s') :: a.vals) then none else
          return (← sufMot c ps m? C) ++ [(c, .var n none, n'), ← branch c ps n 0 (.leaf .zero) v [] z z',
            ← branch c ps n 2 (.unOp .succ (.lvar 0)) (v + 1) [selfEntry a.done l v (v + 1), .var k v] s s']
      | [(.pNil, z), (.pCons h r, s)], .listRec _ C z' _ _ _ s' n' =>
          if !avoids l ((v + 1, C) :: (v, z') :: (v + 3, s') :: a.vals) then none else
          return (← sufMot c ps m? C) ++ [(c, .var n none, n'), ← branch c ps n 0 (.leaf .nil) v [] z z',
            ← branch c ps n 3 (.binOp .cons (.lvar 1) (.lvar 0)) (v + 2)
                [selfEntry a.done l (v + 1) (v + 2), .var r (v + 1), .var h v] s s']
      | _, _ => none
  | _, _ => none

/-- A `match` with a branch that names the declaration itself. -/
def recurses (G : Globals) : SurfaceExpr → Bool
  | .matchExpr _ _ bs => bs.any fun b => surfaceVarFree G.self b.2
  | _ => false

/-- The ways to compare a body: comparisons that must hold, and what is left of the body. -/
def bodyWays (G : Globals) (a : At) (e : SurfaceExpr) (t : ETm) : List (List Goal × Option (At × SurfaceExpr × ETm)) :=
  (if recurses G e then (recursion a e t).toList.map (·, none) else []) ++
  (match a.left, e, t with
   | p :: ps, e, .lam _ A' t =>
       let a' := { a with c := a.c.bind p.name, done := a.done ++ [(p.mode, a.c.vars)], left := ps }
       [([(a.c, p.ty, A')], some (a', e, t))]
   | [], .letIn x T? e b, t =>
       if keeps (letMark a.c x T? e b) t then
         (match t with
          | .binOp .app (.binOp .ann (.lam _ A' b') (.pi ..)) e' =>
              let a' := { a with c := a.c.bindLet x (letRhsExpr T? e).size, vals := (a.c.vars, e') :: a.vals }
              [(opt a.c T? A' ++ [(a.c, e, e')], some (a', b, b'))]
          | _ => [])
       else if surfaceVarFree x b then [([], some ({ a with c := a.c.add (.val x (letRhsExpr T? e)) }, b, t))] else []
   | [], .matchExpr .., _ => if recurses G e then [] else [([(a.c, e, t)], none)]
   | [], e, t => [([(a.c, e, t)], none)]
   | _, _, _ => []) ++
  (match t with
   | .unOp .el t | .unOp .lift t | .binOp .ann t _ => [([], some (a, e, t))]
   | _ => [])

/-- The one way that counts, as in `way`. -/
def bodyWay (G : Globals) (a : At) (e : SurfaceExpr) (t : ETm) : Option (List Goal × Option (At × SurfaceExpr × ETm)) :=
  (bodyWays G a e t).head?

/-- The core term `t` is the body `e` of a declaration. -/
inductive Body (G : Globals) : At → SurfaceExpr → ETm → Prop where
  | last {a e t gs} : bodyWay G a e t = some (gs, none) → (∀ g ∈ gs, Matches G g.1 g.2.1 g.2.2) → Body G a e t
  | step {a e t gs a' e' t'} : bodyWay G a e t = some (gs, some (a', e', t')) →
      (∀ g ∈ gs, Matches G g.1 g.2.1 g.2.2) → Body G a' e' t' → Body G a e t

/-! ## What a name in the text can mean

While core had names, a proof of 5,700 lines said that accepted core keeps every binding (ADR-31). Now
`Ctx.scope` holds what each name stands for, and these theorems say that core matches nothing else. A name
is plain (`x`), has levels (`x.{l}`), a module (`M.x`), or an `@` in front, which turns implicit arguments off. -/

/-- `u` is `t` without some of the wrappers that only core has. -/
inductive Peel : ETm → ETm → Prop where
  | here {t} : Peel t t
  | el {t u} : Peel t u → Peel (.unOp .el t) u
  | lift {t u} : Peel t u → Peel (.unOp .lift t) u
  | ann {t u A} : Peel t u → Peel (.binOp .ann t A) u

private theorem head_aux (e : SurfaceExpr) (as bs : List SurfaceExpr) :
    (collectSurfaceAppAux e as).1 = (collectSurfaceAppAux e bs).1 := by
  cases e with
  | app f u => exact head_aux f _ _
  | _ => rfl

private theorem selfCall_none {G : Globals} {c : Ctx} {e : SurfaceExpr} (t : ETm)
    (h : ∀ g ls?, (collectSurfaceApp e).1 = .var g ls? ∨ (collectSurfaceApp e).1 = .noImpVar g ls? →
      (nameEq g G.self && (find g c.scope).isNone) = false) : selfCall G c e t = none := by
  cases t with
  | lvar n =>
      unfold selfCall
      dsimp only
      split
      · rename_i hf _; simp only [h _ _ (.inl hf), Bool.false_and, given]; rfl
      · rename_i hf _; simp only [h _ _ (.inr hf), Bool.false_and, given]; rfl
      · rfl
  | _ => rfl

/-! ### A name that a binder in scope has -/

private theorem bound_none {G : Globals} {c : Ctx} {x : Name} {ls? : Option (List SLvl)} {v} {e : SurfaceExpr}
    (t : ETm) (hx : find x c.scope = some v)
    (he : (collectSurfaceApp e).1 = .var x ls? ∨ (collectSurfaceApp e).1 = .noImpVar x ls?) :
    call G c e t = none ∧ selfCall G c e t = none := by
  refine ⟨?_, selfCall_none t fun g l h => ?_⟩
  · unfold call
    generalize collectSurfaceApp e = p at he
    obtain ⟨f, as⟩ := p
    dsimp only at he ⊢
    rcases he with rfl | rfl <;> split
    · simp only [callModes, global, hx, Option.isSome_some, Bool.true_or, ite_true]; rfl
    · rfl
    · simp only [callModes, global, hx, Option.isSome_some, Bool.true_or, ite_true]; rfl
    · rfl
  · rcases he with he | he <;> rw [he] at h <;> rcases h with h | h <;> cases h <;>
      simp only [hx, Option.isNone_some, Bool.and_false]

private theorem same_bound {c : Ctx} {x : Name} {v s} {t : ETm} {e : SurfaceExpr} {gs : List Goal}
    (hx : find x c.scope = some (v, s)) (he : e = .var x none ∨ e = .noImpVar x none)
    (hm : gs ∈ (same c e t).toList) : ∃ y l n, v = .var y l ∧ t = .lvar n ∧ n < c.vars ∧ l = c.vars - 1 - n := by
  cases t with
  | lvar n =>
      have hs : same c e (.lvar n) = given (varOk c x n) [] := by rcases he with rfl | rfl <;> rfl
      cases hb : varOk c x n with
      | false => rw [hs, hb] at hm; exact nomatch hm
      | true =>
          simp only [varOk, hx] at hb
          cases v with
          | var y l =>
              have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hb
              exact ⟨y, l, n, rfl, rfl, of_decide_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
          | _ => cases hb
  | _ => rcases he with rfl | rfl <;> cases hm

/-- What a name of the text means when `v` is the innermost entry of that name, and `s` the scope after it. -/
def Means (G : Globals) (c : Ctx) (s : List Entry) (u : ETm) : Entry → Prop
  | .var _ l => ∃ n, u = .lvar n ∧ n < c.vars ∧ l = c.vars - 1 - n
  | .val _ e => Matches G (c.back s) e u
  | .con _ t v => v ≤ c.vars ∧ (t.tshift 0 (c.vars - v)).beq u = true
  | _ => False

/-- A name that a binder of terms in scope has means what its innermost entry says. -/
theorem name_means {G : Globals} {c x v s t} (h : Matches G c (.var x none) t)
    (hx : find x c.scope = some (v, s)) : ∃ u, Peel t u ∧ Means G c s u v := by
  generalize he : SurfaceExpr.var x none = e at h
  induction h with
  | @way c e t gs hm hgs ih =>
    replace hm := way_mem hm
    subst he
    have ⟨h1, h2⟩ := bound_none (G := G) (e := .var x none) t hx (.inl rfl)
    simp only [ways, other, inner, h1, h2, hx, Option.toList_none, List.append_nil, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · have ⟨_, _, n, hv, ht, hn⟩ := same_bound hx (.inl rfl) hm
      subst hv; exact ⟨t, .here, n, ht, hn⟩
    · cases v with
      | val y e => cases List.mem_singleton.mp hm; exact ⟨t, .here, hgs _ (List.mem_singleton.mpr rfl)⟩
      | con y t' w =>
          dsimp only at hm
          split at hm
          · rename_i hw
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hw
            exact ⟨t, .here, of_decide_eq_true h1, h2⟩
          · cases hm
      | _ => cases hm
    · split at hm
      · cases List.mem_singleton.mp hm
        have ⟨u, hp, hu⟩ := ih _ (List.mem_singleton.mpr rfl) hx rfl
        exact ⟨u, .el hp, hu⟩
      · cases List.mem_singleton.mp hm
        have ⟨u, hp, hu⟩ := ih _ (List.mem_singleton.mpr rfl) hx rfl
        exact ⟨u, .lift hp, hu⟩
      · cases List.mem_singleton.mp hm
        have ⟨u, hp, hu⟩ := ih _ (List.mem_singleton.mpr rfl) hx rfl
        exact ⟨u, .ann hp, hu⟩
      · cases hm

/-- The name of a variable is matched only by the variable with that binder's number, and never by a
    declaration of the same name. -/
theorem var_only_binder {G : Globals} {c x y l s t} (h : Matches G c (.var x none) t)
    (hx : find x c.scope = some (.var y l, s)) : ∃ n, Peel t (.lvar n) ∧ n < c.vars ∧ l = c.vars - 1 - n :=
  let ⟨_, hp, n, hu, hn⟩ := name_means h hx
  ⟨n, hu ▸ hp, hn⟩

/-- The name of a `let` that core replaced by its value is matched only by core that matches the value, read
    where the `let` stands (defect D5). -/
theorem let_reads_value {G : Globals} {c x y e s t} (h : Matches G c (.var x none) t)
    (hx : find x c.scope = some (.val y e, s)) : ∃ u, Peel t u ∧ Matches G (c.back s) e u :=
  name_means h hx

/-- In a branch of a recursive `match`, the name of the matched variable is matched only by the pattern. -/
theorem case_reads_pattern {G : Globals} {c x y p v s t} (h : Matches G c (.var x none) t)
    (hx : find x c.scope = some (.con y p v, s)) :
    ∃ u, Peel t u ∧ v ≤ c.vars ∧ (p.tshift 0 (c.vars - v)).beq u = true :=
  name_means h hx

/-- `@x` is matched only by the variable of a binder `x`. For a replaced `let` or a matched variable, nothing
    matches it. -/
theorem noImp_only_binder {G : Globals} {c x v s t} (h : Matches G c (.noImpVar x none) t)
    (hx : find x c.scope = some (v, s)) :
    ∃ y l n, v = .var y l ∧ Peel t (.lvar n) ∧ n < c.vars ∧ l = c.vars - 1 - n := by
  generalize he : SurfaceExpr.noImpVar x none = e at h
  induction h with
  | @way c e t gs hm hgs ih =>
    replace hm := way_mem hm
    subst he
    have ⟨h1, h2⟩ := bound_none (G := G) (e := .noImpVar x none) t hx (.inr rfl)
    simp only [ways, other, inner, h1, h2, Option.toList_none, List.append_nil, List.mem_append] at hm
    rcases hm with hm | hm
    · have ⟨y, l, n, hv, ht, hn⟩ := same_bound hx (.inr rfl) hm
      exact ⟨y, l, n, hv, ht ▸ .here, hn⟩
    · split at hm
      · cases List.mem_singleton.mp hm
        have ⟨y, l, n, hv, hp, hn⟩ := ih _ (List.mem_singleton.mpr rfl) hx rfl
        exact ⟨y, l, n, hv, .el hp, hn⟩
      · cases List.mem_singleton.mp hm
        have ⟨y, l, n, hv, hp, hn⟩ := ih _ (List.mem_singleton.mpr rfl) hx rfl
        exact ⟨y, l, n, hv, .lift hp, hn⟩
      · cases List.mem_singleton.mp hm
        have ⟨y, l, n, hv, hp, hn⟩ := ih _ (List.mem_singleton.mpr rfl) hx rfl
        exact ⟨y, l, n, hv, .ann hp, hn⟩
      · cases hm

/-- A name that a binder in scope has takes no levels: nothing matches `x.{l}` or `@x.{l}`. -/
theorem bound_no_levels {G : Globals} {c : Ctx} {x : Name} {ls : List SLvl} {v} {e : SurfaceExpr} {t : ETm}
    (h : Matches G c e t) (he : e = .var x (some ls) ∨ e = .noImpVar x (some ls)) (hx : find x c.scope = some v) :
    False := by
  induction h with
  | @way c e t gs hm hgs ih =>
    replace hm := way_mem hm
    have ⟨h1, h2⟩ := bound_none (G := G) (e := e) (ls? := some ls) t hx
      (by rcases he with rfl | rfl <;> first | exact .inl rfl | exact .inr rfl)
    have h3 : same c e t = none := by rcases he with rfl | rfl <;> rfl
    simp only [ways, other, inner, h1, h2, h3, Option.toList_none, List.append_nil, List.nil_append, List.mem_append] at hm
    rcases hm with hm | hm
    · rcases he with rfl | rfl <;> cases hm
    · split at hm
      · cases List.mem_singleton.mp hm; exact ih _ (List.mem_singleton.mpr rfl) he hx
      · cases List.mem_singleton.mp hm; exact ih _ (List.mem_singleton.mpr rfl) he hx
      · cases List.mem_singleton.mp hm; exact ih _ (List.mem_singleton.mpr rfl) he hx
      · cases hm

/-- An application, or a name that no binder has. -/
private def Unbound (c : Ctx) : SurfaceExpr → Prop
  | .var x _ | .noImpVar x _ => find x c.scope = none
  | .qvar .. | .noImpQVar .. | .app .. => True
  | _ => False

private theorem unbound_of_head {c : Ctx} {e : SurfaceExpr} (h : Unbound c (collectSurfaceApp e).1) : Unbound c e := by
  cases e with
  | app => trivial
  | _ => exact h

/-- `El a` in the text stands for core without `El` only where core says `(t : U l)`, and then `t` is compared with `a`.
    The kernel checks that annotation, so `t` is a code. -/
theorem other_el {G : Globals} {c : Ctx} {a : SurfaceExpr} {t : ETm} {gs : List Goal}
    (h : gs ∈ other G c (.unOp .el a) t) :
    ∃ t' l, t = .binOp .ann t' (.leaf (.u l)) ∧ gs = [(c, a, t')] := by
  unfold other at h
  split at h
  case h_4 heq => cases heq; exact ⟨_, _, rfl, List.mem_singleton.mp h⟩
  all_goals first | contradiction | (cases h; done)

/-- Core matches such a text as a call, as the induction hypothesis, part by part, or under a wrapper. -/
private theorem ways_unbound {G : Globals} {c : Ctx} {e : SurfaceExpr} {t : ETm} {gs : List Goal}
    (h : Unbound c e) (hm : gs ∈ ways G c e t) :
    call G c e t = some gs ∨ selfCall G c e t = some gs ∨
    (∃ f u f' u', e = .app f u ∧ t = .binOp .app f' u' ∧ gs = [(c, f, f'), (c, u, u')]) ∨
    ∃ t', gs = [(c, e, t')] ∧ (t = .unOp .el t' ∨ t = .unOp .lift t' ∨ ∃ A, t = .binOp .ann t' A) := by
  have hs : same c e t = none := by
    cases e with
    | app => rfl
    | var x l | noImpVar x l =>
        have hx : find x c.scope = none := h
        cases l with
        | some => rfl
        | none => cases t <;> first | rfl | (show given (varOk c x _) [] = none; simp only [varOk, hx]; rfl)
    | qvar | noImpQVar => rfl
    | _ => exact h.elim
  simp only [ways, other, inner, hs, Option.toList_none, List.nil_append, List.mem_append] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · exact .inl (Option.mem_toList.mp hm)
  · exact .inr (.inl (Option.mem_toList.mp hm))
  · refine .inr (.inr (.inl ?_))
    cases e with
    | app f u =>
        cases t with
        | binOp o f' u' =>
            cases o with
            | app =>
                dsimp only at hm
                split at hm
                · exact ⟨f, u, f', u', rfl, rfl, List.mem_singleton.mp hm⟩
                · cases hm
            | _ => cases hm
        | _ => cases hm
    | var x l =>
        have hx : find x c.scope = none := h
        cases l with
        | none => simp only [hx] at hm; cases hm
        | some => cases hm
    | noImpVar | qvar | noImpQVar => cases hm
    | _ => exact h.elim
  · refine .inr (.inr (.inr ?_))
    split at hm
    · exact ⟨_, List.mem_singleton.mp hm, .inl rfl⟩
    · exact ⟨_, List.mem_singleton.mp hm, .inr (.inl rfl)⟩
    · exact ⟨_, List.mem_singleton.mp hm, .inr (.inr ⟨_, rfl⟩)⟩
    · cases hm

/-- If a binder in scope has the name at the head, an application is matched only part by part. So the theorems
    above say what the name means, and no declaration of that name matches. -/
theorem bound_applied {G : Globals} {c : Ctx} {f u : SurfaceExpr} {x : Name} {ls? : Option (List SLvl)} {v}
    {t : ETm} (h : Matches G c (.app f u) t)
    (hf : (collectSurfaceApp f).1 = .var x ls? ∨ (collectSurfaceApp f).1 = .noImpVar x ls?)
    (hx : find x c.scope = some v) :
    ∃ f' u', Peel t (.binOp .app f' u') ∧ Matches G c f f' ∧ Matches G c u u' := by
  generalize he : SurfaceExpr.app f u = e at h
  induction h with
  | @way c e t gs hm hgs ih =>
    replace hm := way_mem hm
    subst he
    have ⟨h1, h2⟩ := bound_none (G := G) (e := .app f u) t hx (head_aux f [u] [] ▸ hf)
    rcases ways_unbound (show Unbound c (.app f u) from trivial) hm with hm | hm | ⟨f, u, f', u', he, rfl, rfl⟩ | ⟨t', rfl, ht⟩
    · rw [h1] at hm; cases hm
    · rw [h2] at hm; cases hm
    · cases he
      exact ⟨f', u', .here, hgs _ (List.mem_cons_self ..), hgs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    · have ⟨f', u', hp, r⟩ := ih _ (List.mem_singleton.mpr rfl) hx rfl
      rcases ht with rfl | rfl | ⟨A, rfl⟩
      · exact ⟨f', u', .el hp, r⟩
      · exact ⟨f', u', .lift hp, r⟩
      · exact ⟨f', u', .ann hp, r⟩

/-- The name of a dimension is matched only by the dimension with that binder's number. -/
theorem dim_only_binder {c : Ctx} {i : Name} {r : EDim} (h : dimOk c (.var i) r = true) :
    ∃ n, r = .var n ∧ n < c.dims ∧ findDim i c.scope = some (c.dims - 1 - n) := by
  cases r with
  | var n =>
      have h : (findDim i c.scope == some (c.dims - 1 - n) && decide (n < c.dims)) = true := h
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
      refine ⟨n, rfl, of_decide_eq_true h2, ?_⟩
      cases hf : findDim i c.scope with
      | none => rw [hf] at h1; cases h1
      | some m => rw [hf] at h1; exact congrArg some (Nat.eq_of_beq_eq_true h1)
  | _ => cases h

/-! ### A name that no binder in scope has, perhaps applied -/

/-- The name `e` of the text belongs to a declaration other than the one that is being checked. -/
inductive IsFree (G : Globals) (c : Ctx) : SurfaceExpr → Prop where
  | var {x ls?} : find x c.scope = none → nameEq x G.self = false → IsFree G c (.var x ls?)
  | noImpVar {x ls?} : find x c.scope = none → nameEq x G.self = false → IsFree G c (.noImpVar x ls?)
  | qvar {m x ls?} : IsFree G c (.qvar m x ls?)
  | noImpQVar {m x ls?} : IsFree G c (.noImpQVar m x ls?)

/-- The reference `m? g` of core is to the declaration that the name `f` of the text means here: the one that
    `global` finds, or the field that a method name stands for. -/
def Refers (G : Globals) (c : Ctx) (f : SurfaceExpr) (m? : Option ModName) (g : Name) : Prop :=
  (∃ d ls? ms, global G c f = some (d, ls?, ms) ∧ refersTo G m? g d = true) ∨
  (global G c f = none ∧ ∃ x ls? m s d, f = .var x ls? ∧
    resolveMethod G.env G.mod (G.specs.map (·.mod)) x = some (m, s) ∧
    findEntryModName (·.mod) (·.name) m (structProjName s x) G.env = some d ∧ refersTo G m? g d = true)

/-- Core `t` refers to the declaration that the head of `e` names, perhaps applied. -/
inductive FreeMeans (G : Globals) (c : Ctx) : SurfaceExpr → ETm → Prop where
  | ref {e t m? g ls} : (spine t []).1 = .leaf (.gvar m? g ls) → Refers G c (collectSurfaceApp e).1 m? g →
      FreeMeans G c e t
  | app {f u f' u'} : FreeMeans G c f f' → Matches G c u u' → FreeMeans G c (.app f u) (.binOp .app f' u')
  | el {e t} : FreeMeans G c e t → FreeMeans G c e (.unOp .el t)
  | lift {e t} : FreeMeans G c e t → FreeMeans G c e (.unOp .lift t)
  | ann {e t A} : FreeMeans G c e t → FreeMeans G c e (.binOp .ann t A)

/-- The text `e` is the declaration that is being checked, by its plain name, perhaps applied. -/
def IsSelf (G : Globals) (c : Ctx) (e : SurfaceExpr) : Prop :=
  ∃ g ls?, ((collectSurfaceApp e).1 = .var g ls? ∨ (collectSurfaceApp e).1 = .noImpVar g ls?) ∧
    nameEq g G.self = true ∧ find g c.scope = none

/-- Core `t` is the induction hypothesis of the nearest `match`. It stands for `f` applied to the explicit
    variables that `selfEntry` lists, or for `@f` applied to all of them, at the declaration's own levels. What
    is left of the arguments is applied as it stands. -/
inductive SelfMeans (G : Globals) (c : Ctx) : SurfaceExpr → ETm → Prop where
  | hyp {e n exp all ih ls g ls?} : findSelf c.scope = some (exp, all, ih) →
      ((collectSurfaceApp e).1 = .var g ls? ∧ exp = some ls ∨
        (collectSurfaceApp e).1 = .noImpVar g ls? ∧ all = ls) →
      recLvlsMatch G.lvls ls? = true →
      (collectSurfaceApp e).2.map (levelOf c) = ls.map some → n < c.vars → ih = c.vars - 1 - n →
      SelfMeans G c e (.lvar n)
  | app {f u f' u'} : SelfMeans G c f f' → Matches G c u u' → SelfMeans G c (.app f u) (.binOp .app f' u')
  | el {e t} : SelfMeans G c e t → SelfMeans G c e (.unOp .el t)
  | lift {e t} : SelfMeans G c e t → SelfMeans G c e (.unOp .lift t)
  | ann {e t A} : SelfMeans G c e t → SelfMeans G c e (.binOp .ann t A)

private theorem call_refers {G : Globals} {c : Ctx} {e : SurfaceExpr} {t : ETm} {gs}
    (h : call G c e t = some gs) :
    ∃ m? g ls, (spine t []).1 = .leaf (.gvar m? g ls) ∧ Refers G c (collectSurfaceApp e).1 m? g := by
  unfold call at h
  generalize collectSurfaceApp e = p at h ⊢
  obtain ⟨f, as⟩ := p
  dsimp only at h ⊢
  split at h
  · rename_i m? g ls' ts heq
    refine ⟨m?, g, ls', by rw [heq], ?_⟩
    have ⟨ms, h, _⟩ := Option.bind_eq_some_iff.mp h
    unfold callModes at h
    split at h
    · rename_i d ls? ms hg
      split at h
      · rename_i hr; exact .inl ⟨d, ls?, ms, hg, ((Bool.and_eq_true _ _).mp hr).1⟩
      · cases h
    · rename_i hg
      split at h
      · rename_i x ls? _
        split at h
        · cases h
        · have ⟨(m, s), hm, h⟩ := Option.bind_eq_some_iff.mp h
          have ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
          have ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · rename_i hr
            simp only [Bool.and_eq_true] at hr
            exact .inr ⟨hg, x, ls?, m, s, d, rfl, hm, hd, hr.1.1⟩
          · cases h
      · cases h
  · cases h

/-- A name that no binder in scope has is matched only by a reference to the declaration that the name means
    here, and never by a bound variable. The text may leave arguments of it out. -/
theorem free_only_its_declaration {G : Globals} {c : Ctx} {e : SurfaceExpr} {t : ETm} (h : Matches G c e t)
    (hf : IsFree G c (collectSurfaceApp e).1) : FreeMeans G c e t := by
  induction h with
  | @way c e t gs hm hgs ih =>
    replace hm := way_mem hm
    have hu : Unbound c (collectSurfaceApp e).1 := by
      generalize (collectSurfaceApp e).1 = f at hf ⊢
      cases hf <;> first | assumption | trivial
    rcases ways_unbound (unbound_of_head hu) hm with hm | hm | ⟨f, u, f', u', rfl, rfl, rfl⟩ | ⟨t', rfl, ht⟩
    · have ⟨_, _, _, h1, h2⟩ := call_refers hm; exact .ref h1 h2
    · rw [selfCall_none t fun g ls? h => ?_] at hm
      · cases hm
      · rcases h with h | h <;> rw [h] at hf <;> cases hf <;> rename_i h' <;> simp only [h', Bool.false_and]
    · have hf : IsFree G c (collectSurfaceApp f).1 := head_aux f [u] [] ▸ hf
      exact .app (ih _ (List.mem_cons_self ..) hf) (hgs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · have r := ih _ (List.mem_singleton.mpr rfl) hf
      rcases ht with rfl | rfl | ⟨A, rfl⟩
      · exact .el r
      · exact .lift r
      · exact .ann r

private theorem maps_eq {α : Type} (f : α → Option Nat) : ∀ (as : List α) (ls : List Nat),
    (as.map f == ls.map some) = true → as.map f = ls.map some
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as, l :: ls, h => by
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (show ((f a == some l) && (as.map f == ls.map some)) = true from h)
      have h3 : f a = some l := by
        cases hf : f a with
        | none => rw [hf] at h1; cases h1
        | some m => rw [hf] at h1; exact congrArg some (Nat.eq_of_beq_eq_true h1)
      simp only [List.map_cons, h3, maps_eq f as ls h2]

private theorem selfCall_means {G : Globals} {c : Ctx} {e : SurfaceExpr} {t : ETm} {gs}
    (hm : selfCall G c e t = some gs) : SelfMeans G c e t := by
  cases t with
  | lvar n =>
      unfold selfCall at hm
      dsimp only at hm
      split at hm
      · rename_i hf hs
        unfold given at hm
        split at hm
        · rename_i hb
          simp only [Bool.and_eq_true] at hb
          obtain ⟨⟨⟨⟨⟨_, _⟩, hl⟩, h1⟩, h2⟩, h3⟩ := hb
          exact .hyp hs (.inl ⟨hf, rfl⟩) hl (maps_eq _ _ _ h3) (of_decide_eq_true h1) (Nat.eq_of_beq_eq_true h2)
        · cases hm
      · rename_i hf hs
        unfold given at hm
        split at hm
        · rename_i hb
          simp only [Bool.and_eq_true] at hb
          obtain ⟨⟨⟨⟨⟨_, _⟩, hl⟩, h1⟩, h2⟩, h3⟩ := hb
          exact .hyp hs (.inr ⟨hf, rfl⟩) hl (maps_eq _ _ _ h3) (of_decide_eq_true h1) (Nat.eq_of_beq_eq_true h2)
        · cases hm
      · cases hm
  | _ => cases hm

private theorem call_self {G : Globals} {c : Ctx} {e : SurfaceExpr} (t : ETm) (h : IsSelf G c e) :
    call G c e t = none := by
  obtain ⟨g, ls?, hf, hg, _⟩ := h
  unfold call
  generalize collectSurfaceApp e = p at hf
  obtain ⟨f, as⟩ := p
  dsimp only at hf ⊢
  split
  · rcases hf with rfl | rfl
    · simp only [callModes, global, hg, Bool.or_true, ite_true, Bool.true_or]; rfl
    · simp only [callModes, global, hg, Bool.or_true, ite_true]; rfl
  · rfl

/-- A recursive call is matched only by the induction hypothesis of the nearest `match`, and only if its
    arguments are the ones that the hypothesis is for. -/
theorem self_only_hypothesis {G : Globals} {c : Ctx} {e : SurfaceExpr} {t : ETm} (h : Matches G c e t)
    (hs : IsSelf G c e) : SelfMeans G c e t := by
  induction h with
  | @way c e t gs hm hgs ih =>
    replace hm := way_mem hm
    have hu : Unbound c (collectSurfaceApp e).1 := by
      obtain ⟨g, ls?, hf | hf, _, hn⟩ := hs <;> rw [hf] <;> exact hn
    rcases ways_unbound (unbound_of_head hu) hm with hm | hm | ⟨f, u, f', u', rfl, rfl, rfl⟩ | ⟨t', rfl, ht⟩
    · rw [call_self t hs] at hm; cases hm
    · exact selfCall_means hm
    · obtain ⟨g, ls?, hf, h⟩ := hs
      have hs : IsSelf G c f := ⟨g, ls?, head_aux f [u] [] ▸ hf, h⟩
      exact .app (ih _ (List.mem_cons_self ..) hs) (hgs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · have r := ih _ (List.mem_singleton.mpr rfl) hs
      rcases ht with rfl | rfl | ⟨A, rfl⟩
      · exact .el r
      · exact .lift r
      · exact .ann r

/-! ## What fills an instance argument that the author left out -/

mutual
  /-- What `instOk` lets through (ADR-19): a hypothesis, which is a variable that the author bound; a
      structure projection of such a term; or a declared instance applied to such terms. -/
  inductive InstFill (G : Globals) (c : Ctx) : ETm → Prop where
    | hyp {x l n} : .var x l ∈ c.scope → n < c.vars → l = c.vars - 1 - n → InstFill G c (.lvar n)
    | proj {t m p s} : projStep G t = some (m, p, s) → InstFill G c s → InstFill G c t
    | inst {t m? g ls ts d} : spine t [] = (.leaf (.gvar m? g ls), ts) → sees G (m?.getD G.mod) = true →
        findEntryModName (·.mod) (·.name) (m?.getD G.mod) g G.env = some d → d.isInstance = true →
        InstArgs G c d.modes ts → InstFill G c t
  /-- One argument for each binder. The kernel's typing settles the implicit ones. -/
  inductive InstArgs (G : Globals) (c : Ctx) : List BinderMode → List ETm → Prop where
    | nil : InstArgs G c [] []
    | implicit {ms a ts} : InstArgs G c ms ts → InstArgs G c (.implicit :: ms) (a :: ts)
    | inst {ms a ts} : InstFill G c a → InstArgs G c ms ts → InstArgs G c (.inst :: ms) (a :: ts)
end

theorem instOk_sound {G : Globals} {c : Ctx} : ∀ {fuel t}, instOk G c fuel t = true → InstFill G c t
  | 0, _, h => by cases h
  | fuel + 1, t, h => by
      have ih : ∀ t, instOk G c fuel t = true → InstFill G c t := fun _ => instOk_sound
      have args : ∀ (ms : List BinderMode) (ts : List ETm), ms.length = ts.length →
          ((ms.zip ts).all fun
            | (.implicit, _) => true | (.inst, a) => instOk G c fuel a | (.explicit, _) => false) = true →
          InstArgs G c ms ts := by
        intro ms
        induction ms with
        | nil => intro ts hl _; cases ts with
          | nil => exact .nil
          | cons => cases hl
        | cons m ms rec => intro ts hl ha; cases ts with
          | nil => cases hl
          | cons a ts =>
              simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ha
              have r := rec ts (Nat.succ.inj hl) ha.2
              cases m with
              | implicit => exact .implicit r
              | inst => exact .inst (ih a ha.1) r
              | explicit => cases ha.1
      unfold instOk at h
      split at h
      · cases h
      · rename_i n
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
        obtain ⟨hn, e, he, hl⟩ := h
        split at hl
        · exact .hyp he hn (Nat.eq_of_beq_eq_true hl)
        · cases hl
      · rename_i he _
        cases he; rename_i t _ _ _
        cases hp : projStep G t with
        | some p => rw [hp] at h; exact .proj hp (ih _ h)
        | none =>
            rw [hp] at h
            cases hs : spine t [] with
            | mk f ts =>
                rw [hs] at h
                cases f with
                | leaf l =>
                    cases l with
                    | gvar m? g ls =>
                        dsimp only at h
                        cases hf : findEntryModName (·.mod) (·.name) (m?.getD G.mod) g G.env with
                        | none => rw [hf] at h; cases h
                        | some d =>
                            rw [hf] at h
                            simp only [Bool.and_eq_true] at h
                            exact .inst hs h.1.1.1 hf h.1.1.2 (args _ _ (Nat.eq_of_beq_eq_true h.1.2) h.2)
                    | _ => cases h
                | _ => cases h

end Feijoa.Frontend.Surface.Numbered
