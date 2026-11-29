import Feijoa.Frontend.Resolve.Graph

/-!
# `V2` Ergonomic Surface AST (`Feijoa.Frontend.V2.AST`)

Factored `V2` surface abstract syntax tree (ADR-15, PoC 7 refinement):
- Groups nullary `V1` leaves into `V2Leaf`, unary pass-throughs into
  `V2UnOp`, and binary pass-throughs into `V2BinOp`, cutting validator and
  elaboration-IR boilerplate by `~2.5×` while preserving 100% of `F1`–`F5c` syntax.
- Adds ergonomic `V2` forms: parameter telescopes (`(x : A)`, `{A : U 0}`),
  non-dependent `A -> B` / `A * B`, `Path A a0 a1` / `a = b`, `@f` explicit
  override, optional lambda domain annotations, optional eliminator motives,
  `let x (: A)? := e in body`, `match scrut (return (x. C))? with ... end`,
  `by { ... }` batch tactic blocks, anonymous `_`, and named holes `?h`.

All definitions stay strictly on `Name := List Char` (zero `String`, zero `partial`).
-/

namespace Feijoa.Frontend.V2

open Feijoa.Frontend

/-- Parameter binder visibility (`(x : A)` vs. `{x : A}`). -/
inductive BinderMode where
  | explicit
  | implicit
  deriving DecidableEq, Repr

/-- Nullary `V1` leaf types, universe codes, and term constructors. -/
inductive V2Leaf where
  | empty | unit | bool | nat | s1
  | u (l : SLvl)
  | cEmpty (l : SLvl) | cUnit (l : SLvl) | cBool (l : SLvl) | cNat (l : SLvl) | cS1 (l : SLvl)
  | cU (l j : SLvl)
  | tt | true | false | zero | nil | base | north | south | abort
  | natLit (k : Nat)
  | loop (r : SDim)
  deriving DecidableEq, Repr

/-- Unary pass-through `V1` type/term constructors. -/
inductive V2UnOp where
  | el | lift | list | cList | susp | cSusp | trunc | cTrunc | inTrunc | quotIn
  | inlP | inrP
  | succ | inl | inr | fst | snd
  | papp (r : SDim)
  | merid (r : SDim)
  | idIn (φ : SCof)
  deriving DecidableEq, Repr

/-- Binary pass-through `V1` type/term constructors. -/
inductive V2BinOp where
  | sum | cSum | cons | pair | ann
  | squash (r : SDim)
  deriving DecidableEq, Repr

/-- Surface `match` branch pattern across all `F1`–`F5` inductive/HIT types. -/
inductive V2Pat where
  | pTrue | pFalse
  | pZero | pSucc (k : Name)
  | pInl (a : Name) | pInr (b : Name)
  | pNil | pCons (h t : Name)
  | pBase | pLoop (i : Name)
  | pNorth | pSouth | pMerid (a i : Name)
  | pInTrunc (a : Name) | pSquash
  deriving DecidableEq, Repr

mutual
  /-- Surface batch tactic inside `by { ... }` (valid only in `theorem`/`opaque` bodies). -/
  inductive V2Tactic where
    | intro (names : List Name)
    | introDim (i : Name)
    | exact (e : V2Expr)
    | refine (e : V2Expr)
    | apply (e : V2Expr)
    | rfl
    | sym
    | trans (mid : V2Expr)
    | ap (fn : V2Expr)
    | splitGoal
    | cases (x : Name)
    | induction (x : Name)
    | rewrite (rev : Bool) (p : V2Expr)
    deriving Repr

  /-- Factored `V2` surface expression (`~33` constructors vs. `66` unfactored). -/
  inductive V2Expr where
    | leaf (k : V2Leaf)
    | unOp (op : V2UnOp) (a : V2Expr)
    | binOp (op : V2BinOp) (a b : V2Expr)
    -- Variables & `@f` implicit-suppression override (optional explicit `.{l1, ...}` levels)
    | var (name : Name) (lvls? : Option (List SLvl) := none)
    | qvar (mod : ModName) (name : Name) (lvls? : Option (List SLvl) := none)
    | noImpVar (name : Name) (lvls? : Option (List SLvl) := none)
    | noImpQVar (mod : ModName) (name : Name) (lvls? : Option (List SLvl) := none)
    -- Dependent & non-dependent type/path formers
    | pi (mode : BinderMode) (x : Name) (A B : V2Expr)
    | sigma (x : Name) (A B : V2Expr)
    | pathP (i : Name) (A a0 a1 : V2Expr)
    | cPi (x : Name) (a b : V2Expr)
    | cSigma (x : Name) (a b : V2Expr)
    | cPathP (i : Name) (a a0 a1 : V2Expr)
    | id (A a0 a1 : V2Expr)
    | cId (a a0 a1 : V2Expr)
    | quot (A : V2Expr) (x y : Name) (R : V2Expr)
    | cQuot (a : V2Expr) (x y : Name) (r : V2Expr)
    | quotEq (a0 a1 rel : V2Expr) (r : SDim)
    | quotTrunc (x y p q : V2Expr) (r s : SDim)
    | pushout (A B C f g : V2Expr)
    | cPushout (a b c f g : V2Expr)
    | glueP (f? g? : Option V2Expr) (c : V2Expr) (r : SDim)
    | arrow (A B : V2Expr)
    | prod (A B : V2Expr)
    | path (A a0 a1 : V2Expr)
    | eqPath (a0 a1 : V2Expr)
    -- Functions, applications, paths
    | lam (x : Name) (A? : Option V2Expr) (body : V2Expr)
    | app (f u : V2Expr)
    | plam (i : Name) (body : V2Expr)
    -- Cubical operations & Glue
    | split (φ : SCof) (t : V2Expr) (ψ : SCof) (u : V2Expr)
    | glue (φ : SCof) (T e B : V2Expr)
    | cGlue (φ : SCof) (t e b : V2Expr)
    | glueTm (φ : SCof) (T e t B a : V2Expr)
    | unglue (φ : SCof) (e B g : V2Expr)
    | com (i : Name) (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
    | fhcom (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
    | coe (i : Name) (A : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeSusp (i : Name) (A : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeTrunc (i : Name) (A : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeId (i : Name) (A a0 a1 : V2Expr) (r r' : SDim) (b : V2Expr)
    | coeQuot (i : Name) (A : V2Expr) (x y : Name) (R : V2Expr) (r r' : SDim) (b : V2Expr)
    | coePushout (i : Name) (A B C f g : V2Expr) (r r' : SDim) (b : V2Expr)
    | hcom (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
    -- Core eliminators (motive optional in V2)
    | emptyRec (motive? : Option (Name × V2Expr)) (t : V2Expr)
    | boolRec (motive? : Option (Name × V2Expr)) (t u0 u1 : V2Expr)
    | natRec (motive? : Option (Name × V2Expr)) (z : V2Expr) (k r : Name) (s t : V2Expr)
    | sumRec (motive? : Option (Name × V2Expr)) (a : Name) (u : V2Expr) (b : Name) (v t : V2Expr)
    | listRec (motive? : Option (Name × V2Expr)) (z : V2Expr) (h t r : Name) (c xs : V2Expr)
    | s1Rec (motive? : Option (Name × V2Expr)) (b : V2Expr) (i : Name) (l sc : V2Expr)
    | suspRec (motive? : Option (Name × V2Expr)) (nT sT : V2Expr) (a i : Name) (m sc : V2Expr)
    | truncRec (motive? : Option (Name × V2Expr)) (a : Name) (f sq sc : V2Expr)
    | idRec (y p : Name) (C A a0 d e : V2Expr)
    | quotRec (motive? : Option (Name × V2Expr)) (a : Name) (f eq tr sc : V2Expr)
    | pushoutRec (motive? : Option (Name × V2Expr)) (a : Name) (fl : V2Expr) (b : Name) (fr : V2Expr)
        (c i : Name) (fg sc : V2Expr)
    -- Ergonomic V2 term forms
    | proj (e : V2Expr) (field : Name) -- `.field` projection on a structure expression (`M10.3`)
    | letIn (x : Name) (ty? : Option V2Expr) (e body : V2Expr)
    | matchExpr (scrut : V2Expr) (motive? : Option (Name × V2Expr)) (branches : List (V2Pat × V2Expr))
    | byTactics (tacs : List V2Tactic)
    | hole (name? : Option Name) -- `none` = `_` wildcard; `some h` = `?h` (rejected in batch check)
    deriving Repr
end

/-- Metadata for one `extends` parent of a `structure` declaration (`M10.3`). -/
structure V2StructParentMeta where
  fieldName : Name
  parentMod? : Option ModName := none
  parentName : Name
  deriving DecidableEq, Repr

/-- Deterministic structure metadata attached to the type-former declaration `def S` (`M10.3`). -/
structure V2StructMeta where
  paramCount : Nat := 0
  parents : List V2StructParentMeta
  ownFields : List Name
  deriving DecidableEq, Repr

/-- One parameter in a declaration telescope `(x : A)` or `{x : A}`. -/
structure V2Param where
  mode : BinderMode
  name : Name
  ty : V2Expr
  deriving Repr

/-- Top-level `V2` declaration. -/
structure V2Decl where
  span : Span
  kind : SDeclKind
  name : Name
  levelParams : List Name := []
  params : List V2Param
  retTy : V2Expr
  body : Option V2Expr
  structMeta? : Option V2StructMeta := none
  deriving Repr

/-- Parsed `V2` module. -/
structure V2Module where
  name : ModName
  imports : List (Span × ModName)
  decls : List V2Decl
  deriving Repr

/-- Declaration binder-mode, universe-level-arity, and optional structure metadata collected deterministically from parsed `V2` modules. -/
structure V2MetaEntry where
  mod : ModName
  name : Name
  modes : List BinderMode
  levelArity : Nat := 0
  structMeta? : Option V2StructMeta := none
  deriving DecidableEq, Repr

abbrev V2MetaEnv := List V2MetaEntry

def extractRetModes : V2Expr → List BinderMode
  | .pi m _ _ B => m :: extractRetModes B
  | .arrow _ B => .explicit :: extractRetModes B
  | _ => []

def declModes (d : V2Decl) : List BinderMode :=
  d.params.map (·.mode) ++ extractRetModes d.retTy

def lookupMetaModes (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (x : Name) : List BinderMode :=
  match env.find? (fun e => modNameEq e.mod curMod && nameEq e.name x) with
  | some e => e.modes
  | none =>
      match env.find? (fun e => memMod e.mod impMods && nameEq e.name x) with
      | some e => e.modes
      | none => []

def lookupQualMetaModes (env : V2MetaEnv) (mod : ModName) (x : Name) : List BinderMode :=
  match env.find? (fun e => modNameEq e.mod mod && nameEq e.name x) with
  | some e => e.modes
  | none => []

def lookupMetaLvlArity (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (x : Name) : Nat :=
  match env.find? (fun e => modNameEq e.mod curMod && nameEq e.name x) with
  | some e => e.levelArity
  | none =>
      match env.find? (fun e => memMod e.mod impMods && nameEq e.name x) with
      | some e => e.levelArity
      | none => 0

def lookupQualMetaLvlArity (env : V2MetaEnv) (mod : ModName) (x : Name) : Nat :=
  match env.find? (fun e => modNameEq e.mod mod && nameEq e.name x) with
  | some e => e.levelArity
  | none => 0

/-- Check if a `V2Expr` uses a top-level `by { ... }` tactic block. -/
def V2Expr.isByTactics : V2Expr → Bool
  | .byTactics _ => true
  | _ => false

mutual
  /-- Check whether a `V2Tactic` contains any named hole `?h`. -/
  def V2Tactic.hasNamedHole : V2Tactic → Bool
    | .intro _ | .introDim _ | .rfl | .sym | .splitGoal | .cases _ | .induction _ => false
    | .exact e | .refine e | .apply e | .trans e | .ap e | .rewrite _ e => e.hasNamedHole

  /-- Check whether a tactic list contains an unclosed named hole `?h`:
      non-`refine` tactics forbid `?h` unconditionally; a trailing `refine ... ?h`
      with no subsequent tactic to discharge its subgoal is also rejected. -/
  def V2Tactics.hasNamedHole : List V2Tactic → Bool
    | [] => false
    | [.refine e] => e.hasNamedHole
    | .refine _ :: rest => V2Tactics.hasNamedHole rest
    | t :: ts => t.hasNamedHole || V2Tactics.hasNamedHole ts

  /-- Check whether any `match` branch body contains a named hole `?h`. -/
  def V2Branches.hasNamedHole : List (V2Pat × V2Expr) → Bool
    | [] => false
    | (_, e) :: bs => e.hasNamedHole || V2Branches.hasNamedHole bs

  /-- Check whether a `V2Expr` (including nested `by { ... }` tactics, motives,
      `let` annotations, and `match` branches) contains any named hole `?h`. -/
  def V2Expr.hasNamedHole : V2Expr → Bool
    | .leaf _ | .var _ _ | .qvar _ _ _ | .noImpVar _ _ | .noImpQVar _ _ _ => false
    | .hole (some _) => true
    | .hole none => false
    | .unOp _ a | .plam _ a | .proj a _ => a.hasNamedHole
    | .binOp _ a b | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
    | .arrow a b | .prod a b | .eqPath a b | .app a b
    | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b =>
        a.hasNamedHole || b.hasNamedHole
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c
    | .glue _ a b c | .cGlue _ a b c | .unglue _ a b c
    | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c
    | .quotEq a b c _ | .coeQuot _ a _ _ b _ _ c =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole
    | .quot a _ _ b | .cQuot a _ _ b => a.hasNamedHole || b.hasNamedHole
    | .coeId _ a b c _ _ d | .quotTrunc a b c d _ _ =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole || d.hasNamedHole
    | .glueTm _ a b c d e | .idRec _ _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole || d.hasNamedHole || e.hasNamedHole
    | .glueP f? g? c _ =>
        (match f? with | none => false | some f => f.hasNamedHole) ||
        (match g? with | none => false | some g => g.hasNamedHole) ||
        c.hasNamedHole
    | .coePushout _ a b c f g _ _ d =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole ||
        f.hasNamedHole || g.hasNamedHole || d.hasNamedHole
    | .lam _ a? b => (match a? with | none => false | some a => a.hasNamedHole) || b.hasNamedHole
    | .emptyRec m? t =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) || t.hasNamedHole
    | .boolRec m? t u0 u1 =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        t.hasNamedHole || u0.hasNamedHole || u1.hasNamedHole
    | .natRec m? z _ _ s t =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        z.hasNamedHole || s.hasNamedHole || t.hasNamedHole
    | .sumRec m? _ u _ v t =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        u.hasNamedHole || v.hasNamedHole || t.hasNamedHole
    | .listRec m? z _ _ _ c xs =>
        (match m? with | none => false | some (_, m) => m.hasNamedHole) ||
        z.hasNamedHole || c.hasNamedHole || xs.hasNamedHole
    | .s1Rec m? b _ l sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        b.hasNamedHole || l.hasNamedHole || sc.hasNamedHole
    | .suspRec m? nT sT _ _ m sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        nT.hasNamedHole || sT.hasNamedHole || m.hasNamedHole || sc.hasNamedHole
    | .truncRec m? _ f sq sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        f.hasNamedHole || sq.hasNamedHole || sc.hasNamedHole
    | .quotRec m? _ f eq tr sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        f.hasNamedHole || eq.hasNamedHole || tr.hasNamedHole || sc.hasNamedHole
    | .pushoutRec m? _ fl _ fr _ _ fg sc =>
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        fl.hasNamedHole || fr.hasNamedHole || fg.hasNamedHole || sc.hasNamedHole
    | .letIn _ ty? e body =>
        (match ty? with | none => false | some ty => ty.hasNamedHole) ||
        e.hasNamedHole || body.hasNamedHole
    | .matchExpr scrut m? branches =>
        scrut.hasNamedHole ||
        (match m? with | none => false | some (_, c) => c.hasNamedHole) ||
        V2Branches.hasNamedHole branches
    | .byTactics tacs => V2Tactics.hasNamedHole tacs
end

/-- Check whether any parameter type, return type, or body of a `V2Decl` contains a named hole `?h`. -/
def V2Decl.hasNamedHole (d : V2Decl) : Bool :=
  d.params.any (fun p => p.ty.hasNamedHole) ||
  d.retTy.hasNamedHole ||
  (match d.body with | none => false | some b => b.hasNamedHole)

def v2PatBinds (v : Name) : V2Pat → Bool
  | .pSucc k | .pInl k | .pInr k | .pMerid k _ | .pInTrunc k => nameEq v k
  | .pCons h t => nameEq v h || nameEq v t
  | _ => false

mutual
  /-- Check whether term variable `v` occurs free in a `V2Expr` (shared by `Validate` and `Elab`). -/
  def v2VarFree (v : Name) : V2Expr → Bool
    | .var x _ | .noImpVar x _ => nameEq v x
    | .leaf _ | .qvar _ _ _ | .noImpQVar _ _ _ | .hole _ | .byTactics _ => false
    | .unOp _ a | .plam _ a | .proj a _ => v2VarFree v a
    | .binOp _ a b | .arrow a b | .prod a b | .app a b | .eqPath a b
    | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b =>
        v2VarFree v a || v2VarFree v b
    | .pi _ x a b | .sigma x a b | .cPi x a b | .cSigma x a b =>
        v2VarFree v a || (!nameEq v x && v2VarFree v b)
    | .quot a x y r | .cQuot a x y r =>
        v2VarFree v a || (!nameEq v x && !nameEq v y && v2VarFree v r)
    | .lam x A? b => v2OptVarFree v A? || ((nameEq x wildcardName || !nameEq v x) && v2VarFree v b)
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c
    | .quotEq a b c _
    | .glue _ a b c | .cGlue _ a b c
    | .unglue _ a b c | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c
    | .coeId _ a b c _ _ d | .quotTrunc a b c d _ _ =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c || v2VarFree v d
    | .coeQuot _ A x y R _ _ b =>
        v2VarFree v A || (!nameEq v x && !nameEq v y && v2VarFree v R) || v2VarFree v b
    | .glueTm _ a b c d e | .pushout a b c d e | .cPushout a b c d e =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c || v2VarFree v d || v2VarFree v e
    | .glueP f? g? c _ =>
        v2OptVarFree v f? || v2OptVarFree v g? || v2VarFree v c
    | .coePushout _ a b c f g _ _ d =>
        v2VarFree v a || v2VarFree v b || v2VarFree v c ||
        v2VarFree v f || v2VarFree v g || v2VarFree v d
    | .emptyRec m? t => v2MotiveVarFree v m? || v2VarFree v t
    | .boolRec m? t u0 u1 => v2MotiveVarFree v m? || v2VarFree v t || v2VarFree v u0 || v2VarFree v u1
    | .natRec m? z k r s t =>
        v2MotiveVarFree v m? || v2VarFree v z || (!nameEq v k && !nameEq v r && v2VarFree v s) || v2VarFree v t
    | .sumRec m? a u b w t =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v u) || (!nameEq v b && v2VarFree v w) || v2VarFree v t
    | .listRec m? z h t r c xs =>
        v2MotiveVarFree v m? || v2VarFree v z ||
        (!nameEq v h && !nameEq v t && !nameEq v r && v2VarFree v c) || v2VarFree v xs
    | .s1Rec m? b _ l sc => v2MotiveVarFree v m? || v2VarFree v b || v2VarFree v l || v2VarFree v sc
    | .suspRec m? nT sT a _ m sc =>
        v2MotiveVarFree v m? || v2VarFree v nT || v2VarFree v sT ||
        (!nameEq v a && v2VarFree v m) || v2VarFree v sc
    | .truncRec m? a f sq sc =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v f) || v2VarFree v sq || v2VarFree v sc
    | .idRec y p C A a0 dT e =>
        (!nameEq v y && !nameEq v p && v2VarFree v C) ||
        v2VarFree v A || v2VarFree v a0 || v2VarFree v dT || v2VarFree v e
    | .quotRec m? a f eq tr sc =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v f) ||
        v2VarFree v eq || v2VarFree v tr || v2VarFree v sc
    | .pushoutRec m? a fl b fr c _ fg sc =>
        v2MotiveVarFree v m? || (!nameEq v a && v2VarFree v fl) ||
        (!nameEq v b && v2VarFree v fr) || (!nameEq v c && v2VarFree v fg) || v2VarFree v sc
    | .letIn x ty? e body => v2OptVarFree v ty? || v2VarFree v e || (!nameEq v x && v2VarFree v body)
    | .matchExpr sc m? brs => v2VarFree v sc || v2MotiveVarFree v m? || v2BranchesVarFree v brs

  def v2OptVarFree (v : Name) : Option V2Expr → Bool
    | none => false
    | some e => v2VarFree v e

  def v2MotiveVarFree (v : Name) : Option (Name × V2Expr) → Bool
    | none => false
    | some (x, C) => !nameEq v x && v2VarFree v C

  def v2BranchesVarFree (v : Name) : List (V2Pat × V2Expr) → Bool
    | [] => false
    | (p, b) :: rest => (!v2PatBinds v p && v2VarFree v b) || v2BranchesVarFree v rest
end

/-- Check whether dimension variable names `x` (`V2`) and `x'` (`V1`) refer to the same binder
    under innermost-first `forall`-binder pairs `ren`, respecting `lookupLocal`'s wildcard rule. -/
def dimNameAlphaEq : List (Name × Name) → Name → Name → Bool
  | [], x, x' => nameEq x x'
  | (b, b') :: rest, x, x' =>
      let hit2 := !nameEq x wildcardName && nameEq x b
      let hit1 := !nameEq x' wildcardName && nameEq x' b'
      if hit2 && hit1 then true
      else if hit2 || hit1 then false
      else dimNameAlphaEq rest x x'

/-- α-equivalence of surface dimensions under `forall`-binder pairs `ren`. -/
def sdimAlphaEq (ren : List (Name × Name)) : SDim → SDim → Bool
  | .zero, .zero => true
  | .one, .one => true
  | .var x, .var x' => dimNameAlphaEq ren x x'
  | _, _ => false

/-- α-equivalence of surface cofibrations up to capture-avoiding `forall`-binder renaming
    (shared by `Validate` and `ElabIR`, Issues #20 & #29(3b)). -/
def scofAlphaEq (ren : List (Name × Name)) : SCof → SCof → Bool
  | .eq r s, .eq r' s' => sdimAlphaEq ren r r' && sdimAlphaEq ren s s'
  | .or a b, .or a' b' => scofAlphaEq ren a a' && scofAlphaEq ren b b'
  | .and a b, .and a' b' => scofAlphaEq ren a a' && scofAlphaEq ren b b'
  | .all i a, .all i' a' => scofAlphaEq ((i, i') :: ren) a a'
  | _, _ => false

end Feijoa.Frontend.V2
