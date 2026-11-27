import Feijoa.Frontend.Resolve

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
  | el | lift | list | cList | susp | cSusp | trunc | cTrunc | inTrunc | succ | inl | inr | fst | snd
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
    -- Ergonomic V2 term forms
    | letIn (x : Name) (ty? : Option V2Expr) (e body : V2Expr)
    | matchExpr (scrut : V2Expr) (motive? : Option (Name × V2Expr)) (branches : List (V2Pat × V2Expr))
    | byTactics (tacs : List V2Tactic)
    | hole (name? : Option Name) -- `none` = `_` wildcard; `some h` = `?h` (rejected in batch check)
    deriving Repr
end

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
  deriving Repr

/-- Parsed `V2` module. -/
structure V2Module where
  name : ModName
  imports : List (Span × ModName)
  decls : List V2Decl
  deriving Repr

/-- Declaration binder-mode and universe-level-arity signature collected deterministically from parsed `V2` modules. -/
structure V2MetaEntry where
  mod : ModName
  name : Name
  modes : List BinderMode
  levelArity : Nat := 0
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
    | .unOp _ a | .plam _ a => a.hasNamedHole
    | .binOp _ a b | .pi _ _ a b | .sigma _ a b | .cPi _ a b | .cSigma _ a b
    | .arrow a b | .prod a b | .eqPath a b | .app a b
    | .split _ a _ b | .coe _ a _ _ b | .coeSusp _ a _ _ b | .coeTrunc _ a _ _ b =>
        a.hasNamedHole || b.hasNamedHole
    | .pathP _ a b c | .cPathP _ a b c | .id a b c | .cId a b c | .path a b c
    | .glue _ a b c | .cGlue _ a b c | .unglue _ a b c
    | .com _ a _ _ _ _ b c | .fhcom a _ _ _ _ b c | .hcom a _ _ _ _ b c =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole
    | .coeId _ a b c _ _ d =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole || d.hasNamedHole
    | .glueTm _ a b c d e | .idRec _ _ a b c d e =>
        a.hasNamedHole || b.hasNamedHole || c.hasNamedHole || d.hasNamedHole || e.hasNamedHole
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

end Feijoa.Frontend.V2
