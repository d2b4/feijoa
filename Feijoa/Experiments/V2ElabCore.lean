import Feijoa.Frontend.Resolve

/-!
# PoC 7 Core: `V2` AST & Verified Statement/`def`-Body Skeleton Validator (`Feijoa/Experiments/V2ElabCore.lean`)

Gates **ADR-15** (`docs/decisions.md`) and **PoC 7** (`docs/pocs.md`).
Defines the minimal `V2` surface AST (`V2Expr`, `V2Decl`, `V2Module`), the
declarative statement- and `def`-body-skeleton faithfulness relation
(`V2Matches`, `V2DeclMatches`, `V2ModMatches`), its total fuel-bounded
executable checker (`checkV2ModMatches`), and the end-to-end soundness theorems:

- `checkV2ModMatches_sound` (strictly `[propext, Quot.sound]`)
- `checkV2ModCore_sound` (composing `checkV2ModMatches_sound` with mainline
  `Feijoa.Frontend.elabDecl_sound` and `Feijoa.Kernel.checkDecl_sound` to prove
  both `V2ModMatches` and `Feijoa.Rules.SigWf`, strictly `[propext, Quot.sound]`).

All definitions stay strictly on `Name := List Char` (zero `String` literals,
zero `partial`, zero `Classical.choice`).
-/

namespace Feijoa.Experiments.V2Elab

open Feijoa.Syntax
open Feijoa.Rules
open Feijoa.Kernel
open Feijoa.Frontend

/-! ## 1. `V2` Surface AST & Binder-Mode Environment -/

inductive BinderMode where
  | explicit
  | implicit
  deriving DecidableEq, Repr

inductive V2Pat where
  | pTrue
  | pFalse
  | pZero
  | pSucc (k : Name)
  | pInl (a : Name)
  | pInr (b : Name)
  | pNil
  | pCons (h t : Name)
  | pBase
  | pLoop (i : Name)
  deriving DecidableEq, Repr

inductive V2Expr where
  | empty | unit | bool | nat | s1
  | u (l : Nat)
  | el (a : V2Expr)
  | lift (a : V2Expr)
  | sum (A B : V2Expr)
  | list (A : V2Expr)
  | pi (mode : BinderMode) (x : Name) (A B : V2Expr)
  | sigma (x : Name) (A B : V2Expr)
  | pathP (i : Name) (A a0 a1 : V2Expr)
  | glue (φ : SCof) (T e B : V2Expr)
  -- V2 type/path sugars
  | arrow (A B : V2Expr)
  | prod (A B : V2Expr)
  | path (A a0 a1 : V2Expr)
  | eqPath (a0 a1 : V2Expr)
  -- Universe codes
  | cEmpty (l : Nat) | cUnit (l : Nat) | cBool (l : Nat) | cNat (l : Nat) | cS1 (l : Nat)
  | cU (l j : Nat)
  | cSum (a b : V2Expr) | cList (a : V2Expr)
  | cPi (x : Name) (a b : V2Expr) | cSigma (x : Name) (a b : V2Expr)
  | cPathP (i : Name) (a a0 a1 : V2Expr)
  | cGlue (φ : SCof) (t e b : V2Expr)
  -- Variables & explicit-application override (`@f`)
  | var (name : Name)
  | qvar (mod : ModName) (name : Name)
  | noImpVar (name : Name)
  | noImpQVar (mod : ModName) (name : Name)
  -- Core terms
  | tt | true | false | zero
  | succ (t : V2Expr)
  | inl (t : V2Expr) | inr (t : V2Expr)
  | nil | cons (h t : V2Expr)
  | base | loop (r : SDim)
  | lam (x : Name) (A? : Option V2Expr) (body : V2Expr)
  | app (f u : V2Expr)
  | pair (t u : V2Expr) | fst (p : V2Expr) | snd (p : V2Expr)
  | plam (i : Name) (t : V2Expr) | papp (p : V2Expr) (r : SDim)
  | ann (t A : V2Expr)
  | abort | split (φ : SCof) (t : V2Expr) (ψ : SCof) (u : V2Expr)
  | com (i : Name) (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
  | fhcom (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
  | coe (i : Name) (A : V2Expr) (r r' : SDim) (b : V2Expr)
  | hcom (A : V2Expr) (r r' : SDim) (φ : SCof) (j : Name) (t b : V2Expr)
  | glueTm (φ : SCof) (T e t B a : V2Expr)
  | unglue (φ : SCof) (e B g : V2Expr)
  -- Core eliminators with optional motive (`none` = inferred)
  | emptyRec (motive? : Option (Name × V2Expr)) (t : V2Expr)
  | boolRec (motive? : Option (Name × V2Expr)) (t u0 u1 : V2Expr)
  | natRec (motive? : Option (Name × V2Expr)) (z : V2Expr) (k r : Name) (s t : V2Expr)
  | sumRec (motive? : Option (Name × V2Expr)) (a : Name) (u : V2Expr) (b : Name) (v t : V2Expr)
  | listRec (motive? : Option (Name × V2Expr)) (z : V2Expr) (h t r : Name) (c xs : V2Expr)
  | s1Rec (motive? : Option (Name × V2Expr)) (b : V2Expr) (i : Name) (l scrut : V2Expr)
  -- V2 ergonomic term constructs
  | letIn (x : Name) (ty? : Option V2Expr) (e body : V2Expr)
  | matchExpr (scrut : V2Expr) (motive? : Option (Name × V2Expr)) (branches : List (V2Pat × V2Expr))
  | hole (name? : Option Name) -- `none` = `_` wildcard; `some h` = `?h` (forbidden in batch check)
  deriving Repr

structure V2Param where
  mode : BinderMode
  name : Name
  ty : V2Expr
  deriving Repr

structure V2Decl where
  span : Span
  kind : SDeclKind
  name : Name
  params : List V2Param
  retTy : V2Expr
  body : Option V2Expr
  isTacticBody : Bool := false
  deriving Repr

structure V2Module where
  name : ModName
  imports : List (Span × ModName)
  decls : List V2Decl
  deriving Repr

/-- Binder-mode signature metadata collected deterministically from parsed `V2` declarations. -/
structure V2MetaEntry where
  mod : ModName
  name : Name
  modes : List BinderMode
  deriving DecidableEq, Repr

abbrev V2MetaEnv := List V2MetaEntry

/-- Extract outer `Pi` binder modes from a `V2` declaration's `params` + `retTy`. -/
def extractRetModes : V2Expr → List BinderMode
  | .pi m _ _ B => m :: extractRetModes B
  | .arrow _ B => .explicit :: extractRetModes B
  | _ => []

def declModes (d : V2Decl) : List BinderMode :=
  d.params.map (·.mode) ++ extractRetModes d.retTy

/-- Look up implicit/explicit binder modes for an unqualified global reference. -/
def lookupMetaModes (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (x : Name) : List BinderMode :=
  match env.find? (fun e => modNameEq e.mod curMod && nameEq e.name x) with
  | some e => e.modes
  | none =>
      match env.find? (fun e => memMod e.mod impMods && nameEq e.name x) with
      | some e => e.modes
      | none => []

/-- Look up implicit/explicit binder modes for a qualified global reference `Mod.x`. -/
def lookupQualMetaModes (env : V2MetaEnv) (mod : ModName) (x : Name) : List BinderMode :=
  match env.find? (fun e => modNameEq e.mod mod && nameEq e.name x) with
  | some e => e.modes
  | none => []

/-! ## 2. Spine & Let-Context Helpers (Purely Structural) -/

def memName (x : Name) : List Name → Bool
  | [] => false
  | y :: ys => if nameEq x y then true else memName x ys

def lookupLet (x : Name) : List (Name × V2Expr) → Option (V2Expr × List (Name × V2Expr))
  | [] => none
  | (y, e) :: rest => if nameEq x y then some (e, rest) else lookupLet x rest

def collectV2AppAux : V2Expr → List V2Expr → V2Expr × List V2Expr
  | .app f u, acc => collectV2AppAux f (u :: acc)
  | e, acc => (e, acc)

def collectV2App (e : V2Expr) : V2Expr × List V2Expr :=
  collectV2AppAux e []

def collectSAppAux : SExpr → List SExpr → SExpr × List SExpr
  | .app f u, acc => collectSAppAux f (u :: acc)
  | e, acc => (e, acc)

def collectSApp (e : SExpr) : SExpr × List SExpr :=
  collectSAppAux e []

/-- Active structural-recursion context `(selfFn, recVar, ihVar)` inside a `match` branch. -/
structure RecCtx where
  selfFn : Name
  recVar : Name
  ihVar : Name
  deriving DecidableEq, Repr

/-- Validation environment shared between declarative `V2Matches` and executable `checkV2Matches`. -/
structure ValCtx where
  metaEnv : V2MetaEnv
  curMod : ModName
  impMods : List ModName
  tctx : List Name
  letEnv : List (Name × V2Expr)
  selfFn? : Option Name
  recCtx : Option RecCtx

def ValCtx.bindVar (ctx : ValCtx) (x : Name) : ValCtx :=
  { ctx with tctx := x :: ctx.tctx }

def ValCtx.bindLet (ctx : ValCtx) (x : Name) (e : V2Expr) : ValCtx :=
  { ctx with letEnv := (x, e) :: ctx.letEnv }

def ValCtx.withRec (ctx : ValCtx) (rc : Option RecCtx) : ValCtx :=
  { ctx with recCtx := rc }

/-- Check if `recVar` appears as a direct argument in a recursive self-call `selfFn ... recVar ...`. -/
def hasRecArg (recVar : Name) : List V2Expr → Bool
  | [] => false
  | .var y :: rest => if nameEq y recVar then true else hasRecArg recVar rest
  | _ :: rest => hasRecArg recVar rest

/-! ## 3. Declarative Skeleton Correspondence (`V2Matches`, `V2DeclMatches`, `V2ModMatches`) -/

mutual
  /-- Strictly positive optional-motive matching (avoids nested `And` in inductive constructors). -/
  inductive V2MotiveMatch : ValCtx → Option (Name × V2Expr) → Name → SExpr → Prop where
    | none {ctx x C'} : V2MotiveMatch ctx none x C'
    | some {ctx x C C'} : V2Matches (ctx.bindVar x) C C' → V2MotiveMatch ctx (some (x, C)) x C'

  /-- Strictly positive optional-type-annotation matching. -/
  inductive V2OptMatch : ValCtx → Option V2Expr → SExpr → Prop where
    | none {ctx A'} : V2OptMatch ctx none A'
    | some {ctx A A'} : V2Matches ctx A A' → V2OptMatch ctx (some A) A'

  /-- Inductive argument-list matching permitting elaborator-filled slots **only**
      at positions explicitly marked `.implicit` in `modes`. -/
  inductive V2ArgsMatch : ValCtx → List BinderMode → List V2Expr → List SExpr → Prop where
    | nil {ctx} : V2ArgsMatch ctx [] [] []
    | skipImp {ctx} {ms : List BinderMode} {v2s : List V2Expr} {a1 : SExpr} {v1s : List SExpr} :
        V2ArgsMatch ctx ms v2s v1s →
        V2ArgsMatch ctx (.implicit :: ms) v2s (a1 :: v1s)
    | consExp {ctx} {ms : List BinderMode} {a2 : V2Expr} {v2s : List V2Expr} {a1 : SExpr} {v1s : List SExpr} :
        V2Matches ctx a2 a1 →
        V2ArgsMatch ctx ms v2s v1s →
        V2ArgsMatch ctx (.explicit :: ms) (a2 :: v2s) (a1 :: v1s)
    | consExtra {ctx} {a2 : V2Expr} {v2s : List V2Expr} {a1 : SExpr} {v1s : List SExpr} :
        V2Matches ctx a2 a1 →
        V2ArgsMatch ctx [] v2s v1s →
        V2ArgsMatch ctx [] (a2 :: v2s) (a1 :: v1s)
    | dropTrailingModes {ctx} {ms : List BinderMode} :
        V2ArgsMatch ctx ms [] []

  /-- Declarative statement- and `def`-body-skeleton faithfulness between a `V2` expression
      and an elaborated canonical `V1` `SExpr`. Named holes `.hole (some h)` have **no**
      introduction rule, so they can never be validated in batch mode. -/
  inductive V2Matches : ValCtx → V2Expr → SExpr → Prop where
    -- Structural Tarski & bidirectional-annotation wrappers
    | elWrap {ctx e v1} : V2Matches ctx e v1 → V2Matches ctx e (.el v1)
    | liftWrap {ctx e v1} : V2Matches ctx e v1 → V2Matches ctx e (.lift v1)
    | annWrap {ctx e v1 A} : V2Matches ctx e v1 → V2Matches ctx e (.ann v1 A)
    -- Author-written anonymous wildcard `_` (NEVER `.hole (some h)`)
    | wildcard {ctx v1} : V2Matches ctx (.hole none) v1
    -- Base types & Tarski code reifications
    | empty {ctx} : V2Matches ctx .empty .empty
    | emptyCode {ctx l} : V2Matches ctx .empty (.cEmpty l)
    | unit {ctx} : V2Matches ctx .unit .unit
    | unitCode {ctx l} : V2Matches ctx .unit (.cUnit l)
    | bool {ctx} : V2Matches ctx .bool .bool
    | boolCode {ctx l} : V2Matches ctx .bool (.cBool l)
    | nat {ctx} : V2Matches ctx .nat .nat
    | natCode {ctx l} : V2Matches ctx .nat (.cNat l)
    | s1 {ctx} : V2Matches ctx .s1 .s1
    | s1Code {ctx l} : V2Matches ctx .s1 (.cS1 l)
    | u {ctx l} : V2Matches ctx (.u l) (.u l)
    | uCode {ctx l j} : V2Matches ctx (.u j) (.cU l j)
    | el {ctx a a'} : V2Matches ctx a a' → V2Matches ctx (.el a) (.el a')
    | lift {ctx a a'} : V2Matches ctx a a' → V2Matches ctx (.lift a) (.lift a')
    | sum {ctx A B A' B'} : V2Matches ctx A A' → V2Matches ctx B B' →
        V2Matches ctx (.sum A B) (.sum A' B')
    | sumCode {ctx A B a b} : V2Matches ctx A a → V2Matches ctx B b →
        V2Matches ctx (.sum A B) (.cSum a b)
    | list {ctx A A'} : V2Matches ctx A A' → V2Matches ctx (.list A) (.list A')
    | listCode {ctx A a} : V2Matches ctx A a → V2Matches ctx (.list A) (.cList a)
    | pi {ctx m x A B A' B'} : V2Matches ctx A A' → V2Matches (ctx.bindVar x) B B' →
        V2Matches ctx (.pi m x A B) (.pi x A' B')
    | piCode {ctx m x A B a b} : V2Matches ctx A a → V2Matches (ctx.bindVar x) B b →
        V2Matches ctx (.pi m x A B) (.cPi x a b)
    | arrow {ctx A B x A' B'} : V2Matches ctx A A' → V2Matches (ctx.bindVar x) B B' →
        V2Matches ctx (.arrow A B) (.pi x A' B')
    | arrowCode {ctx A B x a b} : V2Matches ctx A a → V2Matches (ctx.bindVar x) B b →
        V2Matches ctx (.arrow A B) (.cPi x a b)
    | sigma {ctx x A B A' B'} : V2Matches ctx A A' → V2Matches (ctx.bindVar x) B B' →
        V2Matches ctx (.sigma x A B) (.sigma x A' B')
    | sigmaCode {ctx x A B a b} : V2Matches ctx A a → V2Matches (ctx.bindVar x) B b →
        V2Matches ctx (.sigma x A B) (.cSigma x a b)
    | prod {ctx A B x A' B'} : V2Matches ctx A A' → V2Matches (ctx.bindVar x) B B' →
        V2Matches ctx (.prod A B) (.sigma x A' B')
    | prodCode {ctx A B x a b} : V2Matches ctx A a → V2Matches (ctx.bindVar x) B b →
        V2Matches ctx (.prod A B) (.cSigma x a b)
    | pathP {ctx i A a0 a1 A' a0' a1'} :
        V2Matches ctx A A' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.pathP i A a0 a1) (.pathP i A' a0' a1')
    | pathPCode {ctx i A a0 a1 a a0' a1'} :
        V2Matches ctx A a → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.pathP i A a0 a1) (.cPathP i a a0' a1')
    | path {ctx i A a0 a1 A' a0' a1'} :
        V2Matches ctx A A' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.path A a0 a1) (.pathP i A' a0' a1')
    | eqPath {ctx i A' a0 a1 a0' a1'} :
        V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.eqPath a0 a1) (.pathP i A' a0' a1')
    | glue {ctx φ T e B T' e' B'} :
        V2Matches ctx T T' → V2Matches ctx e e' → V2Matches ctx B B' →
        V2Matches ctx (.glue φ T e B) (.glue φ T' e' B')
    -- Pass-through universe codes
    | cEmpty {ctx l} : V2Matches ctx (.cEmpty l) (.cEmpty l)
    | cUnit {ctx l} : V2Matches ctx (.cUnit l) (.cUnit l)
    | cBool {ctx l} : V2Matches ctx (.cBool l) (.cBool l)
    | cNat {ctx l} : V2Matches ctx (.cNat l) (.cNat l)
    | cS1 {ctx l} : V2Matches ctx (.cS1 l) (.cS1 l)
    | cU {ctx l j} : V2Matches ctx (.cU l j) (.cU l j)
    | cSum {ctx a b a' b'} : V2Matches ctx a a' → V2Matches ctx b b' →
        V2Matches ctx (.cSum a b) (.cSum a' b')
    | cList {ctx a a'} : V2Matches ctx a a' → V2Matches ctx (.cList a) (.cList a')
    | cPi {ctx x a b a' b'} : V2Matches ctx a a' → V2Matches (ctx.bindVar x) b b' →
        V2Matches ctx (.cPi x a b) (.cPi x a' b')
    | cSigma {ctx x a b a' b'} : V2Matches ctx a a' → V2Matches (ctx.bindVar x) b b' →
        V2Matches ctx (.cSigma x a b) (.cSigma x a' b')
    | cPathP {ctx i a a0 a1 a' a0' a1'} :
        V2Matches ctx a a' → V2Matches ctx a0 a0' → V2Matches ctx a1 a1' →
        V2Matches ctx (.cPathP i a a0 a1) (.cPathP i a' a0' a1')
    | cGlue {ctx φ t e b t' e' b'} :
        V2Matches ctx t t' → V2Matches ctx e e' → V2Matches ctx b b' →
        V2Matches ctx (.cGlue φ t e b) (.cGlue φ t' e' b')
    -- Variables, zeta-expanded lets, and spine applications with declared implicit slots
    | varSame {ctx x} : V2Matches ctx (.var x) (.var x)
    | qvarSame {ctx m x} : V2Matches ctx (.qvar m x) (.qvar m x)
    | noImpVarSame {ctx x} : V2Matches ctx (.noImpVar x) (.var x)
    | noImpQVarSame {ctx m x} : V2Matches ctx (.noImpQVar m x) (.qvar m x)
    | letVarZeta {ctx x e outerEnv v1} :
        lookupLet x ctx.letEnv = some (e, outerEnv) →
        V2Matches { ctx with letEnv := outerEnv } e v1 →
        V2Matches ctx (.var x) v1
    | globalApp {ctx g v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.var g, v2Args) →
        collectSApp v1Expr = (.var g, v1Args) →
        memName g ctx.tctx = false →
        lookupLet g ctx.letEnv = none →
        V2ArgsMatch ctx (lookupMetaModes ctx.metaEnv ctx.curMod ctx.impMods g) v2Args v1Args →
        V2Matches ctx v2Expr v1Expr
    | qualGlobalApp {ctx m g v2Expr v1Expr v2Args v1Args} :
        collectV2App v2Expr = (.qvar m g, v2Args) →
        collectSApp v1Expr = (.qvar m g, v1Args) →
        V2ArgsMatch ctx (lookupQualMetaModes ctx.metaEnv m g) v2Args v1Args →
        V2Matches ctx v2Expr v1Expr
    | noImpApp {ctx f u f' u'} :
        V2Matches ctx f f' → V2Matches ctx u u' →
        V2Matches ctx (.app f u) (.app f' u')
    | recSelfCall {ctx rc v2Expr v2Args} :
        ctx.recCtx = some rc →
        collectV2App v2Expr = (.var rc.selfFn, v2Args) →
        hasRecArg rc.recVar v2Args = true →
        V2Matches ctx v2Expr (.var rc.ihVar)
    -- Core term constructors
    | tt {ctx} : V2Matches ctx .tt .tt
    | true {ctx} : V2Matches ctx .true .true
    | false {ctx} : V2Matches ctx .false .false
    | zero {ctx} : V2Matches ctx .zero .zero
    | succ {ctx t t'} : V2Matches ctx t t' → V2Matches ctx (.succ t) (.succ t')
    | inl {ctx t t'} : V2Matches ctx t t' → V2Matches ctx (.inl t) (.inl t')
    | inr {ctx t t'} : V2Matches ctx t t' → V2Matches ctx (.inr t) (.inr t')
    | nil {ctx} : V2Matches ctx .nil .nil
    | cons {ctx h t h' t'} : V2Matches ctx h h' → V2Matches ctx t t' →
        V2Matches ctx (.cons h t) (.cons h' t')
    | base {ctx} : V2Matches ctx .base .base
    | loop {ctx r} : V2Matches ctx (.loop r) (.loop r)
    | lam {ctx x A? body A' body'} :
        V2OptMatch ctx A? A' →
        V2Matches (ctx.bindVar x) body body' →
        V2Matches ctx (.lam x A? body) (.lam x A' body')
    | pair {ctx t u t' u'} : V2Matches ctx t t' → V2Matches ctx u u' →
        V2Matches ctx (.pair t u) (.pair t' u')
    | fst {ctx p p'} : V2Matches ctx p p' → V2Matches ctx (.fst p) (.fst p')
    | snd {ctx p p'} : V2Matches ctx p p' → V2Matches ctx (.snd p) (.snd p')
    | plam {ctx i t t'} : V2Matches ctx t t' → V2Matches ctx (.plam i t) (.plam i t')
    | papp {ctx p r p'} : V2Matches ctx p p' → V2Matches ctx (.papp p r) (.papp p' r)
    | ann {ctx t A t' A'} : V2Matches ctx t t' → V2Matches ctx A A' →
        V2Matches ctx (.ann t A) (.ann t' A')
    | abort {ctx} : V2Matches ctx .abort .abort
    | split {ctx φ t ψ u t' u'} : V2Matches ctx t t' → V2Matches ctx u u' →
        V2Matches ctx (.split φ t ψ u) (.split φ t' ψ u')
    | com {ctx i A r r' φ j t b A' t' b'} :
        V2Matches ctx A A' → V2Matches ctx t t' → V2Matches ctx b b' →
        V2Matches ctx (.com i A r r' φ j t b) (.com i A' r r' φ j t' b')
    | fhcom {ctx A r r' φ j t b A' t' b'} :
        V2Matches ctx A A' → V2Matches ctx t t' → V2Matches ctx b b' →
        V2Matches ctx (.fhcom A r r' φ j t b) (.fhcom A' r r' φ j t' b')
    | coe {ctx i A r r' b A' b'} :
        V2Matches ctx A A' → V2Matches ctx b b' →
        V2Matches ctx (.coe i A r r' b) (.coe i A' r r' b')
    | hcom {ctx A r r' φ j t b A' t' b'} :
        V2Matches ctx A A' → V2Matches ctx t t' → V2Matches ctx b b' →
        V2Matches ctx (.hcom A r r' φ j t b) (.hcom A' r r' φ j t' b')
    | glueTm {ctx φ T e t B a T' e' t' B' a'} :
        V2Matches ctx T T' → V2Matches ctx e e' → V2Matches ctx t t' →
        V2Matches ctx B B' → V2Matches ctx a a' →
        V2Matches ctx (.glueTm φ T e t B a) (.glueTm φ T' e' t' B' a')
    | unglue {ctx φ e B g e' B' g'} :
        V2Matches ctx e e' → V2Matches ctx B B' → V2Matches ctx g g' →
        V2Matches ctx (.unglue φ e B g) (.unglue φ e' B' g')
    -- Core eliminators (motive optional in V2)
    | emptyRec {ctx m? t x C' t'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx t t' →
        V2Matches ctx (.emptyRec m? t) (.emptyRec x C' t')
    | boolRec {ctx m? t u0 u1 x C' t' u0' u1'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx t t' → V2Matches ctx u0 u0' → V2Matches ctx u1 u1' →
        V2Matches ctx (.boolRec m? t u0 u1) (.boolRec x C' t' u0' u1')
    | natRec {ctx m? z k r s t x C' z' s' t'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx z z' → V2Matches ((ctx.bindVar k).bindVar r) s s' → V2Matches ctx t t' →
        V2Matches ctx (.natRec m? z k r s t) (.natRec x C' z' k r s' t')
    | sumRec {ctx m? a u b v t x C' u' v' t'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) u u' → V2Matches (ctx.bindVar b) v v' → V2Matches ctx t t' →
        V2Matches ctx (.sumRec m? a u b v t) (.sumRec x C' a u' b v' t')
    | listRec {ctx m? z h t r c xs x C' z' c' xs'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx z z' → V2Matches (((ctx.bindVar h).bindVar t).bindVar r) c c' →
        V2Matches ctx xs xs' →
        V2Matches ctx (.listRec m? z h t r c xs) (.listRec x C' z' h t r c' xs')
    | s1Rec {ctx m? b i l sc x C' b' l' sc'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx b b' → V2Matches ctx l l' → V2Matches ctx sc sc' →
        V2Matches ctx (.s1Rec m? b i l sc) (.s1Rec x C' b' i l' sc')
    -- Dual `let` lowering: sharing beta-redex OR zeta-expanded body
    | letBeta {ctx x ty? e body A' body' e'} :
        V2OptMatch ctx ty? A' →
        V2Matches ctx e e' →
        V2Matches (ctx.bindVar x) body body' →
        V2Matches ctx (.letIn x ty? e body) (.app (.lam x A' body') e')
    | letBetaAnn {ctx x ty? e body A' body' B' e'} :
        V2OptMatch ctx ty? A' →
        V2Matches ctx e e' →
        V2Matches (ctx.bindVar x) body body' →
        V2Matches ctx (.letIn x ty? e body) (.app (.ann (.lam x A' body') B') e')
    | letZeta {ctx x ty? e body v1} :
        V2Matches (ctx.bindLet x e) body v1 →
        V2Matches ctx (.letIn x ty? e body) v1
    -- Surface `match` lowered to exact corresponding core eliminators
    | matchBool {ctx sc m? u0 u1 x C' sc' u0' u1'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx sc sc' → V2Matches ctx u0 u0' → V2Matches ctx u1 u1' →
        V2Matches ctx (.matchExpr sc m? [(.pTrue, u0), (.pFalse, u1)]) (.boolRec x C' sc' u0' u1')
    | matchNat {ctx sc m? z k s x C' z' r s' sc'} {selfFn? : Option Name} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx z z' →
        V2Matches (((ctx.bindVar k).bindVar r).withRec (selfFn?.map fun fn => ⟨fn, k, r⟩)) s s' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pZero, z), (.pSucc k, s)]) (.natRec x C' z' k r s' sc')
    | matchSum {ctx sc m? a u b v x C' u' v' sc'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches (ctx.bindVar a) u u' → V2Matches (ctx.bindVar b) v v' → V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pInl a, u), (.pInr b, v)]) (.sumRec x C' a u' b v' sc')
    | matchList {ctx sc m? z h t c x C' z' r c' sc'} {selfFn? : Option Name} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx z z' →
        V2Matches ((((ctx.bindVar h).bindVar t).bindVar r).withRec (selfFn?.map fun fn => ⟨fn, t, r⟩)) c c' →
        V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pNil, z), (.pCons h t, c)]) (.listRec x C' z' h t r c' sc')
    | matchS1 {ctx sc m? b i l x C' b' l' sc'} :
        V2MotiveMatch ctx m? x C' →
        V2Matches ctx b b' → V2Matches ctx l l' → V2Matches ctx sc sc' →
        V2Matches ctx (.matchExpr sc m? [(.pBase, b), (.pLoop i, l)]) (.s1Rec x C' b' i l' sc')
end

/-- Peel parameter telescope on a declaration type (`params` + `retTy` ↔ nested `SExpr.pi`). -/
inductive V2ParamsTyMatch : ValCtx → List V2Param → V2Expr → SExpr → Prop where
  | nil {ctx retTy v1Ty} : V2Matches ctx retTy v1Ty → V2ParamsTyMatch ctx [] retTy v1Ty
  | cons {ctx p ps retTy A' B'} :
      V2Matches ctx p.ty A' →
      V2ParamsTyMatch (ctx.bindVar p.name) ps retTy B' →
      V2ParamsTyMatch ctx (p :: ps) retTy (.pi p.name A' B')

/-- Peel parameter telescope on a term-bodied `def` (`params` + `body` ↔ nested `SExpr.lam`). -/
inductive V2ParamsBodyMatch : ValCtx → List V2Param → V2Expr → SExpr → Prop where
  | nil {ctx body v1Body} : V2Matches ctx body v1Body → V2ParamsBodyMatch ctx [] body v1Body
  | cons {ctx p ps body A' body'} :
      V2Matches ctx p.ty A' →
      V2ParamsBodyMatch (ctx.bindVar p.name) ps body body' →
      V2ParamsBodyMatch ctx (p :: ps) body (.lam p.name A' body')

/-- Complete declaration-level correspondence: validates type skeleton for **all** declarations
    AND computational body skeleton for all term-bodied transparent `def` declarations
    (forbidding `isTacticBody = true` on transparent `def`). -/
def V2DeclMatches (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (d2 : V2Decl) (d1 : SDecl) : Prop :=
  let tyCtx : ValCtx := ⟨env, curMod, impMods, [], [], none, none⟩
  let bodyCtx : ValCtx := ⟨env, curMod, impMods, [], [], some d2.name, none⟩
  d2.kind = d1.kind ∧
  d2.name = d1.name ∧
  V2ParamsTyMatch tyCtx d2.params d2.retTy d1.ty ∧
  match d2.kind with
  | .axiomDecl => d2.body = none ∧ d1.body = none
  | .defDecl =>
      d2.isTacticBody = false ∧
      ∃ b2 b1, d2.body = some b2 ∧ d1.body = some b1 ∧ V2ParamsBodyMatch bodyCtx d2.params b2 b1
  | .opaqueDecl | .theoremDecl =>
      ∃ _b2 _b1, d2.body = some _b2 ∧ d1.body = some _b1

/-- Module-level 1-to-1 declaration list correspondence extending `metaEnv` in exact source order. -/
inductive V2DeclsMatch (curMod : ModName) (impMods : List ModName) :
    V2MetaEnv → List V2Decl → List SDecl → V2MetaEnv → Prop where
  | nil {env} : V2DeclsMatch curMod impMods env [] [] env
  | cons {env env' d2 d1 ds2 ds1} :
      V2DeclMatches env curMod impMods d2 d1 →
      V2DeclsMatch curMod impMods ({ mod := curMod, name := d2.name, modes := declModes d2 } :: env)
        ds2 ds1 env' →
      V2DeclsMatch curMod impMods env (d2 :: ds2) (d1 :: ds1) env'

def V2ModMatches (env : V2MetaEnv) (m2 : V2Module) (m1 : SModule) (env' : V2MetaEnv) : Prop :=
  m2.name = m1.name ∧
  m2.imports = m1.imports ∧
  V2DeclsMatch m2.name (m2.imports.map Prod.snd) env m2.decls m1.decls env'

/-! ## 4. Total Executable Validator (`checkV2ModMatches`) & Soundness Proof -/

inductive ValErr where
  | outOfFuel
  | stmtMismatch (decl : Name)
  | bodyMismatch (decl : Name)
  | tacticInTransparentDef (decl : Name)
  | moduleHeaderMismatch
  | declCountMismatch
  deriving DecidableEq, Repr

def checkMotive (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (m? : Option (Name × V2Expr)) (x : Name) (C' : SExpr) : Bool :=
  match m? with
  | none => true
  | some (mx, C) => nameEq mx x && chk (ctx.bindVar x) C C'

theorem checkMotive_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1)
    {ctx m? x C'} (h : checkMotive chk ctx m? x C' = true) :
    V2MotiveMatch ctx m? x C' := by
  cases m? with
  | none => exact .none
  | some p =>
      rcases p with ⟨mx, C⟩
      simp only [checkMotive, Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1; subst hx
      exact .some (hchk _ _ _ h.2)

def checkOpt (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx)
    (a? : Option V2Expr) (A' : SExpr) : Bool :=
  match a? with
  | none => true
  | some A => chk ctx A A'

theorem checkOpt_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1)
    {ctx a? A'} (h : checkOpt chk ctx a? A' = true) :
    V2OptMatch ctx a? A' := by
  cases a? with
  | none => exact .none
  | some A => exact .some (hchk _ _ _ h)

/-- Total fuel-bounded executable skeleton validator (`Bool`, strictly `[propext]`). -/
def checkV2Args (chk : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) :
    List BinderMode → List V2Expr → List SExpr → Bool
  | [], [], [] => true
  | .implicit :: ms, v2s, _ :: v1s => checkV2Args chk ctx ms v2s v1s
  | .explicit :: ms, a2 :: v2s, a1 :: v1s => chk ctx a2 a1 && checkV2Args chk ctx ms v2s v1s
  | [], a2 :: v2s, a1 :: v1s => chk ctx a2 a1 && checkV2Args chk ctx [] v2s v1s
  | _ :: _, [], [] => true
  | _, _, _ => false

theorem checkV2Args_sound {chk : ValCtx → V2Expr → SExpr → Bool}
    (hchk : ∀ ctx e v1, chk ctx e v1 = true → V2Matches ctx e v1)
    {ctx : ValCtx} :
    ∀ {ms : List BinderMode} {v2s : List V2Expr} {v1s : List SExpr},
      checkV2Args chk ctx ms v2s v1s = true → V2ArgsMatch ctx ms v2s v1s
  | [], [], [], _ => .nil
  | .implicit :: ms, v2s, _ :: v1s, h =>
      .skipImp (checkV2Args_sound hchk h)
  | .explicit :: ms, a2 :: v2s, a1 :: v1s, h => by
      simp only [checkV2Args, Bool.and_eq_true] at h
      exact .consExp (hchk _ _ _ h.1) (checkV2Args_sound hchk h.2)
  | [], a2 :: v2s, a1 :: v1s, h => by
      simp only [checkV2Args, Bool.and_eq_true] at h
      exact .consExtra (hchk _ _ _ h.1) (checkV2Args_sound hchk h.2)
  | _ :: _, [], [], _ => .dropTrailingModes
  | .implicit :: _, _ :: _, [], h => by cases h
  | .explicit :: _, [], _ :: _, h => by cases h
  | .explicit :: _, _ :: _, [], h => by cases h
  | [], [], _ :: _, h => by cases h
  | [], _ :: _, [], h => by cases h

/-- Stage 1: Direct structural, sugar, `let` beta-redex, and `match`-to-recursor checks
    (outer dispatch on `V2Expr` only, avoiding quadratic `V2Expr × SExpr` splitter blowup). -/
def checkV2Direct (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  match e with
  | .hole none => true
  | .hole (some _) => false
  | .empty => match v1 with | .empty => true | .cEmpty _ => true | _ => false
  | .unit => match v1 with | .unit => true | .cUnit _ => true | _ => false
  | .bool => match v1 with | .bool => true | .cBool _ => true | _ => false
  | .nat => match v1 with | .nat => true | .cNat _ => true | _ => false
  | .s1 => match v1 with | .s1 => true | .cS1 _ => true | _ => false
  | .u l => match v1 with | .u l' => decide (l = l') | .cU _ j' => decide (l = j') | _ => false
  | .el a => match v1 with | .el a' => go ctx a a' | _ => false
  | .lift a => match v1 with | .lift a' => go ctx a a' | _ => false
  | .sum A B => match v1 with
      | .sum A' B' => go ctx A A' && go ctx B B'
      | .cSum a b => go ctx A a && go ctx B b
      | _ => false
  | .list A => match v1 with
      | .list A' => go ctx A A'
      | .cList a => go ctx A a
      | _ => false
  | .pi _ x A B => match v1 with
      | .pi x' A' B' => nameEq x x' && go ctx A A' && go (ctx.bindVar x) B B'
      | .cPi x' a b => nameEq x x' && go ctx A a && go (ctx.bindVar x) B b
      | _ => false
  | .arrow A B => match v1 with
      | .pi x A' B' => go ctx A A' && go (ctx.bindVar x) B B'
      | .cPi x a b => go ctx A a && go (ctx.bindVar x) B b
      | _ => false
  | .sigma x A B => match v1 with
      | .sigma x' A' B' => nameEq x x' && go ctx A A' && go (ctx.bindVar x) B B'
      | .cSigma x' a b => nameEq x x' && go ctx A a && go (ctx.bindVar x) B b
      | _ => false
  | .prod A B => match v1 with
      | .sigma x A' B' => go ctx A A' && go (ctx.bindVar x) B B'
      | .cSigma x a b => go ctx A a && go (ctx.bindVar x) B b
      | _ => false
  | .pathP i A a0 a1 => match v1 with
      | .pathP i' A' a0' a1' => nameEq i i' && go ctx A A' && go ctx a0 a0' && go ctx a1 a1'
      | .cPathP i' a a0' a1' => nameEq i i' && go ctx A a && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .path A a0 a1 => match v1 with
      | .pathP _ A' a0' a1' => go ctx A A' && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .eqPath a0 a1 => match v1 with
      | .pathP _ _ a0' a1' => go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .glue φ T e' B => match v1 with
      | .glue φ' T' e'' B' => decide (φ = φ') && go ctx T T' && go ctx e' e'' && go ctx B B'
      | _ => false
  | .cEmpty l => match v1 with | .cEmpty l' => decide (l = l') | _ => false
  | .cUnit l => match v1 with | .cUnit l' => decide (l = l') | _ => false
  | .cBool l => match v1 with | .cBool l' => decide (l = l') | _ => false
  | .cNat l => match v1 with | .cNat l' => decide (l = l') | _ => false
  | .cS1 l => match v1 with | .cS1 l' => decide (l = l') | _ => false
  | .cU l j => match v1 with | .cU l' j' => decide (l = l') && decide (j = j') | _ => false
  | .cSum a b => match v1 with | .cSum a' b' => go ctx a a' && go ctx b b' | _ => false
  | .cList a => match v1 with | .cList a' => go ctx a a' | _ => false
  | .cPi x a b => match v1 with | .cPi x' a' b' => nameEq x x' && go ctx a a' && go (ctx.bindVar x) b b' | _ => false
  | .cSigma x a b => match v1 with | .cSigma x' a' b' => nameEq x x' && go ctx a a' && go (ctx.bindVar x) b b' | _ => false
  | .cPathP i a a0 a1 => match v1 with
      | .cPathP i' a' a0' a1' => nameEq i i' && go ctx a a' && go ctx a0 a0' && go ctx a1 a1'
      | _ => false
  | .cGlue φ t e' b => match v1 with
      | .cGlue φ' t' e'' b' => decide (φ = φ') && go ctx t t' && go ctx e' e'' && go ctx b b'
      | _ => false
  | .var x => match v1 with | .var x' => nameEq x x' | _ => false
  | .qvar m x => match v1 with | .qvar m' x' => modNameEq m m' && nameEq x x' | _ => false
  | .noImpVar x => match v1 with | .var x' => nameEq x x' | _ => false
  | .noImpQVar m x => match v1 with | .qvar m' x' => modNameEq m m' && nameEq x x' | _ => false
  | .tt => match v1 with | .tt => true | _ => false
  | .true => match v1 with | .true => true | _ => false
  | .false => match v1 with | .false => true | _ => false
  | .zero => match v1 with | .zero => true | _ => false
  | .succ t => match v1 with | .succ t' => go ctx t t' | _ => false
  | .inl t => match v1 with | .inl t' => go ctx t t' | _ => false
  | .inr t => match v1 with | .inr t' => go ctx t t' | _ => false
  | .nil => match v1 with | .nil => true | _ => false
  | .cons h t => match v1 with | .cons h' t' => go ctx h h' && go ctx t t' | _ => false
  | .base => match v1 with | .base => true | _ => false
  | .loop r => match v1 with | .loop r' => decide (r = r') | _ => false
  | .lam x A? body => match v1 with
      | .lam x' A' body' => nameEq x x' && checkOpt go ctx A? A' && go (ctx.bindVar x) body body'
      | _ => false
  | .app _ _ => false
  | .pair t u => match v1 with | .pair t' u' => go ctx t t' && go ctx u u' | _ => false
  | .fst p => match v1 with | .fst p' => go ctx p p' | _ => false
  | .snd p => match v1 with | .snd p' => go ctx p p' | _ => false
  | .plam i t => match v1 with | .plam i' t' => nameEq i i' && go ctx t t' | _ => false
  | .papp p r => match v1 with | .papp p' r' => decide (r = r') && go ctx p p' | _ => false
  | .ann t A => match v1 with | .ann t' A' => go ctx t t' && go ctx A A' | _ => false
  | .abort => match v1 with | .abort => true | _ => false
  | .split φ t ψ u => match v1 with
      | .split φ' t' ψ' u' => decide (φ = φ') && decide (ψ = ψ') && go ctx t t' && go ctx u u'
      | _ => false
  | .com i A r r' φ j t b => match v1 with
      | .com i' A' r0 r1 φ' j' t' b' =>
          nameEq i i' && nameEq j j' && decide (r = r0) && decide (r' = r1) &&
          decide (φ = φ') && go ctx A A' && go ctx t t' && go ctx b b'
      | _ => false
  | .fhcom A r r' φ j t b => match v1 with
      | .fhcom A' r0 r1 φ' j' t' b' =>
          nameEq j j' && decide (r = r0) && decide (r' = r1) &&
          decide (φ = φ') && go ctx A A' && go ctx t t' && go ctx b b'
      | _ => false
  | .coe i A r r' b => match v1 with
      | .coe i' A' r0 r1 b' => nameEq i i' && decide (r = r0) && decide (r' = r1) && go ctx A A' && go ctx b b'
      | _ => false
  | .hcom A r r' φ j t b => match v1 with
      | .hcom A' r0 r1 φ' j' t' b' =>
          nameEq j j' && decide (r = r0) && decide (r' = r1) &&
          decide (φ = φ') && go ctx A A' && go ctx t t' && go ctx b b'
      | _ => false
  | .glueTm φ T e' t B a => match v1 with
      | .glueTm φ' T' e'' t' B' a' =>
          decide (φ = φ') && go ctx T T' && go ctx e' e'' && go ctx t t' && go ctx B B' && go ctx a a'
      | _ => false
  | .unglue φ e' B g => match v1 with
      | .unglue φ' e'' B' g' => decide (φ = φ') && go ctx e' e'' && go ctx B B' && go ctx g g'
      | _ => false
  | .emptyRec m? t => match v1 with
      | .emptyRec x C' t' => checkMotive go ctx m? x C' && go ctx t t'
      | _ => false
  | .boolRec m? t u0 u1 => match v1 with
      | .boolRec x C' t' u0' u1' => checkMotive go ctx m? x C' && go ctx t t' && go ctx u0 u0' && go ctx u1 u1'
      | _ => false
  | .natRec m? z k r s t => match v1 with
      | .natRec x C' z' k' r' s' t' =>
          nameEq k k' && nameEq r r' && checkMotive go ctx m? x C' &&
          go ctx z z' && go ((ctx.bindVar k).bindVar r) s s' && go ctx t t'
      | _ => false
  | .sumRec m? a u b v t => match v1 with
      | .sumRec x C' a' u' b' v' t' =>
          nameEq a a' && nameEq b b' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) u u' && go (ctx.bindVar b) v v' && go ctx t t'
      | _ => false
  | .listRec m? z h t r c xs => match v1 with
      | .listRec x C' z' h' t' r' c' xs' =>
          nameEq h h' && nameEq t t' && nameEq r r' && checkMotive go ctx m? x C' &&
          go ctx z z' && go (((ctx.bindVar h).bindVar t).bindVar r) c c' && go ctx xs xs'
      | _ => false
  | .s1Rec m? b i l sc => match v1 with
      | .s1Rec x C' b' i' l' sc' =>
          nameEq i i' && checkMotive go ctx m? x C' && go ctx b b' && go ctx l l' && go ctx sc sc'
      | _ => false
  | .letIn x ty? e' body => match v1 with
      | .app (.lam x' A' body') e'' =>
          nameEq x x' && checkOpt go ctx ty? A' && go ctx e' e'' && go (ctx.bindVar x) body body'
      | .app (.ann (.lam x' A' body') _) e'' =>
          nameEq x x' && checkOpt go ctx ty? A' && go ctx e' e'' && go (ctx.bindVar x) body body'
      | _ => false
  | .matchExpr sc m? brs =>
      match brs, v1 with
      | [(.pTrue, u0), (.pFalse, u1)], .boolRec x C' sc' u0' u1' =>
          checkMotive go ctx m? x C' && go ctx sc sc' && go ctx u0 u0' && go ctx u1 u1'
      | [(.pZero, z), (.pSucc k, s)], .natRec x C' z' k' r s' sc' =>
          nameEq k k' && checkMotive go ctx m? x C' && go ctx z z' && go ctx sc sc' &&
          (go (((ctx.bindVar k).bindVar r).withRec none) s s' ||
            match ctx.selfFn? with
            | some fn => go (((ctx.bindVar k).bindVar r).withRec (some ⟨fn, k, r⟩)) s s'
            | none => false)
      | [(.pInl a, u), (.pInr b, v)], .sumRec x C' a' u' b' v' sc' =>
          nameEq a a' && nameEq b b' && checkMotive go ctx m? x C' &&
          go (ctx.bindVar a) u u' && go (ctx.bindVar b) v v' && go ctx sc sc'
      | [(.pNil, z), (.pCons h t, c)], .listRec x C' z' h' t' r c' sc' =>
          nameEq h h' && nameEq t t' && checkMotive go ctx m? x C' && go ctx z z' && go ctx sc sc' &&
          (go ((((ctx.bindVar h).bindVar t).bindVar r).withRec none) c c' ||
            match ctx.selfFn? with
            | some fn => go ((((ctx.bindVar h).bindVar t).bindVar r).withRec (some ⟨fn, t, r⟩)) c c'
            | none => false)
      | [(.pBase, b), (.pLoop i, l)], .s1Rec x C' b' i' l' sc' =>
          nameEq i i' && checkMotive go ctx m? x C' && go ctx b b' && go ctx l l' && go ctx sc sc'
      | _, _ => false

theorem checkV2Direct_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx : ValCtx} {e : V2Expr} {v1 : SExpr}
    (h : checkV2Direct go ctx e v1 = true) : V2Matches ctx e v1 := by
  cases e <;> simp only [checkV2Direct] at h
  -- Note: each arm splits only its 1–2 matching `v1` patterns!
  · split at h <;> first | exact .empty | exact .emptyCode | cases h
  · split at h <;> first | exact .unit | exact .unitCode | cases h
  · split at h <;> first | exact .bool | exact .boolCode | cases h
  · split at h <;> first | exact .nat | exact .natCode | cases h
  · split at h <;> first | exact .s1 | exact .s1Code | cases h
  · split at h
    · simp only [decide_eq_true_eq] at h; subst h; exact .u
    · simp only [decide_eq_true_eq] at h; subst h; exact .uCode
    · cases h
  · split at h
    · exact .el (ih _ _ _ h)
    · cases h
  · split at h
    · exact .lift (ih _ _ _ h)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .sum (ih _ _ _ h.1) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; exact .sumCode (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h
    · exact .list (ih _ _ _ h)
    · exact .listCode (ih _ _ _ h)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .pi (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .piCode (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .sigma (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .sigmaCode (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hi := nameEq_true_iff.mp h.1.1.1; subst hi
      exact .pathP (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      have hi := nameEq_true_iff.mp h.1.1.1; subst hi
      exact .pathPCode (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hφ, hT⟩, he⟩, hB⟩ := h; subst hφ
      exact .glue (ih _ _ _ hT) (ih _ _ _ he) (ih _ _ _ hB)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .arrow (ih _ _ _ h.1) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; exact .arrowCode (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .prod (ih _ _ _ h.1) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h; exact .prodCode (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .path (ih _ _ _ h.1.1) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; exact .eqPath (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h; · simp only [decide_eq_true_eq] at h; subst h; exact .cEmpty
    · cases h
  · split at h; · simp only [decide_eq_true_eq] at h; subst h; exact .cUnit
    · cases h
  · split at h; · simp only [decide_eq_true_eq] at h; subst h; exact .cBool
    · cases h
  · split at h; · simp only [decide_eq_true_eq] at h; subst h; exact .cNat
    · cases h
  · split at h; · simp only [decide_eq_true_eq] at h; subst h; exact .cS1
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact .cU
    · cases h
  · split at h; · simp only [Bool.and_eq_true] at h; exact .cSum (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h; · exact .cList (ih _ _ _ h)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .cPi (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .cSigma (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hi := nameEq_true_iff.mp h.1.1.1; subst hi
      exact .cPathP (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hφ, ht⟩, he⟩, hb⟩ := h; subst hφ
      exact .cGlue (ih _ _ _ ht) (ih _ _ _ he) (ih _ _ _ hb)
    · cases h
  · split at h; · have hx := nameEq_true_iff.mp h; subst hx; exact .varSame
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hm := modNameEq_true_iff.mp h.1; have hx := nameEq_true_iff.mp h.2
      subst hm; subst hx; exact .qvarSame
    · cases h
  · split at h; · have hx := nameEq_true_iff.mp h; subst hx; exact .noImpVarSame
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hm := modNameEq_true_iff.mp h.1; have hx := nameEq_true_iff.mp h.2
      subst hm; subst hx; exact .noImpQVarSame
    · cases h
  · split at h <;> first | exact .tt | cases h
  · split at h <;> first | exact .true | cases h
  · split at h <;> first | exact .false | cases h
  · split at h <;> first | exact .zero | cases h
  · split at h; · exact .succ (ih _ _ _ h)
    · cases h
  · split at h; · exact .inl (ih _ _ _ h)
    · cases h
  · split at h; · exact .inr (ih _ _ _ h)
    · cases h
  · split at h <;> first | exact .nil | cases h
  · split at h; · simp only [Bool.and_eq_true] at h; exact .cons (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h <;> first | exact .base | cases h
  · split at h; · simp only [decide_eq_true_eq] at h; subst h; exact .loop
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hx := nameEq_true_iff.mp h.1.1; subst hx
      exact .lam (checkOpt_sound ih h.1.2) (ih _ _ _ h.2)
    · cases h
  · cases h
  · split at h; · simp only [Bool.and_eq_true] at h; exact .pair (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h; · exact .fst (ih _ _ _ h)
    · cases h
  · split at h; · exact .snd (ih _ _ _ h)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h; have hi := nameEq_true_iff.mp h.1; subst hi
      exact .plam (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨hr, hp⟩ := h; subst hr
      exact .papp (ih _ _ _ hp)
    · cases h
  · split at h; · simp only [Bool.and_eq_true] at h; exact .ann (ih _ _ _ h.1) (ih _ _ _ h.2)
    · cases h
  · split at h <;> first | exact .abort | cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hφ, hψ⟩, ht⟩, hu⟩ := h; subst hφ; subst hψ
      exact .split (ih _ _ _ ht) (ih _ _ _ hu)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hr⟩, hr'⟩, hφ⟩, hA⟩, ht⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi; have hj := nameEq_true_iff.mp hj
      subst hi; subst hj; subst hr; subst hr'; subst hφ
      exact .com (ih _ _ _ hA) (ih _ _ _ ht) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hj, hr⟩, hr'⟩, hφ⟩, hA⟩, ht⟩, hb⟩ := h
      have hj := nameEq_true_iff.mp hj
      subst hj; subst hr; subst hr'; subst hφ
      exact .fhcom (ih _ _ _ hA) (ih _ _ _ ht) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hi, hr⟩, hr'⟩, hA⟩, hb⟩ := h
      have hi := nameEq_true_iff.mp hi
      subst hi; subst hr; subst hr'
      exact .coe (ih _ _ _ hA) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hj, hr⟩, hr'⟩, hφ⟩, hA⟩, ht⟩, hb⟩ := h
      have hj := nameEq_true_iff.mp hj
      subst hj; subst hr; subst hr'; subst hφ
      exact .hcom (ih _ _ _ hA) (ih _ _ _ ht) (ih _ _ _ hb)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hφ, hT⟩, he⟩, ht⟩, hB⟩, ha⟩ := h; subst hφ
      exact .glueTm (ih _ _ _ hT) (ih _ _ _ he) (ih _ _ _ ht) (ih _ _ _ hB) (ih _ _ _ ha)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hφ, he⟩, hB⟩, hg⟩ := h; subst hφ
      exact .unglue (ih _ _ _ he) (ih _ _ _ hB) (ih _ _ _ hg)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .emptyRec (checkMotive_sound ih h.1) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .boolRec (checkMotive_sound ih h.1.1.1) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hk := nameEq_true_iff.mp h.1.1.1.1.1; have hr := nameEq_true_iff.mp h.1.1.1.1.2
      subst hk; subst hr
      exact .natRec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1.1; have hb := nameEq_true_iff.mp h.1.1.1.1.2
      subst ha; subst hb
      exact .sumRec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hh := nameEq_true_iff.mp h.1.1.1.1.1.1
      have ht := nameEq_true_iff.mp h.1.1.1.1.1.2
      have hr := nameEq_true_iff.mp h.1.1.1.1.2
      subst hh; subst ht; subst hr
      exact .listRec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hi := nameEq_true_iff.mp h.1.1.1.1; subst hi
      exact .s1Rec (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1.1; subst hx
      exact .letBeta (checkOpt_sound ih h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true] at h
      have hx := nameEq_true_iff.mp h.1.1.1; subst hx
      exact .letBetaAnn (checkOpt_sound ih h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact .matchBool (checkMotive_sound ih h.1.1.1) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have hk := nameEq_true_iff.mp h.1.1.1.1; subst hk
      cases h.2 with
      | inl hNoRec =>
          exact .matchNat (selfFn? := none) (checkMotive_sound ih h.1.1.1.2)
            (ih _ _ _ h.1.1.2) (ih _ _ _ hNoRec) (ih _ _ _ h.1.2)
      | inr hRec =>
          cases hfn : ctx.selfFn? with
          | none => rw [hfn] at hRec; cases hRec
          | some fn =>
              rw [hfn] at hRec
              exact .matchNat (selfFn? := some fn) (checkMotive_sound ih h.1.1.1.2)
                (ih _ _ _ h.1.1.2) (ih _ _ _ hRec) (ih _ _ _ h.1.2)
    · simp only [Bool.and_eq_true] at h
      have ha := nameEq_true_iff.mp h.1.1.1.1.1; have hb := nameEq_true_iff.mp h.1.1.1.1.2
      subst ha; subst hb
      exact .matchSum (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      have hh := nameEq_true_iff.mp h.1.1.1.1.1; have ht := nameEq_true_iff.mp h.1.1.1.1.2
      subst hh; subst ht
      cases h.2 with
      | inl hNoRec =>
          exact .matchList (selfFn? := none) (checkMotive_sound ih h.1.1.1.2)
            (ih _ _ _ h.1.1.2) (ih _ _ _ hNoRec) (ih _ _ _ h.1.2)
      | inr hRec =>
          cases hfn : ctx.selfFn? with
          | none => rw [hfn] at hRec; cases hRec
          | some fn =>
              rw [hfn] at hRec
              exact .matchList (selfFn? := some fn) (checkMotive_sound ih h.1.1.1.2)
                (ih _ _ _ h.1.1.2) (ih _ _ _ hRec) (ih _ _ _ h.1.2)
    · simp only [Bool.and_eq_true] at h
      have hi := nameEq_true_iff.mp h.1.1.1.1; subst hi
      exact .matchS1 (checkMotive_sound ih h.1.1.1.2) (ih _ _ _ h.1.1.2) (ih _ _ _ h.1.2) (ih _ _ _ h.2)
    · cases h
  · rename_i nm?
    cases nm? with
    | none => exact .wildcard
    | some _ => cases h

/-- Stage 2: Zeta-expanded `let` binding & variable lookup. -/
def checkV2LetZeta (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  match e with
  | .letIn x _ e' body => go (ctx.bindLet x e') body v1
  | .var x =>
      match lookupLet x ctx.letEnv with
      | some (e', outerEnv) => go { ctx with letEnv := outerEnv } e' v1
      | none => false
  | _ => false

theorem checkV2LetZeta_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx : ValCtx} {e : V2Expr} {v1 : SExpr}
    (h : checkV2LetZeta go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2LetZeta at h
  split at h
  · exact .letZeta (ih _ _ _ h)
  · rename_i x
    cases hl : lookupLet x ctx.letEnv with
    | none => rw [hl] at h; cases h
    | some p => rw [hl] at h; exact .letVarZeta hl (ih _ _ _ h)
  · cases h

/-- Stage 3: Global implicit-slot spine application, structural self-call, or ordinary app. -/
def checkV2AppSpine (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  let globalOk : Bool :=
    match collectV2App e, collectSApp v1 with
    | (.var g, v2Args), (.var g', v1Args) =>
        nameEq g g' && !memName g ctx.tctx && (lookupLet g ctx.letEnv).isNone &&
        checkV2Args go ctx (lookupMetaModes ctx.metaEnv ctx.curMod ctx.impMods g) v2Args v1Args
    | (.qvar m g, v2Args), (.qvar m' g', v1Args) =>
        modNameEq m m' && nameEq g g' &&
        checkV2Args go ctx (lookupQualMetaModes ctx.metaEnv m g) v2Args v1Args
    | _, _ => false
  let recOk : Bool :=
    match ctx.recCtx, collectV2App e, v1 with
    | some rc, (.var g, v2Args), .var v1Name =>
        nameEq g rc.selfFn && nameEq v1Name rc.ihVar && hasRecArg rc.recVar v2Args
    | _, _, _ => false
  let appOk : Bool :=
    match e, v1 with
    | .app f u, .app f' u' => go ctx f f' && go ctx u u'
    | _, _ => false
  globalOk || recOk || appOk

theorem checkV2AppSpine_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx : ValCtx} {e : V2Expr} {v1 : SExpr}
    (h : checkV2AppSpine go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2AppSpine at h
  simp only [Bool.or_eq_true] at h
  rcases h with (hGlob | hRec) | hApp
  · cases hC2 : collectV2App e with
    | mk hd2 v2Args =>
      cases hC1 : collectSApp v1 with
      | mk hd1 v1Args =>
        rw [hC2, hC1] at hGlob
        cases hd2 <;> cases hd1 <;> simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hGlob
        all_goals try exact False.elim (Bool.false_ne_true hGlob)
        · have hg := nameEq_true_iff.mp hGlob.1.1.1; subst hg
          exact .globalApp hC2 hC1 hGlob.1.1.2 hGlob.1.2 (checkV2Args_sound ih hGlob.2)
        · have hm := modNameEq_true_iff.mp hGlob.1.1; have hg := nameEq_true_iff.mp hGlob.1.2
          subst hm; subst hg
          exact .qualGlobalApp hC2 hC1 (checkV2Args_sound ih hGlob.2)
  · cases hrc : ctx.recCtx with
    | none => rw [hrc] at hRec; cases hRec
    | some rc =>
      cases hC2 : collectV2App e with
      | mk hd2 v2Args =>
        rw [hrc, hC2] at hRec
        cases hd2 with
        | var g =>
            cases v1 with
            | var v1Name =>
                simp only [Bool.and_eq_true] at hRec
                have hg := nameEq_true_iff.mp hRec.1.1
                have hv := nameEq_true_iff.mp hRec.1.2
                subst hg; subst hv
                exact .recSelfCall hrc hC2 hRec.2
            | _ => cases hRec
        | _ => cases hRec
  · cases e with
    | app f u =>
        cases v1 with
        | app f' u' =>
            simp only [Bool.and_eq_true] at hApp
            exact .noImpApp (ih _ _ _ hApp.1) (ih _ _ _ hApp.2)
        | _ => cases hApp
    | _ => cases hApp

/-- Stage 4: Structural `El`, `lift`, and bidirectional `.ann` wrapper stripping. -/
def checkV2Wrap (go : ValCtx → V2Expr → SExpr → Bool) (ctx : ValCtx) (e : V2Expr) (v1 : SExpr) : Bool :=
  match v1 with
  | .el inner => go ctx e inner
  | .lift inner => go ctx e inner
  | .ann inner _ => go ctx e inner
  | _ => false

theorem checkV2Wrap_sound {go : ValCtx → V2Expr → SExpr → Bool}
    (ih : ∀ ctx e v1, go ctx e v1 = true → V2Matches ctx e v1)
    {ctx : ValCtx} {e : V2Expr} {v1 : SExpr}
    (h : checkV2Wrap go ctx e v1 = true) : V2Matches ctx e v1 := by
  unfold checkV2Wrap at h
  split at h
  · exact .elWrap (ih _ _ _ h)
  · exact .liftWrap (ih _ _ _ h)
  · exact .annWrap (ih _ _ _ h)
  · cases h

/-- Total structural skeleton validator (`fuel` guarantees termination with zero `Classical.choice`). -/
def checkV2Matches : Nat → ValCtx → V2Expr → SExpr → Bool
  | 0, _, _, _ => false
  | fuel + 1, ctx, e, v1 =>
      let go := checkV2Matches fuel
      checkV2Direct go ctx e v1 || checkV2LetZeta go ctx e v1 ||
      checkV2AppSpine go ctx e v1 || checkV2Wrap go ctx e v1

theorem checkV2Matches_sound :
    ∀ {fuel : Nat} {ctx : ValCtx} {e : V2Expr} {v1 : SExpr},
      checkV2Matches fuel ctx e v1 = true → V2Matches ctx e v1
  | 0, _, _, _, h => by cases h
  | fuel + 1, ctx, e, v1, h => by
      have ih : ∀ ctx' e' v1', checkV2Matches fuel ctx' e' v1' = true → V2Matches ctx' e' v1' :=
        fun _ _ _ hx => checkV2Matches_sound hx
      simp only [checkV2Matches, Bool.or_eq_true] at h
      rcases h with ((h1 | h2) | h3) | h4
      · exact checkV2Direct_sound ih h1
      · exact checkV2LetZeta_sound ih h2
      · exact checkV2AppSpine_sound ih h3
      · exact checkV2Wrap_sound ih h4

/-! ## 5. Declaration & Module Validators + `checkV2ModCore_sound` -/

def checkV2ParamsTy (fuel : Nat) (ctx : ValCtx) : List V2Param → V2Expr → SExpr → Bool
  | [], retTy, v1Ty => checkV2Matches fuel ctx retTy v1Ty
  | p :: ps, retTy, .pi x A' B' =>
      nameEq p.name x && checkV2Matches fuel ctx p.ty A' &&
      checkV2ParamsTy fuel (ctx.bindVar p.name) ps retTy B'
  | _ :: _, _, _ => false

theorem checkV2ParamsTy_sound {fuel : Nat} :
    ∀ {ctx : ValCtx} {ps : List V2Param} {retTy : V2Expr} {v1Ty : SExpr},
      checkV2ParamsTy fuel ctx ps retTy v1Ty = true → V2ParamsTyMatch ctx ps retTy v1Ty
  | _, [], _, _, h => .nil (checkV2Matches_sound h)
  | ctx, p :: ps, retTy, v1Ty, h => by
      cases v1Ty with
      | pi x A' B' =>
          simp only [checkV2ParamsTy, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1.1; subst hx
          exact .cons (checkV2Matches_sound h.1.2) (checkV2ParamsTy_sound h.2)
      | _ => simp only [checkV2ParamsTy] at h; cases h

def checkV2ParamsBody (fuel : Nat) (ctx : ValCtx) : List V2Param → V2Expr → SExpr → Bool
  | [], body, v1Body => checkV2Matches fuel ctx body v1Body
  | p :: ps, body, .lam x A' body' =>
      nameEq p.name x && checkV2Matches fuel ctx p.ty A' &&
      checkV2ParamsBody fuel (ctx.bindVar p.name) ps body body'
  | _ :: _, _, _ => false

theorem checkV2ParamsBody_sound {fuel : Nat} :
    ∀ {ctx : ValCtx} {ps : List V2Param} {body : V2Expr} {v1Body : SExpr},
      checkV2ParamsBody fuel ctx ps body v1Body = true → V2ParamsBodyMatch ctx ps body v1Body
  | _, [], _, _, h => .nil (checkV2Matches_sound h)
  | ctx, p :: ps, body, v1Body, h => by
      cases v1Body with
      | lam x A' body' =>
          simp only [checkV2ParamsBody, Bool.and_eq_true] at h
          have hx := nameEq_true_iff.mp h.1.1; subst hx
          exact .cons (checkV2Matches_sound h.1.2) (checkV2ParamsBody_sound h.2)
      | _ => simp only [checkV2ParamsBody] at h; cases h

def checkV2DeclMatches (fuel : Nat) (env : V2MetaEnv) (curMod : ModName) (impMods : List ModName)
    (d2 : V2Decl) (d1 : SDecl) : Except ValErr Unit :=
  if !(d2.kind == d1.kind && nameEq d2.name d1.name) then
    .error (.stmtMismatch d2.name)
  else
    let tyCtx : ValCtx := ⟨env, curMod, impMods, [], [], none, none⟩
    let bodyCtx : ValCtx := ⟨env, curMod, impMods, [], [], some d2.name, none⟩
    if !checkV2ParamsTy fuel tyCtx d2.params d2.retTy d1.ty then
      .error (.stmtMismatch d2.name)
    else
      match d2.kind with
      | .axiomDecl =>
          match d2.body, d1.body with
          | none, none => .ok ()
          | _, _ => .error (.bodyMismatch d2.name)
      | .defDecl =>
          if d2.isTacticBody then
            .error (.tacticInTransparentDef d2.name)
          else
            match d2.body, d1.body with
            | some b2, some b1 =>
                if checkV2ParamsBody fuel bodyCtx d2.params b2 b1 then .ok ()
                else .error (.bodyMismatch d2.name)
            | _, _ => .error (.bodyMismatch d2.name)
      | .opaqueDecl | .theoremDecl =>
          match d2.body, d1.body with
          | some _, some _ => .ok ()
          | _, _ => .error (.bodyMismatch d2.name)

theorem checkV2DeclMatches_sound {fuel : Nat} {env : V2MetaEnv} {curMod : ModName}
    {impMods : List ModName} {d2 : V2Decl} {d1 : SDecl}
    (h : checkV2DeclMatches fuel env curMod impMods d2 d1 = .ok ()) :
    V2DeclMatches env curMod impMods d2 d1 := by
  unfold checkV2DeclMatches at h
  dsimp only at h
  cases hHdr : (d2.kind == d1.kind && nameEq d2.name d1.name) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
      have hKind : d2.kind = d1.kind := hHdr.1
      have hName : d2.name = d1.name := nameEq_true_iff.mp hHdr.2
      cases hTy : checkV2ParamsTy fuel ⟨env, curMod, impMods, [], [], none, none⟩ d2.params d2.retTy d1.ty with
      | false => rw [hTy] at h; cases h
      | true =>
          rw [hTy] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          refine ⟨hKind, hName, checkV2ParamsTy_sound hTy, ?_⟩
          cases hk : d2.kind with
          | axiomDecl =>
              rw [hk] at h
              cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
              exact ⟨rfl, rfl⟩
          | defDecl =>
              rw [hk] at h
              cases ht : d2.isTacticBody with
              | true => rw [ht] at h; cases h
              | false =>
                  rw [ht] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                  cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
                  rename_i b2 b1
                  dsimp only at h
                  cases hBody : checkV2ParamsBody fuel ⟨env, curMod, impMods, [], [], some d2.name, none⟩ d2.params b2 b1 with
                  | false => rw [hBody] at h; cases h
                  | true => exact ⟨rfl, b2, b1, rfl, rfl, checkV2ParamsBody_sound hBody⟩
          | opaqueDecl =>
              rw [hk] at h
              cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
              exact ⟨_, _, rfl, rfl⟩
          | theoremDecl =>
              rw [hk] at h
              cases hb2 : d2.body <;> cases hb1 : d1.body <;> rw [hb2, hb1] at h <;> try cases h
              exact ⟨_, _, rfl, rfl⟩

def checkV2DeclsMatches (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    V2MetaEnv → List V2Decl → List SDecl → Except ValErr V2MetaEnv
  | env, [], [] => .ok env
  | env, d2 :: ds2, d1 :: ds1 => do
      checkV2DeclMatches fuel env curMod impMods d2 d1
      checkV2DeclsMatches fuel curMod impMods
        ({ mod := curMod, name := d2.name, modes := declModes d2 } :: env) ds2 ds1
  | _, _, _ => .error .declCountMismatch

theorem checkV2DeclsMatches_sound {fuel : Nat} {curMod : ModName} {impMods : List ModName} :
    ∀ {env env' : V2MetaEnv} {ds2 : List V2Decl} {ds1 : List SDecl},
      checkV2DeclsMatches fuel curMod impMods env ds2 ds1 = .ok env' →
      V2DeclsMatch curMod impMods env ds2 ds1 env'
  | _, _, [], [], h => by
      simp only [checkV2DeclsMatches, Except.ok.injEq] at h
      subst h; exact .nil
  | _, _, d2 :: ds2, d1 :: ds1, h => by
      simp only [checkV2DeclsMatches] at h
      obtain ⟨u, hu, hrest⟩ := except_bind_ok h
      cases u
      exact .cons (checkV2DeclMatches_sound hu) (checkV2DeclsMatches_sound hrest)
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by
      simp only [checkV2DeclsMatches] at h; cases h

def checkV2ModMatches (fuel : Nat) (env : V2MetaEnv) (m2 : V2Module) (m1 : SModule) :
    Except ValErr V2MetaEnv :=
  if !(modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) then
    .error .moduleHeaderMismatch
  else
    checkV2DeclsMatches fuel m2.name (m2.imports.map Prod.snd) env m2.decls m1.decls

theorem checkV2ModMatches_sound {fuel : Nat} {env env' : V2MetaEnv} {m2 : V2Module} {m1 : SModule}
    (h : checkV2ModMatches fuel env m2 m1 = .ok env') :
    V2ModMatches env m2 m1 env' := by
  unfold checkV2ModMatches at h
  cases hHdr : (modNameEq m2.name m1.name && decide (m2.imports = m1.imports)) with
  | false => rw [hHdr] at h; cases h
  | true =>
      rw [hHdr] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
      exact ⟨modNameEq_true_iff.mp hHdr.1, hHdr.2, checkV2DeclsMatches_sound h⟩

/-! ## 6. Bounded Certifying Pipeline Soundness (`checkV2ModCore_sound`) -/

inductive V2CertErr where
  | valErr (err : ValErr)
  | frontErr (err : FrontErr)
  deriving DecidableEq, Repr

/-- Check one `V1` declaration list directly via mainline `elabDecl` + `checkDecl`,
    preserving `SigWf` and `ElaboratesDecl` strictly within `[propext, Quot.sound]`. -/
def checkSDeclsCore (fuel : Nat) (curMod : ModName) (impMods : List ModName) :
    Sig → List SymEntry → List SDecl → Except FrontErr (Sig × List SymEntry × List (SDecl × Decl))
  | S, syms, [] => .ok (S, syms, [])
  | S, syms, sd :: rest => do
      let coreDecl ← elabDecl syms curMod impMods sd
      match checkDecl fuel S coreDecl with
      | .error kerr => .error (.kernelError sd.span curMod sd.name kerr)
      | .outOfFuel st => .error (.kernelOutOfFuel sd.span curMod sd.name st)
      | .ok () => do
          let entry : SymEntry := ⟨curMod, sd.name, S.len, sd.kind⟩
          let (S', syms', pairs) ← checkSDeclsCore fuel curMod impMods (S.snoc coreDecl) (entry :: syms) rest
          .ok (S', syms', (sd, coreDecl) :: pairs)

theorem checkSDeclsCore_sound {fuel : Nat} {curMod : ModName} {impMods : List ModName} :
    ∀ {S S' : Sig} {syms syms' : List SymEntry} {ds : List SDecl} {pairs : List (SDecl × Decl)},
      SigWf S →
      checkSDeclsCore fuel curMod impMods S syms ds = .ok (S', syms', pairs) →
      SigWf S' ∧
      pairs.map Prod.fst = ds ∧
      (∀ p ∈ pairs, ∃ symsB, ElaboratesDecl symsB curMod impMods p.1 p.2)
  | S, S', _, _, [], pairs, hWf, h => by
      simp only [checkSDeclsCore, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, rfl⟩ := h
      exact ⟨hWf, rfl, fun _ hm => nomatch hm⟩
  | S, S', syms, syms', sd :: rest, pairs, hWf, h => by
      simp only [checkSDeclsCore] at h
      obtain ⟨coreDecl, hElab, h1⟩ := except_bind_ok h
      cases hChk : checkDecl fuel S coreDecl with
      | error _ => rw [hChk] at h1; cases h1
      | outOfFuel _ => rw [hChk] at h1; cases h1
      | ok u =>
          cases u
          rw [hChk] at h1
          obtain ⟨res, hRest, hEnd⟩ := except_bind_ok h1
          rcases res with ⟨S1, syms1, ps1⟩
          simp only [Except.ok.injEq, Prod.mk.injEq] at hEnd
          obtain ⟨rfl, rfl, rfl⟩ := hEnd
          have hWf1 := checkDecl_sound hWf fuel coreDecl hChk
          obtain ⟨hWf', hMap, hElabs⟩ := checkSDeclsCore_sound hWf1 hRest
          refine ⟨hWf', by simp [hMap], ?_⟩
          intro p hp
          cases List.mem_cons.mp hp with
          | inl heq => subst heq; exact ⟨syms, elabDecl_sound hElab⟩
          | inr htail => exact hElabs p htail

/-- Certifying check of a candidate `V1` module `m1` against its authored `V2` module `m2`,
    independent of how `m1` was produced by an untrusted elaborator. -/
def checkV2ModCore (fuel : Nat) (env : V2MetaEnv) (S : Sig) (syms : List SymEntry)
    (m2 : V2Module) (m1 : SModule) :
    Except V2CertErr (V2MetaEnv × Sig × List SymEntry × List (SDecl × Decl)) := do
  let env' ← (checkV2ModMatches fuel env m2 m1).mapError V2CertErr.valErr
  let (S', syms', pairs) ←
    (checkSDeclsCore fuel m1.name (m1.imports.map Prod.snd) S syms m1.decls).mapError V2CertErr.frontErr
  .ok (env', S', syms', pairs)

/-- **PoC 7 End-to-End Certifying Soundness Theorem (`[propext, Quot.sound]`):**
    Regardless of what untrusted elaborator/unifier/tactic produced `m1`, whenever
    `checkV2ModCore` accepts `(m2, m1)` over a well-formed base signature `S`:
    1. `V2ModMatches env m2 m1 env'` (every declaration's type skeleton AND every
       term-bodied `def`'s computational body skeleton match `m2`, zero `?h` holes),
    2. `SigWf S'` (the resulting core signature is derivable in `Feijoa.Rules`), and
    3. Every declaration in `m1` appears in exact order and satisfies `ElaboratesDecl`. -/
theorem checkV2ModCore_sound {fuel : Nat} {env env' : V2MetaEnv} {S S' : Sig}
    {syms syms' : List SymEntry} {m2 : V2Module} {m1 : SModule} {pairs : List (SDecl × Decl)}
    (hWf : SigWf S)
    (h : checkV2ModCore fuel env S syms m2 m1 = .ok (env', S', syms', pairs)) :
    V2ModMatches env m2 m1 env' ∧
    SigWf S' ∧
    pairs.map Prod.fst = m1.decls ∧
    (∀ p ∈ pairs, ∃ symsB, ElaboratesDecl symsB m1.name (m1.imports.map Prod.snd) p.1 p.2) := by
  unfold checkV2ModCore at h
  obtain ⟨env1, hVal, h1⟩ := except_bind_ok h
  obtain ⟨res, hCore, h2⟩ := except_bind_ok h1
  rcases res with ⟨S1, syms1, ps1⟩
  simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
  cases hVal' : checkV2ModMatches fuel env m2 m1 with
  | error _ => rw [hVal'] at hVal; cases hVal
  | ok ev =>
      rw [hVal'] at hVal
      simp only [Except.mapError, Except.ok.injEq] at hVal
      subst hVal
      cases hCore' : checkSDeclsCore fuel m1.name (m1.imports.map Prod.snd) S syms m1.decls with
      | error _ => rw [hCore'] at hCore; cases hCore
      | ok res' =>
          rw [hCore'] at hCore
          simp only [Except.mapError, Except.ok.injEq] at hCore
          subst hCore
          obtain ⟨hSig', hMap, hEl⟩ := checkSDeclsCore_sound hWf hCore'
          exact ⟨checkV2ModMatches_sound hVal', hSig', hMap, hEl⟩

#print axioms checkV2ModMatches_sound
#print axioms checkV2ModCore_sound

end Feijoa.Experiments.V2Elab
