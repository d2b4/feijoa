import Feijoa.Frontend.Resolve.Graph

/-!
# Surface AST (`Feijoa.Frontend.Surface.AST`)

Factored surface abstract syntax tree (ADR-15, PoC 7 refinement):
- Groups nullary core leaves into `SurfaceLeaf`, unary pass-throughs into
  `SurfaceUnOp`, and binary pass-throughs into `SurfaceBinOp`, cutting validator and
  elaboration-IR boilerplate by `~2.5×` while preserving 100% of `F1`–`F5c` syntax.
- Adds ergonomic surface forms: parameter telescopes (`(x : A)`, `{A : U 0}`),
  non-dependent `A -> B` / `A * B`, `Path A a0 a1` / `a = b`, `@f` explicit
  override, optional lambda domain annotations, optional eliminator motives,
  `let x (: A)? := e in body`, `match scrut (return (x. C))? with ... end`,
  `by { ... }` batch tactic blocks, anonymous `_`, and named holes `?h`.

All definitions stay strictly on `Name := List Char` (zero `String`, zero `partial`).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-- Parameter binder visibility (`(x : A)`, `{x : A}` or the instance binder `[x : A]`). An
    instance argument is not written at a call site: the elaborator fills it with a hypothesis in
    scope or a parent projection of one (ADR-19, `docs/design/instance-args.md`), and the validator
    admits only such fills (`SurfaceInstFill`). `f {{e}}` passes it explicitly. -/
inductive BinderMode where
  | explicit
  | implicit
  | inst
  deriving DecidableEq, Repr

/-- Nullary core leaf types, universe codes, and term constructors. -/
inductive SurfaceLeaf where
  | empty | unit | bool | nat | s1
  | u (l : SLvl)
  | cEmpty (l : SLvl) | cUnit (l : SLvl) | cBool (l : SLvl) | cNat (l : SLvl) | cS1 (l : SLvl)
  | cU (l j : SLvl)
  | tt | true | false | zero | nil | base | north | south | abort
  | natLit (k : Nat)
  | loop (r : SDim)
  deriving DecidableEq, Repr

/-- Unary pass-through core type/term constructors. -/
inductive SurfaceUnOp where
  | el | lift | list | cList | susp | cSusp | trunc | cTrunc | inTrunc | quotIn
  | inlP | inrP
  | succ | inl | inr | fst | snd
  | papp (r : SDim)
  | merid (r : SDim)
  | idIn (φ : SCof)
  /-- `{{e}}`: an explicit instance argument. It is not a core constructor: it occurs only as an
      argument at an instance slot, where `SurfaceArgsMatch.consInst` matches `e` itself. -/
  | instArg
  deriving DecidableEq, Repr

/-- Binary pass-through core type/term constructors. -/
inductive SurfaceBinOp where
  | sum | cSum | cons | pair | ann
  | squash (r : SDim)
  deriving DecidableEq, Repr

/-- Surface `match` branch pattern across all `F1`–`F5` inductive/HIT types. -/
inductive SurfacePat where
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
  inductive SurfaceTactic where
    | intro (names : List Name)
    | introDim (i : Name)
    | exact (e : SurfaceExpr)
    | refine (e : SurfaceExpr)
    | apply (e : SurfaceExpr)
    | rfl
    | sym
    | trans (mid : SurfaceExpr)
    | ap (fn : SurfaceExpr)
    | splitGoal
    | cases (x : Name)
    | induction (x : Name)
    | rewrite (rev : Bool) (p : SurfaceExpr)
    /-- `ring C`: prove a commutative-ring identity, `C : IsCommutativeRing plus mult z o neg`;
        `ring F, h1, ..., hk`: a field identity, `F : IsDecField plus mult z o neg inv`, where
        each `hj : Path A t z -> Empty` lets `inv t` cancel against `t`. -/
    | ring (C : SurfaceExpr) (hyps : List SurfaceExpr)
    /-- `linarith OF`: prove `t < s`, `t ≤ s`, `t = s` or `Empty` by linear arithmetic over an
        ordered field `OF : IsOrderedField plus mult z o neg inv le lt` from the hypotheses in
        scope; `linarith OF, e1, ..., ek` also uses the terms `ej`. -/
    | linarith (OF : SurfaceExpr) (hyps : List SurfaceExpr)

  /-- Factored surface expression (`~33` constructors vs. `66` unfactored). -/
  inductive SurfaceExpr where
    | leaf (k : SurfaceLeaf)
    | unOp (op : SurfaceUnOp) (a : SurfaceExpr)
    | binOp (op : SurfaceBinOp) (a b : SurfaceExpr)
    -- Variables & `@f` implicit-suppression override (optional explicit `.{l1, ...}` levels)
    | var (name : Name) (lvls? : Option (List SLvl) := none)
    | qvar (mod : ModName) (name : Name) (lvls? : Option (List SLvl) := none)
    | noImpVar (name : Name) (lvls? : Option (List SLvl) := none)
    | noImpQVar (mod : ModName) (name : Name) (lvls? : Option (List SLvl) := none)
    -- Dependent & non-dependent type/path formers
    | pi (mode : BinderMode) (x : Name) (A B : SurfaceExpr)
    | sigma (x : Name) (A B : SurfaceExpr)
    | pathP (i : Name) (A a0 a1 : SurfaceExpr)
    | cPi (x : Name) (a b : SurfaceExpr)
    | cSigma (x : Name) (a b : SurfaceExpr)
    | cPathP (i : Name) (a a0 a1 : SurfaceExpr)
    | id (A a0 a1 : SurfaceExpr)
    | cId (a a0 a1 : SurfaceExpr)
    | quot (A : SurfaceExpr) (x y : Name) (R : SurfaceExpr)
    | cQuot (a : SurfaceExpr) (x y : Name) (r : SurfaceExpr)
    | quotEq (a0 a1 rel : SurfaceExpr) (r : SDim)
    | quotTrunc (x y p q : SurfaceExpr) (r s : SDim)
    | pushout (A B C f g : SurfaceExpr)
    | cPushout (a b c f g : SurfaceExpr)
    | glueP (f? g? : Option SurfaceExpr) (c : SurfaceExpr) (r : SDim)
    | arrow (A B : SurfaceExpr)
    | prod (A B : SurfaceExpr)
    | path (A a0 a1 : SurfaceExpr)
    | eqPath (a0 a1 : SurfaceExpr)
    -- Functions, applications, paths
    | lam (x : Name) (A? : Option SurfaceExpr) (body : SurfaceExpr)
    | app (f u : SurfaceExpr)
    | plam (i : Name) (body : SurfaceExpr)
    -- Cubical operations & Glue
    | split (φ : SCof) (t : SurfaceExpr) (ψ : SCof) (u : SurfaceExpr)
    | glue (φ : SCof) (T e B : SurfaceExpr)
    | cGlue (φ : SCof) (t e b : SurfaceExpr)
    | glueTm (φ : SCof) (T e t B a : SurfaceExpr)
    | unglue (φ : SCof) (e B g : SurfaceExpr)
    | com (i : Name) (A : SurfaceExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : SurfaceExpr)
    | fhcom (A : SurfaceExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : SurfaceExpr)
    | coe (i : Name) (A : SurfaceExpr) (r r' : SDim) (b : SurfaceExpr)
    | coeSusp (i : Name) (A : SurfaceExpr) (r r' : SDim) (b : SurfaceExpr)
    | coeTrunc (i : Name) (A : SurfaceExpr) (r r' : SDim) (b : SurfaceExpr)
    | coeId (i : Name) (A a0 a1 : SurfaceExpr) (r r' : SDim) (b : SurfaceExpr)
    | coeQuot (i : Name) (A : SurfaceExpr) (x y : Name) (R : SurfaceExpr) (r r' : SDim) (b : SurfaceExpr)
    | coePushout (i : Name) (A B C f g : SurfaceExpr) (r r' : SDim) (b : SurfaceExpr)
    | hcom (A : SurfaceExpr) (r r' : SDim) (φ : SCof) (j : Name) (t b : SurfaceExpr)
    -- Core eliminators (motive optional in surface)
    | emptyRec (motive? : Option (Name × SurfaceExpr)) (t : SurfaceExpr)
    | boolRec (motive? : Option (Name × SurfaceExpr)) (t u0 u1 : SurfaceExpr)
    | natRec (motive? : Option (Name × SurfaceExpr)) (z : SurfaceExpr) (k r : Name) (s t : SurfaceExpr)
    | sumRec (motive? : Option (Name × SurfaceExpr)) (a : Name) (u : SurfaceExpr) (b : Name) (v t : SurfaceExpr)
    | listRec (motive? : Option (Name × SurfaceExpr)) (z : SurfaceExpr) (h t r : Name) (c xs : SurfaceExpr)
    | s1Rec (motive? : Option (Name × SurfaceExpr)) (b : SurfaceExpr) (i : Name) (l sc : SurfaceExpr)
    | suspRec (motive? : Option (Name × SurfaceExpr)) (nT sT : SurfaceExpr) (a i : Name) (m sc : SurfaceExpr)
    | truncRec (motive? : Option (Name × SurfaceExpr)) (a : Name) (f sq sc : SurfaceExpr)
    | idRec (y p : Name) (C A a0 d e : SurfaceExpr)
    | quotRec (motive? : Option (Name × SurfaceExpr)) (a : Name) (f eq tr sc : SurfaceExpr)
    | pushoutRec (motive? : Option (Name × SurfaceExpr)) (a : Name) (fl : SurfaceExpr) (b : Name) (fr : SurfaceExpr)
        (c i : Name) (fg sc : SurfaceExpr)
    -- Ergonomic surface term forms
    | proj (e : SurfaceExpr) (field : Name) -- `.field` projection on a structure expression (`M10.3`)
    | letIn (x : Name) (ty? : Option SurfaceExpr) (e body : SurfaceExpr)
    | matchExpr (scrut : SurfaceExpr) (motive? : Option (Name × SurfaceExpr)) (branches : List (SurfacePat × SurfaceExpr))
    | byTactics (tacs : List SurfaceTactic)
    | hole (name? : Option Name) -- `none` = `_` wildcard; `some h` = `?h` (rejected in batch check)
end

/-- Metadata for one `extends` parent of a `structure` declaration (`M10.3`). -/
structure SurfaceStructParentMeta where
  fieldName : Name
  parentMod? : Option ModName := none
  parentName : Name
  deriving DecidableEq, Repr

/-- Deterministic structure metadata attached to the type-former declaration `def S` (`M10.3`). -/
structure SurfaceStructMeta where
  paramCount : Nat := 0
  parents : List SurfaceStructParentMeta
  ownFields : List Name
  deriving DecidableEq, Repr

/-- One parameter in a declaration telescope `(x : A)` or `{x : A}`. -/
structure SurfaceParam where
  mode : BinderMode
  name : Name
  ty : SurfaceExpr

/-- Top-level surface declaration. -/
structure SurfaceDecl where
  span : Span
  kind : SDeclKind
  name : Name
  levelParams : List Name := []
  params : List SurfaceParam
  retTy : SurfaceExpr
  body : Option SurfaceExpr
  structMeta? : Option SurfaceStructMeta := none
  /-- Declared with `instance def` (ADR-19 rule 4): a candidate the instance search may apply at
      an instance slot, whose binders are all implicit or instance ones and whose type is a class.
      The validator admits it at a slot only through `SurfaceInstFill.inst`. -/
  isInstance : Bool := false

/-- Canonical span-erased copy of a `SurfaceDecl`. -/
def SurfaceDecl.eraseSpan (d : SurfaceDecl) : SurfaceDecl :=
  { d with span := ⟨0, 0⟩ }

/-- Whether `x` occurs in `ys`, compared with `nameEq` (stops at the first match). -/
def memName (x : Name) : List Name → Bool
  | [] => false
  | y :: ys =>
      match nameEq x y with
      | true => true
      | false => memName x ys

@[simp] theorem memName_nil (x : Name) : memName x [] = false := rfl

@[simp] theorem memName_cons (x y : Name) (ys : List Name) :
    memName x (y :: ys) = if nameEq x y then true else memName x ys := by
  show (match nameEq x y with | true => true | false => memName x ys) =
    if nameEq x y then true else memName x ys
  cases nameEq x y <;> rfl

/-- Unqualified-name visibility filter on a surface `import` clause (`Phase 11.4`). -/
inductive SurfaceImportFilter where
  /-- Plain `import Mod`: exposes all declarations of `Mod` unqualified. -/
  | all
  /-- Selective `import Mod (a, b)`: exposes only the listed names unqualified. -/
  | only (names : List Name)
  /-- Excluding `import Mod hiding (a, b)`: exposes all declarations of `Mod` except the listed names. -/
  | hiding (names : List Name)
  /-- Qualified-only `import qualified Mod`: exposes no names unqualified (only `Mod.x` / `Alias.x`). -/
  | qualified
  deriving DecidableEq, Repr

/-- Whether an import filter exposes `x` for unqualified reference. -/
def SurfaceImportFilter.allows (x : Name) : SurfaceImportFilter → Bool
  | .all => true
  | .only xs => memName x xs
  | .hiding xs =>
      match memName x xs with
      | true => false
      | false => true
  | .qualified => false

/-- One parsed surface import declaration (`import [qualified] Mod [as Alias] [(a, b) | hiding (a, b)]`). -/
structure SurfaceImportSpec where
  span : Span
  mod : ModName
  alias? : Option ModName := none
  filter : SurfaceImportFilter := .all
  deriving DecidableEq, Repr

/-- Canonical span-erased copy of a `SurfaceImportSpec`. -/
def SurfaceImportSpec.eraseSpan (s : SurfaceImportSpec) : SurfaceImportSpec :=
  { s with span := ⟨0, 0⟩ }

/-- Whether any import clause in `specs` exposes declaration `x` from module `m` unqualified. -/
def allowsImportName (specs : List SurfaceImportSpec) (m : ModName) (x : Name) : Bool :=
  match specs with
  | [] => false
  | s :: rest =>
      match modNameEq s.mod m with
      | true =>
          match s.filter.allows x with
          | true => true
          | false => allowsImportName rest m x
      | false => allowsImportName rest m x

@[simp] theorem allowsImportName_nil (m : ModName) (x : Name) :
    allowsImportName [] m x = false := rfl

@[simp] theorem allowsImportName_cons (s : SurfaceImportSpec) (rest : List SurfaceImportSpec)
    (m : ModName) (x : Name) :
    allowsImportName (s :: rest) m x =
      ((modNameEq s.mod m && s.filter.allows x) || allowsImportName rest m x) := by
  change (match modNameEq s.mod m with
          | true => match s.filter.allows x with | true => true | false => allowsImportName rest m x
          | false => allowsImportName rest m x) =
    ((modNameEq s.mod m && s.filter.allows x) || allowsImportName rest m x)
  cases modNameEq s.mod m <;> cases s.filter.allows x <;> rfl

/-- Parsed surface module. -/
structure SurfaceModule where
  name : ModName
  imports : List (Span × ModName)
  importSpecs : List SurfaceImportSpec := []
  decls : List SurfaceDecl

/-- Effective import specs for a `SurfaceModule`: uses `importSpecs` when populated by the parser,
    falling back to open `.all` imports derived from `imports` for legacy/test literals. -/
def SurfaceModule.effectiveImportSpecs (m : SurfaceModule) : List SurfaceImportSpec :=
  if m.importSpecs.isEmpty then
    m.imports.map fun (sp, mod) => { span := sp, mod := mod, alias? := none, filter := .all }
  else
    m.importSpecs

/-- Declaration binder-mode, universe-level-arity, and optional structure metadata collected deterministically from parsed surface modules. -/
structure SurfaceMetaEntry where
  mod : ModName
  name : Name
  modes : List BinderMode
  levelArity : Nat := 0
  structMeta? : Option SurfaceStructMeta := none
  /-- The declaration is a declared instance (`SurfaceDecl.isInstance`, ADR-19 rule 4). -/
  isInstance : Bool := false
  deriving DecidableEq, Repr

abbrev SurfaceMetaEnv := List SurfaceMetaEntry

def extractRetModes : SurfaceExpr → List BinderMode
  | .pi m _ _ B => m :: extractRetModes B
  | .arrow _ B => .explicit :: extractRetModes B
  | _ => []

def declModes (d : SurfaceDecl) : List BinderMode :=
  d.params.map (·.mode) ++ extractRetModes d.retTy

/-! ### Shared Name, Level, Spine & Structural-Recursion Helpers (`#148`, `#124`) -/

def distinctNames : List Name → Bool
  | [] => true
  | x :: xs => !memName x xs && distinctNames xs

/-- Peel an application spine `f u₁ … uₙ` into its head and arguments, onto `acc`. -/
def collectSurfaceAppAux : SurfaceExpr → List SurfaceExpr → SurfaceExpr × List SurfaceExpr
  | .app f u, acc => collectSurfaceAppAux f (u :: acc)
  | e, acc => (e, acc)

/-- The head and arguments of `e`'s application spine. -/
def collectSurfaceApp (e : SurfaceExpr) : SurfaceExpr × List SurfaceExpr := collectSurfaceAppAux e []

@[simp] theorem collectSurfaceAppAux_app (f u : SurfaceExpr) (acc : List SurfaceExpr) :
    collectSurfaceAppAux (.app f u) acc = collectSurfaceAppAux f (u :: acc) := rfl

theorem collectSurfaceApp_eq (e : SurfaceExpr) : collectSurfaceApp e = collectSurfaceAppAux e [] := rfl

/-- Monomorphic structural equality on `SLvl` without boxed `Decidable.decide` (issue #124). -/
def sLvlEq : SLvl → SLvl → Bool
  | .nat a => fun
      | .nat b => if a = b then true else false
      | _ => false
  | .var x => fun
      | .var y => nameEq x y
      | _ => false
  | .succ l1 => fun
      | .succ l2 => sLvlEq l1 l2
      | _ => false
  | .lmax a1 b1 => fun
      | .lmax a2 b2 =>
          match sLvlEq a1 a2 with
          | true => sLvlEq b1 b2
          | false => false
      | _ => false

/-- Short-circuiting `ls.length = k` check on `List SLvl` without full-list `List.length` or `decide`. -/
def sLvlListLenEq : List SLvl → Nat → Bool
  | [], 0 => true
  | [], _ + 1 => false
  | _ :: _, 0 => false
  | _ :: rest, k + 1 => sLvlListLenEq rest k

/-- Direct zero-allocation check for `ls = ps.map SLvl.var` without `List.map` or `decide`. -/
def sLvlVarsEq : List SLvl → List Name → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | .var x :: ls, p :: ps =>
      match nameEq x p with
      | true => sLvlVarsEq ls ps
      | false => false
  | .nat _ :: _, _ :: _ => false
  | .succ _ :: _, _ :: _ => false
  | .lmax _ _ :: _, _ :: _ => false

/-- Structural self-call level-instantiation check: either omitted (`none`) or
    passing the enclosing declaration's own level parameters unchanged in exact order
    (shared by `Validate` and `Elab`, `#148`, `#124`). -/
def recLvlsMatch (selfLvlParams : List Name) (surfaceLvls? : Option (List SLvl)) : Bool :=
  match surfaceLvls? with
  | none => true
  | some ls => sLvlVarsEq ls selfLvlParams

theorem sLvlEq_true_iff : ∀ {a b : SLvl}, sLvlEq a b = true ↔ a = b
  | .nat a, .nat b => by
      change (if a = b then true else false) = true ↔ SLvl.nat a = SLvl.nat b
      by_cases h : a = b
      · subst h; simp
      · simp [h]
  | .nat _, .var _ | .nat _, .succ _ | .nat _, .lmax _ _
  | .var _, .nat _ | .var _, .succ _ | .var _, .lmax _ _
  | .succ _, .nat _ | .succ _, .var _ | .succ _, .lmax _ _
  | .lmax _ _, .nat _ | .lmax _ _, .var _ | .lmax _ _, .succ _ =>
      ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .var x, .var y => by
      change nameEq x y = true ↔ SLvl.var x = SLvl.var y
      simp only [nameEq_true_iff, SLvl.var.injEq]
  | .succ l1, .succ l2 => by
      change sLvlEq l1 l2 = true ↔ SLvl.succ l1 = SLvl.succ l2
      simp only [sLvlEq_true_iff, SLvl.succ.injEq]
  | .lmax a1 b1, .lmax a2 b2 => by
      change (match sLvlEq a1 a2 with | true => sLvlEq b1 b2 | false => false) = true ↔
        SLvl.lmax a1 b1 = SLvl.lmax a2 b2
      cases h1 : sLvlEq a1 a2 with
      | true =>
          have ha := sLvlEq_true_iff.mp h1
          subst ha
          simp only [SLvl.lmax.injEq, true_and]
          exact sLvlEq_true_iff
      | false =>
          have ha : a1 ≠ a2 := fun hEq => by
            subst hEq
            have ht : sLvlEq a1 a1 = true := sLvlEq_true_iff.mpr rfl
            rw [ht] at h1; cases h1
          simp only [Bool.false_eq_true, SLvl.lmax.injEq, ha, false_and]

theorem sLvlListLenEq_true_iff : ∀ {ls : List SLvl} {k : Nat},
    sLvlListLenEq ls k = true ↔ ls.length = k
  | [], 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ + 1 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, 0 => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: rest, k + 1 =>
      ⟨fun h => congrArg (· + 1) ((sLvlListLenEq_true_iff (ls := rest) (k := k)).mp h),
       fun h => (sLvlListLenEq_true_iff (ls := rest) (k := k)).mpr (Nat.add_right_cancel h)⟩

theorem sLvlVarsEq_true_iff : ∀ {ls : List SLvl} {ps : List Name},
    sLvlVarsEq ls ps = true ↔ ls = ps.map SLvl.var
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .nat _ :: _, _ :: _ | .succ _ :: _, _ :: _ | .lmax _ _ :: _, _ :: _ =>
      ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | .var x :: ls, p :: ps => by
      change (match nameEq x p with | true => sLvlVarsEq ls ps | false => false) = true ↔
        SLvl.var x :: ls = SLvl.var p :: ps.map SLvl.var
      cases h1 : nameEq x p with
      | true =>
          have hx := nameEq_true_iff.mp h1
          subst hx
          simp only [List.cons.injEq, true_and]
          exact sLvlVarsEq_true_iff
      | false =>
          have hx : SLvl.var x ≠ SLvl.var p := fun hEq => by
            injection hEq with hEq
            subst hEq
            have ht : nameEq x x = true := nameEq_true_iff.mpr rfl
            rw [ht] at h1; cases h1
          simp only [Bool.false_eq_true, List.cons.injEq, hx, false_and]

theorem recLvlsMatch_true_iff {selfLvlParams : List Name} {surfaceLvls? : Option (List SLvl)} :
    recLvlsMatch selfLvlParams surfaceLvls? = true ↔
      (match surfaceLvls? with | none => True | some ls => ls = selfLvlParams.map SLvl.var) := by
  cases surfaceLvls? with
  | none => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | some ls => exact sLvlVarsEq_true_iff

/-- Exact 1-to-1 structural self-call argument check: `surfaceArgs` must match `params` in length,
    passing `.var recVar none` at `scrutName` and `.var p none` unchanged at every other
    parameter slot (shared by `Validate` and `Elab`, `#148`, `#124`). -/
def matchRecArgs (scrutName recVar : Name) : List Name → List SurfaceExpr → Bool
  | [], [] => true
  | p :: ps, .var a none :: as =>
      match nameEq a wildcardName with
      | true => false
      | false =>
          match nameEq p scrutName with
          | true =>
              match nameEq a recVar with
              | true => matchRecArgs scrutName recVar ps as
              | false => false
          | false =>
              match nameEq a p with
              | true => matchRecArgs scrutName recVar ps as
              | false => false
  | _, _ => false

@[simp] theorem matchRecArgs_nil (scrutName recVar : Name) :
    matchRecArgs scrutName recVar [] [] = true := rfl

@[simp] theorem matchRecArgs_consVar (scrutName recVar p a : Name)
    (ps : List Name) (as : List SurfaceExpr) :
    matchRecArgs scrutName recVar (p :: ps) (.var a none :: as) =
      (!nameEq a wildcardName &&
       (if nameEq p scrutName then nameEq a recVar else nameEq a p) &&
       matchRecArgs scrutName recVar ps as) := by
  have h1 : matchRecArgs scrutName recVar (p :: ps) (.var a none :: as) =
      (match nameEq a wildcardName with
       | true => false
       | false =>
           match nameEq p scrutName with
           | true => match nameEq a recVar with
             | true => matchRecArgs scrutName recVar ps as
             | false => false
           | false => match nameEq a p with
             | true => matchRecArgs scrutName recVar ps as
             | false => false) := rfl
  rw [h1]
  cases nameEq a wildcardName <;> cases nameEq p scrutName <;>
    cases nameEq a recVar <;> cases nameEq a p <;> rfl

/-! ### Parametric Global Module/Import Visibility Resolver (`Phase 11.4`, `#148` & `#124`) -/

/-- Outcome of resolving an unqualified global name against entries of type `α` (#148). -/
inductive LookupOutcome (α : Type) where
  | localHit (entry : α)
  | importedHit (entry : α)
  | ambiguous
  | notFound
  deriving DecidableEq, Repr

/-- Extract the resolved entry when unambiguous (`.localHit` or `.importedHit`). -/
def LookupOutcome.hit? {α : Type} : LookupOutcome α → Option α
  | .localHit e | .importedHit e => some e
  | .ambiguous | .notFound => none

/-- Whether at least one visible declaration (unique or ambiguous) matched. -/
def LookupOutcome.isPresent {α : Type} : LookupOutcome α → Bool
  | .notFound => false
  | _ => true

/-- The first entry of `entries` named `x` in module `mod` (#124). -/
@[specialize] def findEntryModName {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (mod : ModName) (x : Name) : List α → Option α
  | [] => none
  | e :: rest =>
      match nameEq (entryName e) x with
      | true =>
          match modNameEq (entryMod e) mod with
          | true => some e
          | false => findEntryModName entryMod entryName mod x rest
      | false => findEntryModName entryMod entryName mod x rest

theorem findEntryModName_eq_find? {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (mod : ModName) (x : Name) :
    ∀ (entries : List α),
      findEntryModName entryMod entryName mod x entries =
        entries.find? (fun e => nameEq (entryName e) x && modNameEq (entryMod e) mod)
  | [] => rfl
  | e :: rest => by
      change (match nameEq (entryName e) x with
              | true => match modNameEq (entryMod e) mod with
                | true => some e
                | false => findEntryModName entryMod entryName mod x rest
              | false => findEntryModName entryMod entryName mod x rest) =
        List.find? (fun e => nameEq (entryName e) x && modNameEq (entryMod e) mod) (e :: rest)
      rw [List.find?_cons, findEntryModName_eq_find? entryMod entryName mod x rest]
      cases nameEq (entryName e) x <;> cases modNameEq (entryMod e) mod <;> rfl

/-- Scan `entries` for the declarations named `x` that `allowImport` exposes, remembering the
    first in `found?`; two from different modules are `.ambiguous` (#124). -/
@[specialize] private def findUniqueImportBy {α : Type} (entryMod : α → ModName)
    (entryName : α → Name) (allowImport : ModName → Name → Bool) (x : Name) :
    Option α → List α → LookupOutcome α
  | found?, [] => match found? with | some e => .importedHit e | none => .notFound
  | found?, e :: rest =>
      match nameEq (entryName e) x with
      | true =>
          match allowImport (entryMod e) x with
          | true =>
              match found? with
              | none => findUniqueImportBy entryMod entryName allowImport x (some e) rest
              | some e0 =>
                  match modNameEq (entryMod e) (entryMod e0) with
                  | true => findUniqueImportBy entryMod entryName allowImport x (some e0) rest
                  | false => .ambiguous
          | false => findUniqueImportBy entryMod entryName allowImport x found? rest
      | false => findUniqueImportBy entryMod entryName allowImport x found? rest

@[simp] private theorem findUniqueImportBy_nil {α : Type} (entryMod : α → ModName)
    (entryName : α → Name) (allowImport : ModName → Name → Bool) (x : Name) (found? : Option α) :
    findUniqueImportBy entryMod entryName allowImport x found? [] =
      (match found? with | some e => .importedHit e | none => .notFound) := rfl

@[simp] private theorem findUniqueImportBy_cons {α : Type} (entryMod : α → ModName)
    (entryName : α → Name) (allowImport : ModName → Name → Bool) (x : Name)
    (found? : Option α) (e : α) (rest : List α) :
    findUniqueImportBy entryMod entryName allowImport x found? (e :: rest) =
      if nameEq (entryName e) x && allowImport (entryMod e) x then
        match found? with
        | none => findUniqueImportBy entryMod entryName allowImport x (some e) rest
        | some e0 =>
            if modNameEq (entryMod e) (entryMod e0) then
              findUniqueImportBy entryMod entryName allowImport x (some e0) rest
            else .ambiguous
      else
        findUniqueImportBy entryMod entryName allowImport x found? rest := by
  have h1 : findUniqueImportBy entryMod entryName allowImport x found? (e :: rest) =
      (match nameEq (entryName e) x with
       | true =>
           match allowImport (entryMod e) x with
           | true =>
               match found? with
               | none => findUniqueImportBy entryMod entryName allowImport x (some e) rest
               | some e0 =>
                   match modNameEq (entryMod e) (entryMod e0) with
                   | true => findUniqueImportBy entryMod entryName allowImport x (some e0) rest
                   | false => .ambiguous
           | false => findUniqueImportBy entryMod entryName allowImport x found? rest
       | false => findUniqueImportBy entryMod entryName allowImport x found? rest) := rfl
  rw [h1]
  cases nameEq (entryName e) x <;> cases allowImport (entryMod e) x <;> cases found? with
  | none => rfl
  | some e0 => dsimp only; cases modNameEq (entryMod e) (entryMod e0) <;> rfl

/-- Resolve an unqualified global name `x` against `entries` under `(curMod, allowImport)`:
    current-module declarations shadow imports; otherwise an imported declaration is visible
    iff `allowImport (entryMod e) x = true` from a unique defining module (#148). -/
@[specialize] def resolveUnqualBy {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (allowImport : ModName → Name → Bool) (entries : List α) (curMod : ModName)
    (x : Name) : LookupOutcome α :=
  match findEntryModName entryMod entryName curMod x entries with
  | some e => .localHit e
  | none => findUniqueImportBy entryMod entryName allowImport x none entries

/-- Resolve an unqualified global name `x` under surface import controls `specs`
    (shared across `Validate`, `Struct`, and `Unify`/`Elab`, `#148`, `#124`). -/
@[inline] def resolveVisibleUnqual {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (entries : List α) (curMod : ModName) (specs : List SurfaceImportSpec)
    (x : Name) : LookupOutcome α :=
  resolveUnqualBy entryMod entryName (allowsImportName specs) entries curMod x

/-- Resolve an unqualified global name `x` under plain core module-import list `impMods` (#148). -/
def resolveImportedUnqual {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (entries : List α) (curMod : ModName) (impMods : List ModName)
    (x : Name) : LookupOutcome α :=
  resolveUnqualBy entryMod entryName (fun m _ => memMod m impMods) entries curMod x

/-- Resolve a qualified global `m.x` visible from `(curMod, impMods)` (#148). -/
def resolveVisibleQual {α : Type} (entryMod : α → ModName) (entryName : α → Name)
    (entries : List α) (curMod : ModName) (impMods : List ModName)
    (m : ModName) (x : Name) : Option α :=
  if modNameEq m curMod || memMod m impMods then
    findEntryModName entryMod entryName m x entries
  else none

/-- Outcome of resolving an unqualified global name `x` in `SurfaceMetaEnv` under `(curMod, specs)`. -/
inductive MetaUnqualRes where
  | inCurMod (entry : SurfaceMetaEntry)
  | uniqueImport (entry : SurfaceMetaEntry)
  | ambiguous
  | none
  deriving DecidableEq, Repr

/-- Convert parametric `LookupOutcome SurfaceMetaEntry` into `MetaUnqualRes`. -/
def LookupOutcome.toMetaUnqualRes : LookupOutcome SurfaceMetaEntry → MetaUnqualRes
  | .localHit e => .inCurMod e
  | .importedHit e => .uniqueImport e
  | .ambiguous => .ambiguous
  | .notFound => .none

/-- Resolve an unqualified global name `x` against `env` under `(curMod, specs)`:
    current-module declarations shadow imports; otherwise an imported declaration is visible
    iff exposed by `specs` from a unique imported module. -/
def resolveMetaUnqual (env : SurfaceMetaEnv) (curMod : ModName) (specs : List SurfaceImportSpec)
    (x : Name) : MetaUnqualRes :=
  (resolveVisibleUnqual (·.mod) (·.name) env curMod specs x).toMetaUnqualRes

def lookupMetaModesSpecs (env : SurfaceMetaEnv) (curMod : ModName) (specs : List SurfaceImportSpec)
    (x : Name) : List BinderMode :=
  match (resolveVisibleUnqual (·.mod) (·.name) env curMod specs x).hit? with
  | some e => e.modes
  | none => []

def lookupQualMetaModes (env : SurfaceMetaEnv) (mod : ModName) (x : Name) : List BinderMode :=
  match findEntryModName (·.mod) (·.name) mod x env with
  | some e => e.modes
  | none => []

def lookupMetaLvlAritySpecs (env : SurfaceMetaEnv) (curMod : ModName) (specs : List SurfaceImportSpec)
    (x : Name) : Nat :=
  match (resolveVisibleUnqual (·.mod) (·.name) env curMod specs x).hit? with
  | some e => e.levelArity
  | none => 0

def lookupQualMetaLvlArity (env : SurfaceMetaEnv) (mod : ModName) (x : Name) : Nat :=
  match findEntryModName (·.mod) (·.name) mod x env with
  | some e => e.levelArity
  | none => 0

/-! ### Import-Control Specification Theorems (`Phase 11.4` & `#148`, `[propext]`) -/

private theorem find?_some_of_mem {α : Type} {p : α → Bool} {l : List α} {a : α}
    (hMem : a ∈ l) (hp : p a = true) : ∃ b, l.find? p = some b := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.find?]
      cases hhd : p hd with
      | true => exact ⟨hd, rfl⟩
      | false =>
          cases hMem with
          | head => rw [hp] at hhd; cases hhd
          | tail _ htl => exact ih htl

private theorem find?_none_of_mem {α : Type} {p : α → Bool} {l : List α}
    (h : l.find? p = none) {a : α} (hMem : a ∈ l) : p a = false := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.find?] at h
      cases hhd : p hd with
      | true => rw [hhd] at h; cases h
      | false =>
          rw [hhd] at h
          cases hMem with
          | head => exact hhd
          | tail _ htl => exact ih h htl

private theorem findUniqueImportBy_unique {α : Type} {entryMod : α → ModName}
    {entryName : α → Name} {allowImport : ModName → Name → Bool} {x : Name}
    {found? : Option α} {rest : List α} {res : α}
    (hInv : ∀ e0, found? = some e0 → entryName e0 = x ∧ allowImport (entryMod e0) x = true)
    (h : findUniqueImportBy entryMod entryName allowImport x found? rest = .importedHit res) :
    (entryName res = x ∧ allowImport (entryMod res) x = true) ∧
    (∀ e0, found? = some e0 → res = e0) ∧
    (∀ e ∈ rest, entryName e = x → allowImport (entryMod e) x = true →
      entryMod e = entryMod res) := by
  induction rest generalizing found? with
  | nil =>
      cases found? with
      | none => simp [findUniqueImportBy_nil] at h
      | some e0 =>
          simp only [findUniqueImportBy_nil, LookupOutcome.importedHit.injEq] at h
          rcases h with rfl
          exact ⟨hInv e0 rfl, (fun _ hEq => by cases hEq; rfl), (fun _ hm => nomatch hm)⟩
  | cons hd tl ih =>
      rw [findUniqueImportBy_cons] at h
      cases hMatch : (nameEq (entryName hd) x && allowImport (entryMod hd) x) with
      | false =>
          rw [hMatch] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hRes, hF, hTl⟩ := ih hInv h
          refine ⟨hRes, hF, fun e hm hnm hAl => ?_⟩
          cases hm with
          | head =>
              rw [nameEq_true_iff.mpr hnm, hAl] at hMatch
              cases hMatch
          | tail _ htl => exact hTl e htl hnm hAl
      | true =>
          rw [hMatch] at h; simp only [↓reduceIte] at h
          simp only [Bool.and_eq_true] at hMatch
          have hHdNm := nameEq_true_iff.mp hMatch.1
          have hHdAl := hMatch.2
          cases found? with
          | none =>
              have hInv' : ∀ e0, some hd = some e0 →
                  entryName e0 = x ∧ allowImport (entryMod e0) x = true := by
                intro e0 hEq; injection hEq with hEq; subst hEq; exact ⟨hHdNm, hHdAl⟩
              obtain ⟨hRes, hF, hTl⟩ := ih hInv' h
              have hResEq : res = hd := hF hd rfl
              refine ⟨hRes, (fun _ hEq => nomatch hEq), fun e hm hnm hAl => ?_⟩
              cases hm with
              | head => exact hResEq.symm ▸ rfl
              | tail _ htl => exact hTl e htl hnm hAl
          | some e0 =>
              dsimp only at h
              cases hMod : modNameEq (entryMod hd) (entryMod e0) with
              | false => rw [hMod] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h
              | true =>
                  rw [hMod] at h; simp only [↓reduceIte] at h
                  obtain ⟨hRes, hF, hTl⟩ := ih hInv h
                  have hResEq : res = e0 := hF e0 rfl
                  refine ⟨hRes, hF, fun e hm hnm hAl => ?_⟩
                  cases hm with
                  | head => rw [hResEq]; exact modNameEq_true_iff.mp hMod
                  | tail _ htl => exact hTl e htl hnm hAl

/-- Current-module declarations always shadow imports under parametric `resolveUnqualBy` (#148). -/
theorem resolveUnqualBy_curMod_wins {α : Type} {entryMod : α → ModName}
    {entryName : α → Name} {allowImport : ModName → Name → Bool}
    {entries : List α} {curMod : ModName} {x : Name} {e : α}
    (hMem : e ∈ entries) (hMod : entryMod e = curMod) (hNm : entryName e = x) :
    ∃ e', resolveUnqualBy entryMod entryName allowImport entries curMod x = .localHit e' := by
  change ∃ e', (match findEntryModName entryMod entryName curMod x entries with
                | some b => LookupOutcome.localHit b
                | none => findUniqueImportBy entryMod entryName allowImport x none entries) = .localHit e'
  rw [findEntryModName_eq_find?]
  have hp : (fun e : α => nameEq (entryName e) x && modNameEq (entryMod e) curMod) e = true := by
    simp only [Bool.and_eq_true, nameEq_true_iff, modNameEq_true_iff]
    exact ⟨hNm, hMod⟩
  obtain ⟨b, hb⟩ :=
    find?_some_of_mem (p := fun e : α => nameEq (entryName e) x && modNameEq (entryMod e) curMod) hMem hp
  exact ⟨b, by rw [hb]⟩

/-- Every `.importedHit e` result from parametric `resolveUnqualBy` is guaranteed to:
    (1) not be shadowed by any `curMod` entry,
    (2) satisfy `allowImport (entryMod e) x = true`, and
    (3) be unique across all modules exposing `x` under `allowImport` (#148). -/
theorem resolveUnqualBy_importedHit_sound {α : Type} {entryMod : α → ModName}
    {entryName : α → Name} {allowImport : ModName → Name → Bool}
    {entries : List α} {curMod : ModName} {x : Name} {e : α}
    (h : resolveUnqualBy entryMod entryName allowImport entries curMod x = .importedHit e) :
    entryName e = x ∧
    allowImport (entryMod e) x = true ∧
    (∀ e' ∈ entries, entryName e' = x → entryMod e' ≠ curMod) ∧
    (∀ e' ∈ entries, entryName e' = x → allowImport (entryMod e') x = true →
      entryMod e' = entryMod e) := by
  change (match findEntryModName entryMod entryName curMod x entries with
          | some b => LookupOutcome.localHit b
          | none => findUniqueImportBy entryMod entryName allowImport x none entries) =
      .importedHit e at h
  rw [findEntryModName_eq_find?] at h
  cases hFind : entries.find? (fun e => nameEq (entryName e) x && modNameEq (entryMod e) curMod) with
  | some _ => rw [hFind] at h; cases h
  | none =>
      rw [hFind] at h
      obtain ⟨⟨hNm, hAl⟩, _, hUniq⟩ := findUniqueImportBy_unique (fun _ hEq => by cases hEq) h
      refine ⟨hNm, hAl, ?_, hUniq⟩
      intro e' hMem hNm' hModEq
      have hF := find?_none_of_mem hFind hMem
      simp only [Bool.and_eq_false_iff] at hF
      rcases hF with h1 | h2
      · rw [nameEq_true_iff.mpr hNm'] at h1; cases h1
      · rw [modNameEq_true_iff.mpr hModEq] at h2; cases h2

/-- Current-module declarations always shadow imports under `resolveVisibleUnqual` (#148). -/
theorem resolveVisibleUnqual_curMod_wins {α : Type} {entryMod : α → ModName}
    {entryName : α → Name} {entries : List α} {curMod : ModName}
    {specs : List SurfaceImportSpec} {x : Name} {e : α}
    (hMem : e ∈ entries) (hMod : entryMod e = curMod) (hNm : entryName e = x) :
    ∃ e', resolveVisibleUnqual entryMod entryName entries curMod specs x = .localHit e' :=
  resolveUnqualBy_curMod_wins hMem hMod hNm

/-- Soundness & unambiguity of `.importedHit` for parametric `resolveVisibleUnqual` (#148). -/
theorem resolveVisibleUnqual_importedHit_sound {α : Type} {entryMod : α → ModName}
    {entryName : α → Name} {entries : List α} {curMod : ModName}
    {specs : List SurfaceImportSpec} {x : Name} {e : α}
    (h : resolveVisibleUnqual entryMod entryName entries curMod specs x = .importedHit e) :
    entryName e = x ∧
    allowsImportName specs (entryMod e) x = true ∧
    (∀ e' ∈ entries, entryName e' = x → entryMod e' ≠ curMod) ∧
    (∀ e' ∈ entries, entryName e' = x → allowsImportName specs (entryMod e') x = true →
      entryMod e' = entryMod e) :=
  resolveUnqualBy_importedHit_sound h

/-- Any module blocked by `allowsImportName specs m x = false` can never produce `.importedHit`
    under `resolveVisibleUnqual` (#148). -/
theorem resolveVisibleUnqual_blocked_never_importedHit {α : Type} {entryMod : α → ModName}
    {entryName : α → Name} {entries : List α} {curMod m : ModName}
    {specs : List SurfaceImportSpec} {x : Name} {e : α}
    (hBlocked : allowsImportName specs m x = false)
    (h : resolveVisibleUnqual entryMod entryName entries curMod specs x = .importedHit e) :
    entryMod e ≠ m := by
  intro hEq
  have hAl := (resolveVisibleUnqual_importedHit_sound h).2.1
  rw [hEq, hBlocked] at hAl
  cases hAl

/-- Current-module declarations always shadow imports under `resolveMetaUnqual`, regardless of
    import filters. -/
theorem resolveMetaUnqual_curMod_wins {env : SurfaceMetaEnv} {curMod : ModName}
    {specs : List SurfaceImportSpec} {x : Name} {e : SurfaceMetaEntry}
    (hMem : e ∈ env) (hMod : e.mod = curMod) (hNm : e.name = x) :
    ∃ e', resolveMetaUnqual env curMod specs x = .inCurMod e' := by
  obtain ⟨e', he'⟩ :=
    resolveVisibleUnqual_curMod_wins (entryMod := (·.mod)) (entryName := (·.name)) (specs := specs) hMem hMod hNm
  exact ⟨e', by rw [resolveMetaUnqual, he', LookupOutcome.toMetaUnqualRes]⟩

/-- Every `.uniqueImport e` result from `resolveMetaUnqual` is guaranteed to:
    (1) not be shadowed by any `curMod` declaration,
    (2) be explicitly exposed by `specs`, and
    (3) be unique across all modules exposing `x` under `specs`. -/
theorem resolveMetaUnqual_uniqueImport_sound {env : SurfaceMetaEnv} {curMod : ModName}
    {specs : List SurfaceImportSpec} {x : Name} {e : SurfaceMetaEntry}
    (h : resolveMetaUnqual env curMod specs x = .uniqueImport e) :
    e.name = x ∧
    allowsImportName specs e.mod x = true ∧
    (∀ e' ∈ env, e'.name = x → e'.mod ≠ curMod) ∧
    (∀ e' ∈ env, e'.name = x → allowsImportName specs e'.mod x = true → e'.mod = e.mod) := by
  unfold resolveMetaUnqual at h
  cases hRes : resolveVisibleUnqual (·.mod) (·.name) env curMod specs x with
  | localHit _ => rw [hRes] at h; cases h
  | importedHit e0 =>
      rw [hRes] at h; injection h with hEq; subst hEq
      exact resolveVisibleUnqual_importedHit_sound hRes
  | ambiguous => rw [hRes] at h; cases h
  | notFound => rw [hRes] at h; cases h

/-- A module imported exclusively as `qualified` (or hiding / omitting `x`, i.e.
    `allowsImportName specs m x = false`) can never satisfy `resolveMetaUnqual` as `.uniqueImport`. -/
theorem resolveMetaUnqual_blocked_never_unique {env : SurfaceMetaEnv} {curMod m : ModName}
    {specs : List SurfaceImportSpec} {x : Name} {e : SurfaceMetaEntry}
    (hBlocked : allowsImportName specs m x = false)
    (h : resolveMetaUnqual env curMod specs x = .uniqueImport e) :
    e.mod ≠ m := by
  intro hEq
  have hAl := (resolveMetaUnqual_uniqueImport_sound h).2.1
  rw [hEq, hBlocked] at hAl
  cases hAl

/-- A `qualified`-only import list never exposes any unqualified name from any module. -/
theorem allowsImportName_all_qualified {specs : List SurfaceImportSpec} {m : ModName} {x : Name}
    (hQual : ∀ s ∈ specs, s.filter = .qualified) :
    allowsImportName specs m x = false := by
  induction specs with
  | nil => rfl
  | cons s rest ih =>
      rw [allowsImportName_cons]
      simp only [Bool.or_eq_false_iff]
      have hs : s.filter = .qualified := hQual s List.mem_cons_self
      have hFl : s.filter.allows x = false := by rw [hs]; rfl
      exact ⟨by rw [hFl, Bool.and_false], ih (fun s' hm => hQual s' (List.mem_cons_of_mem s hm))⟩

/-- Erasing `Span` metadata from `SurfaceImportSpec`s preserves `allowsImportName`. -/
theorem allowsImportName_eraseSpan (specs : List SurfaceImportSpec) (m : ModName) (x : Name) :
    allowsImportName (specs.map SurfaceImportSpec.eraseSpan) m x = allowsImportName specs m x := by
  induction specs with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, allowsImportName_cons, SurfaceImportSpec.eraseSpan, ih]

private theorem findUniqueImportBy_eraseSpan {α : Type} (entryMod : α → ModName)
    (entryName : α → Name) (specs : List SurfaceImportSpec) (x : Name) :
    ∀ (env : List α) (found? : Option α),
      findUniqueImportBy entryMod entryName (allowsImportName (specs.map SurfaceImportSpec.eraseSpan)) x found? env =
        findUniqueImportBy entryMod entryName (allowsImportName specs) x found? env
  | [], _ => rfl
  | _ :: rest, found? => by
      cases found? with
      | none =>
          simp only [findUniqueImportBy_cons, allowsImportName_eraseSpan,
            findUniqueImportBy_eraseSpan entryMod entryName specs x rest]
      | some _ =>
          simp only [findUniqueImportBy_cons, allowsImportName_eraseSpan,
            findUniqueImportBy_eraseSpan entryMod entryName specs x rest]

/-- Erasing `Span` metadata from `SurfaceImportSpec`s preserves `resolveVisibleUnqual` (#148). -/
theorem resolveVisibleUnqual_eraseSpan {α : Type} (entryMod : α → ModName)
    (entryName : α → Name) (entries : List α) (curMod : ModName)
    (specs : List SurfaceImportSpec) (x : Name) :
    resolveVisibleUnqual entryMod entryName entries curMod (specs.map SurfaceImportSpec.eraseSpan) x =
      resolveVisibleUnqual entryMod entryName entries curMod specs x := by
  change (match findEntryModName entryMod entryName curMod x entries with
          | some e => LookupOutcome.localHit e
          | none => findUniqueImportBy entryMod entryName
              (allowsImportName (specs.map SurfaceImportSpec.eraseSpan)) x none entries) =
    (match findEntryModName entryMod entryName curMod x entries with
     | some e => LookupOutcome.localHit e
     | none => findUniqueImportBy entryMod entryName (allowsImportName specs) x none entries)
  cases findEntryModName entryMod entryName curMod x entries with
  | some _ => rfl
  | none => exact findUniqueImportBy_eraseSpan entryMod entryName specs x entries none

/-- Erasing `Span` metadata from `SurfaceImportSpec`s preserves `resolveMetaUnqual`. -/
theorem resolveMetaUnqual_eraseSpan (env : SurfaceMetaEnv) (curMod : ModName)
    (specs : List SurfaceImportSpec) (x : Name) :
    resolveMetaUnqual env curMod (specs.map SurfaceImportSpec.eraseSpan) x =
      resolveMetaUnqual env curMod specs x := by
  simp only [resolveMetaUnqual, resolveVisibleUnqual_eraseSpan]


/-- Check if a `SurfaceExpr` uses a top-level `by { ... }` tactic block. -/
def SurfaceExpr.isByTactics : SurfaceExpr → Bool
  | .byTactics _ => true
  | _ => false

/-- Term-binder names bound by a `SurfacePat` branch pattern (#148). -/
def surfacePatNames : SurfacePat → List Name
  | .pSucc k | .pInl k | .pInr k | .pMerid k _ | .pInTrunc k => [k]
  | .pCons h t => [h, t]
  | _ => []

def surfacePatBinds (v : Name) : SurfacePat → Bool
  | .pSucc k | .pInl k | .pInr k | .pMerid k _ | .pInTrunc k => nameEq v k
  | .pCons h t => nameEq v h || nameEq v t
  | _ => false

def surfacePatBindsDim (d : Name) : SurfacePat → Bool
  | .pLoop i | .pMerid _ i => nameEq d i
  | _ => false

/-! ### Total Structural `SurfaceExpr` Traversal Combinators (`#148`, `#252`) -/

/-- Configuration for short-circuiting scoped `Bool` queries over `SurfaceExpr` (#148, #252).
    Returning `none` from `enterTerm`, `enterDim`, or `enterPat` prunes traversal under a shadowing binder. -/
structure SurfaceAnySpec (σ : Type) where
  onLeaf : σ → SurfaceLeaf → Bool := fun _ _ => false
  onUnOp : σ → SurfaceUnOp → Bool := fun _ _ => false
  onBinOp : σ → SurfaceBinOp → Bool := fun _ _ => false
  onVar : σ → Bool → Name → Option (List SLvl) → Bool := fun _ _ _ _ => false
  onQVar : σ → Bool → ModName → Name → Option (List SLvl) → Bool := fun _ _ _ _ _ => false
  onHole : σ → Option Name → Bool := fun _ _ => false
  onApp : σ → SurfaceExpr → SurfaceExpr → Bool := fun _ _ _ => false
  onDim : σ → SDim → Bool := fun _ _ => false
  onCof : σ → SCof → Bool := fun _ _ => false
  enterTerm : Bool → Name → σ → Option σ := fun _ _ s => some s
  enterDim : Name → σ → Option σ := fun _ s => some s
  enterPat : SurfacePat → σ → Option σ := fun _ s => some s
  enterAppFn : σ → σ := id
  enterChild : σ → σ := id
  onByTactics : σ → Bool := fun _ => false
  enterTactics : Bool := false

mutual
  def SurfaceTactic.anyScoped {σ : Type} (spec : SurfaceAnySpec σ) : SurfaceTactic → σ → Bool
    | .exact e, s | .refine e, s | .apply e, s | .trans e, s | .ap e, s | .rewrite _ e, s =>
        SurfaceExpr.anyScoped spec e (spec.enterChild s)
    | .ring e hs, s | .linarith e hs, s =>
        SurfaceExpr.anyScoped spec e (spec.enterChild s) || SurfaceExprList.anyScoped spec hs s
    | _, _ => false

  def SurfaceExprList.anyScoped {σ : Type} (spec : SurfaceAnySpec σ) : List SurfaceExpr → σ → Bool
    | [], _ => false
    | e :: es, s => SurfaceExpr.anyScoped spec e (spec.enterChild s) || SurfaceExprList.anyScoped spec es s

  def SurfaceTactics.anyScoped {σ : Type} (spec : SurfaceAnySpec σ) : List SurfaceTactic → σ → Bool
    | [], _ => false
    | t :: ts, s => SurfaceTactic.anyScoped spec t s || SurfaceTactics.anyScoped spec ts s

  def SurfaceOptExpr.anyScoped {σ : Type} (spec : SurfaceAnySpec σ) : Option SurfaceExpr → σ → Bool
    | none, _ => false
    | some e, s => SurfaceExpr.anyScoped spec e (spec.enterChild s)

  def SurfaceOptMotive.anyScoped {σ : Type} (spec : SurfaceAnySpec σ) : Option (Name × SurfaceExpr) → σ → Bool
    | none, _ => false
    | some (x, C), s =>
        match spec.enterTerm false x (spec.enterChild s) with
        | none => false
        | some s1 => SurfaceExpr.anyScoped spec C s1

  def SurfaceBranches.anyScoped {σ : Type} (spec : SurfaceAnySpec σ) : List (SurfacePat × SurfaceExpr) → σ → Bool
    | [], _ => false
    | (p, b) :: rest, s =>
        (match spec.enterPat p (spec.enterChild s) with
         | none => false
         | some s1 => SurfaceExpr.anyScoped spec b s1) ||
        SurfaceBranches.anyScoped spec rest s

  /-- Total structural short-circuiting query over `SurfaceExpr` (`brecOn`, zero `WellFounded.fix`). -/
  def SurfaceExpr.anyScoped {σ : Type} (spec : SurfaceAnySpec σ) : SurfaceExpr → σ → Bool
    | .leaf k, s => spec.onLeaf s k
    | .var x ls?, s => spec.onVar s false x ls?
    | .noImpVar x ls?, s => spec.onVar s true x ls?
    | .qvar m x ls?, s => spec.onQVar s false m x ls?
    | .noImpQVar m x ls?, s => spec.onQVar s true m x ls?
    | .hole h?, s => spec.onHole s h?
    | .app f u, s =>
        spec.onApp s f u ||
        SurfaceExpr.anyScoped spec f (spec.enterAppFn s) ||
        SurfaceExpr.anyScoped spec u (spec.enterChild s)
    | .unOp op a, s => spec.onUnOp s op || SurfaceExpr.anyScoped spec a (spec.enterChild s)
    | .plam i a, s =>
        match spec.enterDim i (spec.enterChild s) with
        | none => false
        | some s1 => SurfaceExpr.anyScoped spec a s1
    | .proj a _, s => SurfaceExpr.anyScoped spec a (spec.enterChild s)
    | .binOp op a b, s =>
        let sc := spec.enterChild s
        spec.onBinOp s op || SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc
    | .arrow a b, s | .prod a b, s | .eqPath a b, s =>
        let sc := spec.enterChild s
        SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc
    | .pi _ x a b, s | .sigma x a b, s | .cPi x a b, s | .cSigma x a b, s =>
        let sc := spec.enterChild s
        SurfaceExpr.anyScoped spec a sc ||
        (match spec.enterTerm false x sc with | none => false | some s1 => SurfaceExpr.anyScoped spec b s1)
    | .quot a x y r, s | .cQuot a x y r, s =>
        let sc := spec.enterChild s
        SurfaceExpr.anyScoped spec a sc ||
        (match spec.enterTerm false x sc with
         | none => false
         | some s1 =>
             match spec.enterTerm false y s1 with
             | none => false
             | some s2 => SurfaceExpr.anyScoped spec r s2)
    | .lam x a? b, s =>
        let sc := spec.enterChild s
        SurfaceOptExpr.anyScoped spec a? sc ||
        (match spec.enterTerm true x sc with | none => false | some s1 => SurfaceExpr.anyScoped spec b s1)
    | .pathP i a b c, s | .cPathP i a b c, s =>
        let sc := spec.enterChild s
        (match spec.enterDim i sc with | none => false | some s1 => SurfaceExpr.anyScoped spec a s1) ||
        SurfaceExpr.anyScoped spec b sc || SurfaceExpr.anyScoped spec c sc
    | .id a b c, s | .cId a b c, s | .path a b c, s =>
        let sc := spec.enterChild s
        SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc || SurfaceExpr.anyScoped spec c sc
    | .quotEq a b c r, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc || SurfaceExpr.anyScoped spec c sc
    | .quotTrunc a b c d r r', s =>
        let sc := spec.enterChild s
        spec.onDim sc r || spec.onDim sc r' ||
        SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc ||
        SurfaceExpr.anyScoped spec c sc || SurfaceExpr.anyScoped spec d sc
    | .pushout a b c f g, s | .cPushout a b c f g, s =>
        let sc := spec.enterChild s
        SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc ||
        SurfaceExpr.anyScoped spec c sc || SurfaceExpr.anyScoped spec f sc || SurfaceExpr.anyScoped spec g sc
    | .glueP f? g? c r, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || SurfaceOptExpr.anyScoped spec f? sc ||
        SurfaceOptExpr.anyScoped spec g? sc || SurfaceExpr.anyScoped spec c sc
    | .split φ a ψ b, s =>
        let sc := spec.enterChild s
        spec.onCof sc φ || spec.onCof sc ψ || SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc
    | .glue φ a b c, s | .cGlue φ a b c, s | .unglue φ a b c, s =>
        let sc := spec.enterChild s
        spec.onCof sc φ || SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc || SurfaceExpr.anyScoped spec c sc
    | .glueTm φ a b c d f, s =>
        let sc := spec.enterChild s
        spec.onCof sc φ || SurfaceExpr.anyScoped spec a sc || SurfaceExpr.anyScoped spec b sc ||
        SurfaceExpr.anyScoped spec c sc || SurfaceExpr.anyScoped spec d sc || SurfaceExpr.anyScoped spec f sc
    | .com i a r r' φ j b c, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || spec.onDim sc r' || spec.onCof sc φ ||
        (match spec.enterDim i sc with | none => false | some s1 => SurfaceExpr.anyScoped spec a s1) ||
        (match spec.enterDim j sc with | none => false | some s1 => SurfaceExpr.anyScoped spec b s1) ||
        SurfaceExpr.anyScoped spec c sc
    | .fhcom a r r' φ j b c, s | .hcom a r r' φ j b c, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || spec.onDim sc r' || spec.onCof sc φ ||
        SurfaceExpr.anyScoped spec a sc ||
        (match spec.enterDim j sc with | none => false | some s1 => SurfaceExpr.anyScoped spec b s1) ||
        SurfaceExpr.anyScoped spec c sc
    | .coe i a r r' b, s | .coeSusp i a r r' b, s | .coeTrunc i a r r' b, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || spec.onDim sc r' ||
        (match spec.enterDim i sc with | none => false | some s1 => SurfaceExpr.anyScoped spec a s1) ||
        SurfaceExpr.anyScoped spec b sc
    | .coeId i a b c r r' d, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || spec.onDim sc r' ||
        (match spec.enterDim i sc with
         | none => false
         | some sd =>
             SurfaceExpr.anyScoped spec a sd || SurfaceExpr.anyScoped spec b sd || SurfaceExpr.anyScoped spec c sd) ||
        SurfaceExpr.anyScoped spec d sc
    | .coeQuot i A x y R r r' b, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || spec.onDim sc r' ||
        (match spec.enterDim i sc with
         | none => false
         | some sd =>
             SurfaceExpr.anyScoped spec A sd ||
             (match spec.enterTerm false x sd with
              | none => false
              | some s1 =>
                  match spec.enterTerm false y s1 with
                  | none => false
                  | some s2 => SurfaceExpr.anyScoped spec R s2)) ||
        SurfaceExpr.anyScoped spec b sc
    | .coePushout i a b c f g r r' d, s =>
        let sc := spec.enterChild s
        spec.onDim sc r || spec.onDim sc r' ||
        (match spec.enterDim i sc with
         | none => false
         | some sd =>
             SurfaceExpr.anyScoped spec a sd || SurfaceExpr.anyScoped spec b sd || SurfaceExpr.anyScoped spec c sd ||
             SurfaceExpr.anyScoped spec f sd || SurfaceExpr.anyScoped spec g sd) ||
        SurfaceExpr.anyScoped spec d sc
    | .emptyRec m? t, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc || SurfaceExpr.anyScoped spec t sc
    | .boolRec m? t u0 u1, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc || SurfaceExpr.anyScoped spec t sc ||
        SurfaceExpr.anyScoped spec u0 sc || SurfaceExpr.anyScoped spec u1 sc
    | .natRec m? z k r step t, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc || SurfaceExpr.anyScoped spec z sc ||
        (match spec.enterTerm false k sc with
         | none => false
         | some s1 =>
             match spec.enterTerm false r s1 with
             | none => false
             | some s2 => SurfaceExpr.anyScoped spec step s2) ||
        SurfaceExpr.anyScoped spec t sc
    | .sumRec m? a u b w t, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc ||
        (match spec.enterTerm false a sc with | none => false | some s1 => SurfaceExpr.anyScoped spec u s1) ||
        (match spec.enterTerm false b sc with | none => false | some s1 => SurfaceExpr.anyScoped spec w s1) ||
        SurfaceExpr.anyScoped spec t sc
    | .listRec m? z h t r c xs, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc || SurfaceExpr.anyScoped spec z sc ||
        (match spec.enterTerm false h sc with
         | none => false
         | some s1 =>
             match spec.enterTerm false t s1 with
             | none => false
             | some s2 =>
                 match spec.enterTerm false r s2 with
                 | none => false
                 | some s3 => SurfaceExpr.anyScoped spec c s3) ||
        SurfaceExpr.anyScoped spec xs sc
    | .s1Rec m? b i l sc0, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc || SurfaceExpr.anyScoped spec b sc ||
        (match spec.enterDim i sc with | none => false | some s1 => SurfaceExpr.anyScoped spec l s1) ||
        SurfaceExpr.anyScoped spec sc0 sc
    | .suspRec m? nT sT a i m sc0, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc || SurfaceExpr.anyScoped spec nT sc || SurfaceExpr.anyScoped spec sT sc ||
        (match spec.enterTerm false a sc with
         | none => false
         | some s1 =>
             match spec.enterDim i s1 with
             | none => false
             | some s2 => SurfaceExpr.anyScoped spec m s2) ||
        SurfaceExpr.anyScoped spec sc0 sc
    | .truncRec m? a f sq sc0, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc ||
        (match spec.enterTerm false a sc with | none => false | some s1 => SurfaceExpr.anyScoped spec f s1) ||
        SurfaceExpr.anyScoped spec sq sc || SurfaceExpr.anyScoped spec sc0 sc
    | .idRec y p C A a0 dT e', s =>
        let sc := spec.enterChild s
        (match spec.enterTerm false y sc with
         | none => false
         | some s1 =>
             match spec.enterTerm false p s1 with
             | none => false
             | some s2 => SurfaceExpr.anyScoped spec C s2) ||
        SurfaceExpr.anyScoped spec A sc || SurfaceExpr.anyScoped spec a0 sc ||
        SurfaceExpr.anyScoped spec dT sc || SurfaceExpr.anyScoped spec e' sc
    | .quotRec m? a f eq tr sc0, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc ||
        (match spec.enterTerm false a sc with | none => false | some s1 => SurfaceExpr.anyScoped spec f s1) ||
        SurfaceExpr.anyScoped spec eq sc || SurfaceExpr.anyScoped spec tr sc || SurfaceExpr.anyScoped spec sc0 sc
    | .pushoutRec m? a fl b fr c i fg sc0, s =>
        let sc := spec.enterChild s
        SurfaceOptMotive.anyScoped spec m? sc ||
        (match spec.enterTerm false a sc with | none => false | some s1 => SurfaceExpr.anyScoped spec fl s1) ||
        (match spec.enterTerm false b sc with | none => false | some s1 => SurfaceExpr.anyScoped spec fr s1) ||
        (match spec.enterTerm false c sc with
         | none => false
         | some s1 =>
             match spec.enterDim i s1 with
             | none => false
             | some s2 => SurfaceExpr.anyScoped spec fg s2) ||
        SurfaceExpr.anyScoped spec sc0 sc
    | .letIn x ty? eVal body, s =>
        let sc := spec.enterChild s
        SurfaceOptExpr.anyScoped spec ty? sc || SurfaceExpr.anyScoped spec eVal sc ||
        (match spec.enterTerm false x sc with | none => false | some s1 => SurfaceExpr.anyScoped spec body s1)
    | .matchExpr sc0 m? brs, s =>
        let sc := spec.enterChild s
        SurfaceExpr.anyScoped spec sc0 sc || SurfaceOptMotive.anyScoped spec m? sc || SurfaceBranches.anyScoped spec brs sc
    | .byTactics tacs, s =>
        spec.onByTactics s || (spec.enterTactics && SurfaceTactics.anyScoped spec tacs (spec.enterChild s))
end

mutual
  def SurfaceOptExpr.foldAcc {β : Type} (onVar : Bool → Name → Option (List SLvl) → β → β)
      (onBinder : Name → β → β) : Option SurfaceExpr → β → β
    | none, acc => acc
    | some e, acc => SurfaceExpr.foldAcc onVar onBinder e acc

  def SurfaceOptMotive.foldAcc {β : Type} (onVar : Bool → Name → Option (List SLvl) → β → β)
      (onBinder : Name → β → β) : Option (Name × SurfaceExpr) → β → β
    | none, acc => acc
    | some (x, C), acc => onBinder x (SurfaceExpr.foldAcc onVar onBinder C acc)

  def SurfaceBranches.foldAcc {β : Type} (onVar : Bool → Name → Option (List SLvl) → β → β)
      (onBinder : Name → β → β) : List (SurfacePat × SurfaceExpr) → β → β
    | [], acc => acc
    | (p, b) :: rest, acc =>
        let acc1 := SurfaceBranches.foldAcc onVar onBinder rest acc
        let acc2 := SurfaceExpr.foldAcc onVar onBinder b acc1
        (surfacePatNames p).foldr onBinder acc2

  /-- Total linear-time right-accumulator fold over term variables and binders of `SurfaceExpr` (#148). -/
  def SurfaceExpr.foldAcc {β : Type} (onVar : Bool → Name → Option (List SLvl) → β → β)
      (onBinder : Name → β → β) : SurfaceExpr → β → β
    | .var x ls?, acc => onVar false x ls? acc
    | .noImpVar x ls?, acc => onVar true x ls? acc
    | .leaf _, acc | .qvar _ _ _, acc | .noImpQVar _ _ _, acc | .hole _, acc | .byTactics _, acc => acc
    | .unOp _ a, acc | .plam _ a, acc | .proj a _, acc => SurfaceExpr.foldAcc onVar onBinder a acc
    | .binOp _ a b, acc | .arrow a b, acc | .prod a b, acc | .app a b, acc | .eqPath a b, acc
    | .split _ a _ b, acc | .coe _ a _ _ b, acc | .coeSusp _ a _ _ b, acc | .coeTrunc _ a _ _ b, acc =>
        SurfaceExpr.foldAcc onVar onBinder a (SurfaceExpr.foldAcc onVar onBinder b acc)
    | .pi _ x a b, acc | .sigma x a b, acc | .cPi x a b, acc | .cSigma x a b, acc =>
        onBinder x (SurfaceExpr.foldAcc onVar onBinder a (SurfaceExpr.foldAcc onVar onBinder b acc))
    | .quot a x y r, acc | .cQuot a x y r, acc =>
        onBinder x (onBinder y (SurfaceExpr.foldAcc onVar onBinder a (SurfaceExpr.foldAcc onVar onBinder r acc)))
    | .lam x a? b, acc =>
        onBinder x (SurfaceOptExpr.foldAcc onVar onBinder a? (SurfaceExpr.foldAcc onVar onBinder b acc))
    | .pathP _ a b c, acc | .cPathP _ a b c, acc | .id a b c, acc | .cId a b c, acc | .path a b c, acc
    | .quotEq a b c _, acc | .glue _ a b c, acc | .cGlue _ a b c, acc | .unglue _ a b c, acc
    | .com _ a _ _ _ _ b c, acc | .fhcom a _ _ _ _ b c, acc | .hcom a _ _ _ _ b c, acc =>
        SurfaceExpr.foldAcc onVar onBinder a (SurfaceExpr.foldAcc onVar onBinder b (SurfaceExpr.foldAcc onVar onBinder c acc))
    | .coeId _ a b c _ _ d, acc | .quotTrunc a b c d _ _, acc =>
        SurfaceExpr.foldAcc onVar onBinder a (SurfaceExpr.foldAcc onVar onBinder b
          (SurfaceExpr.foldAcc onVar onBinder c (SurfaceExpr.foldAcc onVar onBinder d acc)))
    | .coeQuot _ A x y R _ _ b, acc =>
        onBinder x (onBinder y (SurfaceExpr.foldAcc onVar onBinder A
          (SurfaceExpr.foldAcc onVar onBinder R (SurfaceExpr.foldAcc onVar onBinder b acc))))
    | .glueTm _ a b c d e, acc | .pushout a b c d e, acc | .cPushout a b c d e, acc =>
        SurfaceExpr.foldAcc onVar onBinder a (SurfaceExpr.foldAcc onVar onBinder b
          (SurfaceExpr.foldAcc onVar onBinder c (SurfaceExpr.foldAcc onVar onBinder d (SurfaceExpr.foldAcc onVar onBinder e acc))))
    | .glueP f? g? c _, acc =>
        SurfaceOptExpr.foldAcc onVar onBinder f? (SurfaceOptExpr.foldAcc onVar onBinder g? (SurfaceExpr.foldAcc onVar onBinder c acc))
    | .coePushout _ A B C f g _ _ b, acc =>
        SurfaceExpr.foldAcc onVar onBinder A (SurfaceExpr.foldAcc onVar onBinder B (SurfaceExpr.foldAcc onVar onBinder C
          (SurfaceExpr.foldAcc onVar onBinder f (SurfaceExpr.foldAcc onVar onBinder g (SurfaceExpr.foldAcc onVar onBinder b acc)))))
    | .emptyRec m? t, acc =>
        SurfaceOptMotive.foldAcc onVar onBinder m? (SurfaceExpr.foldAcc onVar onBinder t acc)
    | .boolRec m? t u0 u1, acc =>
        SurfaceOptMotive.foldAcc onVar onBinder m? (SurfaceExpr.foldAcc onVar onBinder t
          (SurfaceExpr.foldAcc onVar onBinder u0 (SurfaceExpr.foldAcc onVar onBinder u1 acc)))
    | .natRec m? z k r s t, acc =>
        onBinder k (onBinder r (SurfaceOptMotive.foldAcc onVar onBinder m?
          (SurfaceExpr.foldAcc onVar onBinder z (SurfaceExpr.foldAcc onVar onBinder s (SurfaceExpr.foldAcc onVar onBinder t acc)))))
    | .sumRec m? a u b w t, acc =>
        onBinder a (onBinder b (SurfaceOptMotive.foldAcc onVar onBinder m?
          (SurfaceExpr.foldAcc onVar onBinder u (SurfaceExpr.foldAcc onVar onBinder w (SurfaceExpr.foldAcc onVar onBinder t acc)))))
    | .listRec m? z h t r c xs, acc =>
        onBinder h (onBinder t (onBinder r (SurfaceOptMotive.foldAcc onVar onBinder m?
          (SurfaceExpr.foldAcc onVar onBinder z (SurfaceExpr.foldAcc onVar onBinder c (SurfaceExpr.foldAcc onVar onBinder xs acc))))))
    | .s1Rec m? b _ l sc, acc =>
        SurfaceOptMotive.foldAcc onVar onBinder m? (SurfaceExpr.foldAcc onVar onBinder b
          (SurfaceExpr.foldAcc onVar onBinder l (SurfaceExpr.foldAcc onVar onBinder sc acc)))
    | .suspRec m? nT sT a _ m sc, acc =>
        onBinder a (SurfaceOptMotive.foldAcc onVar onBinder m? (SurfaceExpr.foldAcc onVar onBinder nT
          (SurfaceExpr.foldAcc onVar onBinder sT (SurfaceExpr.foldAcc onVar onBinder m (SurfaceExpr.foldAcc onVar onBinder sc acc)))))
    | .truncRec m? a f sq sc, acc =>
        onBinder a (SurfaceOptMotive.foldAcc onVar onBinder m? (SurfaceExpr.foldAcc onVar onBinder f
          (SurfaceExpr.foldAcc onVar onBinder sq (SurfaceExpr.foldAcc onVar onBinder sc acc))))
    | .idRec y p C A a0 dT e, acc =>
        onBinder y (onBinder p (SurfaceExpr.foldAcc onVar onBinder C (SurfaceExpr.foldAcc onVar onBinder A
          (SurfaceExpr.foldAcc onVar onBinder a0 (SurfaceExpr.foldAcc onVar onBinder dT (SurfaceExpr.foldAcc onVar onBinder e acc))))))
    | .quotRec m? a f eq tr sc, acc =>
        onBinder a (SurfaceOptMotive.foldAcc onVar onBinder m? (SurfaceExpr.foldAcc onVar onBinder f
          (SurfaceExpr.foldAcc onVar onBinder eq (SurfaceExpr.foldAcc onVar onBinder tr (SurfaceExpr.foldAcc onVar onBinder sc acc)))))
    | .pushoutRec m? a fl b fr c _ fg sc, acc =>
        onBinder a (onBinder b (onBinder c (SurfaceOptMotive.foldAcc onVar onBinder m?
          (SurfaceExpr.foldAcc onVar onBinder fl (SurfaceExpr.foldAcc onVar onBinder fr
            (SurfaceExpr.foldAcc onVar onBinder fg (SurfaceExpr.foldAcc onVar onBinder sc acc)))))))
    | .letIn x ty? e body, acc =>
        onBinder x (SurfaceOptExpr.foldAcc onVar onBinder ty?
          (SurfaceExpr.foldAcc onVar onBinder e (SurfaceExpr.foldAcc onVar onBinder body acc)))
    | .matchExpr sc m? brs, acc =>
        SurfaceExpr.foldAcc onVar onBinder sc (SurfaceOptMotive.foldAcc onVar onBinder m?
          (SurfaceBranches.foldAcc onVar onBinder brs acc))
end

/-- Configuration for total scoped `SurfaceExpr → SurfaceExpr` AST transformations (#148). -/
structure SurfaceMapSpec (σ : Type) where
  onVar : σ → Bool → Name → Option (List SLvl) → SurfaceExpr :=
    fun _ noImp x ls? => if noImp then .noImpVar x ls? else .var x ls?
  onQVar : σ → Bool → ModName → Name → Option (List SLvl) → SurfaceExpr :=
    fun _ noImp m x ls? => if noImp then .noImpQVar m x ls? else .qvar m x ls?
  enterTerm : Name → σ → σ := fun _ s => s
  enterPat : SurfacePat → σ → σ := fun _ s => s
  mapTactics : Bool := false

mutual
  def SurfaceTactic.mapScoped {σ : Type} (spec : SurfaceMapSpec σ) : SurfaceTactic → σ → SurfaceTactic
    | .exact e, s => .exact (SurfaceExpr.mapScoped spec e s)
    | .refine e, s => .refine (SurfaceExpr.mapScoped spec e s)
    | .apply e, s => .apply (SurfaceExpr.mapScoped spec e s)
    | .trans e, s => .trans (SurfaceExpr.mapScoped spec e s)
    | .ap e, s => .ap (SurfaceExpr.mapScoped spec e s)
    | .rewrite rev e, s => .rewrite rev (SurfaceExpr.mapScoped spec e s)
    | .ring e hs, s => .ring (SurfaceExpr.mapScoped spec e s) (SurfaceExprList.mapScoped spec hs s)
    | .linarith e hs, s => .linarith (SurfaceExpr.mapScoped spec e s) (SurfaceExprList.mapScoped spec hs s)
    | t, _ => t

  def SurfaceExprList.mapScoped {σ : Type} (spec : SurfaceMapSpec σ) : List SurfaceExpr → σ → List SurfaceExpr
    | [], _ => []
    | e :: es, s => SurfaceExpr.mapScoped spec e s :: SurfaceExprList.mapScoped spec es s

  def SurfaceTactics.mapScoped {σ : Type} (spec : SurfaceMapSpec σ) : List SurfaceTactic → σ → List SurfaceTactic
    | [], _ => []
    | t :: ts, s => SurfaceTactic.mapScoped spec t s :: SurfaceTactics.mapScoped spec ts s

  def SurfaceOptExpr.mapScoped {σ : Type} (spec : SurfaceMapSpec σ) : Option SurfaceExpr → σ → Option SurfaceExpr
    | none, _ => none
    | some e, s => some (SurfaceExpr.mapScoped spec e s)

  def SurfaceOptMotive.mapScoped {σ : Type} (spec : SurfaceMapSpec σ) :
      Option (Name × SurfaceExpr) → σ → Option (Name × SurfaceExpr)
    | none, _ => none
    | some (x, C), s => some (x, SurfaceExpr.mapScoped spec C (spec.enterTerm x s))

  def SurfaceBranches.mapScoped {σ : Type} (spec : SurfaceMapSpec σ) :
      List (SurfacePat × SurfaceExpr) → σ → List (SurfacePat × SurfaceExpr)
    | [], _ => []
    | (p, b) :: rest, s =>
        (p, SurfaceExpr.mapScoped spec b (spec.enterPat p s)) :: SurfaceBranches.mapScoped spec rest s

  /-- Total structural scoped transformer over `SurfaceExpr` (`brecOn`, zero `WellFounded.fix`). -/
  def SurfaceExpr.mapScoped {σ : Type} (spec : SurfaceMapSpec σ) : SurfaceExpr → σ → SurfaceExpr
    | .leaf l, _ => .leaf l
    | .var x ls?, s => spec.onVar s false x ls?
    | .noImpVar x ls?, s => spec.onVar s true x ls?
    | .qvar m x ls?, s => spec.onQVar s false m x ls?
    | .noImpQVar m x ls?, s => spec.onQVar s true m x ls?
    | .hole h, _ => .hole h
    | .unOp op a, s => .unOp op (SurfaceExpr.mapScoped spec a s)
    | .binOp op a b, s => .binOp op (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
    | .proj a f, s => .proj (SurfaceExpr.mapScoped spec a s) f
    | .plam i b, s => .plam i (SurfaceExpr.mapScoped spec b s)
    | .arrow a b, s => .arrow (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
    | .prod a b, s => .prod (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
    | .app a b, s => .app (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
    | .eqPath a b, s => .eqPath (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
    | .pi m x a b, s => .pi m x (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b (spec.enterTerm x s))
    | .sigma x a b, s => .sigma x (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b (spec.enterTerm x s))
    | .cPi x a b, s => .cPi x (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b (spec.enterTerm x s))
    | .cSigma x a b, s => .cSigma x (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b (spec.enterTerm x s))
    | .quot a x y r, s =>
        .quot (SurfaceExpr.mapScoped spec a s) x y (SurfaceExpr.mapScoped spec r (spec.enterTerm y (spec.enterTerm x s)))
    | .cQuot a x y r, s =>
        .cQuot (SurfaceExpr.mapScoped spec a s) x y (SurfaceExpr.mapScoped spec r (spec.enterTerm y (spec.enterTerm x s)))
    | .lam x a? b, s => .lam x (SurfaceOptExpr.mapScoped spec a? s) (SurfaceExpr.mapScoped spec b (spec.enterTerm x s))
    | .pathP i a b c, s => .pathP i (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .cPathP i a b c, s => .cPathP i (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .id a b c, s => .id (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .cId a b c, s => .cId (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .path a b c, s => .path (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .quotEq a b c r, s => .quotEq (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s) r
    | .quotTrunc a b c d r r', s =>
        .quotTrunc (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
          (SurfaceExpr.mapScoped spec c s) (SurfaceExpr.mapScoped spec d s) r r'
    | .pushout a b c f g, s =>
        .pushout (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
          (SurfaceExpr.mapScoped spec c s) (SurfaceExpr.mapScoped spec f s) (SurfaceExpr.mapScoped spec g s)
    | .cPushout a b c f g, s =>
        .cPushout (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
          (SurfaceExpr.mapScoped spec c s) (SurfaceExpr.mapScoped spec f s) (SurfaceExpr.mapScoped spec g s)
    | .glueP f? g? c r, s =>
        .glueP (SurfaceOptExpr.mapScoped spec f? s) (SurfaceOptExpr.mapScoped spec g? s) (SurfaceExpr.mapScoped spec c s) r
    | .split φ a ψ b, s => .split φ (SurfaceExpr.mapScoped spec a s) ψ (SurfaceExpr.mapScoped spec b s)
    | .glue φ a b c, s => .glue φ (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .cGlue φ a b c, s => .cGlue φ (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .glueTm φ a b c d e, s =>
        .glueTm φ (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
          (SurfaceExpr.mapScoped spec c s) (SurfaceExpr.mapScoped spec d s) (SurfaceExpr.mapScoped spec e s)
    | .unglue φ a b c, s => .unglue φ (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s) (SurfaceExpr.mapScoped spec c s)
    | .coe i a r r' b, s => .coe i (SurfaceExpr.mapScoped spec a s) r r' (SurfaceExpr.mapScoped spec b s)
    | .coeSusp i a r r' b, s => .coeSusp i (SurfaceExpr.mapScoped spec a s) r r' (SurfaceExpr.mapScoped spec b s)
    | .coeTrunc i a r r' b, s => .coeTrunc i (SurfaceExpr.mapScoped spec a s) r r' (SurfaceExpr.mapScoped spec b s)
    | .coeId i a b c r r' d, s =>
        .coeId i (SurfaceExpr.mapScoped spec a s) (SurfaceExpr.mapScoped spec b s)
          (SurfaceExpr.mapScoped spec c s) r r' (SurfaceExpr.mapScoped spec d s)
    | .coeQuot i A x y R r r' b, s =>
        .coeQuot i (SurfaceExpr.mapScoped spec A s) x y
          (SurfaceExpr.mapScoped spec R (spec.enterTerm y (spec.enterTerm x s))) r r' (SurfaceExpr.mapScoped spec b s)
    | .coePushout i A B C f g r r' b, s =>
        .coePushout i (SurfaceExpr.mapScoped spec A s) (SurfaceExpr.mapScoped spec B s) (SurfaceExpr.mapScoped spec C s)
          (SurfaceExpr.mapScoped spec f s) (SurfaceExpr.mapScoped spec g s) r r' (SurfaceExpr.mapScoped spec b s)
    | .com i a r r' φ j t b, s =>
        .com i (SurfaceExpr.mapScoped spec a s) r r' φ j (SurfaceExpr.mapScoped spec t s) (SurfaceExpr.mapScoped spec b s)
    | .fhcom a r r' φ j t b, s =>
        .fhcom (SurfaceExpr.mapScoped spec a s) r r' φ j (SurfaceExpr.mapScoped spec t s) (SurfaceExpr.mapScoped spec b s)
    | .hcom a r r' φ j t b, s =>
        .hcom (SurfaceExpr.mapScoped spec a s) r r' φ j (SurfaceExpr.mapScoped spec t s) (SurfaceExpr.mapScoped spec b s)
    | .emptyRec m? t, s => .emptyRec (SurfaceOptMotive.mapScoped spec m? s) (SurfaceExpr.mapScoped spec t s)
    | .boolRec m? t u0 u1, s =>
        .boolRec (SurfaceOptMotive.mapScoped spec m? s) (SurfaceExpr.mapScoped spec t s)
          (SurfaceExpr.mapScoped spec u0 s) (SurfaceExpr.mapScoped spec u1 s)
    | .natRec m? z k r step t, s =>
        .natRec (SurfaceOptMotive.mapScoped spec m? s) (SurfaceExpr.mapScoped spec z s) k r
          (SurfaceExpr.mapScoped spec step (spec.enterTerm r (spec.enterTerm k s))) (SurfaceExpr.mapScoped spec t s)
    | .sumRec m? a u b w t, s =>
        .sumRec (SurfaceOptMotive.mapScoped spec m? s) a (SurfaceExpr.mapScoped spec u (spec.enterTerm a s))
          b (SurfaceExpr.mapScoped spec w (spec.enterTerm b s)) (SurfaceExpr.mapScoped spec t s)
    | .listRec m? z h t r c xs, s =>
        .listRec (SurfaceOptMotive.mapScoped spec m? s) (SurfaceExpr.mapScoped spec z s) h t r
          (SurfaceExpr.mapScoped spec c (spec.enterTerm r (spec.enterTerm t (spec.enterTerm h s))))
          (SurfaceExpr.mapScoped spec xs s)
    | .s1Rec m? b i l sc, s =>
        .s1Rec (SurfaceOptMotive.mapScoped spec m? s) (SurfaceExpr.mapScoped spec b s) i
          (SurfaceExpr.mapScoped spec l s) (SurfaceExpr.mapScoped spec sc s)
    | .suspRec m? nT sT a i m sc, s =>
        .suspRec (SurfaceOptMotive.mapScoped spec m? s) (SurfaceExpr.mapScoped spec nT s) (SurfaceExpr.mapScoped spec sT s)
          a i (SurfaceExpr.mapScoped spec m (spec.enterTerm a s)) (SurfaceExpr.mapScoped spec sc s)
    | .truncRec m? a f sq sc, s =>
        .truncRec (SurfaceOptMotive.mapScoped spec m? s) a (SurfaceExpr.mapScoped spec f (spec.enterTerm a s))
          (SurfaceExpr.mapScoped spec sq s) (SurfaceExpr.mapScoped spec sc s)
    | .idRec y p C A a0 dT e, s =>
        .idRec y p (SurfaceExpr.mapScoped spec C (spec.enterTerm p (spec.enterTerm y s)))
          (SurfaceExpr.mapScoped spec A s) (SurfaceExpr.mapScoped spec a0 s)
          (SurfaceExpr.mapScoped spec dT s) (SurfaceExpr.mapScoped spec e s)
    | .quotRec m? a f eq tr sc, s =>
        .quotRec (SurfaceOptMotive.mapScoped spec m? s) a (SurfaceExpr.mapScoped spec f (spec.enterTerm a s))
          (SurfaceExpr.mapScoped spec eq s) (SurfaceExpr.mapScoped spec tr s) (SurfaceExpr.mapScoped spec sc s)
    | .pushoutRec m? a fl b fr c i fg sc, s =>
        .pushoutRec (SurfaceOptMotive.mapScoped spec m? s) a (SurfaceExpr.mapScoped spec fl (spec.enterTerm a s))
          b (SurfaceExpr.mapScoped spec fr (spec.enterTerm b s)) c i
          (SurfaceExpr.mapScoped spec fg (spec.enterTerm c s)) (SurfaceExpr.mapScoped spec sc s)
    | .letIn x ty? e body, s =>
        .letIn x (SurfaceOptExpr.mapScoped spec ty? s) (SurfaceExpr.mapScoped spec e s)
          (SurfaceExpr.mapScoped spec body (spec.enterTerm x s))
    | .matchExpr sc m? brs, s =>
        .matchExpr (SurfaceExpr.mapScoped spec sc s) (SurfaceOptMotive.mapScoped spec m? s)
          (SurfaceBranches.mapScoped spec brs s)
    | .byTactics tacs, s =>
        if spec.mapTactics then .byTactics (SurfaceTactics.mapScoped spec tacs s) else .byTactics tacs
end

/-! ### Factored `hasNamedHole`, `surfaceVarFree`, and `scrutBindersOk` (`#148`) -/

/-- Spec for detecting named `?h` holes anywhere inside a `SurfaceExpr` (including nested `by { ... }`
    tactic arguments, `refine` included: issue #155). -/
abbrev surfaceNamedHoleSpec : SurfaceAnySpec Unit :=
  { onHole := fun _ h? => h?.isSome
    enterTactics := true }

/-- Check whether a `SurfaceTactic` contains any named hole `?h`. -/
def SurfaceTactic.hasNamedHole (t : SurfaceTactic) : Bool := SurfaceTactic.anyScoped surfaceNamedHoleSpec t ()

/-- Check whether a tactic list contains a named hole `?h` in any tactic, `refine` included. -/
def SurfaceTactics.hasNamedHole (ts : List SurfaceTactic) : Bool := SurfaceTactics.anyScoped surfaceNamedHoleSpec ts ()

/-- Check whether any `match` branch body contains a named hole `?h`. -/
def SurfaceBranches.hasNamedHole (bs : List (SurfacePat × SurfaceExpr)) : Bool :=
  SurfaceBranches.anyScoped surfaceNamedHoleSpec bs ()

/-- Check whether a `SurfaceExpr` (including nested `by { ... }` tactics, motives,
    `let` annotations, and `match` branches) contains any named hole `?h`. -/
def SurfaceExpr.hasNamedHole (e : SurfaceExpr) : Bool := SurfaceExpr.anyScoped surfaceNamedHoleSpec e ()

/-- Check whether any parameter type, return type, or body of a `SurfaceDecl` contains a named hole `?h`. -/
def SurfaceDecl.hasNamedHole (d : SurfaceDecl) : Bool :=
  d.params.any (fun p => p.ty.hasNamedHole) ||
  d.retTy.hasNamedHole ||
  (match d.body with | none => false | some b => b.hasNamedHole)

/-- Spec for free term-variable occurrence on `SurfaceExpr` (shared by `Validate`, `Section`, and `Elab`). -/
abbrev surfaceVarFreeSpec (v : Name) : SurfaceAnySpec Unit :=
  { onVar := fun _ _ x _ => nameEq v x
    enterTerm := fun isLam x _ =>
      if (if isLam then !nameEq x wildcardName && nameEq v x else nameEq v x) then none else some ()
    enterPat := fun p _ => if surfacePatBinds v p then none else some () }

/-- Check whether term variable `v` occurs free in a `SurfaceExpr` (shared by `Validate` and `Elab`). -/
abbrev surfaceVarFree (v : Name) (e : SurfaceExpr) : Bool := SurfaceExpr.anyScoped (surfaceVarFreeSpec v) e ()

abbrev surfaceOptVarFree (v : Name) (e? : Option SurfaceExpr) : Bool :=
  SurfaceOptExpr.anyScoped (surfaceVarFreeSpec v) e? ()

abbrev surfaceMotiveVarFree (v : Name) (m? : Option (Name × SurfaceExpr)) : Bool :=
  SurfaceOptMotive.anyScoped (surfaceVarFreeSpec v) m? ()

abbrev surfaceBranchesVarFree (v : Name) (brs : List (SurfacePat × SurfaceExpr)) : Bool :=
  SurfaceBranches.anyScoped (surfaceVarFreeSpec v) brs ()

/-- When a recursive step branch uses the scrutinee, the scrutinee stands for the constructor
    form over the pattern binders (`natStepScrut k`, `listStepScrut h t`), so those binders must
    be distinct names and not `_`: neither `cons _ t` nor `cons h h` can name `cons hd tl`
    (issue #38, PR #40 review, shared by `Validate`, `Binding`, and `Elab` in `#148`). -/
def scrutBindersOk (scrutName : Name) (pats : List Name) (step : SurfaceExpr) : Bool :=
  pats.any (nameEq · scrutName) || !surfaceVarFree scrutName step ||
    (distinctNames pats && !pats.any (nameEq · wildcardName))

/-- Check whether dimension variable names `x` (surface) and `x'` (core) refer to the same binder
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

/-! ### Total Structural Equality & Span-Insensitive Comparison (Issue #137) -/

-- Curried 1-level outer-dispatch structural equality on `SurfaceTactic` and `SurfaceExpr`
-- (compiles via structural `brecOn` with zero `partial` and zero `WellFounded.fix`).
mutual
  def SurfaceTactic.beq : SurfaceTactic → SurfaceTactic → Bool
    | .intro xs1 => fun | .intro xs2 => xs1 == xs2 | _ => false
    | .introDim i1 => fun | .introDim i2 => nameEq i1 i2 | _ => false
    | .exact e1 => fun | .exact e2 => SurfaceExpr.beq e1 e2 | _ => false
    | .refine e1 => fun | .refine e2 => SurfaceExpr.beq e1 e2 | _ => false
    | .apply e1 => fun | .apply e2 => SurfaceExpr.beq e1 e2 | _ => false
    | .rfl => fun | .rfl => true | _ => false
    | .sym => fun | .sym => true | _ => false
    | .trans m1 => fun | .trans m2 => SurfaceExpr.beq m1 m2 | _ => false
    | .ap f1 => fun | .ap f2 => SurfaceExpr.beq f1 f2 | _ => false
    | .splitGoal => fun | .splitGoal => true | _ => false
    | .cases x1 => fun | .cases x2 => nameEq x1 x2 | _ => false
    | .induction x1 => fun | .induction x2 => nameEq x1 x2 | _ => false
    | .rewrite r1 p1 => fun | .rewrite r2 p2 => r1 == r2 && SurfaceExpr.beq p1 p2 | _ => false
    | .ring c1 hs1 => fun | .ring c2 hs2 => SurfaceExpr.beq c1 c2 && SurfaceExprList.beq hs1 hs2 | _ => false
    | .linarith c1 hs1 => fun | .linarith c2 hs2 => SurfaceExpr.beq c1 c2 && SurfaceExprList.beq hs1 hs2 | _ => false

  def SurfaceExprList.beq : List SurfaceExpr → List SurfaceExpr → Bool
    | [] => fun | [] => true | _ => false
    | e1 :: es1 => fun | e2 :: es2 => SurfaceExpr.beq e1 e2 && SurfaceExprList.beq es1 es2 | _ => false

  def SurfaceTactics.beq : List SurfaceTactic → List SurfaceTactic → Bool
    | [] => fun | [] => true | _ => false
    | t1 :: ts1 => fun | t2 :: ts2 => SurfaceTactic.beq t1 t2 && SurfaceTactics.beq ts1 ts2 | _ => false

  def SurfaceBranches.beq : List (SurfacePat × SurfaceExpr) → List (SurfacePat × SurfaceExpr) → Bool
    | [] => fun | [] => true | _ => false
    | (p1, b1) :: br1 => fun
        | (p2, b2) :: br2 => p1 == p2 && SurfaceExpr.beq b1 b2 && SurfaceBranches.beq br1 br2
        | _ => false

  def SurfaceOptExpr.beq : Option SurfaceExpr → Option SurfaceExpr → Bool
    | none => fun | none => true | _ => false
    | some x => fun | some y => SurfaceExpr.beq x y | _ => false

  def SurfaceOptMotive.beq : Option (Name × SurfaceExpr) → Option (Name × SurfaceExpr) → Bool
    | none => fun | none => true | _ => false
    | some (x1, c1) => fun | some (x2, c2) => nameEq x1 x2 && SurfaceExpr.beq c1 c2 | _ => false

  def SurfaceExpr.beq : SurfaceExpr → SurfaceExpr → Bool
    | .leaf k1 => fun | .leaf k2 => k1 == k2 | _ => false
    | .unOp op1 a1 => fun | .unOp op2 a2 => op1 == op2 && SurfaceExpr.beq a1 a2 | _ => false
    | .binOp op1 a1 b1 => fun
        | .binOp op2 a2 b2 => op1 == op2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .var x1 l1 => fun | .var x2 l2 => nameEq x1 x2 && l1 == l2 | _ => false
    | .qvar m1 x1 l1 => fun
        | .qvar m2 x2 l2 => modNameEq m1 m2 && nameEq x1 x2 && l1 == l2
        | _ => false
    | .noImpVar x1 l1 => fun | .noImpVar x2 l2 => nameEq x1 x2 && l1 == l2 | _ => false
    | .noImpQVar m1 x1 l1 => fun
        | .noImpQVar m2 x2 l2 => modNameEq m1 m2 && nameEq x1 x2 && l1 == l2
        | _ => false
    | .pi m1 x1 a1 b1 => fun
        | .pi m2 x2 a2 b2 => m1 == m2 && nameEq x1 x2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .sigma x1 a1 b1 => fun
        | .sigma x2 a2 b2 => nameEq x1 x2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .pathP i1 a1 b1 c1 => fun
        | .pathP i2 a2 b2 c2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2
        | _ => false
    | .cPi x1 a1 b1 => fun
        | .cPi x2 a2 b2 => nameEq x1 x2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .cSigma x1 a1 b1 => fun
        | .cSigma x2 a2 b2 => nameEq x1 x2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .cPathP i1 a1 b1 c1 => fun
        | .cPathP i2 a2 b2 c2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2
        | _ => false
    | .id a1 b1 c1 => fun
        | .id a2 b2 c2 => SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2
        | _ => false
    | .cId a1 b1 c1 => fun
        | .cId a2 b2 c2 => SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2
        | _ => false
    | .quot a1 x1 y1 r1 => fun
        | .quot a2 x2 y2 r2 =>
            SurfaceExpr.beq a1 a2 && nameEq x1 x2 && nameEq y1 y2 && SurfaceExpr.beq r1 r2
        | _ => false
    | .cQuot a1 x1 y1 r1 => fun
        | .cQuot a2 x2 y2 r2 =>
            SurfaceExpr.beq a1 a2 && nameEq x1 x2 && nameEq y1 y2 && SurfaceExpr.beq r1 r2
        | _ => false
    | .quotEq a1 b1 c1 r1 => fun
        | .quotEq a2 b2 c2 r2 =>
            SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2 && r1 == r2
        | _ => false
    | .quotTrunc a1 b1 c1 d1 r1 s1 => fun
        | .quotTrunc a2 b2 c2 d2 r2 s2 =>
            SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2 &&
            SurfaceExpr.beq d1 d2 && r1 == r2 && s1 == s2
        | _ => false
    | .pushout a1 b1 c1 f1 g1 => fun
        | .pushout a2 b2 c2 f2 g2 =>
            SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2 &&
            SurfaceExpr.beq f1 f2 && SurfaceExpr.beq g1 g2
        | _ => false
    | .cPushout a1 b1 c1 f1 g1 => fun
        | .cPushout a2 b2 c2 f2 g2 =>
            SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2 &&
            SurfaceExpr.beq f1 f2 && SurfaceExpr.beq g1 g2
        | _ => false
    | .glueP f1 g1 c1 r1 => fun
        | .glueP f2 g2 c2 r2 =>
            SurfaceOptExpr.beq f1 f2 && SurfaceOptExpr.beq g1 g2 && SurfaceExpr.beq c1 c2 && r1 == r2
        | _ => false
    | .arrow a1 b1 => fun | .arrow a2 b2 => SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 | _ => false
    | .prod a1 b1 => fun | .prod a2 b2 => SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 | _ => false
    | .path a1 b1 c1 => fun
        | .path a2 b2 c2 => SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2
        | _ => false
    | .eqPath a1 b1 => fun | .eqPath a2 b2 => SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 | _ => false
    | .lam x1 a1 b1 => fun
        | .lam x2 a2 b2 => nameEq x1 x2 && SurfaceOptExpr.beq a1 a2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .app f1 u1 => fun | .app f2 u2 => SurfaceExpr.beq f1 f2 && SurfaceExpr.beq u1 u2 | _ => false
    | .plam i1 b1 => fun | .plam i2 b2 => nameEq i1 i2 && SurfaceExpr.beq b1 b2 | _ => false
    | .split φ1 t1 ψ1 u1 => fun
        | .split φ2 t2 ψ2 u2 => φ1 == φ2 && SurfaceExpr.beq t1 t2 && ψ1 == ψ2 && SurfaceExpr.beq u1 u2
        | _ => false
    | .glue φ1 t1 e1 b1 => fun
        | .glue φ2 t2 e2' b2 =>
            φ1 == φ2 && SurfaceExpr.beq t1 t2 && SurfaceExpr.beq e1 e2' && SurfaceExpr.beq b1 b2
        | _ => false
    | .cGlue φ1 t1 e1 b1 => fun
        | .cGlue φ2 t2 e2' b2 =>
            φ1 == φ2 && SurfaceExpr.beq t1 t2 && SurfaceExpr.beq e1 e2' && SurfaceExpr.beq b1 b2
        | _ => false
    | .glueTm φ1 t1 e1 u1 b1 a1 => fun
        | .glueTm φ2 t2 e2' u2 b2 a2 =>
            φ1 == φ2 && SurfaceExpr.beq t1 t2 && SurfaceExpr.beq e1 e2' &&
            SurfaceExpr.beq u1 u2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq a1 a2
        | _ => false
    | .unglue φ1 e1 b1 g1 => fun
        | .unglue φ2 e2' b2 g2 =>
            φ1 == φ2 && SurfaceExpr.beq e1 e2' && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq g1 g2
        | _ => false
    | .com i1 a1 r1 r1' φ1 j1 t1 b1 => fun
        | .com i2 a2 r2 r2' φ2 j2 t2 b2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && r1 == r2 && r1' == r2' &&
            φ1 == φ2 && nameEq j1 j2 && SurfaceExpr.beq t1 t2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .fhcom a1 r1 r1' φ1 j1 t1 b1 => fun
        | .fhcom a2 r2 r2' φ2 j2 t2 b2 =>
            SurfaceExpr.beq a1 a2 && r1 == r2 && r1' == r2' && φ1 == φ2 &&
            nameEq j1 j2 && SurfaceExpr.beq t1 t2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .coe i1 a1 r1 r1' b1 => fun
        | .coe i2 a2 r2 r2' b2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && r1 == r2 && r1' == r2' && SurfaceExpr.beq b1 b2
        | _ => false
    | .coeSusp i1 a1 r1 r1' b1 => fun
        | .coeSusp i2 a2 r2 r2' b2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && r1 == r2 && r1' == r2' && SurfaceExpr.beq b1 b2
        | _ => false
    | .coeTrunc i1 a1 r1 r1' b1 => fun
        | .coeTrunc i2 a2 r2 r2' b2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && r1 == r2 && r1' == r2' && SurfaceExpr.beq b1 b2
        | _ => false
    | .coeId i1 a1 b1 c1 r1 r1' d1 => fun
        | .coeId i2 a2 b2 c2 r2 r2' d2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2 &&
            r1 == r2 && r1' == r2' && SurfaceExpr.beq d1 d2
        | _ => false
    | .coeQuot i1 a1 x1 y1 r1 s1 s1' b1 => fun
        | .coeQuot i2 a2 x2 y2 r2 s2 s2' b2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && nameEq x1 x2 && nameEq y1 y2 &&
            SurfaceExpr.beq r1 r2 && s1 == s2 && s1' == s2' && SurfaceExpr.beq b1 b2
        | _ => false
    | .coePushout i1 a1 b1 c1 f1 g1 r1 r1' d1 => fun
        | .coePushout i2 a2 b2 c2 f2 g2 r2 r2' d2 =>
            nameEq i1 i2 && SurfaceExpr.beq a1 a2 && SurfaceExpr.beq b1 b2 && SurfaceExpr.beq c1 c2 &&
            SurfaceExpr.beq f1 f2 && SurfaceExpr.beq g1 g2 && r1 == r2 && r1' == r2' && SurfaceExpr.beq d1 d2
        | _ => false
    | .hcom a1 r1 r1' φ1 j1 t1 b1 => fun
        | .hcom a2 r2 r2' φ2 j2 t2 b2 =>
            SurfaceExpr.beq a1 a2 && r1 == r2 && r1' == r2' && φ1 == φ2 &&
            nameEq j1 j2 && SurfaceExpr.beq t1 t2 && SurfaceExpr.beq b1 b2
        | _ => false
    | .emptyRec m1 t1 => fun
        | .emptyRec m2 t2 => SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq t1 t2
        | _ => false
    | .boolRec m1 t1 u1 v1 => fun
        | .boolRec m2 t2 u2 v2 =>
            SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq t1 t2 && SurfaceExpr.beq u1 u2 && SurfaceExpr.beq v1 v2
        | _ => false
    | .natRec m1 z1 k1 r1 s1 t1 => fun
        | .natRec m2 z2 k2 r2 s2 t2 =>
            SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq z1 z2 && nameEq k1 k2 && nameEq r1 r2 &&
            SurfaceExpr.beq s1 s2 && SurfaceExpr.beq t1 t2
        | _ => false
    | .sumRec m1 a1 u1 b1 v1 t1 => fun
        | .sumRec m2 a2 u2 b2 v2 t2 =>
            SurfaceOptMotive.beq m1 m2 && nameEq a1 a2 && SurfaceExpr.beq u1 u2 && nameEq b1 b2 &&
            SurfaceExpr.beq v1 v2 && SurfaceExpr.beq t1 t2
        | _ => false
    | .listRec m1 z1 h1 t1 r1 c1 xs1 => fun
        | .listRec m2 z2 h2 t2 r2 c2 xs2 =>
            SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq z1 z2 && nameEq h1 h2 && nameEq t1 t2 &&
            nameEq r1 r2 && SurfaceExpr.beq c1 c2 && SurfaceExpr.beq xs1 xs2
        | _ => false
    | .s1Rec m1 b1 i1 l1 sc1 => fun
        | .s1Rec m2 b2 i2 l2 sc2 =>
            SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq b1 b2 && nameEq i1 i2 &&
            SurfaceExpr.beq l1 l2 && SurfaceExpr.beq sc1 sc2
        | _ => false
    | .suspRec m1 n1 s1 a1 i1 m1' sc1 => fun
        | .suspRec m2 n2 s2 a2 i2 m2' sc2 =>
            SurfaceOptMotive.beq m1 m2 && SurfaceExpr.beq n1 n2 && SurfaceExpr.beq s1 s2 &&
            nameEq a1 a2 && nameEq i1 i2 && SurfaceExpr.beq m1' m2' && SurfaceExpr.beq sc1 sc2
        | _ => false
    | .truncRec m1 a1 f1 sq1 sc1 => fun
        | .truncRec m2 a2 f2 sq2 sc2 =>
            SurfaceOptMotive.beq m1 m2 && nameEq a1 a2 && SurfaceExpr.beq f1 f2 &&
            SurfaceExpr.beq sq1 sq2 && SurfaceExpr.beq sc1 sc2
        | _ => false
    | .idRec y1 p1 c1 a1 a01 d1 e1 => fun
        | .idRec y2 p2 c2 a2 a02 d2 e2' =>
            nameEq y1 y2 && nameEq p1 p2 && SurfaceExpr.beq c1 c2 && SurfaceExpr.beq a1 a2 &&
            SurfaceExpr.beq a01 a02 && SurfaceExpr.beq d1 d2 && SurfaceExpr.beq e1 e2'
        | _ => false
    | .quotRec m1 a1 f1 eq1 tr1 sc1 => fun
        | .quotRec m2 a2 f2 eq2 tr2 sc2 =>
            SurfaceOptMotive.beq m1 m2 && nameEq a1 a2 && SurfaceExpr.beq f1 f2 &&
            SurfaceExpr.beq eq1 eq2 && SurfaceExpr.beq tr1 tr2 && SurfaceExpr.beq sc1 sc2
        | _ => false
    | .pushoutRec m1 a1 fl1 b1 fr1 c1 i1 fg1 sc1 => fun
        | .pushoutRec m2 a2 fl2 b2 fr2 c2 i2 fg2 sc2 =>
            SurfaceOptMotive.beq m1 m2 && nameEq a1 a2 && SurfaceExpr.beq fl1 fl2 &&
            nameEq b1 b2 && SurfaceExpr.beq fr1 fr2 && nameEq c1 c2 && nameEq i1 i2 &&
            SurfaceExpr.beq fg1 fg2 && SurfaceExpr.beq sc1 sc2
        | _ => false
    | .proj a1 f1 => fun | .proj a2 f2 => SurfaceExpr.beq a1 a2 && nameEq f1 f2 | _ => false
    | .letIn x1 ty1 e1 b1 => fun
        | .letIn x2 ty2 e2' b2 =>
            nameEq x1 x2 && SurfaceOptExpr.beq ty1 ty2 && SurfaceExpr.beq e1 e2' && SurfaceExpr.beq b1 b2
        | _ => false
    | .matchExpr sc1 m1 br1 => fun
        | .matchExpr sc2 m2 br2 =>
            SurfaceExpr.beq sc1 sc2 && SurfaceOptMotive.beq m1 m2 && SurfaceBranches.beq br1 br2
        | _ => false
    | .byTactics ts1 => fun | .byTactics ts2 => SurfaceTactics.beq ts1 ts2 | _ => false
    | .hole h1 => fun | .hole h2 => h1 == h2 | _ => false
end

instance : BEq SurfaceTactic := ⟨SurfaceTactic.beq⟩
instance : BEq SurfaceExpr := ⟨SurfaceExpr.beq⟩

def SurfaceParam.beq (p1 p2 : SurfaceParam) : Bool :=
  p1.mode == p2.mode && nameEq p1.name p2.name && SurfaceExpr.beq p1.ty p2.ty

def SurfaceParams.beq : List SurfaceParam → List SurfaceParam → Bool
  | [], [] => true
  | p1 :: ps1, p2 :: ps2 => SurfaceParam.beq p1 p2 && SurfaceParams.beq ps1 ps2
  | _, _ => false

/-- Total span-insensitive structural equality on `SurfaceDecl` (used by LSP declaration-prefix reuse). -/
def SurfaceDecl.beqNoSpan (d1 d2 : SurfaceDecl) : Bool :=
  d1.kind == d2.kind &&
  nameEq d1.name d2.name &&
  d1.levelParams == d2.levelParams &&
  SurfaceParams.beq d1.params d2.params &&
  SurfaceExpr.beq d1.retTy d2.retTy &&
  SurfaceOptExpr.beq d1.body d2.body &&
  d1.structMeta? == d2.structMeta? &&
  d1.isInstance == d2.isInstance

/-- Span-insensitive structural equality on `SurfaceImportSpec`. -/
def SurfaceImportSpec.beqNoSpan (s1 s2 : SurfaceImportSpec) : Bool :=
  modNameEq s1.mod s2.mod && s1.alias? == s2.alias? && s1.filter == s2.filter

/-- Span-insensitive structural equality on `List SurfaceImportSpec`. -/
def SurfaceImportSpecs.beqNoSpan : List SurfaceImportSpec → List SurfaceImportSpec → Bool
  | [], [] => true
  | s1 :: ss1, s2 :: ss2 => SurfaceImportSpec.beqNoSpan s1 s2 && SurfaceImportSpecs.beqNoSpan ss1 ss2
  | _, _ => false

end Feijoa.Frontend.Surface
