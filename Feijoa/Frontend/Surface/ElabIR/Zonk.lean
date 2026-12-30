import Feijoa.Frontend.Surface.ElabIR.Ops

/-!
# Surface Elaboration State & Metavariable Zonking (`Feijoa.Frontend.Surface.ElabIR.Zonk`)

Global, local, and scoped cubical metavariable state structures (`GlobalInfo`, `LocalEntry`,
`MetaEntry`, `ElabState`), `BudgetRes`, and fuel-bounded `zonkLvl` / `zonk`.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

/-! ## 5. Global, Local & Metavariable State Structures -/

/-- Global declaration info tracked across topologically ordered surface modules. -/
structure GlobalInfo where
  mod : ModName
  name : Name
  levelParams : List Name := []
  ty : ETm
  modes : List BinderMode
  body? : Option ETm -- `some` only for transparent `def`
  structMeta? : Option SurfaceStructMeta := none
  /-- A declared instance (`SurfaceDecl.isInstance`), a tier-2 or tier-3 candidate (ADR-19). -/
  isInstance : Bool := false
  deriving DecidableEq

/-- Convert elaboration `GlobalInfo` list to `SurfaceMetaEnv` for shared `resolveStructField`. -/
def globalsToMetaEnv (globals : List GlobalInfo) : SurfaceMetaEnv :=
  globals.map fun g =>
    { mod := g.mod, name := g.name, modes := g.modes,
      levelArity := g.levelParams.length, structMeta? := g.structMeta?, isInstance := g.isInstance }

/-- Local variable entry (`val? = some e` for definitional `let` bindings). -/
structure LocalEntry where
  name : Name
  ty : ETm
  val? : Option ETm := none
  /-- The recursion hypothesis of a surface `match` step, a binder the source never wrote: no
      instance slot is filled with it (ADR-19), and the validator's scope has no entry for it (`Numbered.Ctx.skip`). -/
  recHyp : Bool := false

/-- Scoped cubical metavariable created in context `(d, Φ, n)` with optional expected type. -/
structure MetaEntry where
  id : Nat
  d : Nat
  Φ : List ECof
  n : Nat
  ty? : Option ETm := none
  sol : Option ETm := none

/-- Postponed unification constraint retaining its exact `(d, Φ, lctx)` context. -/
structure PostponedConstraint where
  d : Nat
  Φ : List ECof
  lctx : List LocalEntry
  lhs : ETm
  rhs : ETm

/-- Recorded open goal / named hole for `refine` and `feijoa check --goals` inspection. -/
structure OpenGoal where
  metaId : Nat
  mod : ModName
  decl : Name
  span : Span
  holeName : Option Name
  dctx : List Name
  Φ : List ECof
  lctx : List LocalEntry
  target : ETm

/-- An instance slot (ADR-19): a metavariable inserted for a `.inst` binder, with the context
    it was created in. The resolver (`resolveInstSlots`) fills it from the hypotheses of `lctx`
    and their parent projections. -/
structure InstSlot where
  metaId : Nat
  d : Nat
  Φ : List ECof
  lctx : List LocalEntry

/-- Where a metavariable was made, and what for. -/
structure MetaOrigin where
  span : Span
  /-- The implicit parameter it was inserted for, or `_`, when there is one. -/
  arg? : Option Name := none
  /-- The function that has this parameter, or whose universe level it is. -/
  fn? : Option Name := none
  /-- The names of the variables in scope, innermost first. -/
  ctx : List Name := []

/-- `os`, newest first, with `f` applied to the origin of each metavariable from `first` on. It stops
    at the first older one, so naming each metavariable as it is made takes linear time in all. -/
def MetaOrigin.updateFrom (first : Nat) (f : MetaOrigin → MetaOrigin) :
    List (Nat × MetaOrigin) → List (Nat × MetaOrigin)
  | [] => []
  | (i, o) :: os => if first ≤ i then (i, f o) :: updateFrom first f os else (i, o) :: os

/-- What an equation of elaboration is about (`ElabEq`). -/
inductive EqSubject where
  /-- The type of an expression, or a term that a tactic compares. -/
  | expr
  /-- The type written for the variable `x` of a `fun`. -/
  | binder (x : Name)
  /-- The end of a path, 0 or 1. -/
  | pathEnd (n : Nat)
  /-- The type of what was found for the omitted argument `arg` of `fn?`, or for a `_`. -/
  | omitted (arg : Name) (fn? : Option Name)
  deriving Repr

/-- Two types or terms that elaboration took to be equal, and left to the kernel to compare. -/
structure ElabEq where
  span : Span
  /-- The names of the dimension variables in scope, innermost first. -/
  dctx : List Name
  Φ : List ECof
  lctx : List LocalEntry
  /-- What the expression at `span` has: its type, or an end of its path. For an omitted argument it is
      the argument, whose type is compared. -/
  found : ETm
  /-- What its context expects. -/
  expected : ETm
  subject : EqSubject := .expr

/-- What elaboration of a located copy records for error messages. -/
structure Places where
  /-- The position of the innermost marked expression that is being elaborated. -/
  cur : Span
  /-- The dimension variables in scope there. -/
  dctx : List Name := []
  /-- The equations that elaboration relied on, newest first (`explainKernelErr`). -/
  eqs : List ElabEq := []
  metas : List (Nat × MetaOrigin) := []
  lvls : List (Nat × MetaOrigin) := []

def Places.addMeta (p : Places) (id : Nat) : Places :=
  { p with metas := (id, { span := p.cur }) :: p.metas }

def Places.addLvl (p : Places) (id : Nat) : Places :=
  { p with lvls := (id, { span := p.cur }) :: p.lvls }

/-- Record an equation in a located copy (`ElabEq`). -/
def Places.relyOn (p : Places) (span : Span) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (found expected : ETm) (subject : EqSubject := .expr) : Places :=
  { p with eqs :=
    { span, Φ, lctx, found, expected, subject
      dctx := if p.dctx.length = d then p.dctx else List.replicate d ['i'] } :: p.eqs }

/-- Mutable-threaded elaboration state for one declaration. -/
structure ElabState where
  metas : List MetaEntry := []
  nextId : Nat := 0
  lvlMetas : List (Nat × Option ELvl) := []
  nextLvlId : Nat := 0
  postponed : List PostponedConstraint := []
  postponedLvls : List (ELvl × ELvl) := []
  reifiedBaseLvls : List Nat := []
  sawFaceBlock : Bool := false
  sawScopeEscape : Bool := false
  allowHoles : Bool := false
  recordedGoals : List OpenGoal := []
  /-- Same-head pairs whose unfoldings only postponed (Issue #12). `drainPostponed` tries the
      first-order approximation on them once draining makes no more progress (`trySameHeadCands`). -/
  sameHeadCands : List PostponedConstraint := []
  /-- Guess at once, as before Issue #12: the fallback when a declaration fails with the guess
      deferred (`elabSurfaceDecl`). Nothing is recorded in `sameHeadCands` then. -/
  eagerSameHead : Bool := false
  /-- Reduction writes the type on a constructor form that it moves to where the kernel may have to
      infer it (`eWhnf`, issue #473). Set only when a declaration is elaborated again because the
      result without annotations has such a term (`elabSurfaceDeclCore`). -/
  annotate : Bool := false
  /-- Instance slots inserted so far, newest first (ADR-19). -/
  instSlots : List InstSlot := []
  /-- Positions for error messages: `none` until a mark is met (`SurfaceUnOp.at`), so a declaration
      without an error is elaborated without them. No decision of the elaborator reads them. -/
  places? : Option Places := none

def lookupMeta (st : ElabState) (id : Nat) : Option MetaEntry :=
  st.metas.find? (·.id == id)

def solveMetaEntry (st : ElabState) (id : Nat) (sol : ETm) : ElabState :=
  { st with metas := st.metas.map fun m => if m.id == id then { m with sol := some sol } else m }

def lookupLvlMeta (st : ElabState) (id : Nat) : Option (Option ELvl) :=
  (st.lvlMetas.find? (·.1 == id)).map Prod.snd

def solveLvlMeta (st : ElabState) (id : Nat) (sol : ELvl) : ElabState :=
  { st with lvlMetas := st.lvlMetas.map fun p => if p.1 == id then (p.1, some sol) else p }

def freshLvlMeta (st : ElabState) : ElabState × Nat × ELvl :=
  let id := st.nextLvlId
  ({ st with
      lvlMetas := (id, none) :: st.lvlMetas, nextLvlId := id + 1
      places? := st.places?.map (·.addLvl id) }, id, .lmeta id)

def freshLvlMetas (st : ElabState) : Nat → ElabState × List ELvl
  | 0 => (st, [])
  | k + 1 =>
      let (st1, _, l) := freshLvlMeta st
      let (st2, ls) := freshLvlMetas st1 k
      (st2, l :: ls)

def countSolvedMetas (st : ElabState) : Nat :=
  st.metas.foldl (fun acc m => if m.sol.isSome then acc + 1 else acc) 0

def countSolvedLvlMetas (st : ElabState) : Nat :=
  st.lvlMetas.foldl (fun acc p => if p.2.isSome then acc + 1 else acc) 0

/-- Result of a fuel-bounded surface front-end loop (`Issue #21`).
    Separating `.outOfFuel` at the type level prevents any caller from silently
    treating budget exhaustion as a completed normalization or unification result. -/
inductive BudgetRes (α : Type) where
  | ok (val : α)
  | outOfFuel
  deriving Repr, DecidableEq

namespace BudgetRes

def bind {α β : Type} : BudgetRes α → (α → BudgetRes β) → BudgetRes β
  | .ok a, f => f a
  | .outOfFuel, _ => .outOfFuel

def map {α β : Type} (f : α → β) : BudgetRes α → BudgetRes β
  | .ok a => .ok (f a)
  | .outOfFuel => .outOfFuel

def toExcept {α : Type} (mod : ModName) (decl : Name) (sp : Span) :
    BudgetRes α → Except SurfaceElabErr α
  | .ok a => .ok a
  | .outOfFuel => .error (.outOfFuel mod decl sp)

def getD {α : Type} (fallback : α) : BudgetRes α → α
  | .ok a => a
  | .outOfFuel => fallback

def seqList {α : Type} : List (BudgetRes α) → BudgetRes (List α)
  | [] => .ok []
  | r :: rs => r.bind fun x => (seqList rs).map (x :: ·)


theorem bind_ok {α β : Type} {r : BudgetRes α} {f : α → BudgetRes β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | outOfFuel => cases h

theorem map_ok {α β : Type} {r : BudgetRes α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => cases h; exact ⟨a, rfl, rfl⟩
  | outOfFuel => cases h

end BudgetRes

instance : Monad BudgetRes where
  pure := BudgetRes.ok
  bind := BudgetRes.bind

def zonkLvlStep (expand : ELvl → BudgetRes ELvl) (st : ElabState) : ELvl → BudgetRes ELvl
  | .zero => .ok .zero
  | .lparam x => .ok (.lparam x)
  | .succ a => (zonkLvlStep expand st a).map .succ
  | .lmax a b =>
      (zonkLvlStep expand st a).bind fun a' =>
        (zonkLvlStep expand st b).map fun b' => ELvl.mkLMax a' b'
  | .lmeta id =>
      match lookupLvlMeta st id with
      | some (some sol) => expand sol
      | _ => .ok (.lmeta id)

def zonkLvl (fuel : Nat) (st : ElabState) (l : ELvl) : BudgetRes ELvl :=
  match fuel with
  | 0 => (zonkLvlStep (fun _ => .outOfFuel) st l).map ELvl.norm
  | fuel + 1 => (zonkLvlStep (zonkLvl fuel st) st l).map ELvl.norm

def ELeaf.zonk (fuel : Nat) (st : ElabState) : ELeaf → BudgetRes ELeaf
  | .u l => (zonkLvl fuel st l).map .u
  | .cEmpty l => (zonkLvl fuel st l).map .cEmpty
  | .cUnit l => (zonkLvl fuel st l).map .cUnit
  | .cBool l => (zonkLvl fuel st l).map .cBool
  | .cNat l => (zonkLvl fuel st l).map .cNat
  | .cS1 l => (zonkLvl fuel st l).map .cS1
  | .cU l j => (zonkLvl fuel st l).bind fun l' => (zonkLvl fuel st j).map (.cU l')
  | .gvar m? nm ls => (BudgetRes.seqList (ls.map (zonkLvl fuel st))).map (fun ls' => .gvar m? nm ls')
  | other => .ok other

def freshMeta (st : ElabState) (d : Nat) (Φ : List ECof) (n : Nat) (ty? : Option ETm := none) :
    ElabState × ETm :=
  let id := st.nextId
  let ds := (List.range d).map EDim.var
  let ts := (List.range n).map ETm.lvar
  let entry : MetaEntry := { id := id, d := d, Φ := Φ, n := n, ty? := ty?, sol := none }
  ({ st with
      metas := entry :: st.metas, nextId := id + 1
      places? := st.places?.map (·.addMeta id) }, .emeta id ds ts)

/-- Record an equation (`ElabEq`), in a located copy only. -/
def ElabState.relyOn (st : ElabState) (span : Span) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (found expected : ETm) (subject : EqSubject := .expr) : ElabState :=
  match st.places? with
  | none => st
  | some p => { st with places? := some (p.relyOn span d Φ lctx found expected subject) }

/-- Record that `body`, under one more dimension variable, goes from `a0` to `a1`. -/
def ElabState.relyOnEnds (st : ElabState) (span : Span) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (body a0 a1 : ETm) : ElabState :=
  match st.places? with
  | none => st
  | some p =>
      let p := p.relyOn span d Φ lctx (body.dsubst1 0 .zero) a0 (.pathEnd 0)
      { st with places? := some (p.relyOn span d Φ lctx (body.dsubst1 0 .one) a1 (.pathEnd 1)) }

/-- Say that the metavariable `id`, the last one made, stands for the implicit parameter `arg` of
    the function `fn?`, or for a `_`, with the variables `lctx` in scope. -/
def ElabState.nameMeta (st : ElabState) (id : Nat) (arg : Name) (fn? : Option Name)
    (lctx : List LocalEntry) : ElabState :=
  match st.places? with
  | none => st
  | some p =>
      let ctx := lctx.map (·.name)
      { st with places? := some { p with
          metas := MetaOrigin.updateFrom id ({ · with arg? := some arg, fn?, ctx }) p.metas } }

/-- Record that `m`, found for the implicit parameter `arg` of `fn?` or for a `_`, has to have the
    type `A`. -/
def ElabState.relyOnFound (st : ElabState) (arg : Name) (fn? : Option Name) (d : Nat) (Φ : List ECof)
    (lctx : List LocalEntry) (m A : ETm) : ElabState :=
  match st.places? with
  | none => st
  | some p => { st with places? := some (p.relyOn p.cur d Φ lctx m A (.omitted arg fn?)) }

/-- Say that the level metavariables from `first` on are universe levels of `fn`. -/
def ElabState.nameLvls (st : ElabState) (first : Nat) (fn : Name) : ElabState :=
  match st.places? with
  | none => st
  | some p =>
      { st with places? := some { p with
          lvls := MetaOrigin.updateFrom first ({ · with fn? := some fn }) p.lvls } }


mutual
  def zonkStepList (expand : ETm → BudgetRes ETm) (lvlFuel : Nat) (st : ElabState)
      (ts : List ETm) : BudgetRes (List ETm) :=
    match ts with
    | [] => .ok []
    | t :: ts' => (zonkStep expand lvlFuel st t).bind fun y =>
        (zonkStepList expand lvlFuel st ts').map (y :: ·)
  termination_by structural ts

  /-- One structural pass unfolding solved metavariables across unbounded AST depth;
      calls `expand` only when a solved meta body itself may contain chained metas. -/
  def zonkStep (expand : ETm → BudgetRes ETm) (lvlFuel : Nat) (st : ElabState) (t : ETm) : BudgetRes ETm :=
    match t with
    | .leaf l => (l.zonk lvlFuel st).map .leaf
    | .lvar idx => .ok (.lvar idx)
    | .loop r => .ok (.loop r)
    | .merid a r => (zonkStep expand lvlFuel st a).map fun a' => .merid a' r
    | .squash x y r => do
        return .squash (← zonkStep expand lvlFuel st x) (← zonkStep expand lvlFuel st y) r
    | .unOp op a => (zonkStep expand lvlFuel st a).map (.unOp op)
    | .binOp op a b => do
        return .binOp op (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
    | .pi m x A B => do
        return .pi m x (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
    | .sigma x A B => do
        return .sigma x (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
    | .pathP i A a0 a1 => do
        return .pathP i (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
    | .cPi x a b => do
        return .cPi x (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
    | .cSigma x a b => do
        return .cSigma x (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
    | .cPathP i a a0 a1 => do
        return .cPathP i (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
    | .id A a0 a1 => do
        return .id (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
    | .cId a a0 a1 => do
        return .cId (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1)
    | .idIn φ p => (zonkStep expand lvlFuel st p).map (.idIn φ)
    | .quot A x y R => do
        return .quot (← zonkStep expand lvlFuel st A) x y (← zonkStep expand lvlFuel st R)
    | .cQuot a x y r => do
        return .cQuot (← zonkStep expand lvlFuel st a) x y (← zonkStep expand lvlFuel st r)
    | .quotEq a0 a1 rel r => do
        return .quotEq (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1) (← zonkStep expand lvlFuel st rel) r
    | .quotTrunc x y p q r s => do
        return .quotTrunc (← zonkStep expand lvlFuel st x) (← zonkStep expand lvlFuel st y)
          (← zonkStep expand lvlFuel st p) (← zonkStep expand lvlFuel st q) r s
    | .pushout A B C f g => do
        return .pushout (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
          (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
    | .cPushout a b c f g => do
        return .cPushout (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st b)
          (← zonkStep expand lvlFuel st c) (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
    | .glueP f g c r => do
        return .glueP (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
          (← zonkStep expand lvlFuel st c) r
    | .lam x A b => do
        return .lam x (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st b)
    | .plam i b => (zonkStep expand lvlFuel st b).map (.plam i)
    | .papp p r => (zonkStep expand lvlFuel st p).map fun p' => .papp p' r
    | .split φ a ψ b => do
        return .split φ (← zonkStep expand lvlFuel st a) ψ (← zonkStep expand lvlFuel st b)
    | .glue φ T e B => do
        return .glue φ (← zonkStep expand lvlFuel st T) (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st B)
    | .cGlue φ a e b => do
        return .cGlue φ (← zonkStep expand lvlFuel st a) (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st b)
    | .glueTm φ T e u B a => do
        return .glueTm φ (← zonkStep expand lvlFuel st T) (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st u)
          (← zonkStep expand lvlFuel st B) (← zonkStep expand lvlFuel st a)
    | .unglue φ e B g => do
        return .unglue φ (← zonkStep expand lvlFuel st e) (← zonkStep expand lvlFuel st B) (← zonkStep expand lvlFuel st g)
    | .com i A r r' φ j u b => do
        return .com i (← zonkStep expand lvlFuel st A) r r' φ j (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st b)
    | .fhcom A r r' φ j u b => do
        return .fhcom (← zonkStep expand lvlFuel st A) r r' φ j (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st b)
    | .coe i A r r' b => do
        return .coe i (← zonkStep expand lvlFuel st A) r r' (← zonkStep expand lvlFuel st b)
    | .coeSusp i A r r' b => do
        return .coeSusp i (← zonkStep expand lvlFuel st A) r r' (← zonkStep expand lvlFuel st b)
    | .coeTrunc i A r r' b => do
        return .coeTrunc i (← zonkStep expand lvlFuel st A) r r' (← zonkStep expand lvlFuel st b)
    | .coeId i A a0 a1 r r' b => do
        return .coeId i (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0) (← zonkStep expand lvlFuel st a1) r r' (← zonkStep expand lvlFuel st b)
    | .coeQuot i A x y R r r' b => do
        return .coeQuot i (← zonkStep expand lvlFuel st A) x y (← zonkStep expand lvlFuel st R) r r' (← zonkStep expand lvlFuel st b)
    | .coePushout i A B C f g r r' b => do
        return .coePushout i (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st B)
          (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st g)
          r r' (← zonkStep expand lvlFuel st b)
    | .hcom A r r' φ j u b => do
        return .hcom (← zonkStep expand lvlFuel st A) r r' φ j (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st b)
    | .emptyRec x C u => do
        return .emptyRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st u)
    | .boolRec x C u u0 u1 => do
        return .boolRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st u) (← zonkStep expand lvlFuel st u0) (← zonkStep expand lvlFuel st u1)
    | .natRec x C z0 k r s u => do
        return .natRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st z0) k r (← zonkStep expand lvlFuel st s) (← zonkStep expand lvlFuel st u)
    | .sumRec x C a u0 b v u => do
        return .sumRec x (← zonkStep expand lvlFuel st C) a (← zonkStep expand lvlFuel st u0) b (← zonkStep expand lvlFuel st v) (← zonkStep expand lvlFuel st u)
    | .listRec x C z0 h t' r col xs => do
        return .listRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st z0) h t' r
          (← zonkStep expand lvlFuel st col) (← zonkStep expand lvlFuel st xs)
    | .s1Rec x C b i l sc => do
        return .s1Rec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st b) i (← zonkStep expand lvlFuel st l) (← zonkStep expand lvlFuel st sc)
    | .suspRec x C nT sT a i m sc => do
        return .suspRec x (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st nT) (← zonkStep expand lvlFuel st sT) a i
          (← zonkStep expand lvlFuel st m) (← zonkStep expand lvlFuel st sc)
    | .truncRec x C a f sq sc => do
        return .truncRec x (← zonkStep expand lvlFuel st C) a (← zonkStep expand lvlFuel st f) (← zonkStep expand lvlFuel st sq) (← zonkStep expand lvlFuel st sc)
    | .idRec y p C A a0 d e => do
        return .idRec y p (← zonkStep expand lvlFuel st C) (← zonkStep expand lvlFuel st A) (← zonkStep expand lvlFuel st a0)
          (← zonkStep expand lvlFuel st d) (← zonkStep expand lvlFuel st e)
    | .quotRec x C a f eq tr sc => do
        return .quotRec x (← zonkStep expand lvlFuel st C) a (← zonkStep expand lvlFuel st f)
          (← zonkStep expand lvlFuel st eq) (← zonkStep expand lvlFuel st tr) (← zonkStep expand lvlFuel st sc)
    | .pushoutRec x M a fl b fr cp i fg sc => do
        return .pushoutRec x (← zonkStep expand lvlFuel st M) a (← zonkStep expand lvlFuel st fl)
          b (← zonkStep expand lvlFuel st fr) cp i (← zonkStep expand lvlFuel st fg) (← zonkStep expand lvlFuel st sc)
    | .emeta id ds ts => do
        let ts' ← zonkStepList expand lvlFuel st ts
        match lookupMeta st id with
        | some m =>
            match m.sol with
            | some sol => expand (sol.instSpine ds ts')
            | none => .ok (.emeta id ds ts')
        | none => .ok (.emeta id ds ts')

  termination_by structural t
end

/-- Unfold all solved metavariables in `t` across unbounded AST depth, bounding meta-chain
    expansion depth by `fuel` and reporting `.outOfFuel` if a solved chain exceeds `fuel`. -/
def zonk (fuel : Nat) (st : ElabState) (t : ETm) : BudgetRes ETm :=
  match fuel with
  | 0 => zonkStep (fun _ => .outOfFuel) 0 st t
  | fuel + 1 => zonkStep (zonk fuel st) (fuel + 1) st t


end Feijoa.Frontend.Surface
