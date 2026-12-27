import Feijoa.Kernel.Cof
import Feijoa.Frontend.Surface.AST
import Feijoa.Frontend.Surface.Struct

/-!
# Surface Factored Elaboration IR & Scoped Cubical Metavariable Store (`Feijoa.Frontend.Surface.ElabIR`)

Untrusted total elaboration IR for `Feijoa.Frontend.Surface` (ADR-15, `M5.2`):
- Applies PoC 7's `ELeaf`/`EUnOp`/`EBinOp` factoring so shifting, substitution,
  spine instantiation, zonking, occurs checks, variable abstraction, and `CoreExpr`
  conversion each take ~20–30 lines and compile in `~1–2 s`.
- Implements scoped `(d, Φ, Γ)` metavariables (`MetaEntry`, `ElabState`) and
  **face-monotonicity checking (`faceMonotonic`)** delegating directly to the
  verified mainline cofibration decider `Feijoa.Kernel.entailsDec`.
- Strictly `List Char`-based (`natToChars`, zero `String` / `String.toList`) so
  `checkSurfaceCharModules_sound` stays strictly within `[propext, Quot.sound]` (ADR-05).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

/-! ## 1. Pure `List Char` Number Formatting & Structured Surface Elaboration Errors -/

/-- Pure `List Char` decimal formatting (avoids `String.toList` `Classical.choice`, ADR-05). -/
def natToCharsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | _ + 1, 0, acc => if acc.isEmpty then ['0'] else acc
  | fuel + 1, n, acc =>
      let d := Char.ofNat (48 + n % 10)
      let q := n / 10
      if q == 0 then d :: acc else natToCharsAux fuel q (d :: acc)

def natToChars (n : Nat) : List Char :=
  natToCharsAux (n + 1) n []

/-- Fresh depth-indexed motive binder name `_m<depth>` (never `['_']`, avoiding core wildcard lookup). -/
def freshMotiveName (depth : Nat) : Name :=
  '_' :: 'm' :: natToChars depth

/-- Fresh depth-indexed wildcard lambda binder name `_w<depth>` (never `['_']`, avoiding core wildcard lookup). -/
def freshWildName (depth : Nat) : Name :=
  '_' :: 'w' :: natToChars depth

/-- Fresh depth-indexed cofibration `forall`-binder name `_q<depth>` (never `['_']`). -/
def freshCofName (depth : Nat) : Name :=
  '_' :: 'q' :: natToChars depth

/-- Pick the first name `mk k` (`start ≤ k < start + forbidden.length + 1`) not in `forbidden`.
    By pigeonhole (`pickFreshAvoiding_not_mem`), whenever `mk` is injective, the returned name
    is strictly outside `forbidden` (Issues #20, #21, #29). -/
def pickFreshAvoiding (mk : Nat → Name) (forbidden : List Name) (start : Nat := 0) : Name :=
  let rec go : Nat → Nat → Name
    | 0, k => mk k
    | fuel + 1, k =>
        let cand := mk k
        if forbidden.any (fun x => nameEq x cand) then go fuel (k + 1) else cand
  go (forbidden.length + 1) start


/-- Specific cause when a structurally recursive self-call is rejected (issue #35). -/
inductive NonStructuralReason where
  | notPredecessor
  | notAtBodyRoot
  | patternShadowsParam (pat : Name)
  | implicitScrutinee (scrut : Name)
  | scrutineeInMotive (scrut : Name)
  | outerLetUsesScrutinee (scrut : Name)
  | outerLetShadows (name : Name)
  | binderShadowedInCall (name : Name)
  | invalidParamNames
  /-- The declaration's own name, used other than as a structural self-call, is also exported
      by the import `imp` (issue #230). -/
  | ownNameIsImported (imp : ModName)
  deriving DecidableEq, Repr

/-- Why the `ring` tactic refused a goal (rendered as `RING_FAILED` in `CLI/Diagnostics.lean`). -/
inductive RingFailure where
  /-- The goal is not an equation `x = y` in the carrier of the given ring. -/
  | notEquation
  /-- The argument's type is neither `IsCommutativeRing plus mult z o neg` nor
      `IsDecField plus mult z o neg inv`. -/
  | notCommRing
  /-- `Hierarchy.RingTactic`, which holds the lemmas the proof applies, is not imported. -/
  | lemmasNotImported
  /-- An operation of the ring is neither a global nor a local name. -/
  | opsUnsupported
  /-- The two sides have different normal forms: the equation is not a ring identity. -/
  | notIdentity
  /-- `Hierarchy.FieldTactic`, which holds the inverse lemmas, is not imported (field case). -/
  | fieldLemmasNotImported
  /-- Non-zero hypotheses were passed, but the structure is a commutative ring, not a field. -/
  | hypsNeedField
  /-- Hypothesis `k` (1-based) has type `ty`, not `Path A t z -> Empty` for the field's carrier
      `A` and zero `z`. -/
  | badHypothesis (k : Nat) (ty : CoreExpr)
  /-- The normal forms differ and the goal holds `inv t` with no hypothesis that `t` is
      non-zero, so `inv t` could not cancel. -/
  | missingNonzero (t : CoreExpr)
  /-- The normal forms differ and the goal divides by a compound `t` with a hypothesis: `inv t`
      cancels only against `t` itself, since the tactic does not clear denominators. -/
  | compoundDenominator (t : CoreExpr)
  deriving DecidableEq, Repr

/-- Why the `linarith` tactic refused a goal (rendered as `LINARITH_FAILED` in
    `CLI/Diagnostics.lean`). -/
inductive LinarithFailure where
  /-- The goal is not `lt t s`, `le t s`, `t = s` in the ordered field's carrier, or `Empty`. -/
  | notOrderGoal
  /-- The argument's type is not `IsOrderedField plus mult z o neg inv le lt`. -/
  | notOrderedField
  /-- `Hierarchy.LinarithTactic` or `Hierarchy.RingTactic`, which hold the lemmas the proof
      applies, is not imported. -/
  | lemmasNotImported
  /-- An operation of the field is neither a global nor a local name. -/
  | opsUnsupported
  /-- Term `k` (1-based) passed after the field has type `ty`, not `lt a b`, `le a b` or
      `Path A a b` in the field's carrier. -/
  | badHypothesis (k : Nat) (ty : CoreExpr)
  /-- No non-negative combination of the hypotheses and the negated goal is contradictory: the
      goal does not follow by linear arithmetic. `onlyNonStrict`: the goal is `t < s`, and
      `t ≤ s` would follow. -/
  | noCertificate (onlyNonStrict : Bool)
  /-- A certificate was found but its proof did not elaborate (a defect of the tactic). -/
  | proofFailed
  deriving DecidableEq, Repr

/-- Structured error kinds for type-directed surface elaboration (rendered in `CLI/Diagnostics.lean`). -/
inductive SurfaceElabErr where
  | outOfFuel (mod : ModName) (decl : Name) (span : Span)
  | unsolvedHole (mod : ModName) (decl : Name) (span : Span) (hole : Name)
  | unsolvedMeta (mod : ModName) (decl : Name) (span : Span) (metaId : Nat)
  | unsolvedLvlMeta (mod : ModName) (decl : Name) (span : Span) (lvlId : Nat)
  | unknownLevelVar (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | duplicateLevelParam (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | levelArityMismatch (mod : ModName) (decl : Name) (span : Span) (name : Name) (expected found : Nat)
  | metaScopeEscape (mod : ModName) (decl : Name) (span : Span) (metaId : Nat)
  | metaFaceEscape (mod : ModName) (decl : Name) (span : Span) (metaId : Nat)
  | nameCapture (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | tacticInTransparentDef (mod : ModName) (decl : Name) (span : Span)
  | unknownName (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | unknownQualName (mod : ModName) (decl : Name) (span : Span) (qmod : ModName) (name : Name)
  | unknownImportName (mod : ModName) (span : Span) (qmod : ModName) (name : Name)
  | ambiguousName (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | unknownDim (mod : ModName) (decl : Name) (span : Span) (dim : Name)
  | expectedPi (mod : ModName) (decl : Name) (span : Span)
  | expectedSigma (mod : ModName) (decl : Name) (span : Span)
  | expectedPath (mod : ModName) (decl : Name) (span : Span)
  | expectedSum (mod : ModName) (decl : Name) (span : Span)
  | expectedList (mod : ModName) (decl : Name) (span : Span)
  | expectedSusp (mod : ModName) (decl : Name) (span : Span)
  | expectedTrunc (mod : ModName) (decl : Name) (span : Span)
  | expectedId (mod : ModName) (decl : Name) (span : Span)
  | expectedQuot (mod : ModName) (decl : Name) (span : Span)
  | expectedPushout (mod : ModName) (decl : Name) (span : Span)
  | expectedStruct (mod : ModName) (decl : Name) (span : Span)
  | unknownField (mod : ModName) (decl : Name) (span : Span) (structName field : Name)
  | ambiguousField (mod : ModName) (decl : Name) (span : Span) (structName field : Name)
  | expectedType (mod : ModName) (decl : Name) (span : Span)
  | expectedUniverse (mod : ModName) (decl : Name) (span : Span)
  | cannotInfer (mod : ModName) (decl : Name) (span : Span)
  | badMatch (mod : ModName) (decl : Name) (span : Span)
  | nonStructuralRec (mod : ModName) (decl : Name) (span : Span)
      (reason : NonStructuralReason := .notPredecessor)
  /-- A recursive branch uses the matched variable `scrut`, which there stands for the branch's
      constructor form, but a pattern binder is `_` or repeated, so that form cannot be named
      (issue #38, PR #40 review). -/
  | scrutNeedsNamedBinders (mod : ModName) (decl : Name) (span : Span) (scrut : Name)
  | tacticFailed (mod : ModName) (decl : Name) (span : Span) (tactic : Name) (goalTy? : Option CoreExpr := none)
  | rewriteMotiveIllTyped (mod : ModName) (decl : Name) (span : Span)
  /-- No candidate of any tier has the type of an instance slot: no hypothesis in scope, no parent
      projection of one and no declared instance (ADR-19 rule 5, `docs/design/instance-args.md`). -/
  | instanceNotFound (mod : ModName) (decl : Name) (span : Span) (goalTy? : Option CoreExpr := none)
  /-- Several candidates of the first tier that has a match fit an instance slot, and rule 8 does
      not choose among them: their types differ, or the class has no `ishprop_*` proof.
      `{{e}}` passes the instance explicitly. -/
  | instanceAmbiguous (mod : ModName) (decl : Name) (span : Span) (goalTy? : Option CoreExpr)
      (candidates : List CoreExpr)
  /-- An unqualified name `f` that no binder or global claims, and that several visible
      structures declare as a field, so it names no one method (ADR-19 rule 3). -/
  | ambiguousMethod (mod : ModName) (decl : Name) (span : Span) (f : Name)
      (structs : List (ModName × Name))
  /-- An instance binder `[x : T]` whose type `T` is not a structure (a class, ADR-19 rule 2). -/
  | instBinderNotClass (mod : ModName) (decl : Name) (span : Span) (x : Name)
  /-- `f {{e}}` where the next binder of `f` is not an instance binder, or `@f ... {{e}}`. -/
  | misplacedInstArg (mod : ModName) (decl : Name) (span : Span)
  /-- An instance slot that unification solved with `fill?`, which is neither a hypothesis in
      scope nor a parent projection of one (ADR-19 tier 1), so the validator would reject it. -/
  | instanceNotHypothesis (mod : ModName) (decl : Name) (span : Span) (goalTy? : Option CoreExpr)
      (fill? : Option CoreExpr)
  /-- An `instance def` with an explicit binder, or whose type is not a class (ADR-19 rule 4): a
      declared instance's binders are implicit or instance ones, and its type is a structure. -/
  | instanceDeclShape (mod : ModName) (decl : Name) (span : Span)
  | ringFailed (mod : ModName) (decl : Name) (span : Span) (reason : RingFailure)
      (goalTy? : Option CoreExpr := none)
  | linarithFailed (mod : ModName) (decl : Name) (span : Span) (reason : LinarithFailure)
      (goalTy? : Option CoreExpr := none)
  deriving Repr

/-! ## 2. Dimensions, Cofibrations & `faceMonotonic` (`Feijoa.Kernel.entailsDec`) -/

/-- Unscoped elaboration dimension term (index `0` = innermost dimension binder). -/
inductive EDim where
  | zero
  | one
  | var (idx : Nat)
  deriving DecidableEq, Repr

/-- Unscoped elaboration cofibration. -/
inductive ECof where
  | eq (r s : EDim)
  | or (a b : ECof)
  | and (a b : ECof)
  | all (a : ECof)
  deriving DecidableEq, Repr

def EDim.shift (r : EDim) (c : Nat) (k : Nat := 1) : EDim :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => .var (if i >= c then i + k else i)

def EDim.dsubst1 (r : EDim) (c : Nat) (val : EDim) : EDim :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i =>
      if i == c then val
      else if i > c then .var (i - 1)
      else .var i

def EDim.applySpine (r : EDim) (σ : List EDim) : EDim :=
  match r with
  | .zero => .zero
  | .one => .one
  | .var i => σ.getD i .zero

def EDim.toCore (r : EDim) (d : Nat) : Option (Dim d) :=
  match r with
  | .zero => some .zero
  | .one => some .one
  | .var i => if h : i < d then some (.var ⟨i, h⟩) else none

def ECof.dshift (φ : ECof) (c : Nat) (k : Nat := 1) : ECof :=
  match φ with
  | .eq r s => .eq (r.shift c k) (s.shift c k)
  | .or a b => .or (a.dshift c k) (b.dshift c k)
  | .and a b => .and (a.dshift c k) (b.dshift c k)
  | .all a => .all (a.dshift (c + 1) k)

def ECof.dsubst1 (φ : ECof) (c : Nat) (r : EDim) : ECof :=
  match φ with
  | .eq a b => .eq (a.dsubst1 c r) (b.dsubst1 c r)
  | .or a b => .or (a.dsubst1 c r) (b.dsubst1 c r)
  | .and a b => .and (a.dsubst1 c r) (b.dsubst1 c r)
  | .all a => .all (a.dsubst1 (c + 1) (r.shift 0 1))

def ECof.applySpine (φ : ECof) (σ : List EDim) : ECof :=
  match φ with
  | .eq r s => .eq (r.applySpine σ) (s.applySpine σ)
  | .or a b => .or (a.applySpine σ) (b.applySpine σ)
  | .and a b => .and (a.applySpine σ) (b.applySpine σ)
  | .all a => .all (a.applySpine (.var 0 :: σ.map (·.shift 0 1)))

def ECof.toCore (φ : ECof) (d : Nat) : Option (Cof d) :=
  match φ with
  | .eq r s => do return .ceq (← r.toCore d) (← s.toCore d)
  | .or a b => do return .cor (← a.toCore d) (← b.toCore d)
  | .and a b => do return .cand (← a.toCore d) (← b.toCore d)
  | .all a => do return .call (← a.toCore (d + 1))

/-- **Face-strength monotonicity check via verified `Feijoa.Kernel.entailsDec`:**
    returns `true` iff every face assumption `ψ ∈ Φcur` is already entailed by `?m`'s
    creation face `Φm` transported along dimension spine `σd`. If `false`, `?m` MUST stay frozen. -/
def faceMonotonic (dCur : Nat) (Φm : List ECof) (σd : List EDim) (Φcur : List ECof) : Bool :=
  let ΦmLifted := Φm.map (·.applySpine σd)
  match ΦmLifted.mapM (fun c => c.toCore dCur), Φcur.mapM (fun c => c.toCore dCur) with
  | some coreΦm, some coreΦcur =>
      coreΦcur.all (fun ψ => entailsDec dCur coreΦm ψ)
  | _, _ => false

/-! ## 2b. Universe Level Expressions & Metavariables (`ELvl`) -/

/-- Elaboration-time universe level expression with declaration parameters and level metas. -/
inductive ELvl where
  | zero
  | succ (l : ELvl)
  | lmax (a b : ELvl)
  | lparam (name : Name)
  | lmeta (id : Nat)
  deriving DecidableEq, Repr

namespace ELvl

def ofNat : Nat → ELvl
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

instance (n : Nat) : OfNat ELvl n where
  ofNat := ofNat n

def ofSLvl (mod : ModName) (decl : Name) (sp : Span) (lparams : List Name) :
    SLvl → Except SurfaceElabErr ELvl
  | .nat n => .ok (ofNat n)
  | .var x =>
      if lparams.any (nameEq · x) then .ok (.lparam x)
      else .error (.unknownLevelVar mod decl sp x)
  | .succ l => do return .succ (← ofSLvl mod decl sp lparams l)
  | .lmax a b => do return .lmax (← ofSLvl mod decl sp lparams a) (← ofSLvl mod decl sp lparams b)

def lsubst (sub : List (Name × ELvl)) : ELvl → ELvl
  | .zero => .zero
  | .succ l => .succ (l.lsubst sub)
  | .lmax a b => .lmax (a.lsubst sub) (b.lsubst sub)
  | .lparam x =>
      match sub.find? (fun p => nameEq p.1 x) with
      | some (_, v) => v
      | none => .lparam x
  | .lmeta id => .lmeta id

def occursMeta (id : Nat) : ELvl → Bool
  | .zero | .lparam _ => false
  | .succ l => l.occursMeta id
  | .lmax a b => a.occursMeta id || b.occursMeta id
  | .lmeta id' => id' == id

def hasAnyMeta : ELvl → Bool
  | .zero | .lparam _ => false
  | .succ l => l.hasAnyMeta
  | .lmax a b => a.hasAnyMeta || b.hasAnyMeta
  | .lmeta _ => true

def peelSucc : ELvl → ELvl × Nat
  | .succ l =>
      let (b, k) := l.peelSucc
      (b, k + 1)
  | l => (l, 0)

def mkLMax : ELvl → ELvl → ELvl
  | .zero, y => y
  | x, .zero => x
  | .succ x, .succ y => .succ (mkLMax x y)
  | x, y =>
      let (xb, xk) := x.peelSucc
      let (yb, yk) := y.peelSucc
      if xb == yb then (if xk >= yk then x else y)
      else .lmax x y

def norm : ELvl → ELvl
  | .zero => .zero
  | .lparam x => .lparam x
  | .lmeta id => .lmeta id
  | .succ l => .succ l.norm
  | .lmax a b => mkLMax a.norm b.norm

/-- Constant strict positive lift offset `k > 0` such that `l ≡ succ^k j` (or `l = m + k, j = m`). -/
def strictDiff? (j l : ELvl) : Option Nat :=
  let (jb, jk) := j.norm.peelSucc
  let (lb, lk) := l.norm.peelSucc
  if jb == lb && jk < lk then some (lk - jk)
  else none

/-- Convert a meta-free `ELvl` into core `Syntax.Lvl` for exact checks via `Lvl.eqDec`/`Lvl.ltDec`. -/
def toCoreLvl? (lparams : List Name) : ELvl → Option Lvl
  | .zero => some .zero
  | .succ l => (l.toCoreLvl? lparams).map .succ
  | .lmax a b => do return .lmax (← a.toCoreLvl? lparams) (← b.toCoreLvl? lparams)
  | .lparam x =>
      let rec idxOf : List Name → Nat → Option Nat
        | [], _ => none
        | y :: ys, i => if nameEq x y then some i else idxOf ys (i + 1)
      (idxOf lparams 0).map .lvar
  | .lmeta _ => none

/-- Convert a meta-free `ELvl` to canonical `SLvl`, rejecting any remaining level meta. -/
def toSLvl (mod : ModName) (decl : Name) (sp : Span) (l : ELvl) : Except SurfaceElabErr SLvl :=
  let rec go : ELvl → Except SurfaceElabErr SLvl
    | .zero => .ok (.nat 0)
    | .lparam x => .ok (.var x)
    | .lmeta id => .error (.unsolvedLvlMeta mod decl sp id)
    | .succ inner =>
        match inner.peelSucc with
        | (.zero, k) => .ok (.nat (k + 1))
        | _ => do return .succ (← go inner)
    | .lmax a b => do return .lmax (← go a) (← go b)
  go l.norm

/-- Display-only `ELvl → SLvl` for `--goals` and diagnostics (prints unsolved metas as `?_u<id>`). -/
def toSLvlDisplay (l : ELvl) : SLvl :=
  let rec go : ELvl → SLvl
    | .zero => .nat 0
    | .lparam x => .var x
    | .lmeta id => .var ('?' :: '_' :: 'u' :: natToChars id)
    | .succ inner =>
        match inner.peelSucc with
        | (.zero, k) => .nat (k + 1)
        | _ => .succ (go inner)
    | .lmax a b => .lmax (go a) (go b)
  go l.norm

end ELvl

def checkDistinctLvlParams (mod : ModName) (decl : Name) (sp : Span) :
    List Name → Except SurfaceElabErr Unit
  | [] => .ok ()
  | x :: xs =>
      if xs.any (nameEq · x) then .error (.duplicateLevelParam mod decl sp x)
      else checkDistinctLvlParams mod decl sp xs

/-! ## 3. Factored `ETm` IR (`ELeaf`, `EUnOp`, `EBinOp`) -/

/-- Nullary leaves and global references in `ETm`. -/
inductive ELeaf where
  | empty | unit | bool | nat | s1
  | u (l : ELvl)
  | cEmpty (l : ELvl) | cUnit (l : ELvl) | cBool (l : ELvl) | cNat (l : ELvl) | cS1 (l : ELvl)
  | cU (l j : ELvl)
  | tt | true | false | zero | nil | base | north | south | abort
  | natLit (k : Nat)
  | gvar (mod? : Option ModName) (name : Name) (lvls : List ELvl := [])
  deriving BEq, Repr

def ELeaf.lsubst (sub : List (Name × ELvl)) : ELeaf → ELeaf
  | .u l => .u (l.lsubst sub)
  | .cEmpty l => .cEmpty (l.lsubst sub)
  | .cUnit l => .cUnit (l.lsubst sub)
  | .cBool l => .cBool (l.lsubst sub)
  | .cNat l => .cNat (l.lsubst sub)
  | .cS1 l => .cS1 (l.lsubst sub)
  | .cU l j => .cU (l.lsubst sub) (j.lsubst sub)
  | .gvar m? nm ls => .gvar m? nm (ls.map (·.lsubst sub))
  | other => other

def ELeaf.hasAnyLvlMeta : ELeaf → Bool
  | .u l | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cS1 l => l.hasAnyMeta
  | .cU l j => l.hasAnyMeta || j.hasAnyMeta
  | .gvar _ _ ls => ls.any ELvl.hasAnyMeta
  | _ => Bool.false

/-- Unary pass-through type/term constructors in `ETm`. -/
inductive EUnOp where
  | el | lift | list | cList | susp | cSusp | trunc | cTrunc | inTrunc | quotIn
  | inlP | inrP | succ | inl | inr | fst | snd
  deriving DecidableEq, Repr

/-- Binary pass-through type/term constructors in `ETm`. -/
inductive EBinOp where
  | sum | cSum | cons | pair | app | ann
  deriving DecidableEq, Repr

/-- Factored elaboration IR (~29 constructors vs. 59 unfactored) with unscoped de Bruijn
    term/dimension indices and scoped metavariable applications `emeta`. -/
inductive ETm where
  | leaf (k : ELeaf)
  | unOp (op : EUnOp) (a : ETm)
  | binOp (op : EBinOp) (a b : ETm)
  | lvar (idx : Nat)
  | loop (r : EDim)
  | merid (a : ETm) (r : EDim)
  | squash (x y : ETm) (r : EDim)
  | pi (mode : BinderMode) (x : Name) (A B : ETm)
  | sigma (x : Name) (A B : ETm)
  | pathP (i : Name) (A a0 a1 : ETm)
  | cPi (x : Name) (a b : ETm)
  | cSigma (x : Name) (a b : ETm)
  | cPathP (i : Name) (a a0 a1 : ETm)
  | id (A a0 a1 : ETm)
  | cId (a a0 a1 : ETm)
  | idIn (φ : ECof) (p : ETm)
  | quot (A : ETm) (x y : Name) (R : ETm)
  | cQuot (a : ETm) (x y : Name) (r : ETm)
  | quotEq (a0 a1 rel : ETm) (r : EDim)
  | quotTrunc (x y p q : ETm) (r s : EDim)
  | pushout (A B C f g : ETm)
  | cPushout (a b c f g : ETm)
  | glueP (f g c : ETm) (r : EDim)
  | lam (x : Name) (A body : ETm)
  | plam (i : Name) (body : ETm)
  | papp (p : ETm) (r : EDim)
  | split (φ : ECof) (t : ETm) (ψ : ECof) (u : ETm)
  | glue (φ : ECof) (T e B : ETm)
  | cGlue (φ : ECof) (t e b : ETm)
  | glueTm (φ : ECof) (T e t B a : ETm)
  | unglue (φ : ECof) (e B g : ETm)
  | com (i : Name) (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | fhcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | coe (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeSusp (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeTrunc (i : Name) (A : ETm) (r r' : EDim) (b : ETm)
  | coeId (i : Name) (A a0 a1 : ETm) (r r' : EDim) (b : ETm)
  | coeQuot (i : Name) (A : ETm) (x y : Name) (R : ETm) (r r' : EDim) (b : ETm)
  | coePushout (i : Name) (A B C f g : ETm) (r r' : EDim) (b : ETm)
  | hcom (A : ETm) (r r' : EDim) (φ : ECof) (j : Name) (t b : ETm)
  | emptyRec (x : Name) (C t : ETm)
  | boolRec (x : Name) (C t u0 u1 : ETm)
  | natRec (x : Name) (C z : ETm) (k r : Name) (s t : ETm)
  | sumRec (x : Name) (C : ETm) (a : Name) (u : ETm) (b : Name) (v t : ETm)
  | listRec (x : Name) (C z : ETm) (h t r : Name) (c xs : ETm)
  | s1Rec (x : Name) (C b : ETm) (i : Name) (l sc : ETm)
  | suspRec (x : Name) (C nT sT : ETm) (a i : Name) (m sc : ETm)
  | truncRec (x : Name) (C : ETm) (a : Name) (f sq sc : ETm)
  | idRec (y p : Name) (C A a0 d e : ETm)
  | quotRec (x : Name) (C : ETm) (a : Name) (f eq tr sc : ETm)
  | pushoutRec (x : Name) (M : ETm) (a : Name) (fl : ETm) (b : Name) (fr : ETm)
      (c i : Name) (fg sc : ETm)
  | emeta (id : Nat) (dSpine : List EDim) (tSpine : List ETm)


-- Manual 1-level outer-dispatch structural `BEq` for `ETm` (avoids `O(k²)` simultaneous-match blowup).
mutual
  def ETm.beqList (xs ys : List ETm) : Bool :=
    match xs, ys with
    | [], [] => true
    | x :: xs', y :: ys' => x.beq y && ETm.beqList xs' ys'
    | _, _ => false
  termination_by structural xs

  def ETm.beq (x : ETm) : ETm → Bool :=
    match x with
    | .leaf a => fun | .leaf b => a == b | _ => false
    | .unOp o1 a => fun | .unOp o2 b => o1 == o2 && a.beq b | _ => false
    | .binOp o1 a1 b1 => fun | .binOp o2 a2 b2 => o1 == o2 && a1.beq a2 && b1.beq b2 | _ => false
    | .lvar i => fun | .lvar j => i == j | _ => false
    | .loop r => fun | .loop s => r == s | _ => false
    | .merid a1 r1 => fun | .merid a2 r2 => r1 == r2 && a1.beq a2 | _ => false
    | .squash x1 y1 r1 => fun
        | .squash x2 y2 r2 => r1 == r2 && x1.beq x2 && y1.beq y2 | _ => false
    | .pi m1 x1 A1 B1 => fun
        | .pi m2 x2 A2 B2 => m1 == m2 && x1 == x2 && A1.beq A2 && B1.beq B2 | _ => false
    | .sigma x1 A1 B1 => fun
        | .sigma x2 A2 B2 => x1 == x2 && A1.beq A2 && B1.beq B2 | _ => false
    | .pathP i1 A1 x1 y1 => fun
        | .pathP i2 A2 x2 y2 => i1 == i2 && A1.beq A2 && x1.beq x2 && y1.beq y2 | _ => false
    | .cPi x1 a1 b1 => fun | .cPi x2 a2 b2 => x1 == x2 && a1.beq a2 && b1.beq b2 | _ => false
    | .cSigma x1 a1 b1 => fun | .cSigma x2 a2 b2 => x1 == x2 && a1.beq a2 && b1.beq b2 | _ => false
    | .cPathP i1 a1 x1 y1 => fun
        | .cPathP i2 a2 x2 y2 => i1 == i2 && a1.beq a2 && x1.beq x2 && y1.beq y2 | _ => false
    | .id A1 x1 y1 => fun
        | .id A2 x2 y2 => A1.beq A2 && x1.beq x2 && y1.beq y2 | _ => false
    | .cId a1 x1 y1 => fun
        | .cId a2 x2 y2 => a1.beq a2 && x1.beq x2 && y1.beq y2 | _ => false
    | .idIn φ1 p1 => fun
        | .idIn φ2 p2 => φ1 == φ2 && p1.beq p2 | _ => false
    | .quot A1 x1 y1 R1 => fun
        | .quot A2 x2 y2 R2 => x1 == x2 && y1 == y2 && A1.beq A2 && R1.beq R2 | _ => false
    | .cQuot a1 x1 y1 r1 => fun
        | .cQuot a2 x2 y2 r2 => x1 == x2 && y1 == y2 && a1.beq a2 && r1.beq r2 | _ => false
    | .quotEq a01 a11 rel1 r1 => fun
        | .quotEq a02 a12 rel2 r2 => r1 == r2 && a01.beq a02 && a11.beq a12 && rel1.beq rel2 | _ => false
    | .quotTrunc x1 y1 p1 q1 r1 s1 => fun
        | .quotTrunc x2 y2 p2 q2 r2 s2 =>
            r1 == r2 && s1 == s2 && x1.beq x2 && y1.beq y2 && p1.beq p2 && q1.beq q2
        | _ => false
    | .pushout A1 B1 C1 f1 g1 => fun
        | .pushout A2 B2 C2 f2 g2 =>
            A1.beq A2 && B1.beq B2 && C1.beq C2 && f1.beq f2 && g1.beq g2
        | _ => false
    | .cPushout a1 b1 c1 f1 g1 => fun
        | .cPushout a2 b2 c2 f2 g2 =>
            a1.beq a2 && b1.beq b2 && c1.beq c2 && f1.beq f2 && g1.beq g2
        | _ => false
    | .glueP f1 g1 c1 r1 => fun
        | .glueP f2 g2 c2 r2 => r1 == r2 && f1.beq f2 && g1.beq g2 && c1.beq c2
        | _ => false
    | .lam x1 A1 b1 => fun | .lam x2 A2 b2 => x1 == x2 && A1.beq A2 && b1.beq b2 | _ => false
    | .plam i1 b1 => fun | .plam i2 b2 => i1 == i2 && b1.beq b2 | _ => false
    | .papp p1 r1 => fun | .papp p2 r2 => r1 == r2 && p1.beq p2 | _ => false
    | .split φ1 t1 ψ1 u1 => fun
        | .split φ2 t2 ψ2 u2 => φ1 == φ2 && ψ1 == ψ2 && t1.beq t2 && u1.beq u2 | _ => false
    | .glue φ1 T1 e1 B1 => fun
        | .glue φ2 T2 e2 B2 => φ1 == φ2 && T1.beq T2 && e1.beq e2 && B1.beq B2 | _ => false
    | .cGlue φ1 t1 e1 b1 => fun
        | .cGlue φ2 t2 e2 b2 => φ1 == φ2 && t1.beq t2 && e1.beq e2 && b1.beq b2 | _ => false
    | .glueTm φ1 T1 e1 t1 B1 a1 => fun
        | .glueTm φ2 T2 e2 t2 B2 a2 =>
            φ1 == φ2 && T1.beq T2 && e1.beq e2 && t1.beq t2 && B1.beq B2 && a1.beq a2
        | _ => false
    | .unglue φ1 e1 B1 g1 => fun
        | .unglue φ2 e2 B2 g2 => φ1 == φ2 && e1.beq e2 && B1.beq B2 && g1.beq g2 | _ => false
    | .com i1 A1 r1 s1 φ1 j1 t1 b1 => fun
        | .com i2 A2 r2 s2 φ2 j2 t2 b2 =>
            i1 == i2 && r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2
        | _ => false
    | .fhcom A1 r1 s1 φ1 j1 t1 b1 => fun
        | .fhcom A2 r2 s2 φ2 j2 t2 b2 =>
            r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2
        | _ => false
    | .coe i1 A1 r1 s1 b1 => fun
        | .coe i2 A2 r2 s2 b2 => i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2 | _ => false
    | .coeSusp i1 A1 r1 s1 b1 => fun
        | .coeSusp i2 A2 r2 s2 b2 => i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2 | _ => false
    | .coeTrunc i1 A1 r1 s1 b1 => fun
        | .coeTrunc i2 A2 r2 s2 b2 => i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && b1.beq b2 | _ => false
    | .coeId i1 A1 x1 y1 r1 s1 b1 => fun
        | .coeId i2 A2 x2 y2 r2 s2 b2 =>
            i1 == i2 && r1 == r2 && s1 == s2 && A1.beq A2 && x1.beq x2 && y1.beq y2 && b1.beq b2
        | _ => false
    | .coeQuot i1 A1 x1 y1 R1 r1 s1 b1 => fun
        | .coeQuot i2 A2 x2 y2 R2 r2 s2 b2 =>
            i1 == i2 && x1 == x2 && y1 == y2 && r1 == r2 && s1 == s2 && A1.beq A2 && R1.beq R2 && b1.beq b2
        | _ => false
    | .coePushout i1 A1 B1 C1 f1 g1 r1 s1 b1 => fun
        | .coePushout i2 A2 B2 C2 f2 g2 r2 s2 b2 =>
            i1 == i2 && r1 == r2 && s1 == s2 &&
            A1.beq A2 && B1.beq B2 && C1.beq C2 && f1.beq f2 && g1.beq g2 && b1.beq b2
        | _ => false
    | .hcom A1 r1 s1 φ1 j1 t1 b1 => fun
        | .hcom A2 r2 s2 φ2 j2 t2 b2 =>
            r1 == r2 && s1 == s2 && φ1 == φ2 && j1 == j2 && A1.beq A2 && t1.beq t2 && b1.beq b2
        | _ => false
    | .emptyRec x1 C1 t1 => fun | .emptyRec x2 C2 t2 => x1 == x2 && C1.beq C2 && t1.beq t2 | _ => false
    | .boolRec x1 C1 t1 u1 v1 => fun
        | .boolRec x2 C2 t2 u2 v2 => x1 == x2 && C1.beq C2 && t1.beq t2 && u1.beq u2 && v1.beq v2
        | _ => false
    | .natRec x1 C1 z1 k1 r1 s1 t1 => fun
        | .natRec x2 C2 z2 k2 r2 s2 t2 =>
            x1 == x2 && k1 == k2 && r1 == r2 && C1.beq C2 && z1.beq z2 && s1.beq s2 && t1.beq t2
        | _ => false
    | .sumRec x1 C1 a1 u1 b1 v1 t1 => fun
        | .sumRec x2 C2 a2 u2 b2 v2 t2 =>
            x1 == x2 && a1 == a2 && b1 == b2 && C1.beq C2 && u1.beq u2 && v1.beq v2 && t1.beq t2
        | _ => false
    | .listRec x1 C1 z1 h1 t1 r1 c1 xs1 => fun
        | .listRec x2 C2 z2 h2 t2 r2 c2 xs2 =>
            x1 == x2 && h1 == h2 && t1 == t2 && r1 == r2 && C1.beq C2 && z1.beq z2 && c1.beq c2 && xs1.beq xs2
        | _ => false
    | .s1Rec x1 C1 b1 i1 l1 sc1 => fun
        | .s1Rec x2 C2 b2 i2 l2 sc2 =>
            x1 == x2 && i1 == i2 && C1.beq C2 && b1.beq b2 && l1.beq l2 && sc1.beq sc2
        | _ => false
    | .suspRec x1 C1 n1 s1 a1 i1 m1 sc1 => fun
        | .suspRec x2 C2 n2 s2 a2 i2 m2 sc2 =>
            x1 == x2 && a1 == a2 && i1 == i2 && C1.beq C2 && n1.beq n2 && s1.beq s2 && m1.beq m2 && sc1.beq sc2
        | _ => false
    | .truncRec x1 C1 a1 f1 sq1 sc1 => fun
        | .truncRec x2 C2 a2 f2 sq2 sc2 =>
            x1 == x2 && a1 == a2 && C1.beq C2 && f1.beq f2 && sq1.beq sq2 && sc1.beq sc2
        | _ => false
    | .idRec y1 p1 C1 A1 a01 d1 e1 => fun
        | .idRec y2 p2 C2 A2 a02 d2 e2 =>
            y1 == y2 && p1 == p2 && C1.beq C2 && A1.beq A2 && a01.beq a02 && d1.beq d2 && e1.beq e2
        | _ => false
    | .quotRec x1 C1 a1 f1 eq1 tr1 sc1 => fun
        | .quotRec x2 C2 a2 f2 eq2 tr2 sc2 =>
            x1 == x2 && a1 == a2 && C1.beq C2 && f1.beq f2 && eq1.beq eq2 && tr1.beq tr2 && sc1.beq sc2
        | _ => false
    | .pushoutRec x1 M1 a1 fl1 b1 fr1 c1 i1 fg1 sc1 => fun
        | .pushoutRec x2 M2 a2 fl2 b2 fr2 c2 i2 fg2 sc2 =>
            x1 == x2 && a1 == a2 && b1 == b2 && c1 == c2 && i1 == i2 &&
            M1.beq M2 && fl1.beq fl2 && fr1.beq fr2 && fg1.beq fg2 && sc1.beq sc2
        | _ => false
    | .emeta id1 ds1 ts1 => fun
        | .emeta id2 ds2 ts2 => id1 == id2 && ds1 == ds2 && ETm.beqList ts1 ts2 | _ => false
  termination_by structural x
end

instance : BEq ETm := ⟨ETm.beq⟩


end Feijoa.Frontend.Surface
