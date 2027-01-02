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

/-- The value of a `let`, with the type that the author gave it. -/
def letRhsExpr (ty? : Option SurfaceExpr) (eVal : SurfaceExpr) : SurfaceExpr :=
  match ty? with
  | some T => .binOp .ann eVal T
  | none => eVal

/-- The name of the unused binder in the type of a `let` that core keeps, such as `_l9`. The number is the size of
    the `let` in the text (`SurfaceExpr.size`) and of the values of the `let`s around it (`Numbered.letMark`), so that
    the matcher knows which one it is (issues #673 and #685). -/
def letName (n : Nat) : Name := '_' :: 'l' :: natToChars n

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

/-- A metavariable in an error: its number, and what a reader can recognize it by. Those fields
    are known once the declaration is elaborated from its located copy (`ElabState.places?`). -/
structure MetaRef where
  id : Nat
  /-- The implicit parameter that it stands for, or `_` for one that is written as `_`. -/
  arg? : Option Name := none
  /-- The function whose implicit parameter or universe level it is. -/
  fn? : Option Name := none
  ty? : Option CoreExpr := none
  deriving Repr

instance : Coe Nat MetaRef := ⟨fun id => { id }⟩

/-- Structured error kinds for type-directed surface elaboration (rendered in `CLI/Diagnostics.lean`). -/
inductive SurfaceElabErr where
  | outOfFuel (mod : ModName) (decl : Name) (span : Span)
  | unsolvedHole (mod : ModName) (decl : Name) (span : Span) (hole : Name)
  | unsolvedMeta (mod : ModName) (decl : Name) (span : Span) (metaId : MetaRef)
  | unsolvedLvlMeta (mod : ModName) (decl : Name) (span : Span) (lvlId : MetaRef)
  | unknownLevelVar (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | duplicateLevelParam (mod : ModName) (decl : Name) (span : Span) (name : Name)
  | levelArityMismatch (mod : ModName) (decl : Name) (span : Span) (name : Name) (expected found : Nat)
  | metaScopeEscape (mod : ModName) (decl : Name) (span : Span) (metaId : MetaRef)
  | metaFaceEscape (mod : ModName) (decl : Name) (span : Span) (metaId : MetaRef)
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

/-- The maximum of two levels, without a `0` that adds nothing. -/
def join : ELvl → ELvl → ELvl
  | .zero, b => b
  | a, .zero => a
  | a, b => .lmax a b

/-- `l` without the metavariable `id` where it is one of the levels that `l` is the maximum of. If nothing of it is left,
    this is the least solution of `id = l` (`Feijoa/Frontend/Surface/Levels.lean`). -/
def withoutMeta (id : Nat) : ELvl → ELvl
  | .lmeta id' => if id' == id then .zero else .lmeta id'
  | .lmax a b => (a.withoutMeta id).join (b.withoutMeta id)
  | l => l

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

/-- A level of core as text, unchanged. Core has no metavariable; one would become a name that no author can
    write. -/
def toText : ELvl → SLvl
  | .zero => .nat 0
  | .succ l => match l.toText with | .nat n => .nat (n + 1) | s => .succ s
  | .lmax a b => .lmax a.toText b.toText
  | .lparam x => .var x
  | .lmeta _ => .var ['?']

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

end Feijoa.Frontend.Surface
