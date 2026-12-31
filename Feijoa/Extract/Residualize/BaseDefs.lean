import Feijoa.Extract.CoreIR.Demand
import Feijoa.Extract.Reduce.Defs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Structured Extraction Errors & Type Erasure -/

/-- Why a term cannot be translated as it stands, where evaluating a part of it can help. -/
inductive Stuck where
  | live (chain : List DeclId)
  | cannotInfer
  | irTypeMismatch
  | expectedPi
  deriving DecidableEq, Repr

/-- A number for the first `k` levels of the term, without its variables. -/
def _root_.Feijoa.Syntax.Tm.outlineTo {d n : Nat} : Nat → Tm d n → Nat
  | 0, _ => 0
  | k + 1, t =>
      match t with
      | .const c _ => mix 1 c 0
      | .natLit m => mix 2 m 0
      | .unOp _ a => mix 3 (a.outlineTo k) 0
      | .binOp _ a b => mix 4 (a.outlineTo k) (b.outlineTo k)
      | .lam _ b => mix 5 (b.outlineTo k) 0
      | .ann a _ => mix 6 (a.outlineTo k) 0
      | .natRec _ _ s a => mix 7 (s.outlineTo k) (a.outlineTo k)
      | _ => 8
where
  mix (tag a b : Nat) : Nat := (tag + 31 * a + 1009 * b) % 1000000007

def _root_.Feijoa.Syntax.Tm.outline {d n : Nat} (t : Tm d n) : Nat := t.outlineTo 64

mutual
  /-- The free variables of the type, as the binary digits of a number. -/
  def _root_.Feijoa.Syntax.Ty.used {d n : Nat} : Ty d n → Nat
    | .unOp _ A => A.used
    | .sum A B => A.used ||| B.used
    | .binder _ A B => A.used ||| B.used >>> 1
    | .pathP A a0 a1 => A.used ||| a0.used ||| a1.used
    | .el a => a.used
    | .glue _ T e B => T.used ||| e.used ||| B.used
    | .id A a0 a1 => A.used ||| a0.used ||| a1.used
    | .quot A R => A.used ||| R.used >>> 2
    | .pushout A B C f g => A.used ||| B.used ||| C.used ||| f.used ||| g.used
    | _ => 0

  /-- The free variables of the term, as the binary digits of a number. -/
  def _root_.Feijoa.Syntax.Tm.used {d n : Nat} : Tm d n → Nat
    | .var x => 1 <<< x.val
    | .unOp _ t => t.used
    | .binOp _ a b => a.used ||| b.used
    | .cBinder _ a b => a.used ||| b.used >>> 1
    | .dim1 _ t _ => t.used
    | .triDim1 _ a b c _ => a.used ||| b.used ||| c.used
    | .coeHit A _ _ b => A.used ||| b.used
    | .emptyRec C t => C.used >>> 1 ||| t.used
    | .boolRec C t u0 u1 => C.used >>> 1 ||| t.used ||| u0.used ||| u1.used
    | .natRec C z s t => C.used >>> 1 ||| z.used ||| s.used >>> 2 ||| t.used
    | .sumRec C u v t => C.used >>> 1 ||| u.used >>> 1 ||| v.used >>> 1 ||| t.used
    | .lam A t => A.used ||| t.used >>> 1
    | .plam t => t.used
    | .split _ t _ u => t.used ||| u.used
    | .com A _ _ _ t b => A.used ||| t.used ||| b.used
    | .fhcom A _ _ _ t b => A.used ||| t.used ||| b.used
    | .ann t A => t.used ||| A.used
    | .cPathP a a0 a1 => a.used ||| a0.used ||| a1.used
    | .cGlue _ t e b => t.used ||| e.used ||| b.used
    | .glueTm _ T e B t a => T.used ||| e.used ||| B.used ||| t.used ||| a.used
    | .unglue _ e B g => e.used ||| B.used ||| g.used
    | .listRec C z c xs => C.used >>> 1 ||| z.used ||| c.used >>> 3 ||| xs.used
    | .s1Rec C b l x => C.used >>> 1 ||| b.used ||| l.used ||| x.used
    | .squash x y _ => x.used ||| y.used
    | .truncRec C f sq x => C.used >>> 1 ||| f.used >>> 1 ||| sq.used ||| x.used
    | .idIn _ p => p.used
    | .idRec A a0 C dTerm e => A.used ||| a0.used ||| C.used >>> 2 ||| dTerm.used ||| e.used
    | .cId a a0 a1 => a.used ||| a0.used ||| a1.used
    | .quotTrunc x y p q _ _ => x.used ||| y.used ||| p.used ||| q.used
    | .quotRec C f eq tr x => C.used >>> 1 ||| f.used >>> 1 ||| eq.used ||| tr.used ||| x.used
    | .cQuot a r => a.used ||| r.used >>> 2
    | .pushoutRec M fl fr fg x => M.used >>> 1 ||| fl.used >>> 1 ||| fr.used >>> 1 ||| fg.used >>> 1 ||| x.used
    | .cPushout a b c f g => a.used ||| b.used ||| c.used ||| f.used ||| g.used
    | _ => 0
end

mutual
  /-- Give the free variable `x` of the type the number `ρ x`. The type is under `k` binders. -/
  def _root_.Feijoa.Syntax.Ty.renumber (ρ : Nat → Nat) (k : Nat) {d m n : Nat} : Ty d n → Ty d (m + 1)
    | .leaf a => .leaf a
    | .unOp op A => .unOp op (A.renumber ρ k)
    | .sum A B => .sum (A.renumber ρ k) (B.renumber ρ k)
    | .binder op A B => .binder op (A.renumber ρ k) (B.renumber ρ (k + 1))
    | .pathP A a0 a1 => .pathP (A.renumber ρ k) (a0.renumber ρ k) (a1.renumber ρ k)
    | .el a => .el (a.renumber ρ k)
    | .glue φ T e B => .glue φ (T.renumber ρ k) (e.renumber ρ k) (B.renumber ρ k)
    | .id A a0 a1 => .id (A.renumber ρ k) (a0.renumber ρ k) (a1.renumber ρ k)
    | .quot A R => .quot (A.renumber ρ k) (R.renumber ρ (k + 2))
    | .pushout A B C f g =>
        .pushout (A.renumber ρ k) (B.renumber ρ k) (C.renumber ρ k) (f.renumber ρ k) (g.renumber ρ k)

  /-- Give the free variable `x` of the term the number `ρ x`. The term is under `k` binders. -/
  def _root_.Feijoa.Syntax.Tm.renumber (ρ : Nat → Nat) (k : Nat) {d m n : Nat} : Tm d n → Tm d (m + 1)
    | .var x => .var (Fin.ofNat (m + 1) (if x < k then x else k + ρ (x - k)))
    | .const c ls => .const c ls
    | .leaf a => .leaf a
    | .unOp op t => .unOp op (t.renumber ρ k)
    | .binOp op a b => .binOp op (a.renumber ρ k) (b.renumber ρ k)
    | .cBinder op a b => .cBinder op (a.renumber ρ k) (b.renumber ρ (k + 1))
    | .dim1 op t r => .dim1 op (t.renumber ρ k) r
    | .triDim1 op a b c r => .triDim1 op (a.renumber ρ k) (b.renumber ρ k) (c.renumber ρ k) r
    | .coeHit A r r' b => .coeHit (A.renumber ρ k) r r' (b.renumber ρ k)
    | .emptyRec C t => .emptyRec (C.renumber ρ (k + 1)) (t.renumber ρ k)
    | .boolRec C t u0 u1 => .boolRec (C.renumber ρ (k + 1)) (t.renumber ρ k) (u0.renumber ρ k) (u1.renumber ρ k)
    | .natRec C z s t => .natRec (C.renumber ρ (k + 1)) (z.renumber ρ k) (s.renumber ρ (k + 2)) (t.renumber ρ k)
    | .sumRec C u v t =>
        .sumRec (C.renumber ρ (k + 1)) (u.renumber ρ (k + 1)) (v.renumber ρ (k + 1)) (t.renumber ρ k)
    | .lam A t => .lam (A.renumber ρ k) (t.renumber ρ (k + 1))
    | .plam t => .plam (t.renumber ρ k)
    | .split φ t ψ u => .split φ (t.renumber ρ k) ψ (u.renumber ρ k)
    | .com A r r' φ t b => .com (A.renumber ρ k) r r' φ (t.renumber ρ k) (b.renumber ρ k)
    | .fhcom A r r' φ t b => .fhcom (A.renumber ρ k) r r' φ (t.renumber ρ k) (b.renumber ρ k)
    | .ann t A => .ann (t.renumber ρ k) (A.renumber ρ k)
    | .cPathP a a0 a1 => .cPathP (a.renumber ρ k) (a0.renumber ρ k) (a1.renumber ρ k)
    | .cGlue φ t e b => .cGlue φ (t.renumber ρ k) (e.renumber ρ k) (b.renumber ρ k)
    | .glueTm φ T e B t a => .glueTm φ (T.renumber ρ k) (e.renumber ρ k) (B.renumber ρ k) (t.renumber ρ k) (a.renumber ρ k)
    | .unglue φ e B g => .unglue φ (e.renumber ρ k) (B.renumber ρ k) (g.renumber ρ k)
    | .listRec C z c xs =>
        .listRec (C.renumber ρ (k + 1)) (z.renumber ρ k) (c.renumber ρ (k + 3)) (xs.renumber ρ k)
    | .loop r => .loop r
    | .s1Rec C b l x => .s1Rec (C.renumber ρ (k + 1)) (b.renumber ρ k) (l.renumber ρ k) (x.renumber ρ k)
    | .squash x y r => .squash (x.renumber ρ k) (y.renumber ρ k) r
    | .truncRec C f sq x =>
        .truncRec (C.renumber ρ (k + 1)) (f.renumber ρ (k + 1)) (sq.renumber ρ k) (x.renumber ρ k)
    | .idIn φ p => .idIn φ (p.renumber ρ k)
    | .idRec A a0 C dTerm e =>
        .idRec (A.renumber ρ k) (a0.renumber ρ k) (C.renumber ρ (k + 2)) (dTerm.renumber ρ k) (e.renumber ρ k)
    | .cId a a0 a1 => .cId (a.renumber ρ k) (a0.renumber ρ k) (a1.renumber ρ k)
    | .quotTrunc x y p q r s => .quotTrunc (x.renumber ρ k) (y.renumber ρ k) (p.renumber ρ k) (q.renumber ρ k) r s
    | .quotRec C f eq tr x =>
        .quotRec (C.renumber ρ (k + 1)) (f.renumber ρ (k + 1)) (eq.renumber ρ k) (tr.renumber ρ k) (x.renumber ρ k)
    | .cQuot a r => .cQuot (a.renumber ρ k) (r.renumber ρ (k + 2))
    | .pushoutRec M fl fr fg x =>
        .pushoutRec (M.renumber ρ (k + 1)) (fl.renumber ρ (k + 1)) (fr.renumber ρ (k + 1))
          (fg.renumber ρ (k + 1)) (x.renumber ρ k)
    | .cPushout a b c f g =>
        .cPushout (a.renumber ρ k) (b.renumber ρ k) (c.renumber ρ k) (f.renumber ρ k) (g.renumber ρ k)
end

/-- What the translation of a term depends on, with variables numbered from the last one that it uses. A term gives the
    same problem in two contexts that differ only in variables that it does not use. -/
structure Problem where
  /-- How many variables the term uses. -/
  n : Nat
  /-- Their types, from the last one. -/
  Γ : List (Ty 0 (n + 1))
  t : Tm 0 (n + 1)
  expected : Option (Ty 0 (n + 1))
  deriving DecidableEq

/-- The variables among `x, x + 1, …` that `used` or the type of another one of them mentions, in order. `k` bounds the search. -/
def usedFrom {n : Nat} (Γ : Ctx 0 n) : (k x : Nat) → (used : Nat) → List (Fin n)
  | 0, _, _ => []
  | k + 1, x, used =>
      if h : x < n then
        if used.testBit x then ⟨x, h⟩ :: usedFrom Γ k (x + 1) (used ||| (Γ.lookupFast ⟨x, h⟩).used)
        else usedFrom Γ k (x + 1) used
      else []

/-- The place of `x` in the list, or its length. -/
def placeIn {n : Nat} (x : Nat) : List (Fin n) → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else placeIn x ys + 1

/-- The `Problem` that the term gives in the context `Γ`. -/
def problem {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (expected : Option (Ty 0 n)) : Problem :=
  let vars := usedFrom Γ n 0 (t.used ||| (expected.map (·.used)).getD 0)
  let ρ := fun x => placeIn x vars
  { n := vars.length, Γ := vars.map fun x => (Γ.lookupFast x).renumber ρ 0, t := t.renumber ρ 0,
    expected := expected.map (·.renumber ρ 0) }

/-- A term that could not be translated, and where. It is compared by its `Problem`, which is computed only then, because
    renumbering copies the parts that a term shares. -/
structure FailedTerm where
  n : Nat
  Γ : Ctx 0 n
  t : Tm 0 n
  expected : Option (Ty 0 n)
  why : Stuck
  /-- `outline` of the term, to pass over other terms quickly. -/
  outline : Nat
  deriving DecidableEq

/-- Failed terms, in a tree that is searched by the binary digits of `outline`, the last one first. -/
inductive FailedTerms where
  | none
  | node (f : FailedTerm) (even odd : FailedTerms)
  deriving DecidableEq

/-- Add a term in the first free place on the path of the digits of `k`. -/
def FailedTerms.add (f : FailedTerm) : FailedTerms → (k : Nat) → FailedTerms
  | .none, _ => .node f .none .none
  | .node g even odd, k => if k % 2 = 0 then .node g (even.add f (k / 2)) odd else .node g even (odd.add f (k / 2))

/-- The first term on the path of the digits of `k` for which `p` holds. -/
def FailedTerms.find? (p : FailedTerm → Bool) : FailedTerms → (k : Nat) → Option FailedTerm
  | .none, _ => Option.none
  | .node g even odd, k => if p g then some g else if k % 2 = 0 then even.find? p (k / 2) else odd.find? p (k / 2)

/-- What failed so far. A second attempt meets most of the same terms again, and looks them up here. Where attempts are
    nested, repeating the work would double it at each level (#617, #632, #661). -/
structure Failed where
  /-- Functions whose bodies cannot be translated. This does not depend on where the function is used. -/
  consts : List (DeclId × List Lvl × Stuck) := []
  terms : FailedTerms := .none
  deriving DecidableEq

/-- Structured extraction failure reasons (zero `String` in verified core). -/
inductive ExtractErr where
  | unknownEntry (c : DeclId)
  | dependsOnAxiom (chain : List DeclId) (offending : DeclId)
  | dependsOnOpaque (chain : List DeclId) (offending : DeclId)
  | liveCubicalOp (chain : List DeclId)
  | unsupportedEmptyType
  | erasedExportType
  | nonDataExportType
  | fuelExhausted (chain : List DeclId)
  | cannotInfer
  | expectedPi
  | expectedSigma
  | expectedSum
  | expectedList
  | irTypeMismatch
  /-- `e`, with all that could not be translated before it. -/
  | after (failed : Failed) (e : ExtractErr)
  deriving DecidableEq

/-- Where the extractor is, and what it has found out on the way. -/
structure Trail where
  /-- The functions that it went into, from the entry on. -/
  chain : List DeclId
  failed : Failed := {}

/-- The trail inside the body of the function `c`. -/
def Trail.into (tr : Trail) (c : DeclId) : Trail := { tr with chain := tr.chain ++ [c] }

/-- The error alone. -/
def ExtractErr.core : ExtractErr → ExtractErr
  | .after _ e => e.core
  | e => e

/-- All that could not be translated before this error, which came up at the trail `tr`. -/
def ExtractErr.failed (tr : Trail) : ExtractErr → Failed
  | .after l _ => l
  | _ => tr.failed

/-- Why the term is stuck, if evaluating a part of it can help. -/
def ExtractErr.stuck? (e : ExtractErr) : Option Stuck :=
  match e.core with
  | .liveCubicalOp chain => some (.live chain)
  | .cannotInfer => some .cannotInfer
  | .irTypeMismatch => some .irTypeMismatch
  | .expectedPi => some .expectedPi
  | _ => none

def Stuck.toErr : Stuck → ExtractErr
  | .live chain => .liveCubicalOp chain
  | .cannotInfer => .cannotInfer
  | .irTypeMismatch => .irTypeMismatch
  | .expectedPi => .expectedPi

/-- Whether the extractor met something that has no run-time form. -/
def ExtractErr.isLive (e : ExtractErr) : Bool :=
  match e.stuck? with
  | some (.live _) => true
  | _ => false

/-- Whether the term may be translated for a known type, or with its value put in place of a variable. -/
def ExtractErr.isLiveOrUntyped (e : ExtractErr) : Bool :=
  match e.stuck? with
  | some (.live _) | some .cannotInfer => true
  | _ => false

/-- Remember that the body of the function `c` cannot be translated. -/
def ExtractErr.inBody (tr : Trail) (c : DeclId) (ls : List Lvl) (e : ExtractErr) : ExtractErr :=
  match e.stuck? with
  | some why =>
      let failed := e.failed tr
      .after { failed with consts := (c, ls, why) :: failed.consts } e.core
  | none => e

/-- Remember that the term cannot be translated. -/
def ExtractErr.inTerm (tr : Trail) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (expected : Option (Ty 0 n))
    (e : ExtractErr) : ExtractErr :=
  match e.stuck? with
  | some why =>
      let failed := e.failed tr
      let outline := t.outline
      .after { failed with terms := failed.terms.add ⟨n, Γ, t, expected, why, outline⟩ outline } e.core
  | none => e

/-- Why this term failed before. -/
def Failed.why? (failed : Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (expected : Option (Ty 0 n)) :
    Option Stuck :=
  match failed.terms with
  | .none => none
  | terms =>
      let outline := t.outline
      match terms.find? (fun f => f.outline == outline) outline with
      | none => none
      | some _ =>
          let p := problem Γ t expected
          (terms.find? (fun f => f.outline == outline && decide (problem f.Γ f.t f.expected = p)) outline).map (·.why)

/-- A second attempt `again`, after a first one failed with `e`. It is told what failed. -/
def ExtractErr.retry {α : Type} (tr : Trail) (e : ExtractErr) (again : Trail → Except ExtractErr α) :
    Except ExtractErr α :=
  let tr := { tr with failed := e.failed tr }
  (again tr).mapError fun e' => .after (e'.failed tr) e'.core

theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {r : α} (h : x.mapError f = .ok r) : x = .ok r := by
  cases x with
  | ok a => simpa [Except.mapError] using h
  | error e => cases h

theorem ExtractErr.retry_ok {α : Type} {tr : Trail} {e : ExtractErr} {again : Trail → Except ExtractErr α} {r : α}
    (h : e.retry tr again = .ok r) : ∃ tr', again tr' = .ok r :=
  ⟨_, mapError_ok h⟩

/-- Erasure shape indexing the extraction logical relation `ExtRelSh`.
    Each constructor determines an exact `Option IRTy` (`sh.toIR`) and is invariant
    under arbitrary `F3` type conversions (`TyEq`) without relying on syntactic head
    preservation (`sameTyHead`) or type-measure invariance (`tyMeasure`). -/
inductive EShape where
  | erased
  | unit
  | bool
  | nat
  | sum (s1 s2 : EShape)
  | list (s : EShape)
  | sigL (s1 : EShape)
  | sigR (s2 : EShape)
  | sigB (s1 s2 : EShape)
  | piDrop (s2 : EShape)
  | piKeep (s1 s2 : EShape)
  deriving DecidableEq, Repr

/-- Erase an `EShape` to its optional `CoreIR` target type. -/
def EShape.toIR : EShape → Option IRTy
  | .erased => none
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .sum s1 s2 => some (.sum (s1.toIR.getD .unit) (s2.toIR.getD .unit))
  | .list s => some (.list (s.toIR.getD .unit))
  | .sigL s1 => s1.toIR
  | .sigR s2 => s2.toIR
  | .sigB s1 s2 =>
      match s1.toIR, s2.toIR with
      | some T1, some T2 => some (.pair T1 T2)
      | _, _ => none
  | .piDrop s2 => s2.toIR
  | .piKeep s1 s2 =>
      match s1.toIR, s2.toIR with
      | some T1, some T2 => some (.arr T1 T2)
      | _, _ => none

/-- True if `s` contains any erased component (used to detect erased proof obligations
    inside contravariant/input domains). -/
def EShape.hasErased : EShape → Bool
  | .erased | .sigL _ | .sigR _ | .piDrop _ => true
  | .unit | .bool | .nat => false
  | .sum s1 s2 | .sigB s1 s2 | .piKeep s1 s2 => s1.hasErased || s2.hasErased
  | .list s => s.hasErased

/-- True if evaluating a value of erasure shape `s` requires the caller to supply any
    erased proof witness (either as an erased `Pi` argument `.piDrop` anywhere in
    positive position, or as an erased component inside a `Pi` domain).
    Erased proof fields in positive (`Sigma`/`Sum`/`List`) return positions are
    guaranteed postconditions rather than caller preconditions. -/
def EShape.hasErasedInput : EShape → Bool
  | .piDrop _ => true
  | .piKeep s1 s2 => s1.hasErased || s2.hasErasedInput
  | .sigL s1 => s1.hasErasedInput
  | .sigR s2 => s2.hasErasedInput
  | .sigB s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .sum s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .list s => s.hasErasedInput
  | .erased | .unit | .bool | .nat => false

/-- Syntactic erasure shape of a core type (`erased` on `Empty`, `PathP`, and `F3` type heads). -/
def eraseShape {d n : Nat} : Ty d n → EShape
  | .empty | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => .erased
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .sum A B => .sum (eraseShape A) (eraseShape B)
  | .list A => .list (eraseShape A)
  | .sigma A B =>
      let s1 := eraseShape A
      let s2 := eraseShape B
      if s1 = .erased then (if s2 = .erased then .erased else .sigR s2)
      else (if s2 = .erased then .sigL s1 else .sigB s1 s2)
  | .pi A B =>
      let s1 := eraseShape A
      let s2 := eraseShape B
      if s2 = .erased then .erased
      else if s1 = .erased then .piDrop s2
      else .piKeep s1 s2

theorem eraseShape_toIR_none {d n : Nat} :
    ∀ (A : Ty d n), (eraseShape A).toIR = none ↔ eraseShape A = .erased
  | .empty | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .unit | .bool | .nat | .sum _ _ | .list _ =>
      ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .sigma A B => by
      have ihA := eraseShape_toIR_none A
      have ihB := eraseShape_toIR_none B
      dsimp only [eraseShape]
      by_cases h1 : eraseShape A = .erased
      · by_cases h2 : eraseShape B = .erased
        · simp [h1, h2, EShape.toIR]
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          exact ⟨fun h => False.elim (h2 (ihB.mp h)), fun h => by cases h⟩
      · by_cases h2 : eraseShape B = .erased
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          exact ⟨fun h => False.elim (h1 (ihA.mp h)), fun h => by cases h⟩
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          cases h1ir : (eraseShape A).toIR with
          | none => exact False.elim (h1 (ihA.mp h1ir))
          | some T1 =>
              cases h2ir : (eraseShape B).toIR with
              | none => exact False.elim (h2 (ihB.mp h2ir))
              | some T2 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .pi A B => by
      have ihA := eraseShape_toIR_none A
      have ihB := eraseShape_toIR_none B
      dsimp only [eraseShape]
      by_cases h2 : eraseShape B = .erased
      · simp [h2, EShape.toIR]
      · by_cases h1 : eraseShape A = .erased
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          exact ⟨fun h => False.elim (h2 (ihB.mp h)), fun h => by cases h⟩
        · simp only [h1, h2, ↓reduceIte, EShape.toIR]
          cases h1ir : (eraseShape A).toIR with
          | none => exact False.elim (h1 (ihA.mp h1ir))
          | some T1 =>
              cases h2ir : (eraseShape B).toIR with
              | none => exact False.elim (h2 (ihB.mp h2ir))
              | some T2 => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- Total type-erasure skeleton: `none` denotes a computationally irrelevant proof type
    (`PathP`, `Sigma` of two irrelevant types, `Pi` returning irrelevant); `some T`
    denotes computational `CoreIR` type `T`. -/
def eraseTyOpt {d n : Nat} (A : Ty d n) : Option IRTy :=
  (eraseShape A).toIR

theorem eraseShape_eq_erased_of_toIR_none {d n : Nat} {A : Ty d n}
    (h : eraseTyOpt A = none) : eraseShape A = .erased :=
  (eraseShape_toIR_none A).mp h

theorem eraseShape_ne_erased_of_toIR_some {d n : Nat} {A : Ty d n} {T : IRTy}
    (h : eraseTyOpt A = some T) : eraseShape A ≠ .erased := by
  intro heq; have h' := (eraseShape_toIR_none A).mpr heq; rw [eraseTyOpt] at h; rw [h'] at h; cases h

theorem eraseShape_sigma_nn {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = none) :
    eraseShape (.sigma A B) = .erased := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_eq_erased_of_toIR_none hB]

theorem eraseShape_sigma_sn {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = none) :
    eraseShape (.sigma A B) = .sigL (eraseShape A) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_eq_erased_of_toIR_none hB]

theorem eraseShape_sigma_ns {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T2 : IRTy}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = some T2) :
    eraseShape (.sigma A B) = .sigR (eraseShape B) := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_ne_erased_of_toIR_some hB]

theorem eraseShape_sigma_ss {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 T2 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = some T2) :
    eraseShape (.sigma A B) = .sigB (eraseShape A) (eraseShape B) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_ne_erased_of_toIR_some hB]

theorem eraseShape_pi_n {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)}
    (hB : eraseTyOpt B = none) :
    eraseShape (.pi A B) = .erased := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hB]

theorem eraseShape_pi_ns {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T2 : IRTy}
    (hA : eraseTyOpt A = none) (hB : eraseTyOpt B = some T2) :
    eraseShape (.pi A B) = .piDrop (eraseShape B) := by
  simp [eraseShape, eraseShape_eq_erased_of_toIR_none hA, eraseShape_ne_erased_of_toIR_some hB]

theorem eraseShape_pi_ss {d n : Nat} {A : Ty d n} {B : Ty d (n + 1)} {T1 T2 : IRTy}
    (hA : eraseTyOpt A = some T1) (hB : eraseTyOpt B = some T2) :
    eraseShape (.pi A B) = .piKeep (eraseShape A) (eraseShape B) := by
  simp [eraseShape, eraseShape_ne_erased_of_toIR_some hA, eraseShape_ne_erased_of_toIR_some hB]

/-- Checked erasure shape rejecting unreduced `F3` type heads outside erased `PathP`.
    `Empty` erases like `PathP` (`eraseShape .empty = .erased`), so a refutation `A -> Empty`
    and the right summand of a decision `Sum P (P -> Empty)` carry no runtime data (#410). -/
def eraseCoreShape {d n : Nat} (A : Ty d n) : Except ExtractErr EShape :=
  if !A.isF2Skeleton then .error (.liveCubicalOp [])
  else .ok (eraseShape A)

/-- Checked type erasure rejecting unreduced `F3` type heads outside erased `PathP`. -/
def eraseCoreTy {d n : Nat} (A : Ty d n) : Except ExtractErr (Option IRTy) := do
  let sh ← eraseCoreShape A
  .ok sh.toIR

theorem isF2Skeleton_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (A : Ty d n), (A.dsubst σ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A, isF2Skeleton_dsubst σ B]
  | .list A => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A]

theorem eraseShape_tren {d m n : Nat} (ρ : TRen m n) :
    ∀ (A : Ty d n), eraseShape (A.tren ρ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B => by simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren ρ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren (TRen.lift ρ) B]
  | .list A => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A]

theorem eraseShape_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (A : Ty d n), eraseShape (A.tsubst γ) = eraseShape A
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B => by simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A, eraseShape_tsubst γ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A, eraseShape_tsubst (TSub.lift γ) B]
  | .list A => by
      simp [Ty.tsubst, eraseShape, eraseShape_tsubst γ A]

theorem eraseShape_tshift {d n : Nat} (A : Ty d n) : eraseShape A.tshift = eraseShape A :=
  eraseShape_tren TRen.shift A

theorem eraseTyOpt_tren {d m n : Nat} (ρ : TRen m n) (A : Ty d n) :
    eraseTyOpt (A.tren ρ) = eraseTyOpt A := by
  simp only [eraseTyOpt, eraseShape_tren]

theorem eraseTyOpt_tshift {d n : Nat} (A : Ty d n) : eraseTyOpt A.tshift = eraseTyOpt A :=
  eraseTyOpt_tren TRen.shift A

def DataTy.toEShape : DataTy → EShape
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .sigB A.toEShape B.toEShape
  | .sum A B => .sum A.toEShape B.toEShape
  | .list A => .list A.toEShape

theorem eraseCoreShape_ok_eq {d n : Nat} {A : Ty d n} {sh : EShape}
    (h : eraseCoreShape A = .ok sh) : sh = eraseShape A ∧ A.isF2Skeleton = true := by
  unfold eraseCoreShape at h
  cases hf : A.isF2Skeleton with
  | false => rw [hf] at h; simp at h
  | true => rw [hf] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; exact ⟨h.symm, rfl⟩

theorem eraseCoreTy_ok_eq {d n : Nat} {A : Ty d n} {e : Option IRTy}
    (h : eraseCoreTy A = .ok e) : e = eraseTyOpt A := by
  unfold eraseCoreTy at h
  cases hsh : eraseCoreShape A with
  | error _ => rw [hsh] at h; cases h
  | ok sh =>
      rw [hsh] at h
      simp only [bind, Except.bind, Except.ok.injEq] at h
      rw [← h, (eraseCoreShape_ok_eq hsh).1]; rfl

/-! ## 2. Optional `CoreIR` Denotation & Erased Context (`ECtx`) -/

/-- Runtime denotation of an optionally erased `IRTy` (`Unit` when erased). -/
@[reducible] def OptDenote : Option IRTy → Type
  | none => Unit
  | some T => T.denote

/-- Optionally erased `CoreIR` expression in context `irΓ`. -/
inductive OptIRExpr (irΓ : List IRTy) : Option IRTy → Type where
  | erased : OptIRExpr irΓ none
  | kept {T : IRTy} (e : IRExpr irΓ T) : OptIRExpr irΓ (some T)
  deriving DecidableEq, Repr

def OptIRExpr.eval {irΓ : List IRTy} : ∀ {e : Option IRTy}, OptIRExpr irΓ e → EnvIR irΓ → OptDenote e
  | none, .erased, _ => ()
  | some _, .kept expr, ρ => expr.eval ρ

def OptIRExpr.weakenClosed {irΓ : List IRTy} : ∀ {e : Option IRTy}, OptIRExpr [] e → OptIRExpr irΓ e
  | none, .erased => .erased
  | some _, .kept expr => .kept expr.weakenClosed

inductive ECtx : (n : Nat) → Ctx 0 n → List IRTy → Type where
  | nil : ECtx 0 .nil []
  | keep {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {A : Ty 0 n} {T : IRTy} :
      eraseTyOpt A = some T →
      ECtx n Γ irΓ →
      ECtx (n + 1) (.snoc Γ A) (T :: irΓ)
  | drop {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {A : Ty 0 n} :
      eraseTyOpt A = none →
      ECtx n Γ irΓ →
      ECtx (n + 1) (.snoc Γ A) irΓ

/-- Result of looking up a core de Bruijn variable `x : Fin n` in `ECtx`. -/
inductive ELookup (A : Ty 0 n) (irΓ : List IRTy) where
  | erased (h : eraseTyOpt A = none)
  | kept (T : IRTy) (h : eraseTyOpt A = some T) (m : IRMem irΓ T)

def ECtx.lookup : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy},
    ECtx n Γ irΓ → (x : Fin n) → ELookup (Γ.lookup x) irΓ
  | _ + 1, .snoc _ A, _, .keep hA _, ⟨0, _⟩ =>
      .kept _ (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact hA) .here
  | _ + 1, .snoc _ A, _, .drop hA _, ⟨0, _⟩ =>
      .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact hA)
  | _ + 1, .snoc _ _, _, .keep _ ec', ⟨k + 1, hk⟩ =>
      match ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | .erased h => .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h)
      | .kept T h m => .kept T (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h) (.there m)
  | _ + 1, .snoc _ _, _, .drop _ ec', ⟨k + 1, hk⟩ =>
      match ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | .erased h => .erased (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h)
      | .kept T h m => .kept T (by simp only [Ctx.lookup, eraseTyOpt_tshift]; exact h) m


end Feijoa.Extract
