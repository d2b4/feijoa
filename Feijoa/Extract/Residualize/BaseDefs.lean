import Feijoa.Extract.CoreIR.Demand
import Feijoa.Extract.Reduce.Defs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Structured Extraction Errors & Type Erasure -/

/-- Why a term cannot be translated. -/
inductive Reason where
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
  deriving DecidableEq, Repr

/-- What to compute from a term, from the leaves up. -/
structure Fold where
  /-- The variable `x` under `k` binders. -/
  var : (k x : Nat) → Nat
  /-- The kind of a node. -/
  tag : Nat → Nat
  /-- One more part of a node. -/
  add : Nat → Nat → Nat

mutual
  def _root_.Feijoa.Syntax.Ty.fold (F : Fold) (k : Nat) {d n : Nat} : Ty d n → Nat
    | .leaf a => F.tag (64 * a.ctorIdx + 1)
    | .unOp op A => F.add (F.tag (64 * op.ctorIdx + 2)) (A.fold F k)
    | .sum A B => F.add (F.add (F.tag 3) (A.fold F k)) (B.fold F k)
    | .binder op A B => F.add (F.add (F.tag (64 * op.ctorIdx + 4)) (A.fold F k)) (B.fold F (k + 1))
    | .pathP A a0 a1 => F.add (F.add (F.add (F.tag 5) (A.fold F k)) (a0.fold F k)) (a1.fold F k)
    | .el a => F.add (F.tag 6) (a.fold F k)
    | .glue _ T e B => F.add (F.add (F.add (F.tag 7) (T.fold F k)) (e.fold F k)) (B.fold F k)
    | .id A a0 a1 => F.add (F.add (F.add (F.tag 8) (A.fold F k)) (a0.fold F k)) (a1.fold F k)
    | .quot A R => F.add (F.add (F.tag 9) (A.fold F k)) (R.fold F (k + 2))
    | .pushout A B C f g => F.add (F.add (F.add (F.add (F.add (F.tag 10) (A.fold F k)) (B.fold F k)) (C.fold F k)) (f.fold F k)) (g.fold F k)

  def _root_.Feijoa.Syntax.Tm.fold (F : Fold) (k : Nat) {d n : Nat} : Tm d n → Nat
    | .var x => F.var k x
    | .const c _ => F.tag (64 * c + 2)
    | .natLit m => F.tag (64 * m + 3)
    | .leaf a => F.tag (64 * a.ctorIdx + 4)
    | .unOp op t => F.add (F.tag (64 * op.ctorIdx + 5)) (t.fold F k)
    | .binOp op a b => F.add (F.add (F.tag (64 * op.ctorIdx + 6)) (a.fold F k)) (b.fold F k)
    | .cBinder op a b => F.add (F.add (F.tag (64 * op.ctorIdx + 7)) (a.fold F k)) (b.fold F (k + 1))
    | .dim1 op t _ => F.add (F.tag (64 * op.ctorIdx + 8)) (t.fold F k)
    | .triDim1 op a b c _ => F.add (F.add (F.add (F.tag (64 * op.ctorIdx + 9)) (a.fold F k)) (b.fold F k)) (c.fold F k)
    | .coeHit A _ _ b => F.add (F.add (F.tag 10) (A.fold F k)) (b.fold F k)
    | .emptyRec C t => F.add (F.add (F.tag 11) (C.fold F (k + 1))) (t.fold F k)
    | .boolRec C t u0 u1 => F.add (F.add (F.add (F.add (F.tag 12) (C.fold F (k + 1))) (t.fold F k)) (u0.fold F k)) (u1.fold F k)
    | .natRec C z s t => F.add (F.add (F.add (F.add (F.tag 13) (C.fold F (k + 1))) (z.fold F k)) (s.fold F (k + 2))) (t.fold F k)
    | .sumRec C u v t => F.add (F.add (F.add (F.add (F.tag 14) (C.fold F (k + 1))) (u.fold F (k + 1))) (v.fold F (k + 1))) (t.fold F k)
    | .lam A t => F.add (F.add (F.tag 15) (A.fold F k)) (t.fold F (k + 1))
    | .plam t => F.add (F.tag 16) (t.fold F k)
    | .split _ t _ u => F.add (F.add (F.tag 17) (t.fold F k)) (u.fold F k)
    | .com A _ _ _ t b => F.add (F.add (F.add (F.tag 18) (A.fold F k)) (t.fold F k)) (b.fold F k)
    | .fhcom A _ _ _ t b => F.add (F.add (F.add (F.tag 19) (A.fold F k)) (t.fold F k)) (b.fold F k)
    | .ann t A => F.add (F.add (F.tag 20) (t.fold F k)) (A.fold F k)
    | .cPathP a a0 a1 => F.add (F.add (F.add (F.tag 21) (a.fold F k)) (a0.fold F k)) (a1.fold F k)
    | .cGlue _ t e b => F.add (F.add (F.add (F.tag 22) (t.fold F k)) (e.fold F k)) (b.fold F k)
    | .glueTm _ T e B t a => F.add (F.add (F.add (F.add (F.add (F.tag 23) (T.fold F k)) (e.fold F k)) (B.fold F k)) (t.fold F k)) (a.fold F k)
    | .unglue _ e B g => F.add (F.add (F.add (F.tag 24) (e.fold F k)) (B.fold F k)) (g.fold F k)
    | .listRec C z c xs => F.add (F.add (F.add (F.add (F.tag 25) (C.fold F (k + 1))) (z.fold F k)) (c.fold F (k + 3))) (xs.fold F k)
    | .loop _ => F.tag 26
    | .s1Rec C b l x => F.add (F.add (F.add (F.add (F.tag 27) (C.fold F (k + 1))) (b.fold F k)) (l.fold F k)) (x.fold F k)
    | .squash x y _ => F.add (F.add (F.tag 28) (x.fold F k)) (y.fold F k)
    | .truncRec C f sq x => F.add (F.add (F.add (F.add (F.tag 29) (C.fold F (k + 1))) (f.fold F (k + 1))) (sq.fold F k)) (x.fold F k)
    | .idIn _ p => F.add (F.tag 30) (p.fold F k)
    | .idRec A a0 C dTerm e => F.add (F.add (F.add (F.add (F.add (F.tag 31) (A.fold F k)) (a0.fold F k)) (C.fold F (k + 2))) (dTerm.fold F k)) (e.fold F k)
    | .cId a a0 a1 => F.add (F.add (F.add (F.tag 32) (a.fold F k)) (a0.fold F k)) (a1.fold F k)
    | .quotTrunc x y p q _ _ => F.add (F.add (F.add (F.add (F.tag 33) (x.fold F k)) (y.fold F k)) (p.fold F k)) (q.fold F k)
    | .quotRec C f eq tr x => F.add (F.add (F.add (F.add (F.add (F.tag 34) (C.fold F (k + 1))) (f.fold F (k + 1))) (eq.fold F k)) (tr.fold F k)) (x.fold F k)
    | .cQuot a r => F.add (F.add (F.tag 35) (a.fold F k)) (r.fold F (k + 2))
    | .pushoutRec M fl fr fg x => F.add (F.add (F.add (F.add (F.add (F.tag 36) (M.fold F (k + 1))) (fl.fold F (k + 1))) (fr.fold F (k + 1))) (fg.fold F (k + 1))) (x.fold F k)
    | .cPushout a b c f g => F.add (F.add (F.add (F.add (F.add (F.tag 37) (a.fold F k)) (b.fold F k)) (c.fold F k)) (f.fold F k)) (g.fold F k)
end

/-- The free variables, as the binary digits of a number. -/
def freeVars : Fold := { var := fun k x => if x < k then 0 else 1 <<< (x - k), tag := fun _ => 0, add := (· ||| ·) }

/-- A hash. It leaves out levels, dimensions and which free variable is used. -/
def hash : Fold :=
  { var := fun k x => if x < k then 2 * x else 1
    tag := fun c => c % 2147483647
    add := fun a b => (a * 1000003 + b + 1) % 2147483647 }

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

/-- Erasure shape indexing the extraction logical relation `ExtRelSh`.
    Each constructor determines an exact `Option IRTy` (`sh.toIR`) and is invariant
    under arbitrary `F3` type conversions (`TyEq`) without relying on syntactic head
    preservation (`sameTyHead`) or type-measure invariance (`tyMeasure`). -/
inductive EShape where
  | erased
  | unit
  | bool
  | nat
  /-- A proof whose type is a recursion on types, like `leq n m`. A program holds the unit value for it. -/
  | proof
  /-- An element of a type `Fin i`, as a number below `i`. -/
  | fin
  | sum (s1 s2 : EShape)
  | list (s : EShape)
  | sigL (s1 : EShape)
  | sigR (s2 : EShape)
  | sigB (s1 s2 : EShape)
  | piDrop (s2 : EShape)
  | piKeep (s1 s2 : EShape)
  deriving DecidableEq, Repr

/-- An expected type, with the shape at which the caller wants the result (`LowerRes.sh`). -/
structure Expected (n : Nat) where
  ty : Ty 0 n
  sh : EShape
  deriving DecidableEq

def Expected.renumber (ρ : Nat → Nat) (k : Nat) {m n : Nat} (E : Expected n) : Expected (m + 1) := ⟨E.ty.renumber ρ k, E.sh⟩

/-- What the translation of a term depends on, with variables numbered from the last one that it uses. A term gives the
    same problem in two contexts that differ only in variables that it does not use. -/
structure Problem where
  /-- How many variables the term uses. -/
  n : Nat
  /-- Their types, from the last one. -/
  Γ : List (Ty 0 (n + 1))
  t : Tm 0 (n + 1)
  expected : Option (Expected (n + 1))
  deriving DecidableEq

/-- The variables from `x` on that the binary digits of `used` name, and those in their types, in order. -/
def usedFrom {n : Nat} (Γ : Ctx 0 n) : (k x : Nat) → (used : Nat) → List (Fin n)
  | 0, _, _ => []
  | k + 1, x, used =>
      if used = 0 then []
      else if h : x < n then
        if used % 2 = 1 then
          ⟨x, h⟩ :: usedFrom Γ k (x + 1) ((used ||| ((Γ.lookupFast ⟨x, h⟩).fold freeVars 0 >>> x)) / 2)
        else usedFrom Γ k (x + 1) (used / 2)
      else []

/-- The variables that the translation of the term depends on. -/
def usedVars {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (expected : Option (Expected n)) : List (Fin n) :=
  usedFrom Γ n 0 (t.fold freeVars 0 ||| (expected.map (·.ty.fold freeVars 0)).getD 0)

/-- The place of `x` in the list, or its length. -/
def placeIn {n : Nat} (x : Nat) : List (Fin n) → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else placeIn x ys + 1

/-- The `Problem` that the term gives in the context `Γ`. -/
def problem {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (expected : Option (Expected n)) : Problem :=
  let vars := usedVars Γ t expected
  let ρ := fun x => placeIn x vars
  { n := vars.length, Γ := vars.map fun x => (Γ.lookupFast x).renumber ρ 0, t := t.renumber ρ 0,
    expected := expected.map (·.renumber ρ 0) }

/-- A hash of the term and the expected type. Equal `Problem`s have equal keys. The types of the variables are left out,
    because reading them took a third of the time where many variables are in scope (#697). `Failed.why?_inTerm` proves
    that this and `shapeDigit` hide no term. -/
def problemKey {n : Nat} (t : Tm 0 n) (expected : Option (Expected n)) : Nat :=
  hash.add (t.fold hash 0) ((expected.map fun E => E.ty.fold hash 0 + 1).getD 0)

/-- A number for the head of a call and the kinds of its arguments. It reads at most `k` nodes, on one path of the term,
    and is the same for equal `Problem`s. -/
def _root_.Feijoa.Syntax.Tm.shape {d n : Nat} : (k : Nat) → Tm d n → Nat
  | k + 1, .app f u => (f.shape k * 1000003 + u.ctorIdx + 1) % 2147483647
  | k + 1, .unOp op t => (t.shape k * 1000003 + op.ctorIdx + 64) % 2147483647
  | k + 1, .ann t _ => (t.shape k * 1000003 + 128) % 2147483647
  | _, .const c _ => 64 * c + 63
  | _, t => t.ctorIdx

/-- The binary digit for a term in `Failed.shapes`. -/
def shapeDigit {n : Nat} (t : Tm 0 n) (expected : Option (Expected n)) : Nat :=
  (2 * t.shape 64 + (if expected.isSome then 1 else 0)) % 1021

/-- A term that could not be translated, and where. It is found by its `problemKey`. The `Problem` itself is computed only
    when the keys agree, because it has a copy of each part that the term shares. -/
structure FailedTerm where
  n : Nat
  Γ : Ctx 0 n
  t : Tm 0 n
  expected : Option (Expected n)
  why : Reason
  key : Nat
  deriving DecidableEq

/-- Failed terms, in a tree that is searched by the binary digits of `key`, the last one first. -/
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
  consts : List (DeclId × List Lvl × Reason) := []
  terms : FailedTerms := .none
  /-- A binary digit for the shape of each of the terms. Most terms that are looked up have another shape, and need no
      hash. -/
  shapes : Nat := 0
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

def ExtractErr.reason : ExtractErr → Reason
  | .after _ e => e.reason
  | .unknownEntry c => .unknownEntry c
  | .dependsOnAxiom chain c => .dependsOnAxiom chain c
  | .dependsOnOpaque chain c => .dependsOnOpaque chain c
  | .liveCubicalOp chain => .liveCubicalOp chain
  | .unsupportedEmptyType => .unsupportedEmptyType
  | .erasedExportType => .erasedExportType
  | .nonDataExportType => .nonDataExportType
  | .fuelExhausted chain => .fuelExhausted chain
  | .cannotInfer => .cannotInfer
  | .expectedPi => .expectedPi
  | .expectedSigma => .expectedSigma
  | .expectedSum => .expectedSum
  | .expectedList => .expectedList
  | .irTypeMismatch => .irTypeMismatch

def Reason.toErr : Reason → ExtractErr
  | .unknownEntry c => .unknownEntry c
  | .dependsOnAxiom chain c => .dependsOnAxiom chain c
  | .dependsOnOpaque chain c => .dependsOnOpaque chain c
  | .liveCubicalOp chain => .liveCubicalOp chain
  | .unsupportedEmptyType => .unsupportedEmptyType
  | .erasedExportType => .erasedExportType
  | .nonDataExportType => .nonDataExportType
  | .fuelExhausted chain => .fuelExhausted chain
  | .cannotInfer => .cannotInfer
  | .expectedPi => .expectedPi
  | .expectedSigma => .expectedSigma
  | .expectedSum => .expectedSum
  | .expectedList => .expectedList
  | .irTypeMismatch => .irTypeMismatch

/-- The error alone. -/
def ExtractErr.core (e : ExtractErr) : ExtractErr := e.reason.toErr

/-- All that could not be translated before this error, which came up at the trail `tr`. -/
def ExtractErr.failed (tr : Trail) : ExtractErr → Failed
  | .after l _ => l
  | _ => tr.failed

/-- Whether evaluating a part of the term can help. -/
def ExtractErr.isStuck (e : ExtractErr) : Bool :=
  match e.reason with
  | .liveCubicalOp _ | .cannotInfer | .irTypeMismatch | .expectedPi => true
  | _ => false

/-- Whether the extractor met something that has no run-time form. -/
def ExtractErr.isLive (e : ExtractErr) : Bool :=
  match e.reason with
  | .liveCubicalOp _ => true
  | _ => false

/-- Whether the term may be translated for a known type, or with its value put in place of a variable. -/
def ExtractErr.isLiveOrUntyped (e : ExtractErr) : Bool :=
  match e.reason with
  | .liveCubicalOp _ | .cannotInfer => true
  | _ => false

/-- Remember that the body of the function `c` cannot be translated. -/
def ExtractErr.inBody (tr : Trail) (c : DeclId) (ls : List Lvl) (e : ExtractErr) : ExtractErr :=
  if e.isStuck then
    let failed := e.failed tr
    .after { failed with consts := (c, ls, e.reason) :: failed.consts } e.core
  else e

/-- Remember that the term cannot be translated. -/
def ExtractErr.inTerm (tr : Trail) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (expected : Option (Expected n))
    (e : ExtractErr) : ExtractErr :=
  let failed := e.failed tr
  let key := problemKey t expected
  .after { failed with
    terms := failed.terms.add ⟨n, Γ, t, expected, e.reason, key⟩ key
    shapes := failed.shapes ||| 1 <<< shapeDigit t expected } e.core

/-- Why this term failed before. -/
def Failed.why? (failed : Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (expected : Option (Expected n)) :
    Option Reason :=
  if !failed.shapes.testBit (shapeDigit t expected) then none
  else
    let key := problemKey t expected
    (failed.terms.find? (fun f => f.key == key && decide (problem f.Γ f.t f.expected = problem Γ t expected)) key).map
      (·.why)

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

/-- Whether programs hold the unit value for every value of the shape. -/
def EShape.isUnit : EShape → Bool
  | .unit | .proof => true
  | .sigL s | .sigR s => s.isUnit
  | _ => false

/-- Whether programs hold the values of a type in the same form for both shapes. The shapes can differ in which proofs of
    a unit value they name, and in a part of a sum or a list also in whether such a proof is left out, because programs
    hold the unit value there in both cases. `inPart` says whether the two shapes stand for such a part. -/
def EShape.agrees (inPart : Bool) : EShape → EShape → Bool
  | .erased, s | s, .erased => (s matches .erased) || (inPart && s.isUnit)
  | .bool, .bool | .nat, .nat | .fin, .fin => true
  | .sum s1 s2, .sum s1' s2' => agrees true s1 s1' && agrees true s2 s2'
  | .list s, .list s' => agrees true s s'
  | .sigL s, .sigL s' | .sigR s, .sigR s' | .piDrop s, .piDrop s' => agrees false s s'
  | .sigB s1 s2, .sigB s1' s2' | .piKeep s1 s2, .piKeep s1' s2' => agrees false s1 s1' && agrees false s2 s2'
  | s, s' => s.isUnit && s'.isUnit

/-- Erase an `EShape` to its optional `CoreIR` target type. -/
def EShape.toIR : EShape → Option IRTy
  | .erased => none
  | .unit | .proof => some .unit
  | .bool => some .bool
  | .nat | .fin => some .nat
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
  | .erased | .sigL _ | .sigR _ | .piDrop _ | .proof | .fin => true
  | .unit | .bool | .nat => false
  | .sum s1 s2 | .sigB s1 s2 | .piKeep s1 s2 => s1.hasErased || s2.hasErased
  | .list s => s.hasErased

/-- Whether a type `Fin i` is a part of the shape. -/
def EShape.hasFin : EShape → Bool
  | .fin => true
  | .erased | .unit | .bool | .nat | .proof => false
  | .sum s1 s2 | .sigB s1 s2 | .piKeep s1 s2 => s1.hasFin || s2.hasFin
  | .list s | .sigL s | .sigR s | .piDrop s => s.hasFin

/-- True if evaluating a value of erasure shape `s` requires the caller to supply any
    erased proof witness (either as an erased `Pi` argument `.piDrop` anywhere in
    positive position, or as an erased component inside a `Pi` domain).
    Erased proof fields in positive (`Sigma`/`Sum`/`List`) return positions are
    guaranteed postconditions rather than caller preconditions. The type of an entry never has the shape `proof` or `fin`,
    so they count as such a witness: a theorem about shapes without one does not have to speak of them. -/
def EShape.hasErasedInput : EShape → Bool
  | .piDrop _ | .proof | .fin => true
  | .piKeep s1 s2 => s1.hasErased || s2.hasErasedInput
  | .sigL s1 => s1.hasErasedInput
  | .sigR s2 => s2.hasErasedInput
  | .sigB s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .sum s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .list s => s.hasErasedInput
  | .erased | .unit | .bool | .nat => false

/-- Whether the shape has the part `proof`, which only occurs inside a program, never in the type of an entry. -/
def EShape.hasProof : EShape → Bool
  | .proof => true
  | .erased | .unit | .bool | .nat | .fin => false
  | .list s | .sigL s | .sigR s | .piDrop s => s.hasProof
  | .sum s1 s2 | .sigB s1 s2 | .piKeep s1 s2 => s1.hasProof || s2.hasProof

/-- Syntactic erasure shape of a core type (`erased` on `Empty`, `PathP`, and `F3` type heads). -/
def eraseShape {d n : Nat} : Ty d n → EShape
  | .el c => if (finIndex? (.el c)).isSome then .fin else if isRecHeaded c && isKeptCode c then .proof else .erased
  | .empty | .pathP _ _ _ | .u _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => .erased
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
  | .el c => by unfold eraseShape; (repeat' split) <;> simp [EShape.toIR]
  | .empty | .pathP _ _ _ | .u _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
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
  if !isShaped A then .error (.liveCubicalOp [])
  else .ok (eraseShape A)

/-- Checked type erasure rejecting unreduced `F3` type heads outside erased `PathP`, and `Fin i` for an unknown `i`
    unless `fin` is set. -/
def eraseCoreTy (fin : Bool) {d n : Nat} (A : Ty d n) : Except ExtractErr (Option IRTy) := do
  let sh ← eraseCoreShape A
  if !fin && sh.hasFin then .error (.liveCubicalOp []) else .ok sh.toIR

/-- The erased type of a term that is lowered. A function on types is refused, unless its types stay `unknown`: the caller
    then unfolds it, so that the types are known. What a program keeps of an element of an unknown type may not fit the
    known one, and to lower the function for both would double the work at each level of a chain of such functions. -/
def eraseTermTy (unknown fin : Bool) {d n : Nat} (A : Ty d n) : Except ExtractErr (Option IRTy) :=
  if !unknown && holdsType A then .error (.liveCubicalOp []) else eraseCoreTy fin A

theorem isF2Skeleton_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (A : Ty d n), (A.dsubst σ).isF2Skeleton = A.isF2Skeleton
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .el _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B | .pi A B | .sigma A B => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A, isF2Skeleton_dsubst σ B]
  | .list A => by
      simp [Ty.dsubst, Ty.isF2Skeleton, isF2Skeleton_dsubst σ A]

theorem eraseShape_tren {d m n : Nat} (ρ : TRen m n) :
    ∀ (A : Ty d n), eraseShape (A.tren ρ) = eraseShape A
  | .el c => by
      show (if (finIndex? ((Ty.el c).tren ρ)).isSome then _ else if (isRecHeaded (c.tren ρ) && isKeptCode (c.tren ρ)) = true then _ else _) = _
      rw [finIndex?_tren, Option.isSome_map, isRecHeaded_tren, isKeptCode_tren]; rfl
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .u _ | .glue _ _ _ _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => rfl
  | .sum A B => by simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren ρ B]
  | .sigma A B | .pi A B => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A, eraseShape_tren (TRen.lift ρ) B]
  | .list A => by
      simp [Ty.tren, eraseShape, eraseShape_tren ρ A]

/-- The shape of a first-order type doesn't depend on the terms put for its variables. This fails for `El x`. -/
theorem eraseShape_tsubst_f2 {d m n : Nat} : ∀ {A : Ty d n}, A.isF2Skeleton = true →
    ∀ {γ : TSub d m n}, eraseShape (A.tsubst γ) = eraseShape A
  | .empty, _, _ | .unit, _, _ | .bool, _, _ | .nat, _, _ => rfl
  | .pathP _ _ _, _, _ | .id _ _ _, _, _ => rfl
  | .sum A B, h, γ | .sigma A B, h, γ | .pi A B, h, γ => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      simp only [Ty.tsubst, eraseShape, eraseShape_tsubst_f2 h.1, eraseShape_tsubst_f2 h.2]
  | .list A, h, γ => by
      simp only [Ty.isF2Skeleton] at h
      simp only [Ty.tsubst, eraseShape, eraseShape_tsubst_f2 h]

theorem eraseShape_hasProof_f2 {d n : Nat} : ∀ {A : Ty d n}, A.isF2Skeleton = true → (eraseShape A).hasProof = false
  | .empty, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .pathP _ _ _, _ | .id _ _ _, _ => rfl
  | .sum A B, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      simp only [eraseShape, EShape.hasProof, eraseShape_hasProof_f2 h.1, eraseShape_hasProof_f2 h.2, Bool.or_false]
  | .sigma A B, h | .pi A B, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      have hA := eraseShape_hasProof_f2 h.1
      have hB := eraseShape_hasProof_f2 h.2
      simp only [eraseShape]
      repeat' split
      all_goals simp only [EShape.hasProof, hA, hB, Bool.or_false]
  | .list A, h => by
      simp only [Ty.isF2Skeleton] at h
      simp only [eraseShape, EShape.hasProof, eraseShape_hasProof_f2 h]

/-- The type of an entry is first-order, so no part of it is held as an element of `Fin i`. -/
theorem eraseShape_hasFin_f2 {d n : Nat} : ∀ {A : Ty d n}, A.isF2Skeleton = true → (eraseShape A).hasFin = false
  | .empty, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .pathP _ _ _, _ | .id _ _ _, _ => rfl
  | .sum A B, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      simp only [eraseShape, EShape.hasFin, eraseShape_hasFin_f2 h.1, eraseShape_hasFin_f2 h.2, Bool.or_false]
  | .sigma A B, h | .pi A B, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      have hA := eraseShape_hasFin_f2 h.1
      have hB := eraseShape_hasFin_f2 h.2
      simp only [eraseShape]
      repeat' split
      all_goals simp only [EShape.hasFin, hA, hB, Bool.or_false]
  | .list A, h => by
      simp only [Ty.isF2Skeleton] at h
      simp only [eraseShape, EShape.hasFin, eraseShape_hasFin_f2 h]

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
    (h : eraseCoreShape A = .ok sh) : sh = eraseShape A ∧ isShaped A = true := by
  unfold eraseCoreShape at h
  cases hf : isShaped A with
  | false => rw [hf] at h; simp at h
  | true => rw [hf] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; exact ⟨h.symm, rfl⟩

theorem eraseCoreTy_ok_eq {d n : Nat} {A : Ty d n} {e : Option IRTy}
    {fin : Bool} (h : eraseCoreTy fin A = .ok e) : e = eraseTyOpt A := by
  unfold eraseCoreTy at h
  cases hsh : eraseCoreShape A with
  | error _ => rw [hsh] at h; cases h
  | ok sh =>
      rw [hsh] at h
      dsimp only [bind, Except.bind] at h
      split at h
      · cases h
      · rw [← Except.ok.inj h, (eraseCoreShape_ok_eq hsh).1]; rfl

theorem eraseTermTy_ok_eq {b fin : Bool} {d n : Nat} {A : Ty d n} {e : Option IRTy}
    (h : eraseTermTy b fin A = .ok e) : e = eraseTyOpt A := by
  unfold eraseTermTy at h
  split at h
  · cases h
  · exact eraseCoreTy_ok_eq h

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
