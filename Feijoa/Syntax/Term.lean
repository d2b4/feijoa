module

public import Feijoa.Syntax.Dim
public import Feijoa.Syntax.Cof
public import Feijoa.Syntax.Lvl

@[expose] public section

/-!
# Fragment `F1`–`F5c` Core Abstract Syntax (`Feijoa.Syntax.Term`)

Well-scoped dual-indexed types `Ty d n` and terms `Tm d n` (`d` dimension
variables, `n` local term variables, `Nat`-indexed global declarations, and
declaration-scoped universe levels `Lvl`) matching `docs/design/rule-sheet.md`
§§1–7, together with global signatures `Sig` and local telescopes `Ctx`.
-/

namespace Feijoa.Syntax

/-- Resolved global declaration index into a global signature `Sig`. -/
abbrev DeclId := Nat

/-- Non-recursive leaf type heads (`Empty`, `Unit`, `Bool`, `Nat`, `S1`, `U l`).
    Factored out of `Ty` so Lean 4.36's structural-recursion equation generator (`mkEqns`)
    stays well below its 200,000-heartbeat budget; exposed via `@[match_pattern] abbrev`
    aliases on `Ty`. -/
inductive TyLeaf where
  | empty
  | unit
  | bool
  | nat
  | s1
  | u (l : Lvl)
  deriving DecidableEq, Repr

/-- Unary pass-through type constructors (`List`, `Susp`, `Trunc`). -/
inductive TyUnOp where
  | list
  | susp
  | trunc
  deriving DecidableEq, Repr

/-- Dependent binder kind shared by `Ty.pi`/`Ty.sigma` and `Tm.cPi`/`Tm.cSigma`. -/
inductive BinderKind where
  | pi
  | sigma
  deriving DecidableEq, Repr

/-- Non-recursive leaf term heads (nullary constructors, numerals, and universe codes
    with no `Ty`/`Tm` subterms). -/
inductive TmLeaf where
  | tt
  | true
  | false
  | zero
  | abort
  | nil
  | base
  | north
  | south
  | natLit (k : Nat)
  | cEmpty (l : Lvl)
  | cUnit (l : Lvl)
  | cBool (l : Lvl)
  | cNat (l : Lvl)
  | cS1 (l : Lvl)
  | cU (l j : Lvl)
  deriving DecidableEq, Repr

/-- Unary pass-through term constructors `(t : Tm d n) → Tm d n`. -/
inductive TmUnOp where
  | succ
  | inl
  | inr
  | fst
  | snd
  | lift
  | cList
  | cSusp
  | inTrunc
  | cTrunc
  | quotIn
  | inlP
  | inrP
  deriving DecidableEq, Repr

/-- Binary pass-through term constructors `(a b : Tm d n) → Tm d n`. -/
inductive TmBinOp where
  | app
  | pair
  | cSum
  | cons
  deriving DecidableEq, Repr

/-- Dimension-indexed unary term constructors `(t : Tm d n) (r : Dim d) → Tm d n`. -/
inductive TmDim1Op where
  | papp
  | merid
  deriving DecidableEq, Repr

/-- Dimension-indexed ternary term constructors `(a b c : Tm d n) (r : Dim d) → Tm d n`. -/
inductive TmTriDim1Op where
  | quotEq
  | glueP
  deriving DecidableEq, Repr

mutual
  /-- Well-scoped `F1`–`F6` types with `d` dimension variables and `n` local term variables. -/
  inductive Ty : Nat → Nat → Type where
    | leaf (k : TyLeaf) : Ty d n
    | unOp (op : TyUnOp) (A : Ty d n) : Ty d n
    | sum (A B : Ty d n) : Ty d n
    | binder (op : BinderKind) (A : Ty d n) (B : Ty d (n + 1)) : Ty d n
    | pathP (A : Ty (d + 1) n) (a0 a1 : Tm d n) : Ty d n
    | el (a : Tm d n) : Ty d n
    | glue (φ : Cof d) (T : Ty d n) (e : Tm d n) (B : Ty d n) : Ty d n
    | id (A : Ty d n) (a0 a1 : Tm d n) : Ty d n
    | quot (A : Ty d n) (R : Ty d (n + 2)) : Ty d n
    | pushout (A B C : Ty d n) (f g : Tm d n) : Ty d n
    deriving DecidableEq

  /-- Well-scoped `F1`–`F6` terms with `d` dimension variables and `n` local term variables. -/
  inductive Tm : Nat → Nat → Type where
    | var (x : Fin n) : Tm d n
    | const (c : DeclId) (ls : List Lvl := []) : Tm d n
    | leaf (k : TmLeaf) : Tm d n
    | unOp (op : TmUnOp) (t : Tm d n) : Tm d n
    | binOp (op : TmBinOp) (a b : Tm d n) : Tm d n
    | cBinder (op : BinderKind) (a : Tm d n) (b : Tm d (n + 1)) : Tm d n
    | dim1 (op : TmDim1Op) (t : Tm d n) (r : Dim d) : Tm d n
    | triDim1 (op : TmTriDim1Op) (a b c : Tm d n) (r : Dim d) : Tm d n
    | coeHit (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n
    | emptyRec (C : Ty d (n + 1)) (t : Tm d n) : Tm d n
    | boolRec (C : Ty d (n + 1)) (t u0 u1 : Tm d n) : Tm d n
    | natRec (C : Ty d (n + 1)) (z : Tm d n) (s : Tm d (n + 2)) (t : Tm d n) : Tm d n
    | sumRec (C : Ty d (n + 1)) (u v : Tm d (n + 1)) (t : Tm d n) : Tm d n
    | lam (A : Ty d n) (t : Tm d (n + 1)) : Tm d n
    | plam (t : Tm (d + 1) n) : Tm d n
    | split (φ : Cof d) (t : Tm d n) (ψ : Cof d) (u : Tm d n) : Tm d n
    | com (A : Ty (d + 1) n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n
    | fhcom (A : Ty d n) (r r' : Dim d) (φ : Cof d) (t : Tm (d + 1) n) (b : Tm d n) : Tm d n
    | ann (t : Tm d n) (A : Ty d n) : Tm d n
    | cPathP (a : Tm (d + 1) n) (a0 a1 : Tm d n) : Tm d n
    | cGlue (φ : Cof d) (t e b : Tm d n) : Tm d n
    | glueTm (φ : Cof d) (T : Ty d n) (e : Tm d n) (B : Ty d n) (t a : Tm d n) : Tm d n
    | unglue (φ : Cof d) (e : Tm d n) (B : Ty d n) (g : Tm d n) : Tm d n
    | listRec (C : Ty d (n + 1)) (z : Tm d n) (c : Tm d (n + 3)) (xs : Tm d n) : Tm d n
    | loop (r : Dim d) : Tm d n
    | s1Rec (C : Ty d (n + 1)) (b : Tm d n) (l : Tm (d + 1) n) (x : Tm d n) : Tm d n
    | suspRec (C : Ty d (n + 1)) (nTerm sTerm : Tm d n) (m : Tm (d + 1) (n + 1)) (x : Tm d n) : Tm d n
    | squash (x y : Tm d n) (r : Dim d) : Tm d n
    | truncRec (C : Ty d (n + 1)) (f : Tm d (n + 1)) (sq : Tm d n) (x : Tm d n) : Tm d n
    | idIn (φ : Cof d) (p : Tm d n) : Tm d n
    | idRec (A : Ty d n) (a0 : Tm d n) (C : Ty d (n + 2)) (dTerm e : Tm d n) : Tm d n
    | cId (a a0 a1 : Tm d n) : Tm d n
    | quotTrunc (x y p q : Tm d n) (r s : Dim d) : Tm d n
    | quotRec (C : Ty d (n + 1)) (f : Tm d (n + 1)) (eq tr x : Tm d n) : Tm d n
    | cQuot (a : Tm d n) (r : Tm d (n + 2)) : Tm d n
    | pushoutRec (M : Ty d (n + 1)) (fl fr : Tm d (n + 1)) (fg : Tm (d + 1) (n + 1)) (x : Tm d n) : Tm d n
    | cPushout (a b c f g : Tm d n) : Tm d n
    deriving DecidableEq
end

/-! ## Backwards-Compatible `@[match_pattern]` Constructor Aliases -/

@[match_pattern] abbrev Ty.empty {d n : Nat} : Ty d n := .leaf .empty
@[match_pattern] abbrev Ty.unit {d n : Nat} : Ty d n := .leaf .unit
@[match_pattern] abbrev Ty.bool {d n : Nat} : Ty d n := .leaf .bool
@[match_pattern] abbrev Ty.nat {d n : Nat} : Ty d n := .leaf .nat
@[match_pattern] abbrev Ty.s1 {d n : Nat} : Ty d n := .leaf .s1
@[match_pattern] abbrev Ty.u {d n : Nat} (l : Lvl) : Ty d n := .leaf (.u l)
@[match_pattern] abbrev Ty.list {d n : Nat} (A : Ty d n) : Ty d n := .unOp .list A
@[match_pattern] abbrev Ty.susp {d n : Nat} (A : Ty d n) : Ty d n := .unOp .susp A
@[match_pattern] abbrev Ty.trunc {d n : Nat} (A : Ty d n) : Ty d n := .unOp .trunc A
@[match_pattern] abbrev Ty.pi {d n : Nat} (A : Ty d n) (B : Ty d (n + 1)) : Ty d n := .binder .pi A B
@[match_pattern] abbrev Ty.sigma {d n : Nat} (A : Ty d n) (B : Ty d (n + 1)) : Ty d n := .binder .sigma A B

@[match_pattern] abbrev Tm.tt {d n : Nat} : Tm d n := .leaf .tt
@[match_pattern] abbrev Tm.true {d n : Nat} : Tm d n := .leaf .true
@[match_pattern] abbrev Tm.false {d n : Nat} : Tm d n := .leaf .false
@[match_pattern] abbrev Tm.zero {d n : Nat} : Tm d n := .leaf .zero
@[match_pattern] abbrev Tm.abort {d n : Nat} : Tm d n := .leaf .abort
@[match_pattern] abbrev Tm.nil {d n : Nat} : Tm d n := .leaf .nil
@[match_pattern] abbrev Tm.base {d n : Nat} : Tm d n := .leaf .base
@[match_pattern] abbrev Tm.north {d n : Nat} : Tm d n := .leaf .north
@[match_pattern] abbrev Tm.south {d n : Nat} : Tm d n := .leaf .south
/-- Decimal numeral `k` (`M10.0n`, `docs/design/numerals.md`): one node whatever its value,
    equal to `succ^k zero` by the rules `natLit_zero` and `natLit_succ`. -/
@[match_pattern] abbrev Tm.natLit {d n : Nat} (k : Nat) : Tm d n := .leaf (.natLit k)
@[match_pattern] abbrev Tm.cEmpty {d n : Nat} (l : Lvl) : Tm d n := .leaf (.cEmpty l)
@[match_pattern] abbrev Tm.cUnit {d n : Nat} (l : Lvl) : Tm d n := .leaf (.cUnit l)
@[match_pattern] abbrev Tm.cBool {d n : Nat} (l : Lvl) : Tm d n := .leaf (.cBool l)
@[match_pattern] abbrev Tm.cNat {d n : Nat} (l : Lvl) : Tm d n := .leaf (.cNat l)
@[match_pattern] abbrev Tm.cS1 {d n : Nat} (l : Lvl) : Tm d n := .leaf (.cS1 l)
@[match_pattern] abbrev Tm.cU {d n : Nat} (l j : Lvl) : Tm d n := .leaf (.cU l j)

@[match_pattern] abbrev Tm.succ {d n : Nat} (t : Tm d n) : Tm d n := .unOp .succ t
@[match_pattern] abbrev Tm.inl {d n : Nat} (t : Tm d n) : Tm d n := .unOp .inl t
@[match_pattern] abbrev Tm.inr {d n : Nat} (t : Tm d n) : Tm d n := .unOp .inr t
@[match_pattern] abbrev Tm.fst {d n : Nat} (t : Tm d n) : Tm d n := .unOp .fst t
@[match_pattern] abbrev Tm.snd {d n : Nat} (t : Tm d n) : Tm d n := .unOp .snd t
@[match_pattern] abbrev Tm.lift {d n : Nat} (a : Tm d n) : Tm d n := .unOp .lift a
@[match_pattern] abbrev Tm.cList {d n : Nat} (a : Tm d n) : Tm d n := .unOp .cList a
@[match_pattern] abbrev Tm.cSusp {d n : Nat} (a : Tm d n) : Tm d n := .unOp .cSusp a
@[match_pattern] abbrev Tm.inTrunc {d n : Nat} (a : Tm d n) : Tm d n := .unOp .inTrunc a
@[match_pattern] abbrev Tm.cTrunc {d n : Nat} (a : Tm d n) : Tm d n := .unOp .cTrunc a
@[match_pattern] abbrev Tm.quotIn {d n : Nat} (a : Tm d n) : Tm d n := .unOp .quotIn a
@[match_pattern] abbrev Tm.inlP {d n : Nat} (a : Tm d n) : Tm d n := .unOp .inlP a
@[match_pattern] abbrev Tm.inrP {d n : Nat} (b : Tm d n) : Tm d n := .unOp .inrP b

@[match_pattern] abbrev Tm.app {d n : Nat} (f u : Tm d n) : Tm d n := .binOp .app f u
@[match_pattern] abbrev Tm.pair {d n : Nat} (t u : Tm d n) : Tm d n := .binOp .pair t u
@[match_pattern] abbrev Tm.cSum {d n : Nat} (a b : Tm d n) : Tm d n := .binOp .cSum a b
@[match_pattern] abbrev Tm.cons {d n : Nat} (h t : Tm d n) : Tm d n := .binOp .cons h t

@[match_pattern] abbrev Tm.cPi {d n : Nat} (a : Tm d n) (b : Tm d (n + 1)) : Tm d n := .cBinder .pi a b
@[match_pattern] abbrev Tm.cSigma {d n : Nat} (a : Tm d n) (b : Tm d (n + 1)) : Tm d n := .cBinder .sigma a b

@[match_pattern] abbrev Tm.papp {d n : Nat} (p : Tm d n) (r : Dim d) : Tm d n := .dim1 .papp p r
@[match_pattern] abbrev Tm.merid {d n : Nat} (a : Tm d n) (r : Dim d) : Tm d n := .dim1 .merid a r

@[match_pattern] abbrev Tm.quotEq {d n : Nat} (a0 a1 rel : Tm d n) (r : Dim d) : Tm d n := .triDim1 .quotEq a0 a1 rel r
@[match_pattern] abbrev Tm.glueP {d n : Nat} (f g c : Tm d n) (r : Dim d) : Tm d n := .triDim1 .glueP f g c r

@[match_pattern] abbrev Tm.coeSusp {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .coeHit (.susp A) r r' b
@[match_pattern] abbrev Tm.coeTrunc {d n : Nat} (A : Ty (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .coeHit (.trunc A) r r' b
@[match_pattern] abbrev Tm.coeId {d n : Nat} (A : Ty (d + 1) n) (a0 a1 : Tm (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .coeHit (.id A a0 a1) r r' b
@[match_pattern] abbrev Tm.coeQuot {d n : Nat} (A : Ty (d + 1) n) (R : Ty (d + 1) (n + 2)) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .coeHit (.quot A R) r r' b
@[match_pattern] abbrev Tm.coePushout {d n : Nat} (A B C : Ty (d + 1) n) (f g : Tm (d + 1) n) (r r' : Dim d) (b : Tm d n) : Tm d n :=
  .coeHit (.pushout A B C f g) r r' b

/-- Whether `A` is a discrete/inductive/closed-HIT base type head (`Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`)
    where constant `com (_. A)` lowers directly to `fhcom A` via `com_fhcom` (ADR-09). -/
def Ty.isDiscreteHead {d n : Nat} : Ty d n → Bool
  | .empty | .bool | .nat | .sum _ _ | .list _ | .s1 => true
  | _ => false

/-- Whether `A` admits formal homogeneous composition `fhcom A` (`Empty`, `Bool`, `Nat`, `Sum`, `List`, `S1`, `Susp`, `Trunc`, `Id`, `Quot`, `Pushout`).
    Parameterized HITs (`Susp`, `Trunc`, `Quot`, `Pushout`) and Swan's `Id` have `hasFhcom = true` and `isDiscreteHead = false`
    so `com_susp`/`com_trunc`/`com_id`/`com_quot`/`com_pushout` never collide with constant-line `com_fhcom` (`rule-sheet.md` §§5, 7, 8). -/
def Ty.hasFhcom {d n : Nat} : Ty d n → Bool
  | .empty | .bool | .nat | .sum _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _ | .pushout _ _ _ _ _ => true
  | _ => false

/-- Whether the outer type skeleton of `A` lies strictly within Fragment `F2`/`List`/`Id`
    (no `U l`, `El`, `Glue`, `S1`, `Susp`, `Trunc`, `Quot`, or `Pushout` type constructors), ensuring dimension-invariant type erasure. -/
def Ty.isF2Skeleton {d n : Nat} : Ty d n → Bool
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .id _ _ _ => true
  | .sum A B | .binder _ A B => A.isF2Skeleton && B.isF2Skeleton
  | .list A => A.isF2Skeleton
  | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .quot _ _ | .pushout _ _ _ _ _ => false

/-! ## Global Signatures (`Sig`) -/

/-- Transparency and assumption kind of a global declaration (`rule-sheet.md` §1.1). -/
inductive DeclKind where
  | defDecl (body : Tm 0 0)
  | opaqueDecl (body : Tm 0 0)
  | axiomDecl
  deriving DecidableEq

/-- A closed global declaration checked in empty `(Ψ = 0, Γ = 0)` with `levelParams` universe parameters. -/
structure Decl where
  ty : Ty 0 0
  kind : DeclKind
  levelParams : Nat := 0
  deriving DecidableEq

/-- Chronological array of global declarations.
    Appending `snoc S decl` assigns index `S.len` without shifting earlier `DeclId`s,
    giving `O(1)` `Sig.len`, `O(1)` `Sig.lookup`, and amortized `O(1)` `Sig.snoc`. -/
structure Sig where
  decls : Array Decl
  deriving DecidableEq

namespace Sig

/-- Empty global signature. -/
def nil : Sig := ⟨#[]⟩

/-- Append a declaration at index `S.len`. -/
def snoc (S : Sig) (d : Decl) : Sig := ⟨S.decls.push d⟩

/-- Number of declarations in `S`. -/
def len (S : Sig) : Nat := S.decls.size

/-- Look up declaration `c` in `S` (indices `0, …, S.len - 1`) in `O(1)` time. -/
def lookup (S : Sig) (c : DeclId) : Option Decl := S.decls[c]?

@[simp] theorem len_nil : nil.len = 0 := rfl

@[simp] theorem len_snoc (S : Sig) (d : Decl) : (S.snoc d).len = S.len + 1 :=
  Array.size_push d

@[simp] theorem lookup_nil (c : DeclId) : nil.lookup c = none := rfl

theorem lookup_lt {S : Sig} {c : DeclId} {d : Decl}
    (h : S.lookup c = some d) : c < S.len := by
  simp only [lookup, len] at h ⊢
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem lookup_snoc_eq (S : Sig) (d : Decl) :
    (S.snoc d).lookup S.len = some d := by
  simp [lookup, snoc, len]

theorem lookup_snoc_of_ne {S : Sig} {d : Decl} {c : DeclId} (hne : c ≠ S.len) :
    (S.snoc d).lookup c = S.lookup c := by
  simp only [lookup, snoc, len] at hne ⊢
  by_cases hlt : c < S.decls.size
  · rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
  · have hgt : S.decls.size < c := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
    rw [Array.getElem?_eq_none (by rw [Array.size_push]; exact hgt)]
    rw [Array.getElem?_eq_none (Nat.le_of_lt hgt)]

theorem lookup_snoc_of_some {S : Sig} {d d' : Decl} {c : DeclId}
    (h : S.lookup c = some d) : (S.snoc d').lookup c = some d := by
  have hlt := lookup_lt h
  rw [lookup_snoc_of_ne (Nat.ne_of_lt hlt), h]

theorem lookup_none_of_ge {S : Sig} {c : DeclId}
    (hle : S.len ≤ c) : S.lookup c = none :=
  Array.getElem?_eq_none hle

/-- Append a list of declarations chronologically onto `acc`. -/
def appendList (acc : Sig) : List Decl → Sig
  | [] => acc
  | d :: ds => appendList (acc.snoc d) ds

theorem appendList_eq (acc : Sig) (ds : List Decl) :
    acc.appendList ds = ⟨⟨acc.decls.toList ++ ds⟩⟩ := by
  induction ds generalizing acc with
  | nil =>
      cases acc with | mk arr =>
        cases arr with | mk l => simp [appendList]
  | cons d ds ih =>
      simp only [appendList, snoc, ih]
      cases acc with | mk arr =>
        cases arr with | mk l =>
          simp [Array.push, List.append_assoc]

theorem nil_appendList_toList (S : Sig) : nil.appendList S.decls.toList = S := by
  rw [appendList_eq]
  cases S with | mk arr =>
    cases arr with | mk l => rfl

theorem appendList_append (acc : Sig) (ds₁ ds₂ : List Decl) :
    acc.appendList (ds₁ ++ ds₂) = (acc.appendList ds₁).appendList ds₂ := by
  induction ds₁ generalizing acc with
  | nil => rfl
  | cons d ds ih => exact ih (acc.snoc d)

end Sig

/-! ## Local Term Contexts (`Ctx`) -/

/-- Well-scoped local dependent telescope `Γ` of `n` variables in dimension scope `d`.
    `x = 0` is the innermost (most recently bound) variable. -/
inductive Ctx (d : Nat) : Nat → Type where
  | nil : Ctx d 0
  | snoc {n : Nat} (Γ : Ctx d n) (A : Ty d n) : Ctx d (n + 1)
  deriving DecidableEq

end Feijoa.Syntax
