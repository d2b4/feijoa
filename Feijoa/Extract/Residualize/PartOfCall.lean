import Feijoa.Extract.Residualize.BaseDefs

/-!
# Lowering a part of a call

What the extractor lowers for `fst p` and `snd p` when `p` evaluates to a pair (#593). Taking the
part out of the evaluated pair copies the arguments of the call. Lowering the whole call computes the
other part too, and a chain of functions that each use both parts of the one before then takes time
exponential in its length. `callHead` unfolds the call only as far as the first argument that is worth
sharing, and `lowerTmWith` binds that argument and goes on with the part of the rest.
-/

namespace Feijoa.Extract

open Feijoa.Syntax

/-! ## Reading the type of a call -/

/-- The type of a constant applied to arguments, from its declaration. -/
def spineTy (S : Sig) {n : Nat} : Tm 0 n → Option (Ty 0 n)
  | .const c ls => (S.lookup c).map fun decl => (decl.ty.lsubst ls).closedShiftFast
  | .app f u =>
      match spineTy S f with
      | some (.pi _ B) => some (B.tsubst1Fast u)
      | _ => none
  | _ => none

/-- `f'`, which is what `f` unfolds to, with the type that `f` has from its declaration. The body of a function
    is a pair or an injection often enough, and these can be lowered only at a known type. Without the type the
    argument would be substituted, and computed again at each use (#593). -/
def withSpineTy (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (f f' : Tm 0 n) : Tm 0 n :=
  match f' with
  | .lam _ _ =>
      match (spineTy S f).bind (extNormTy fin fuel S Γ) with
      | some (.pi A B) =>
          match eraseTermTy false fin A, eraseTermTy false fin B with
          | .ok (some _), .ok (some _) => .ann f' (.pi A B)
          | _, _ => f'
      | _ => f'
  | _ => f'

/-- The domain and the codomain of a function type. It is evaluated only if it is not written as one. -/
def asPi (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (P : Ty 0 n) : Option (Ty 0 n × Ty 0 (n + 1)) :=
  match P with
  | .pi A B => some (A, B)
  | _ => match extNormTy fin fuel S Γ P with
    | some (.pi A B) => some (A, B)
    | _ => none

/-- The two types of a type of pairs. It is evaluated only if it is not written as one. -/
def asSigma (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (P : Ty 0 n) : Option (Ty 0 n × Ty 0 (n + 1)) :=
  match P with
  | .sigma A B => some (A, B)
  | _ => match extNormTy fin fuel S Γ P with
    | some (.sigma A B) => some (A, B)
    | _ => none

/-- The type of a call, read from the declaration or the annotation at its head. -/
def callTy (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) : Tm 0 n → Option (Ty 0 n)
  | .ann _ A => some A
  | .app f u =>
      match (callTy fin fuel S Γ f).bind (asPi fin fuel S Γ) with
      | some (_, B) => some (B.tsubst1Fast u)
      | _ => none
  | .fst p =>
      match (callTy fin fuel S Γ p).bind (asSigma fin fuel S Γ) with
      | some (A, _) => some A
      | _ => none
  | .snd p =>
      match (callTy fin fuel S Γ p).bind (asSigma fin fuel S Γ) with
      | some (_, B) => some (B.tsubst1Fast (.fst p))
      | _ => none
  | t => spineTy S t

/-- Can the call `p`, which evaluates to a pair, be lowered as a call? Only if programs can hold a value of its
    type, which is known.
    Asking first matters for the time. A call that is lowered in vain is lowered again by its component, and in
    a nested sum that would double the work at each level. -/
def lowersAsPair (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (p : Tm 0 n) : Bool :=
  match (callTy fin fuel S Γ p).bind (extNormTy fin fuel S Γ) with
  | some (.sigma A B) => (eraseTermTy false fin (.sigma A B)).isOk
  | _ => false

/-- The type of `snd p`, if it does not depend on `fst p`. -/
def sndTy (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (p : Tm 0 n) : Option (Ty 0 n) :=
  match (callTy fin fuel S Γ p).bind (extNormTy fin fuel S Γ) with
  | some (.sigma _ B) => tryUnshiftTyVar0 B
  | _ => none

/-! ## Unfolding a call -/

/-- Does a program hold values of the type `A`? -/
def isDataTy (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (A : Ty 0 n) : Bool :=
  match extNormTy fin fuel S Γ A with
  | some A' =>
      match eraseTermTy false fin A' with
      | .ok (some _) => true
      | _ => false
  | none => false

/-- Terms that cost a program nothing to repeat: variables, literals, functions, and pairs and parts
    of these. -/
def isCheap (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} : Tm 0 n → Bool
  | .var _ | .lam _ _ | .zero | .natLit _ | .tt | .true | .false | .nil => true
  | .const c ls =>
      match S.lookup c with
      | some decl =>
          match extNormTy fin fuel S .nil (decl.ty.lsubst ls) with
          | some (.pi _ _) => true
          | _ => false
      | none => false
  | .pair a b => isCheap fin fuel S a && isCheap fin fuel S b
  | .ann t _ => isCheap fin fuel S t
  | .fst p => isCheap fin fuel S p
  | .snd p => isCheap fin fuel S p
  | _ => false

/-- What one step at the head of a call gives. -/
inductive HeadStep (n : Nat) where
  /-- The call is equal to `t`, and nothing was copied that has to be computed. -/
  | go (t : Tm 0 n)
  /-- The call is `q` with its last variable, of type `A`, standing for `v`, which has to be computed. -/
  | bind (A : Ty 0 n) (q : Tm 0 (n + 1)) (v : Tm 0 n)
  /-- The head is a pair, or a match that the evaluator decides: lower the part of the evaluated call. -/
  | part
  /-- The head is a recursion or something else that is not unfolded here: lower the whole call. -/
  | whole

/-- The step of a term from the step of its head. -/
def HeadStep.map {n : Nat} (f : Tm 0 n → Tm 0 n) (g : Tm 0 (n + 1) → Tm 0 (n + 1)) :
    HeadStep n → HeadStep n
  | .go t => .go (f t)
  | .bind A q v => .bind A (g q) v
  | .part => .part
  | .whole => .whole

/-- Does the step of a recursion ignore the recursive result, as in a `match`? -/
def ignoresLast {d n : Nat} (s : Tm d (n + 1)) : Bool := (s.tsubst1Fast .true).tshiftFast = s

/-- How often a program that computes `t` may compute the variable `x`, at least 2 if a function or the
    step of a recursion uses it. Types, proofs and compositions other than their base do not count. The number
    decides only whether `x` is shared, so nothing has to be proved about it. -/
def timesUsed : {d n : Nat} → Tm d n → Fin n → Nat
  | _, _, .var y, x => if y = x then 1 else 0
  | _, _, .unOp _ t, x | _, _, .ann t _, x | _, _, .dim1 _ t _, x | _, _, .plam t, x => timesUsed t x
  | _, _, .app (.lam _ b) u, x | _, _, .app (.ann (.lam _ b) _) u, x => timesUsed b x.succ + timesUsed u x
  | _, _, .binOp _ a b, x | _, _, .split _ a _ b, x => timesUsed a x + timesUsed b x
  | _, _, .lam _ b, x => 2 * timesUsed b x.succ
  | _, _, .boolRec _ t u v, x => timesUsed t x + timesUsed u x + timesUsed v x
  | _, _, .natRec _ z s t, x =>
      timesUsed z x + (if ignoresLast s then 1 else 2) * timesUsed s x.succ.succ + timesUsed t x
  | _, _, .listRec _ z s t, x =>
      timesUsed z x + (if ignoresLast s then 1 else 2) * timesUsed s x.succ.succ.succ + timesUsed t x
  | _, _, .sumRec _ u v t, x => timesUsed u x.succ + timesUsed v x.succ + timesUsed t x
  | _, _, .truncRec _ f _ t, x | _, _, .quotRec _ f _ _ t, x => timesUsed f x.succ + timesUsed t x
  | _, _, .pushoutRec _ f g _ t, x => timesUsed f x.succ + timesUsed g x.succ + timesUsed t x
  | _, _, .com _ _ _ _ _ b, x | _, _, .fhcom _ _ _ _ _ b, x | _, _, .coeHit _ _ _ b, x
  | _, _, .glueTm _ _ _ _ _ b, x | _, _, .unglue _ _ _ b, x => timesUsed b x
  | _, _, _, _ => 0

/-- One step at the head of a call. The types stay with the terms, because a pair can be lowered only
    at a known type. -/
def headStep (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) : Tm 0 n → HeadStep n
  | .const c ls =>
      match S.lookup c with
      | some ⟨A, .defDecl body, _⟩ =>
          .go (.ann (body.lsubst ls).closedShiftFast (A.lsubst ls).closedShiftFast)
      | _ => .whole
  | .pair _ _ | .boolRec _ _ _ _ | .sumRec _ _ _ _ => .part
  | .natRec _ _ s _ => if ignoresLast s then .part else .whole
  | .listRec _ _ s _ => if ignoresLast s then .part else .whole
  | .ann (.ann t _) A => .go (.ann t A)
  | .ann t A => (headStep fin fuel S Γ t).map (.ann · A) (.ann · A.tshiftFast)
  | .app (.ann (.lam A b) P) u =>
      match asPi fin fuel S Γ P with
      | some (_, B) =>
          if isCheap fin fuel S u || !isDataTy fin fuel S Γ A then
            .go (.ann (b.tsubst1Fast u) (B.tsubst1Fast u))
          else match tryUnshiftTyVar0 B with
            | some _ => .bind A (.ann b B) u
            | none => .whole
      | _ => .whole
  | .app (.lam _ b) u => if isCheap fin fuel S u then .go (b.tsubst1Fast u) else .whole
  | .app f u => (headStep fin fuel S Γ f).map (.app · u) (.app · u.tshiftFast)
  | .fst (.pair a _) => .go a
  | .fst (.ann (.pair a _) P) =>
      match asSigma fin fuel S Γ P with
      | some (A, _) => .go (.ann a A)
      | _ => .go a
  | .fst p => (headStep fin fuel S Γ p).map .fst .fst
  | .snd (.pair _ b) => .go b
  | .snd (.ann (.pair a b) P) =>
      match asSigma fin fuel S Γ P with
      | some (_, B) => .go (.ann b (B.tsubst1Fast a))
      | _ => .go b
  | .snd p =>
      match headStep fin fuel S Γ p with
      | .bind A q v => if (sndTy fin fuel S Γ p).isSome then .bind A (.snd q) v else .whole
      | r => r.map .snd .snd
  | _ => .whole

/-- Does the part of `q` use its last variable more than once? If the value of the variable decides which pair
    `q` is, the answer is no, so that it is substituted. -/
def partShares (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 (n + 1)) (first : Bool) (q : Tm 0 (n + 1)) : Bool :=
  match extWhnfTm fuel S Γ q with
  | some (.pair a b) => timesUsed (if first then a else b) 0 ≥ 2
  | _ => false

/-- Unfold the head of a call, up to the first argument that has to be computed and that the part of the
    call uses more than once. An argument that is used less is substituted. One that is not used at all must
    not be lowered: in a chain of calls that would double the work at each level. -/
def callHead (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (first : Bool) : Nat → Tm 0 n → HeadStep n
  | 0, _ => .whole
  | k + 1, p =>
      match headStep fin fuel S Γ p with
      | .go p' => callHead fin fuel S Γ first k p'
      | .bind A q v =>
          if partShares fuel S (.snoc Γ A) first q then .bind A q v
          else callHead fin fuel S Γ first k (q.tsubst1Fast v)
      | r => r

/-- `let x : A := v in t`, at the type `C`, as an applied function. -/
def bindAt {n : Nat} (A : Ty 0 n) (v : Tm 0 n) (t : Tm 0 (n + 1)) (C : Ty 0 n) : Tm 0 n :=
  .app (.ann (.lam A t) (.pi A C.tshiftFast)) v

/-- What to lower for a part of a call. -/
inductive PartOfCall (n : Nat) where
  /-- Lower `t`, which shares an argument, or else the part of the evaluated pair. -/
  | shared (t : Tm 0 n)
  /-- Lower the part of the evaluated pair. -/
  | part
  /-- Lower the whole call and take the part of the result. -/
  | whole

/-- How to lower the first or the second part of `p`, whose type is `C?` where it is known. -/
def partOfCall (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (first : Bool)
    (C? : Option (Ty 0 n)) (p : Tm 0 n) : PartOfCall n :=
  match callHead fin fuel S Γ first fuel p with
  | .bind A q v =>
      match C? with
      | some C => if isDataTy fin fuel S Γ C then .shared (bindAt A v (if first then .fst q else .snd q) C) else .part
      | none => if lowersAsPair fin fuel S Γ p then .whole else .part
  | .part | .go _ => .part
  | .whole => if lowersAsPair fin fuel S Γ p then .whole else .part

/-- A part of an evaluated pair, with its type where no type is expected: a pair, for one, can be
    lowered only at a known type. -/
def partAt (fin : Bool) (fuel : Nat) (S : Sig) {n : Nat} (Γ : Ctx 0 n) (C? : Option (Ty 0 n)) (a : Tm 0 n)
    (expected : Option (Ty 0 n)) : Tm 0 n :=
  match expected, C? with
  | none, some C => if isDataTy fin fuel S Γ C then .ann a C else a
  | _, _ => a

end Feijoa.Extract
