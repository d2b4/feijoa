import Feijoa.Frontend.Surface.ElabIR

/-!
# Terms whose type the kernel cannot infer (`Feijoa.Frontend.Surface.Infer`)

The kernel checks a constructor form such as `cons h t` or `(a, b)` against a type and never
infers one for it (`withExpected` in `Feijoa/Kernel/Check/Defs.lean`). It infers the type of the
function in an application, of the pair in a projection, of the path in `p @ r`, of the argument of
`unglue`, and of the scrutinee of `sumRec`, `listRec`, `suspRec`, `truncRec`, `idRec`, `quotRec` and
`pushoutRec` (the calls `recTm … none` there; the others are on universe codes). So a
constructor form there needs an annotation. The elaborator annotates the ones that an author
writes. The definitions here find the ones that reduction creates in a metavariable's solution, and
annotate them (issue #473).
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Frontend

/-- Check whether `ETm` is checking-only in core `Kernel/Check.lean` (`bidir`). -/
def isCheckingOnlyETm : ETm → Bool
  | .binOp .pair _ _ | .unOp .inl _ | .unOp .inr _ | .leaf .nil | .binOp .cons _ _
  | .leaf .north | .leaf .south | .merid _ _
  | .unOp .inTrunc _ | .squash _ _ _ | .idIn _ _
  | .unOp .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _
  | .unOp .inlP _ | .unOp .inrP _ | .glueP _ _ _ _
  | .plam _ _ | .leaf .abort | .split _ _ _ _ => true
  | _ => false

/-- Issue #432: a head the kernel may fail to infer: a lambda, whose body may be checking-only,
    or a checking-only form. -/
def isUninferableHead : ETm → Bool
  | .lam _ _ _ => true
  | t => isCheckingOnlyETm t

/-- Whether `t` has an elimination whose function, pair or path satisfies `head`, or whose
    scrutinee, or argument of `unglue`, satisfies `scrut`. Only eliminators whose scrutinee the
    kernel infers are asked: `boolRec`, `natRec`, `emptyRec` and `s1Rec` check theirs. -/
def ETm.anyElim (head scrut : ETm → Bool) (t : ETm) : Bool :=
  match t with
  | .leaf _ => false
  | .unOp op a =>
      (match op with | .fst | .snd => head a | _ => false) || a.anyElim head scrut
  | .binOp op a b =>
      (match op with | .app => head a | _ => false) || a.anyElim head scrut || b.anyElim head scrut
  | .lvar _ => false
  | .loop _ => false
  | .merid a _ => a.anyElim head scrut
  | .squash x y _ => x.anyElim head scrut || y.anyElim head scrut
  | .pi _ _ A B => A.anyElim head scrut || B.anyElim head scrut
  | .sigma _ A B => A.anyElim head scrut || B.anyElim head scrut
  | .pathP _ A a0 a1 => A.anyElim head scrut || a0.anyElim head scrut || a1.anyElim head scrut
  | .cPi _ a b => a.anyElim head scrut || b.anyElim head scrut
  | .cSigma _ a b => a.anyElim head scrut || b.anyElim head scrut
  | .cPathP _ a a0 a1 => a.anyElim head scrut || a0.anyElim head scrut || a1.anyElim head scrut
  | .id A a0 a1 => A.anyElim head scrut || a0.anyElim head scrut || a1.anyElim head scrut
  | .cId a a0 a1 => a.anyElim head scrut || a0.anyElim head scrut || a1.anyElim head scrut
  | .idIn _ p => p.anyElim head scrut
  | .quot A _ _ R => A.anyElim head scrut || R.anyElim head scrut
  | .cQuot a _ _ r => a.anyElim head scrut || r.anyElim head scrut
  | .quotEq a0 a1 rel _ => a0.anyElim head scrut || a1.anyElim head scrut || rel.anyElim head scrut
  | .quotTrunc x y p q _ _ => x.anyElim head scrut || y.anyElim head scrut || p.anyElim head scrut || q.anyElim head scrut
  | .pushout A B C f g => A.anyElim head scrut || B.anyElim head scrut || C.anyElim head scrut || f.anyElim head scrut || g.anyElim head scrut
  | .cPushout a b c f g => a.anyElim head scrut || b.anyElim head scrut || c.anyElim head scrut || f.anyElim head scrut || g.anyElim head scrut
  | .glueP f g c _ => f.anyElim head scrut || g.anyElim head scrut || c.anyElim head scrut
  | .lam _ A body => A.anyElim head scrut || body.anyElim head scrut
  | .plam _ body => body.anyElim head scrut
  | .papp p _ => head p || p.anyElim head scrut
  | .split _ t _ u => t.anyElim head scrut || u.anyElim head scrut
  | .glue _ T e B => T.anyElim head scrut || e.anyElim head scrut || B.anyElim head scrut
  | .cGlue _ t e b => t.anyElim head scrut || e.anyElim head scrut || b.anyElim head scrut
  | .glueTm _ T e t B a => T.anyElim head scrut || e.anyElim head scrut || t.anyElim head scrut || B.anyElim head scrut || a.anyElim head scrut
  | .unglue _ e B g => scrut g || e.anyElim head scrut || B.anyElim head scrut || g.anyElim head scrut
  | .com _ A _ _ _ _ t b => A.anyElim head scrut || t.anyElim head scrut || b.anyElim head scrut
  | .fhcom A _ _ _ _ t b => A.anyElim head scrut || t.anyElim head scrut || b.anyElim head scrut
  | .coe _ A _ _ b => A.anyElim head scrut || b.anyElim head scrut
  | .coeSusp _ A _ _ b => A.anyElim head scrut || b.anyElim head scrut
  | .coeTrunc _ A _ _ b => A.anyElim head scrut || b.anyElim head scrut
  | .coeId _ A a0 a1 _ _ b => A.anyElim head scrut || a0.anyElim head scrut || a1.anyElim head scrut || b.anyElim head scrut
  | .coeQuot _ A _ _ R _ _ b => A.anyElim head scrut || R.anyElim head scrut || b.anyElim head scrut
  | .coePushout _ A B C f g _ _ b => A.anyElim head scrut || B.anyElim head scrut || C.anyElim head scrut || f.anyElim head scrut || g.anyElim head scrut || b.anyElim head scrut
  | .hcom A _ _ _ _ t b => A.anyElim head scrut || t.anyElim head scrut || b.anyElim head scrut
  | .emptyRec _ C u => C.anyElim head scrut || u.anyElim head scrut
  | .boolRec _ C u u0 u1 => C.anyElim head scrut || u.anyElim head scrut || u0.anyElim head scrut || u1.anyElim head scrut
  | .natRec _ C z _ _ s u => C.anyElim head scrut || z.anyElim head scrut || s.anyElim head scrut || u.anyElim head scrut
  | .sumRec _ C _ u0 _ v u => scrut u || C.anyElim head scrut || u0.anyElim head scrut || v.anyElim head scrut || u.anyElim head scrut
  | .listRec _ C z _ _ _ col xs => scrut xs || C.anyElim head scrut || z.anyElim head scrut || col.anyElim head scrut || xs.anyElim head scrut
  | .s1Rec _ C b _ l sc => C.anyElim head scrut || b.anyElim head scrut || l.anyElim head scrut || sc.anyElim head scrut
  | .suspRec _ C nT sT _ _ m sc => scrut sc || C.anyElim head scrut || nT.anyElim head scrut || sT.anyElim head scrut || m.anyElim head scrut || sc.anyElim head scrut
  | .truncRec _ C _ f sq sc => scrut sc || C.anyElim head scrut || f.anyElim head scrut || sq.anyElim head scrut || sc.anyElim head scrut
  | .idRec _ _ C A a0 d e => scrut e || C.anyElim head scrut || A.anyElim head scrut || a0.anyElim head scrut || d.anyElim head scrut || e.anyElim head scrut
  | .quotRec _ C _ f eq tr sc => scrut sc || C.anyElim head scrut || f.anyElim head scrut || eq.anyElim head scrut || tr.anyElim head scrut || sc.anyElim head scrut
  | .pushoutRec _ M _ fl _ fr _ _ fg sc => scrut sc || M.anyElim head scrut || fl.anyElim head scrut || fr.anyElim head scrut || fg.anyElim head scrut || sc.anyElim head scrut
  | .emeta _ _ _ => false
termination_by structural t

/-- Issue #432: whether `t` has an elimination (`app`, `fst`, `snd`, `@`) of an
    `isUninferableHead` term, such as `(fun (x : A) => (a, b)) u`. Such a subterm is well typed,
    but it is not one the kernel can always infer where a metavariable's solution is emitted. -/
def ETm.hasCheckRedex (t : ETm) : Bool :=
  t.anyElim isUninferableHead (fun _ => false)

/-- Whether the kernel certainly refuses to infer a type for `t`: a checking-only form, possibly
    under lambdas, whose bodies it infers. -/
def isUninferable : ETm → Bool
  | .lam _ _ b => isUninferable b
  | t => isCheckingOnlyETm t

/-- Whether the kernel refuses `t` with `CANNOT_INFER` wherever `t` stands, because it eliminates a
    term whose type cannot be inferred. -/
def ETm.hasUninferableElim (t : ETm) : Bool :=
  t.anyElim isUninferable isUninferable

/-- `t`, a term of type `A`, with that type written on it if the kernel could not infer it. -/
def annotateAt (t A : ETm) : ETm :=
  if isUninferable t then .binOp .ann t A else t

/-- Move the annotation of `(t : T)` to the parts of `t`, for `t` and `T` in weak head normal form.
    Reducing an eliminator at `t` drops the annotation on `t` and keeps its parts, so
    `(cons k nil : List Nat)` becomes `cons k (nil : List Nat)`. No reduction exposes the path in
    `idIn φ p`, so it is left as it is. -/
def annotateParts (t T : ETm) : ETm :=
  match t, T with
  | .binOp .cons h l, .unOp .list A => .binOp .cons (annotateAt h A) (annotateAt l T)
  | .binOp .pair a b, .sigma _ A B =>
      let a' := annotateAt a A
      .binOp .pair a' (annotateAt b (B.tsubst1 0 a'))
  | .unOp .inl a, .binOp .sum A _ => .unOp .inl (annotateAt a A)
  | .unOp .inr b, .binOp .sum _ B => .unOp .inr (annotateAt b B)
  | .unOp .inTrunc a, .unOp .trunc A => .unOp .inTrunc (annotateAt a A)
  | .merid a r, .unOp .susp A => .merid (annotateAt a A) r
  | .squash x y r, .unOp .trunc _ => .squash (annotateAt x T) (annotateAt y T) r
  | .unOp .quotIn a, .quot A _ _ _ => .unOp .quotIn (annotateAt a A)
  | .quotEq a0 a1 rel r, .quot A _ _ R =>
      let a0' := annotateAt a0 A
      let a1' := annotateAt a1 A
      .quotEq a0' a1' (annotateAt rel (R.tsubst2 a0' a1')) r
  | .quotTrunc x y p q r s, .quot _ _ _ _ =>
      let x' := annotateAt x T
      let y' := annotateAt y T
      let path := ETm.pathP ['_'] (T.dshift 0 1) x' y'
      .quotTrunc x' y' (annotateAt p path) (annotateAt q path) r s
  | .unOp .inlP a, .pushout A _ _ _ _ => .unOp .inlP (annotateAt a A)
  | .unOp .inrP b, .pushout _ B _ _ _ => .unOp .inrP (annotateAt b B)
  | .glueP f g c r, .pushout A B C _ _ =>
      .glueP (annotateAt f (.pi .explicit ['_'] C (A.tshift 0 1)))
        (annotateAt g (.pi .explicit ['_'] C (B.tshift 0 1))) (annotateAt c C) r
  | .lam x A b, .pi _ _ _ B => .lam x A (annotateAt b B)
  | .plam i b, .pathP _ A _ _ => .plam i (annotateAt b A)
  | _, _ => t

end Feijoa.Frontend.Surface
