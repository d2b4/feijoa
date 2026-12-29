import Feijoa.Kernel.Conv.Core

namespace Feijoa.Kernel

open Feijoa.Syntax

section Algorithms

variable [cmp : GlueCmp]

/-! ## Helpers -/

/-- Finalize a synthesized type against an optional expected type via `convTy`. -/
def finish (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (expected : Option (Ty d n)) (inferred : Ty d n) : CheckOutcome (Ty d n) :=
  match expected with
  | none => .ok inferred
  | some E =>
      (convTy fuel S Φ Γ inferred E).bind fun eq =>
        if eq then .ok E else .error .typeMismatch


def mapMismatchToLevel {α : Type} : CheckOutcome α → CheckOutcome α
  | .error .typeMismatch => .error .levelMismatch
  | o => o


/-! ## Structurally Recursive Bidirectional Checker (`checkTyWf`, `bidir`) -/

/-- Guard a checking-only rule against `expected : Option (Ty d n)`, returning
    `.error .cannotInfer` when no expected type is provided. -/
def withExpected {d n : Nat} (expected : Option (Ty d n))
    (k : Ty d n → CheckOutcome (Ty d n)) : CheckOutcome (Ty d n) :=
  match expected with
  | some E => k E
  | none => .error .cannotInfer

/-- Dispatch `.lam` between synthesis (`none`) and checking (`some E`) without
    splitting `bidir`'s top-level structural matcher on `Option`. `kNone` is thunked (`Unit → ...`)
    so checking `.lam` against `some E` never evaluates synthesis eagerly (issue #249). -/
def withLamExpected {d n : Nat} (expected : Option (Ty d n))
    (kNone : Unit → CheckOutcome (Ty d n))
    (kSome : Ty d n → CheckOutcome (Ty d n)) : CheckOutcome (Ty d n) :=
  match expected with
  | none => kNone ()
  | some E => kSome E

/-- Type-checker step function for `TyWf` parameterized by recursive callbacks. -/
def checkTyWfStep
    (recTy : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit)
    (recTm : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n))
    (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : CheckOutcome Unit :=
  match A with
  | .empty | .unit | .bool | .nat => .ok ()
  | .sum A B =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ Γ B
  | .pi A B =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ (.snoc Γ A) B
  | .sigma A B =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ (.snoc Γ A) B
  | .pathP A a0 a1 =>
      (recTy Φ.dshiftFast Γ.dshiftFast A).bind fun _ =>
      (recTm Φ Γ a0 (some (A.dsubst1Fast .zero))).bind fun _ =>
      (recTm Φ Γ a1 (some (A.dsubst1Fast .one))).map fun _ => ()
  | .u _ => .ok ()
  | .el a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u _ => .ok ()
        | _ => .error .notUniverse
  | .glue φ T e B =>
      (recTy (φ :: Φ) Γ T).bind fun _ =>
      (recTy Φ Γ B).bind fun _ =>
      (recTm (φ :: Φ) Γ e (some (equivTyFast T B))).map fun _ => ()
  | .list A => recTy Φ Γ A
  | .s1 => .ok ()
  | .susp A => recTy Φ Γ A
  | .trunc A => recTy Φ Γ A
  | .id A a0 a1 =>
      (recTy Φ Γ A).bind fun _ =>
      (recTm Φ Γ a0 (some A)).bind fun _ =>
      (recTm Φ Γ a1 (some A)).map fun _ => ()
  | .quot A R =>
      (recTy Φ Γ A).bind fun _ =>
      recTy Φ (.snoc (.snoc Γ A) A.tshiftFast) R
  | .pushout A B C f g =>
      (recTy Φ Γ A).bind fun _ =>
      (recTy Φ Γ B).bind fun _ =>
      (recTy Φ Γ C).bind fun _ =>
      (recTm Φ Γ f (some (.pi C A.tshiftFast))).bind fun _ =>
      (recTm Φ Γ g (some (.pi C B.tshiftFast))).map fun _ => ()

/-- Single-pass bidirectional typing step function parameterized by recursive callbacks.
    When `expected = some E` and `bidirStep` returns `.ok T`, `T = E`. -/
def bidirStep
    (recTy : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit)
    (recTm : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n))
    (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (expected : Option (Ty d n)) : CheckOutcome (Ty d n) :=
  match t with
  | .var x =>
      finish fuel S Φ Γ expected (Γ.lookupFast x)
  | .const c ls =>
      match S.lookup c with
      | some decl =>
          if ls.length = decl.levelParams then
            finish fuel S Φ Γ expected (decl.ty.lsubst ls).closedShiftFast
          else
            .error .levelArityMismatch
      | none => .error (.unknownConst c)
  | .emptyRec C t =>
      (recTy Φ (.snoc Γ .empty) C).bind fun _ =>
      (recTm Φ Γ t (some .empty)).bind fun _ =>
      finish fuel S Φ Γ expected (C.tsubst1Fast t)
  | .tt =>
      finish fuel S Φ Γ expected .unit
  | .true =>
      finish fuel S Φ Γ expected .bool
  | .false =>
      finish fuel S Φ Γ expected .bool
  | .boolRec C t u0 u1 =>
      (recTy Φ (.snoc Γ .bool) C).bind fun _ =>
      (recTm Φ Γ t (some .bool)).bind fun _ =>
      (recTm Φ Γ u0 (some (C.tsubst1Fast .true))).bind fun _ =>
      (recTm Φ Γ u1 (some (C.tsubst1Fast .false))).bind fun _ =>
      finish fuel S Φ Γ expected (C.tsubst1Fast t)
  | .zero =>
      finish fuel S Φ Γ expected .nat
  | .natLit _ =>
      finish fuel S Φ Γ expected .nat
  | .succ t =>
      (recTm Φ Γ t (some .nat)).bind fun _ =>
      finish fuel S Φ Γ expected .nat
  | .natRec C z s t =>
      (recTy Φ (.snoc Γ .nat) C).bind fun _ =>
      (recTm Φ Γ z (some (C.tsubst1Fast .zero))).bind fun _ =>
      (recTm Φ (.snoc (.snoc Γ .nat) C) s (some (C.tsubstFast .natStep))).bind fun _ =>
      (recTm Φ Γ t (some .nat)).bind fun _ =>
      finish fuel S Φ Γ expected (C.tsubst1Fast t)
  | .inl t =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sum A _ => (recTm Φ Γ t (some A)).map fun _ => E
          | _ => .error .notSum
  | .inr u =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sum _ B => (recTm Φ Γ u (some B)).map fun _ => E
          | _ => .error .notSum
  | .sumRec C u v t =>
      (recTm Φ Γ t none).bind fun Tt =>
      (whnfTy fuel S Φ Γ Tt).bind fun
        | .sum A B =>
            (recTy Φ (.snoc Γ (.sum A B)) C).bind fun _ =>
            (recTm Φ (.snoc Γ A) u (some (C.tsubstFast .inlSub))).bind fun _ =>
            (recTm Φ (.snoc Γ B) v (some (C.tsubstFast .inrSub))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast t)
        | _ => .error .notSum
  | .lam A t =>
      withLamExpected expected
        (fun () =>
          (recTy Φ Γ A).bind fun _ =>
          (recTm Φ (.snoc Γ A) t none).map fun B => .pi A B)
        (fun E =>
          (whnfTy fuel S Φ Γ E).bind fun
            | .pi A' B' =>
                (recTy Φ Γ A).bind fun _ =>
                (convTy fuel S Φ Γ A A').bind fun eq =>
                  if eq then
                    (recTm Φ (.snoc Γ A) t (some B')).map fun _ => E
                  else
                    .error .typeMismatch
            | _ => .error .notPi)
  | .app f u =>
      (recTm Φ Γ f none).bind fun Tf =>
      (whnfTy fuel S Φ Γ Tf).bind fun
        | .pi A B =>
            (recTm Φ Γ u (some A)).bind fun _ =>
            finish fuel S Φ Γ expected (B.tsubst1Fast u)
        | _ => .error .notPi
  | .pair t u =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .sigma A B =>
              (recTm Φ Γ t (some A)).bind fun _ =>
              (recTm Φ Γ u (some (B.tsubst1Fast t))).map fun _ => E
          | _ => .error .notSigma
  | .fst p =>
      (recTm Φ Γ p none).bind fun Tp =>
      (whnfTy fuel S Φ Γ Tp).bind fun
        | .sigma A _ => finish fuel S Φ Γ expected A
        | _ => .error .notSigma
  | .snd p =>
      (recTm Φ Γ p none).bind fun Tp =>
      (whnfTy fuel S Φ Γ Tp).bind fun
        | .sigma _ B => finish fuel S Φ Γ expected (B.tsubst1Fast (.fst p))
        | _ => .error .notSigma
  | .plam t =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pathP A a0 a1 =>
              (recTm Φ.dshiftFast Γ.dshiftFast t (some A)).bind fun _ =>
              (convTm fuel S Φ Γ (t.dsubst1Fast .zero) a0 (A.dsubst1Fast .zero)).bind fun ok0 =>
                if ok0 then
                  (convTm fuel S Φ Γ (t.dsubst1Fast .one) a1 (A.dsubst1Fast .one)).bind fun ok1 =>
                    if ok1 then
                      .ok E
                    else
                      .error .rightBoundaryMismatch
                else
                  .error .leftBoundaryMismatch
          | _ => .error .notPathP
  | .papp p r =>
      (recTm Φ Γ p none).bind fun Tp =>
      (whnfTy fuel S Φ Γ Tp).bind fun
        | .pathP A _ _ => finish fuel S Φ Γ expected (A.dsubst1Fast r)
        | _ => .error .notPathP
  | .abort =>
      withExpected expected fun E =>
        if entailsDec d Φ .cbot then .ok E else .error .notInconsistent
  | .split φ t ψ u =>
      withExpected expected fun E =>
        if entailsDec d Φ (.cor φ ψ) then
          (recTm (φ :: Φ) Γ t (some E)).bind fun _ =>
          (recTm (ψ :: Φ) Γ u (some E)).bind fun _ =>
          (convTm fuel S (φ :: ψ :: Φ) Γ t u E).bind fun ok =>
            if ok then .ok E else .error .badOverlap
        else
          .error .coverNotEntailed
  | .com A r r' φ t b =>
      (recTy Φ.dshiftFast Γ.dshiftFast A).bind fun _ =>
      (recTm (φ.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t (some A)).bind fun _ =>
      (recTm Φ Γ b (some (A.dsubst1Fast r))).bind fun _ =>
      (convTm fuel S (φ :: Φ) Γ (t.dsubst1Fast r) b (A.dsubst1Fast r)).bind fun ok =>
        if ok then
          finish fuel S Φ Γ expected (A.dsubst1Fast r')
        else
          .error .badCap
  | .fhcom A r _ φ t b =>
      if A.hasFhcom then
        (recTy Φ Γ A).bind fun _ =>
        (recTm (φ.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast t (some A.dshiftFast)).bind fun _ =>
        (recTm Φ Γ b (some A)).bind fun _ =>
        (convTm fuel S (φ :: Φ) Γ (t.dsubst1Fast r) b A).bind fun ok =>
          if ok then
            finish fuel S Φ Γ expected A
          else
            .error .badCap
      else
        .error .notDiscreteType
  | .ann t A =>
      (recTy Φ Γ A).bind fun _ =>
      (recTm Φ Γ t (some A)).bind fun _ =>
      finish fuel S Φ Γ expected A
  | .cEmpty l =>
      finish fuel S Φ Γ expected (.u l)
  | .cUnit l =>
      finish fuel S Φ Γ expected (.u l)
  | .cBool l =>
      finish fuel S Φ Γ expected (.u l)
  | .cNat l =>
      finish fuel S Φ Γ expected (.u l)
  | .cU l j =>
      if Lvl.ltDec j l then
        finish fuel S Φ Γ expected (.u l)
      else
        .error .invalidUniverseLevel
  | .cSum a b =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ Γ b none).bind fun Tb =>
            (whnfTy fuel S Φ Γ Tb).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .cPi a b =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ (.snoc Γ (.el a)) b none).bind fun Tb =>
            (whnfTy fuel S Φ (.snoc Γ (.el a)) Tb).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .cSigma a b =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ (.snoc Γ (.el a)) b none).bind fun Tb =>
            (whnfTy fuel S Φ (.snoc Γ (.el a)) Tb).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .cPathP a a0 a1 =>
      (recTm Φ.dshiftFast Γ.dshiftFast a none).bind fun Ta =>
      (whnfTy fuel S Φ.dshiftFast Γ.dshiftFast Ta).bind fun
        | .u l =>
            (recTm Φ Γ a0 (some (.el (a.dsubst1Fast .zero)))).bind fun _ =>
            (recTm Φ Γ a1 (some (.el (a.dsubst1Fast .one)))).bind fun _ =>
            finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .cGlue φ t e b =>
      (recTm Φ Γ b none).bind fun Tb =>
      (whnfTy fuel S Φ Γ Tb).bind fun
        | .u l =>
            (mapMismatchToLevel (recTm (φ :: Φ) Γ t (some (.u l)))).bind fun _ =>
            (recTm (φ :: Φ) Γ e (some (equivTyFast (.el t) (.el b)))).bind fun _ =>
            finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .lift a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u (.succ l))
        | _ => .error .notUniverse
  | .glueTm φ U e B t a =>
      (recTy (φ :: Φ) Γ U).bind fun _ =>
      (recTy Φ Γ B).bind fun _ =>
      (recTm (φ :: Φ) Γ e (some (equivTyFast U B))).bind fun _ =>
      (recTm (φ :: Φ) Γ t (some U)).bind fun _ =>
      (recTm Φ Γ a (some B)).bind fun _ =>
      (convTm fuel S (φ :: Φ) Γ (.app (.fst e) t) a B).bind fun ok =>
        if ok then
          finish fuel S Φ Γ expected (.glue φ U e B)
        else
          .error .badGlueBoundary
  | .unglue φ e B g =>
      (recTy Φ Γ B).bind fun _ =>
      (recTm Φ Γ g none).bind fun Tg =>
      (whnfTy fuel S Φ Γ Tg).bind fun Tg' =>
        if entailsDec d Φ φ then
          (recTm (φ :: Φ) Γ e (some (equivTyFast Tg' B))).bind fun _ =>
          finish fuel S Φ Γ expected B
        else
          match Tg' with
          | .glue φ' U' e' B' =>
              if cofEqDec d Φ φ' φ then
                (convTy fuel S Φ Γ B' B).bind fun okB =>
                  if okB then
                    (recTm (φ :: Φ) Γ e (some (equivTyFast U' B))).bind fun _ =>
                    (convTm fuel S (φ' :: Φ) Γ e' e (equivTyFast U' B')).bind fun okE =>
                      if okE then
                        finish fuel S Φ Γ expected B
                      else
                        .error .glueEquivMismatch
                  else
                    .error .glueEquivMismatch
              else
                .error .glueEquivMismatch
          | _ => .error .notGlue
  | .nil =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .list _ => .ok E
          | _ => .error .notList
  | .cons hd tl =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .list A =>
              (recTm Φ Γ hd (some A)).bind fun _ =>
              (recTm Φ Γ tl (some (.list A))).map fun _ => E
          | _ => .error .notList
  | .listRec C z c xs =>
      (recTm Φ Γ xs none).bind fun Txs =>
      (whnfTy fuel S Φ Γ Txs).bind fun
        | .list A =>
            (recTy Φ (.snoc Γ (.list A)) C).bind fun _ =>
            (recTm Φ Γ z (some (C.tsubst1Fast .nil))).bind fun _ =>
            (recTm Φ (.snoc (.snoc (.snoc Γ A) (.list A.tshiftFast)) C.listMotiveFast)
              c (some (C.tsubstFast .listStep))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast xs)
        | _ => .error .notList
  | .cList a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .base => finish fuel S Φ Γ expected .s1
  | .loop _ => finish fuel S Φ Γ expected .s1
  | .s1Rec C b l x =>
      (recTy Φ (.snoc Γ .s1) C).bind fun _ =>
      (recTm Φ Γ b (some (C.tsubst1Fast .base))).bind fun _ =>
      (recTm Φ.dshiftFast Γ.dshiftFast l (some (C.dshiftFast.tsubst1Fast (.loop (.var 0))))).bind fun _ =>
      (convTm fuel S Φ Γ (l.dsubst1Fast .zero) b (C.tsubst1Fast .base)).bind fun ok0 =>
        if !ok0 then .error .leftBoundaryMismatch
        else
          (convTm fuel S Φ Γ (l.dsubst1Fast .one) b (C.tsubst1Fast .base)).bind fun ok1 =>
            if !ok1 then .error .rightBoundaryMismatch
            else
              (recTm Φ Γ x (some .s1)).bind fun _ =>
              finish fuel S Φ Γ expected (C.tsubst1Fast x)
  | .cS1 l => finish fuel S Φ Γ expected (.u l)
  | .north =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp _ => .ok E
          | _ => .error .notSusp
  | .south =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp _ => .ok E
          | _ => .error .notSusp
  | .merid a _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .susp A => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notSusp
  | .suspRec C nTerm sTerm m x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .susp A =>
            (recTy Φ (.snoc Γ (.susp A)) C).bind fun _ =>
            (recTm Φ Γ nTerm (some (C.tsubst1Fast .north))).bind fun _ =>
            (recTm Φ Γ sTerm (some (C.tsubst1Fast .south))).bind fun _ =>
            (recTm Φ.dshiftFast (.snoc Γ.dshiftFast A.dshiftFast) m
              (some (C.dshiftFast.tsubstFast .suspMerid))).bind fun _ =>
            (convTm fuel S Φ (.snoc Γ A) (m.dsubst1Fast .zero) nTerm.tshiftFast (C.tsubst1Fast .north).tshiftFast).bind fun ok0 =>
              if !ok0 then .error .leftBoundaryMismatch
              else
                (convTm fuel S Φ (.snoc Γ A) (m.dsubst1Fast .one) sTerm.tshiftFast (C.tsubst1Fast .south).tshiftFast).bind fun ok1 =>
                  if !ok1 then .error .rightBoundaryMismatch
                  else
                    finish fuel S Φ Γ expected (C.tsubst1Fast x)
        | _ => .error .notSusp
  | .coeSusp A r r' b =>
      (recTy Φ.dshiftFast Γ.dshiftFast A).bind fun _ =>
      (recTm Φ Γ b (some (.susp (A.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.susp (A.dsubst1Fast r'))
  | .cSusp a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .inTrunc a =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .trunc A => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notTrunc
  | .squash x y _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .trunc A =>
              (recTm Φ Γ x (some (.trunc A))).bind fun _ =>
              (recTm Φ Γ y (some (.trunc A))).map fun _ => E
          | _ => .error .notTrunc
  | .truncRec C f sq x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .trunc A =>
            (recTy Φ (.snoc Γ (.trunc A)) C).bind fun _ =>
            (recTm Φ (.snoc Γ A) f (some (C.tsubstFast .inTruncSub))).bind fun _ =>
            (recTm Φ Γ sq (some (truncSqTyFast A C))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast x)
        | _ => .error .notTrunc
  | .coeTrunc A r r' b =>
      (recTy Φ.dshiftFast Γ.dshiftFast A).bind fun _ =>
      (recTm Φ Γ b (some (.trunc (A.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.trunc (A.dsubst1Fast r'))
  | .cTrunc a =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l => finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .idIn φ p =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .id A a0 a1 =>
              (recTm Φ Γ p (some (.pathP A.dshiftFast a0 a1))).bind fun _ =>
              (convTm fuel S (φ.dshiftFast :: Φ.dshiftFast) Γ.dshiftFast (.papp p.dshiftFast (.var 0)) a0.dshiftFast A.dshiftFast).bind fun ok =>
                if ok then .ok E else .error .badIdConstant
          | _ => .error .notId
  | .idRec A a0 C dTerm e =>
      (recTy Φ Γ A).bind fun _ =>
      (recTm Φ Γ a0 (some A)).bind fun _ =>
      (recTy Φ (.snoc (.snoc Γ A) (.id A.tshiftFast a0.tshiftFast (.var 0))) C).bind fun _ =>
      (recTm Φ Γ dTerm (some (C.tsubst2Fast a0 (Tm.reflIdFast a0)))).bind fun _ =>
      (recTm Φ Γ e none).bind fun Te =>
      (whnfTy fuel S Φ Γ Te).bind fun
        | .id A' a0' a1 =>
            (convTy fuel S Φ Γ A A').bind fun okA =>
              if !okA then .error .typeMismatch
              else
                (convTm fuel S Φ Γ a0 a0' A).bind fun ok0 =>
                  if !ok0 then .error .termMismatch
                  else finish fuel S Φ Γ expected (C.tsubst2Fast a1 e)
        | _ => .error .notId
  | .coeId A a0 a1 r r' b =>
      (recTy Φ.dshiftFast Γ.dshiftFast A).bind fun _ =>
      (recTm Φ.dshiftFast Γ.dshiftFast a0 (some A)).bind fun _ =>
      (recTm Φ.dshiftFast Γ.dshiftFast a1 (some A)).bind fun _ =>
      (recTm Φ Γ b (some (.id (A.dsubst1Fast r) (a0.dsubst1Fast r) (a1.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.id (A.dsubst1Fast r') (a0.dsubst1Fast r') (a1.dsubst1Fast r'))
  | .cId a a0 a1 =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l =>
            (recTm Φ Γ a0 (some (.el a))).bind fun _ =>
            (recTm Φ Γ a1 (some (.el a))).bind fun _ =>
            finish fuel S Φ Γ expected (.u l)
        | _ => .error .notUniverse
  | .quotIn a =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .quot A _ => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notQuot
  | .quotEq a0 a1 rel _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .quot A R =>
              (recTm Φ Γ a0 (some A)).bind fun _ =>
              (recTm Φ Γ a1 (some A)).bind fun _ =>
              (recTm Φ Γ rel (some (R.tsubst2Fast a0 a1))).map fun _ => E
          | _ => .error .notQuot
  | .quotTrunc x y p q _ _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .quot A R =>
              (recTm Φ Γ x (some (.quot A R))).bind fun _ =>
              (recTm Φ Γ y (some (.quot A R))).bind fun _ =>
              (recTm Φ Γ p (some (.pathP (Ty.quot A R).dshiftFast x y))).bind fun _ =>
              (recTm Φ Γ q (some (.pathP (Ty.quot A R).dshiftFast x y))).map fun _ => E
          | _ => .error .notQuot
  | .quotRec C f eq tr x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .quot A R =>
            (recTy Φ (.snoc Γ (.quot A R)) C).bind fun _ =>
            (recTm Φ (.snoc Γ A) f (some (C.tsubstFast .quotInSub))).bind fun _ =>
            (recTm Φ Γ eq (some (quotEqTyFast A R C f))).bind fun _ =>
            (recTm Φ Γ tr (some (quotSetTyFast A R C))).bind fun _ =>
            finish fuel S Φ Γ expected (C.tsubst1Fast x)
        | _ => .error .notQuot
  | .coeQuot A R r r' b =>
      (recTy Φ.dshiftFast Γ.dshiftFast A).bind fun _ =>
      (recTy Φ.dshiftFast (.snoc (.snoc Γ.dshiftFast A) A.tshiftFast) R).bind fun _ =>
      (recTm Φ Γ b (some (.quot (A.dsubst1Fast r) (R.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected (.quot (A.dsubst1Fast r') (R.dsubst1Fast r'))
  | .cQuot a r =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) r none).bind fun Tr =>
            (whnfTy fuel S Φ (.snoc (.snoc Γ (.el a)) (Ty.el a).tshiftFast) Tr).bind fun
              | .u l2 => finish fuel S Φ Γ expected (.u (.lmax l1 l2))
              | _ => .error .notUniverse
        | _ => .error .notUniverse
  | .inlP a =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pushout A _ _ _ _ => (recTm Φ Γ a (some A)).map fun _ => E
          | _ => .error .notPushout
  | .inrP b =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pushout _ B _ _ _ => (recTm Φ Γ b (some B)).map fun _ => E
          | _ => .error .notPushout
  | .glueP f g c _ =>
      withExpected expected fun E =>
        (whnfTy fuel S Φ Γ E).bind fun
          | .pushout A B C fE gE =>
              (recTm Φ Γ f (some (.pi C A.tshiftFast))).bind fun _ =>
              (recTm Φ Γ g (some (.pi C B.tshiftFast))).bind fun _ =>
              (recTm Φ Γ c (some C)).bind fun _ =>
              (convTm fuel S Φ Γ f fE (.pi C A.tshiftFast)).bind fun okF =>
                if !okF then .error .termMismatch
                else
                  (convTm fuel S Φ Γ g gE (.pi C B.tshiftFast)).bind fun okG =>
                    if !okG then .error .termMismatch
                    else .ok E
          | _ => .error .notPushout
  | .pushoutRec M fl fr fg x =>
      (recTm Φ Γ x none).bind fun Tx =>
      (whnfTy fuel S Φ Γ Tx).bind fun
        | .pushout A B C f g =>
            (recTy Φ (.snoc Γ (.pushout A B C f g)) M).bind fun _ =>
            (recTm Φ (.snoc Γ A) fl (some (M.tsubstFast .inlPSub))).bind fun _ =>
            (recTm Φ (.snoc Γ B) fr (some (M.tsubstFast .inrPSub))).bind fun _ =>
            (recTm Φ.dshiftFast (.snoc Γ.dshiftFast C.dshiftFast) fg
              (some (M.dshiftFast.tsubstFast (.gluePSub f g)))).bind fun _ =>
            (convTm fuel S Φ (.snoc Γ C) (fg.dsubst1Fast .zero)
              (fl.tsubstFast (.appVarSub f))
              ((M.tsubstFast .inlPSub).tsubstFast (.appVarSub f))).bind fun ok0 =>
              if !ok0 then .error .leftBoundaryMismatch
              else
                (convTm fuel S Φ (.snoc Γ C) (fg.dsubst1Fast .one)
                  (fr.tsubstFast (.appVarSub g))
                  ((M.tsubstFast .inrPSub).tsubstFast (.appVarSub g))).bind fun ok1 =>
                  if !ok1 then .error .rightBoundaryMismatch
                  else
                    finish fuel S Φ Γ expected (M.tsubst1Fast x)
        | _ => .error .notPushout
  | .coePushout A B C f g r r' b =>
      (recTy Φ.dshiftFast Γ.dshiftFast A).bind fun _ =>
      (recTy Φ.dshiftFast Γ.dshiftFast B).bind fun _ =>
      (recTy Φ.dshiftFast Γ.dshiftFast C).bind fun _ =>
      (recTm Φ.dshiftFast Γ.dshiftFast f (some (.pi C A.tshiftFast))).bind fun _ =>
      (recTm Φ.dshiftFast Γ.dshiftFast g (some (.pi C B.tshiftFast))).bind fun _ =>
      (recTm Φ Γ b (some (.pushout (A.dsubst1Fast r) (B.dsubst1Fast r) (C.dsubst1Fast r)
        (f.dsubst1Fast r) (g.dsubst1Fast r)))).bind fun _ =>
      finish fuel S Φ Γ expected
        (.pushout (A.dsubst1Fast r') (B.dsubst1Fast r') (C.dsubst1Fast r')
          (f.dsubst1Fast r') (g.dsubst1Fast r'))
  | .coeHit _ _ _ _ => .error .typeMismatch
  | .cPushout a b c f g =>
      (recTm Φ Γ a none).bind fun Ta =>
      (whnfTy fuel S Φ Γ Ta).bind fun
        | .u l1 =>
            (recTm Φ Γ b none).bind fun Tb =>
            (whnfTy fuel S Φ Γ Tb).bind fun
              | .u l2 =>
                  (recTm Φ Γ c none).bind fun Tc =>
                  (whnfTy fuel S Φ Γ Tc).bind fun
                    | .u l3 =>
                        (recTm Φ Γ f (some (.pi (.el c) (Ty.el a).tshiftFast))).bind fun _ =>
                        (recTm Φ Γ g (some (.pi (.el c) (Ty.el b).tshiftFast))).bind fun _ =>
                        finish fuel S Φ Γ expected (.u (.lmax l1 (.lmax l2 l3)))
                    | _ => .error .notUniverse
              | _ => .error .notUniverse
        | _ => .error .notUniverse

mutual
  /-- Computable AST height of a type expression (used as structural recursion bound for `checkTyWf`). -/
  def tyDepth : {d n : Nat} → Ty d n → Nat
    | _, _, .leaf _ => 1
    | _, _, .unOp _ A => tyDepth A + 1
    | _, _, .sum A B | _, _, .binder _ A B | _, _, .quot A B => max (tyDepth A) (tyDepth B) + 1
    | _, _, .pathP A a0 a1 | _, _, .id A a0 a1 => max (tyDepth A) (max (tmDepth a0) (tmDepth a1)) + 1
    | _, _, .el a => tmDepth a + 1
    | _, _, .glue _ T e B => max (tyDepth T) (max (tmDepth e) (tyDepth B)) + 1
    | _, _, .pushout A B C f g =>
        max (tyDepth A) (max (tyDepth B) (max (tyDepth C) (max (tmDepth f) (tmDepth g)))) + 1

  /-- Computable AST height of a term expression (used as structural recursion bound for `bidir`). -/
  def tmDepth : {d n : Nat} → Tm d n → Nat
    | _, _, .var _ | _, _, .const _ _ | _, _, .leaf _ | _, _, .loop _ => 1
    | _, _, .unOp _ t | _, _, .plam t | _, _, .dim1 _ t _ | _, _, .idIn _ t => tmDepth t + 1
    | _, _, .binOp _ t u | _, _, .cBinder _ t u | _, _, .split _ t _ u
    | _, _, .squash t u _ | _, _, .cQuot t u => max (tmDepth t) (tmDepth u) + 1
    | _, _, .emptyRec C t | _, _, .lam C t | _, _, .ann t C | _, _, .coeHit C _ _ t =>
        max (tyDepth C) (tmDepth t) + 1
    | _, _, .boolRec C t u0 u1 | _, _, .natRec C t u0 u1
    | _, _, .sumRec C t u0 u1 | _, _, .listRec C t u0 u1 | _, _, .s1Rec C t u0 u1
    | _, _, .truncRec C t u0 u1 =>
        max (tyDepth C) (max (tmDepth t) (max (tmDepth u0) (tmDepth u1))) + 1
    | _, _, .com A _ _ _ t b | _, _, .fhcom A _ _ _ t b | _, _, .unglue _ t A b =>
        max (tyDepth A) (max (tmDepth t) (tmDepth b)) + 1
    | _, _, .cPathP a b c | _, _, .cGlue _ a b c | _, _, .cId a b c | _, _, .triDim1 _ a b c _ =>
        max (tmDepth a) (max (tmDepth b) (tmDepth c)) + 1
    | _, _, .quotTrunc x y p q _ _ =>
        max (tmDepth x) (max (tmDepth y) (max (tmDepth p) (tmDepth q))) + 1
    | _, _, .glueTm _ U e B t a =>
        max (tyDepth U) (max (tyDepth B) (max (tmDepth e) (max (tmDepth t) (tmDepth a)))) + 1
    | _, _, .suspRec C nTerm sTerm m x | _, _, .quotRec C nTerm sTerm m x
    | _, _, .pushoutRec C nTerm sTerm m x =>
        max (tyDepth C) (max (tmDepth nTerm) (max (tmDepth sTerm) (max (tmDepth m) (tmDepth x)))) + 1
    | _, _, .idRec A a0 C dTerm e =>
        max (tyDepth A) (max (tyDepth C) (max (tmDepth a0) (max (tmDepth dTerm) (tmDepth e)))) + 1
    | _, _, .cPushout a b c f g =>
        max (tmDepth a) (max (tmDepth b) (max (tmDepth c) (max (tmDepth f) (tmDepth g)))) + 1
end

structure CheckPair where
  ty : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Ty d n → CheckOutcome Unit
  tm : ∀ {d n : Nat}, FaceCtx d → Ctx d n → Tm d n → Option (Ty d n) → CheckOutcome (Ty d n)

def checkAll (fuel : Nat) (S : Sig) : Nat → CheckPair
  | 0 => ⟨fun _ _ _ => .outOfFuel .whnf, fun _ _ _ _ => .outOfFuel .whnf⟩
  | k + 1 =>
      let prev := Feijoa.Kernel.checkAll fuel S k
      ⟨checkTyWfStep prev.ty prev.tm fuel S, bidirStep prev.ty prev.tm fuel S⟩

/-- Verify `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A type` with conversion budget `fuel`.
    Recurses via `Nat` structural fuel `tyDepth A` so both kernel `rfl`
    on concrete syntax and O(N) unfolding equations hold cleanly. -/
def checkTyWf (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A : Ty d n) : CheckOutcome Unit :=
  (Feijoa.Kernel.checkAll fuel S (tyDepth A)).ty Φ Γ A

/-- Single-pass structural bidirectional typing (`none` = infer, `some E` = check against `E`).
    When `expected = some E` and `bidir` returns `.ok T`, `T = E`. -/
def bidir (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t : Tm d n) (expected : Option (Ty d n)) : CheckOutcome (Ty d n) :=
  (Feijoa.Kernel.checkAll fuel S (tmDepth t)).tm Φ Γ t expected


/-- Synthesize a type for `t` in `(Φ, Γ)`. -/
def inferType (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    CheckOutcome (Ty d n) :=
  bidir fuel S Φ Γ t none

/-- Check `t` against well-formed type `A` in `(Φ, Γ)`. -/
def checkType (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n)
    (A : Ty d n) : CheckOutcome Unit :=
  (bidir fuel S Φ Γ t (some A)).map fun _ => ()

/-- Check a single global declaration `d` against an already verified signature `S`, with one way of
    comparing the annotations of `unglue` and `glueTm`. -/
def checkDeclWith (fuel : Nat) (S : Sig) (d : Decl) : CheckOutcome Unit :=
  if !d.lvlScoped then .error .unboundLevelVar
  else
    (checkTyWf fuel S [] .nil d.ty).bind fun _ =>
      match d.kind with
      | .defDecl body => checkType fuel S [] .nil body d.ty
      | .opaqueDecl body => checkType fuel S [] .nil body d.ty
      | .axiomDecl => .ok ()

end Algorithms

/-- The first outcome if it is `ok`, and otherwise the second. If the first ran out of fuel, a refusal
    by the second does not count, because the first may still accept with more fuel. -/
def CheckOutcome.orElse (o₁ : CheckOutcome Unit) (o₂ : Unit → CheckOutcome Unit) :
    CheckOutcome Unit :=
  match o₁ with
  | .ok _ => .ok ()
  | .error _ => o₂ ()
  | .outOfFuel s =>
      match o₂ () with
      | .ok _ => .ok ()
      | _ => .outOfFuel s

/-- Check a single global declaration `d` against an already verified signature `S`: first with the
    annotations of `unglue` and `glueTm` compared as they are written, and if that fails, after
    evaluation. Whatever the first way accepts is accepted at the cost of that way alone, and the
    second way need not accept it. -/
def checkDecl (fuel : Nat) (S : Sig) (d : Decl) : CheckOutcome Unit :=
  (checkDeclWith (cmp := .asWritten) fuel S d).orElse fun _ => checkDeclWith (cmp := .evaluated) fuel S d

/-- Verify a chronological list of declarations against an accumulator signature `acc`. -/
def checkSigAux (fuel : Nat) (acc : Sig) : List Decl → CheckOutcome Unit
  | [] => .ok ()
  | d :: ds =>
      (checkDecl fuel acc d).bind fun _ =>
      checkSigAux fuel (acc.snoc d) ds

/-- Verify an entire chronological global signature `S`. -/
def checkSig (fuel : Nat) (S : Sig) : CheckOutcome Unit :=
  checkSigAux fuel .nil S.decls.toList


end Feijoa.Kernel
