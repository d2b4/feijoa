import Feijoa.Kernel.Conv.Core

/-!
# Conversion as a counted source (`Feijoa.Kernel.Conv.Source`, issue #340, ADR-22)

`convTyWithM`/`convTmWithM`/`convNeutWithM` are the conversion checker of `Conv/Core.lean` written
once over any `MonadTick` monad, with one tick per mutual call, and every helper they reach is a
counted source: the helpers of `Conv/Helpers.lean`, the kernel reducer `whnfTyM`/`whnfTmM` (#327),
the cofibration solver `entailsDecM`/`cofEqDecM`/`faceSubstsM` (#321), the structural equality
`{Cof,Ty,Tm}.beqM`, `Sig.lookupM`, `{Ty,Tm}.lsubstM` and the substitution passes.

Each `if A = B` short circuit of the definitions is a `match` on `Ty.beqM`/`Tm.beqM`/`Cof.beqM`,
each `&&` a `match` that stops at the first `false`, and `List.isEmpty` a `match` on the list.
Production runs the sources in `Id`: `convTy`, `convTm` and `convNeut` below are those runs. The
definitions in `Conv/Core.lean` stay as the ones `Conv/{Sound,SoundTm,Mono,CodeComplete}.lean`
reason about, and `Conv/Run.lean` shows the runs equal them at every fuel (`convTy_eq`,
`convTm_eq`, `convNeut_eq`).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## Conversion -/

abbrev ConvTyFnM (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → Ty d n → m (CheckOutcome Bool)
abbrev ConvTmFnM (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → Ty d n → m (CheckOutcome Bool)
abbrev ConvNeutFnM (m : Type → Type) :=
  {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → Tm d n → m (CheckOutcome (Option (Ty d n)))

/-- `convAnd`'s source. It does constant work beyond its arguments and does not tick. -/
@[specialize] def convAndM {m : Type → Type} [Monad m] [MonadTick m] (a : m (CheckOutcome Bool))
    (b : Unit → m (CheckOutcome Bool)) : m (CheckOutcome Bool) :=
  CheckOutcome.bindM a fun ok =>
    match ok with
    | true => b ()
    | false => pure (.ok false)

/-- `convBranches`'s counted source: one step per branch, and one for the end. -/
@[specialize] def convBranchesM {m : Type → Type} [Monad m] [MonadTick m] {α : Type} :
    List α → (α → m (CheckOutcome Bool)) → m (CheckOutcome Bool)
  | [], _ => do MonadTick.tick; pure (.ok true)
  | x :: xs, f => do MonadTick.tick; convAndM (f x) fun _ => convBranchesM xs f

/-- `convNeutBool`'s source. -/
@[specialize] def convNeutBoolM {m : Type → Type} [Monad m] [MonadTick m] (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : m (CheckOutcome Bool) :=
  CheckOutcome.bindM (cneut Φ Γ t u) fun
    | some _ => pure (.ok true)
    | none => pure (.ok false)

@[specialize] def convTyDirectCoreM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (cty : ConvTyFnM m) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : m (CheckOutcome Bool) :=
  CheckOutcome.bindM (whnfTyM fuel S Φ Γ A) fun A' =>
    CheckOutcome.bindM (whnfTyM fuel S Φ Γ B) fun B' => do
      match ← A'.beqM B' with
      | true => pure (.ok true)
      | false =>
        match A', B' with
        | .sum A1 B1, .sum A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ Γ B1 B2
        | .list A1, .list A2 => cty Φ Γ A1 A2
        | .susp A1, .susp A2 => cty Φ Γ A1 A2
        | .trunc A1, .trunc A2 => cty Φ Γ A1 A2
        | .id A1 a0 b0, .id A2 a1 b1 =>
            convAndM (cty Φ Γ A1 A2) fun _ =>
              convAndM (ctm Φ Γ a0 a1 A1) fun _ =>
                ctm Φ Γ b0 b1 A1
        | .quot A1 R1, .quot A2 R2 =>
            convAndM (cty Φ Γ A1 A2) fun _ => do
              let A1' ← A1.tshiftFastM
              cty Φ (.snoc (.snoc Γ A1) A1') R1 R2
        | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2 =>
            convAndM (cty Φ Γ A1 A2) fun _ =>
              convAndM (cty Φ Γ B1 B2) fun _ =>
                convAndM (cty Φ Γ C1 C2) fun _ =>
                  convAndM (do let A1' ← A1.tshiftFastM; ctm Φ Γ f1 f2 (.pi C1 A1')) fun _ => do
                    let B1' ← B1.tshiftFastM
                    ctm Φ Γ g1 g2 (.pi C1 B1')
        | .pi A1 B1, .pi A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
        | .sigma A1 B1, .sigma A2 B2 => convAndM (cty Φ Γ A1 A2) fun _ => cty Φ (.snoc Γ A1) B1 B2
        | .pathP A1 a0 b0, .pathP A2 a1 b1 =>
            convAndM (do let Φ1 ← Φ.dshiftFastM; let Γ1 ← Γ.dshiftFastM; cty Φ1 Γ1 A1 A2) fun _ =>
              convAndM (do let T0 ← A1.dsubst1FastM .zero; ctm Φ Γ a0 a1 T0) fun _ => do
                let T1 ← A1.dsubst1FastM .one
                ctm Φ Γ b0 b1 T1
        | .u l1, .u l2 => do
            let ok ← Lvl.eqDecM l1 l2
            pure (.ok ok)
        | .glue φ1 T1 e1 B1, .glue φ2 T2 e2 B2 => do
            match ← cofEqDecM d Φ φ1 φ2 with
            | true =>
                convAndM (cty (φ1 :: Φ) Γ T1 T2) fun _ =>
                  convAndM (cty Φ Γ B1 B2) fun _ => do
                    let E ← equivTyFastM T1 B1
                    ctm (φ1 :: Φ) Γ e1 e2 E
            | false => pure (.ok false)
        | .el a1, .el a2 =>
            match a1 with
            | .split φ1 t1 ψ1 u1 =>
                convAndM (cty (φ1 :: Φ) Γ (.el t1) (.el a2)) fun _ =>
                  cty (ψ1 :: Φ) Γ (.el u1) (.el a2)
            | _ =>
                match a2 with
                | .split φ2 t2 ψ2 u2 =>
                    convAndM (cty (φ2 :: Φ) Γ (.el a1) (.el t2)) fun _ =>
                      cty (ψ2 :: Φ) Γ (.el a1) (.el u2)
                | _ => convNeutBoolM cneut Φ Γ a1 a2
        | _, _ => pure (.ok false)

@[specialize] def convTyDirectM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
    (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFnM m) (ctm ctmNoFast : ConvTmFnM m)
    (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : m (CheckOutcome Bool) :=
  match A, B with
  | .el a1, .el a2 => do
      let a1' ← stripLazyHeadM Φ a1
      let a2' ← stripLazyHeadM Φ a2
      match ← a1'.beqM a2' with
      | true => pure (.ok true)
      | false =>
          match tryFast with
          | true => do
              match ← sameFastHeadM a1' a2' with
              | true =>
                  CheckOutcome.bindM (convNeutBoolM cneut Φ Γ a1' a2') fun okFast =>
                    match okFast with
                    | true => pure (.ok true)
                    | false =>
                        convTyDirectCoreM fuel S ctyNoFast ctmNoFast cneutNoFast Φ Γ (.el a1) (.el a2)
              | false => convTyDirectCoreM fuel S cty ctm cneut Φ Γ (.el a1) (.el a2)
          | false => convTyDirectCoreM fuel S cty ctm cneut Φ Γ (.el a1) (.el a2)
  | _, _ => convTyDirectCoreM fuel S cty ctm cneut Φ Γ A B

@[specialize] def convTyStepM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
    (fuel : Nat) (S : Sig) (cty ctyNoFast : ConvTyFnM m) (ctm ctmNoFast : ConvTmFnM m)
    (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) : m (CheckOutcome Bool) := do
  match ← A.beqM B with
  | true => pure (.ok true)
  | false =>
      match Φ with
      | [] => convTyDirectM tryFast fuel S cty ctyNoFast ctm ctmNoFast cneut cneutNoFast [] Γ A B
      | φ :: Φ' => do
          let θs ← faceSubstsM d (φ :: Φ')
          convBranchesM θs fun θ => do
            let Γ1 ← Γ.dsubstFastM (.fn θ)
            let A1 ← A.dsubstFastM (.fn θ)
            let B1 ← B.dsubstFastM (.fn θ)
            cty [] Γ1 A1 B1

/-- The result of a neutral comparison whose premises `checks` decide. -/
@[specialize] def convNeutResM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (checks : m (CheckOutcome Bool)) (T : Unit → m (Ty d n)) :
    m (CheckOutcome (Option (Ty d n))) :=
  CheckOutcome.bindM checks fun ok =>
    match ok with
    | true => do let T' ← T (); pure (.ok (some T'))
    | false => pure (.ok none)

@[specialize] def convNeutCoeHitStepM {m : Type → Type} [Monad m] [MonadTick m]
    (cty : ConvTyFnM m) (ctm : ConvTmFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (H1 H2 : Ty (d + 1) n)
    (r1 r1' : Dim d) (b1 : Tm d n) (r2 r2' : Dim d) (b2 : Tm d n) :
    m (CheckOutcome (Option (Ty d n))) := do
  match ← entailsDecM d Φ (.ceq r1 r2) with
  | false => pure (.ok none)
  | true =>
  match ← entailsDecM d Φ (.ceq r1' r2') with
  | false => pure (.ok none)
  | true =>
    match H1, H2 with
    | .susp A1, .susp A2 => do
        let Φ1 ← Φ.dshiftFastM
        let Γ1 ← Γ.dshiftFastM
        convNeutResM
          (convAndM (cty Φ1 Γ1 A1 A2) fun _ => do
            let T ← A1.dsubst1FastM r1
            ctm Φ Γ b1 b2 (.susp T))
          fun _ => do let T ← A1.dsubst1FastM r1'; pure (.susp T)
    | .trunc A1, .trunc A2 => do
        let Φ1 ← Φ.dshiftFastM
        let Γ1 ← Γ.dshiftFastM
        convNeutResM
          (convAndM (cty Φ1 Γ1 A1 A2) fun _ => do
            let T ← A1.dsubst1FastM r1
            ctm Φ Γ b1 b2 (.trunc T))
          fun _ => do let T ← A1.dsubst1FastM r1'; pure (.trunc T)
    | .id A1 a01 a11, .id A2 a02 a12 => do
        let Φ1 ← Φ.dshiftFastM
        let Γ1 ← Γ.dshiftFastM
        convNeutResM
          (convAndM (cty Φ1 Γ1 A1 A2) fun _ =>
            convAndM (ctm Φ1 Γ1 a01 a02 A1) fun _ =>
              convAndM (ctm Φ1 Γ1 a11 a12 A1) fun _ => do
                let T ← A1.dsubst1FastM r1
                let x ← a01.dsubst1FastM r1
                let y ← a11.dsubst1FastM r1
                ctm Φ Γ b1 b2 (.id T x y))
          fun _ => do
            let T ← A1.dsubst1FastM r1'
            let x ← a01.dsubst1FastM r1'
            let y ← a11.dsubst1FastM r1'
            pure (.id T x y)
    | .quot A1 R1, .quot A2 R2 => do
        let Φ1 ← Φ.dshiftFastM
        let Γ1 ← Γ.dshiftFastM
        convNeutResM
          (convAndM (cty Φ1 Γ1 A1 A2) fun _ =>
            convAndM (do let A1' ← A1.tshiftFastM; cty Φ1 (.snoc (.snoc Γ1 A1) A1') R1 R2) fun _ => do
              let T ← A1.dsubst1FastM r1
              let R ← R1.dsubst1FastM r1
              ctm Φ Γ b1 b2 (.quot T R))
          fun _ => do
            let T ← A1.dsubst1FastM r1'
            let R ← R1.dsubst1FastM r1'
            pure (.quot T R)
    | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2 => do
        let Φ1 ← Φ.dshiftFastM
        let Γ1 ← Γ.dshiftFastM
        convNeutResM
          (convAndM (cty Φ1 Γ1 A1 A2) fun _ =>
            convAndM (cty Φ1 Γ1 B1 B2) fun _ =>
              convAndM (cty Φ1 Γ1 C1 C2) fun _ =>
                convAndM (do let A1' ← A1.tshiftFastM; ctm Φ1 Γ1 f1 f2 (.pi C1 A1')) fun _ =>
                  convAndM (do let B1' ← B1.tshiftFastM; ctm Φ1 Γ1 g1 g2 (.pi C1 B1')) fun _ => do
                    let A ← A1.dsubst1FastM r1
                    let B ← B1.dsubst1FastM r1
                    let C ← C1.dsubst1FastM r1
                    let f ← f1.dsubst1FastM r1
                    let g ← g1.dsubst1FastM r1
                    ctm Φ Γ b1 b2 (.pushout A B C f g))
          fun _ => do
            let A ← A1.dsubst1FastM r1'
            let B ← B1.dsubst1FastM r1'
            let C ← C1.dsubst1FastM r1'
            let f ← f1.dsubst1FastM r1'
            let g ← g1.dsubst1FastM r1'
            pure (.pushout A B C f g)
    | _, _ => pure (.ok none)

/-- The motive at `t`, the result of most eliminator comparisons. -/
@[specialize] def convNeutMotiveM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (checks : m (CheckOutcome Bool)) (C : Ty d (n + 1)) (t : Tm d n) :
    m (CheckOutcome (Option (Ty d n))) :=
  convNeutResM checks fun _ => C.tsubst1FastM t

@[specialize] def convNeutStepM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (cty : ConvTyFnM m) (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) : m (CheckOutcome (Option (Ty d n))) :=
  match t with
  | .var x =>
      match u with
      | .var y =>
          if x.val = y.val then do
            let T ← Γ.lookupFastM x
            pure (.ok (some T))
          else pure (.ok none)
      | _ => pure (.ok none)
  | .const c1 ls1 =>
      match u with
      | .const c2 ls2 =>
          if c1 = c2 then do
            match ← S.lookupM c1 with
            | some decl => do
                match ← lvlListLenEqM ls1 decl.levelParams with
                | true => do
                    match ← Lvl.listEqDecM ls1 ls2 with
                    | true => do
                        let T ← decl.ty.lsubstM ls1
                        let T1 ← T.closedShiftFastM
                        pure (.ok (some T1))
                    | false => pure (.ok none)
                | false => pure (.ok none)
            | none => pure (.ok none)
          else pure (.ok none)
      | _ => pure (.ok none)
  | .app f1 u1 =>
      match u with
      | .app f2 u2 =>
          CheckOutcome.bindM (cneut Φ Γ f1 f2) fun
            | some Tf =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Tf) fun
                  | .pi Dom Cod => convNeutMotiveM (ctm Φ Γ u1 u2 Dom) Cod u1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .fst p1 =>
      match u with
      | .fst p2 =>
          CheckOutcome.bindM (cneut Φ Γ p1 p2) fun
            | some Tp =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Tp) fun
                  | .sigma Dom _ => pure (.ok (some Dom))
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .snd p1 =>
      match u with
      | .snd p2 =>
          CheckOutcome.bindM (cneut Φ Γ p1 p2) fun
            | some Tp =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Tp) fun
                  | .sigma _ Cod => do
                      let T ← Cod.tsubst1FastM (.fst p1)
                      pure (.ok (some T))
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .papp p1 r1 =>
      match u with
      | .papp p2 r2 => do
          match ← entailsDecM d Φ (.ceq r1 r2) with
          | true =>
              CheckOutcome.bindM (cneut Φ Γ p1 p2) fun
                | some Tp =>
                    CheckOutcome.bindM (whnfTyM fuel S Φ Γ Tp) fun
                      | .pathP Body _ _ => do
                          let T ← Body.dsubst1FastM r1
                          pure (.ok (some T))
                      | _ => pure (.ok none)
                | none => pure (.ok none)
          | false => pure (.ok none)
      | _ => pure (.ok none)
  | .emptyRec C1 t1 =>
      match u with
      | .emptyRec C2 t2 =>
          convNeutMotiveM (convAndM (cty Φ (.snoc Γ .empty) C1 C2) fun _ => ctm Φ Γ t1 t2 .empty) C1 t1
      | _ => pure (.ok none)
  | .boolRec C1 t1 u0 v0 =>
      match u with
      | .boolRec C2 t2 u1 v1 =>
          convNeutMotiveM
            (convAndM (cty Φ (.snoc Γ .bool) C1 C2) fun _ =>
              convAndM (ctm Φ Γ t1 t2 .bool) fun _ =>
                convAndM (do let T ← C1.tsubst1FastM .true; ctm Φ Γ u0 u1 T) fun _ => do
                  let T ← C1.tsubst1FastM .false
                  ctm Φ Γ v0 v1 T)
            C1 t1
      | _ => pure (.ok none)
  | .natRec C1 z1 s1 t1 =>
      match u with
      | .natRec C2 z2 s2 t2 =>
          convNeutMotiveM
            (convAndM (cty Φ (.snoc Γ .nat) C1 C2) fun _ =>
              convAndM (do let T ← C1.tsubst1FastM .zero; ctm Φ Γ z1 z2 T) fun _ =>
                convAndM (do
                    let T ← C1.tsubstFastM .natStep
                    ctm Φ (.snoc (.snoc Γ .nat) C1) s1 s2 T) fun _ =>
                  ctm Φ Γ t1 t2 .nat)
            C1 t1
      | _ => pure (.ok none)
  | .sumRec C1 u1 v1 t1 =>
      match u with
      | .sumRec C2 u2 v2 t2 =>
          CheckOutcome.bindM (cneut Φ Γ t1 t2) fun
            | some Ts =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Ts) fun
                  | .sum A1 B1 =>
                      convNeutMotiveM
                        (convAndM (cty Φ (.snoc Γ (.sum A1 B1)) C1 C2) fun _ =>
                          convAndM (do let T ← C1.tsubstFastM .inlSub; ctm Φ (.snoc Γ A1) u1 u2 T) fun _ => do
                            let T ← C1.tsubstFastM .inrSub
                            ctm Φ (.snoc Γ B1) v1 v2 T)
                        C1 t1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .listRec C1 z1 c1 xs1 =>
      match u with
      | .listRec C2 z2 c2 xs2 =>
          CheckOutcome.bindM (cneut Φ Γ xs1 xs2) fun
            | some Ts =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Ts) fun
                  | .list A0 =>
                      convNeutMotiveM
                        (convAndM (cty Φ (.snoc Γ (.list A0)) C1 C2) fun _ =>
                          convAndM (do let T ← C1.tsubst1FastM .nil; ctm Φ Γ z1 z2 T) fun _ => do
                            let A0' ← A0.tshiftFastM
                            let CM ← C1.listMotiveFastM
                            let T ← C1.tsubstFastM .listStep
                            ctm Φ (.snoc (.snoc (.snoc Γ A0) (.list A0')) CM) c1 c2 T)
                        C1 xs1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .s1Rec C1 b1 l1 x1 =>
      match u with
      | .s1Rec C2 b2 l2 x2 =>
          convNeutMotiveM
            (convAndM (cty Φ (.snoc Γ .s1) C1 C2) fun _ =>
              convAndM (do let T ← C1.tsubst1FastM .base; ctm Φ Γ b1 b2 T) fun _ =>
                convAndM (do
                    let Φ1 ← Φ.dshiftFastM
                    let Γ1 ← Γ.dshiftFastM
                    let C1' ← C1.dshiftFastM
                    let T ← C1'.tsubst1FastM (.loop (.var 0))
                    ctm Φ1 Γ1 l1 l2 T) fun _ =>
                  ctm Φ Γ x1 x2 .s1)
            C1 x1
      | _ => pure (.ok none)
  | .suspRec C1 n1 s1 m1 x1 =>
      match u with
      | .suspRec C2 n2 s2 m2 x2 =>
          CheckOutcome.bindM (cneut Φ Γ x1 x2) fun
            | some Ts =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Ts) fun
                  | .susp A0 =>
                      convNeutMotiveM
                        (convAndM (cty Φ (.snoc Γ (.susp A0)) C1 C2) fun _ =>
                          convAndM (do let T ← C1.tsubst1FastM .north; ctm Φ Γ n1 n2 T) fun _ =>
                            convAndM (do let T ← C1.tsubst1FastM .south; ctm Φ Γ s1 s2 T) fun _ => do
                              let Φ1 ← Φ.dshiftFastM
                              let Γ1 ← Γ.dshiftFastM
                              let A0' ← A0.dshiftFastM
                              let C1' ← C1.dshiftFastM
                              let T ← C1'.tsubstFastM .suspMerid
                              ctm Φ1 (.snoc Γ1 A0') m1 m2 T)
                        C1 x1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .truncRec C1 f1 sq1 x1 =>
      match u with
      | .truncRec C2 f2 sq2 x2 =>
          CheckOutcome.bindM (cneut Φ Γ x1 x2) fun
            | some Ts =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Ts) fun
                  | .trunc A0 =>
                      convNeutMotiveM
                        (convAndM (cty Φ (.snoc Γ (.trunc A0)) C1 C2) fun _ =>
                          convAndM (do let T ← C1.tsubstFastM .inTruncSub; ctm Φ (.snoc Γ A0) f1 f2 T) fun _ => do
                            let T ← truncSqTyFastM A0 C1
                            ctm Φ Γ sq1 sq2 T)
                        C1 x1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .idRec A1 a01 C1 d1 e1 =>
      match u with
      | .idRec A2 a02 C2 d2 e2 =>
          CheckOutcome.bindM (cneut Φ Γ e1 e2) fun
            | some Te =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Te) fun
                  | .id _ _ a1 =>
                      convNeutResM
                        (convAndM (cty Φ Γ A1 A2) fun _ =>
                          convAndM (ctm Φ Γ a01 a02 A1) fun _ =>
                            convAndM (do
                                let A1' ← A1.tshiftFastM
                                let a01' ← a01.tshiftFastM
                                cty Φ (.snoc (.snoc Γ A1) (.id A1' a01' (.var 0))) C1 C2) fun _ => do
                              let r ← Tm.reflIdFastM a01
                              let T ← C1.tsubst2FastM a01 r
                              ctm Φ Γ d1 d2 T)
                        fun _ => C1.tsubst2FastM a1 e1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .quotRec C1 f1 eq1 tr1 x1 =>
      match u with
      | .quotRec C2 f2 eq2 tr2 x2 =>
          CheckOutcome.bindM (cneut Φ Γ x1 x2) fun
            | some Tx =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Tx) fun
                  | .quot A0 R0 =>
                      convNeutMotiveM
                        (convAndM (cty Φ (.snoc Γ (.quot A0 R0)) C1 C2) fun _ =>
                          convAndM (do let T ← C1.tsubstFastM .quotInSub; ctm Φ (.snoc Γ A0) f1 f2 T) fun _ =>
                            convAndM (do let T ← quotEqTyFastM A0 R0 C1 f1; ctm Φ Γ eq1 eq2 T) fun _ => do
                              let T ← quotSetTyFastM A0 R0 C1
                              ctm Φ Γ tr1 tr2 T)
                        C1 x1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .pushoutRec M1 fl1 fr1 fg1 x1 =>
      match u with
      | .pushoutRec M2 fl2 fr2 fg2 x2 =>
          CheckOutcome.bindM (cneut Φ Γ x1 x2) fun
            | some Tx =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ Tx) fun
                  | .pushout A0 B0 C0 f0 g0 =>
                      convNeutMotiveM
                        (convAndM (cty Φ (.snoc Γ (.pushout A0 B0 C0 f0 g0)) M1 M2) fun _ =>
                          convAndM (do let T ← M1.tsubstFastM .inlPSub; ctm Φ (.snoc Γ A0) fl1 fl2 T) fun _ =>
                            convAndM (do let T ← M1.tsubstFastM .inrPSub; ctm Φ (.snoc Γ B0) fr1 fr2 T) fun _ => do
                              let Φ1 ← Φ.dshiftFastM
                              let Γ1 ← Γ.dshiftFastM
                              let C0' ← C0.dshiftFastM
                              let M1' ← M1.dshiftFastM
                              let f0d ← f0.dshiftFastM
                              let f0' ← f0d.tshiftFastM
                              let g0d ← g0.dshiftFastM
                              let g0' ← g0d.tshiftFastM
                              let T ← M1'.tsubstFastM (.replace0 (.glueP f0' g0' (.var 0) (.var 0)))
                              ctm Φ1 (.snoc Γ1 C0') fg1 fg2 T)
                        M1 x1
                  | _ => pure (.ok none)
            | none => pure (.ok none)
      | _ => pure (.ok none)
  | .coeHit H1 r1 r1' b1 =>
      match u with
      | .coeHit H2 r2 r2' b2 => convNeutCoeHitStepM cty ctm Φ Γ H1 H2 r1 r1' b1 r2 r2' b2
      | _ => pure (.ok none)
  | .com A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .com A2 r2 r2' φ2 t2 b2 => do
          match ← entailsDecM d Φ (.ceq r1 r2) with
          | false => pure (.ok none)
          | true =>
          match ← entailsDecM d Φ (.ceq r1' r2') with
          | false => pure (.ok none)
          | true =>
          match ← cofEqDecM d Φ φ1 φ2 with
          | false => pure (.ok none)
          | true => do
              let Φ1 ← Φ.dshiftFastM
              let Γ1 ← Γ.dshiftFastM
              convNeutResM
                (convAndM (cty Φ1 Γ1 A1 A2) fun _ =>
                  convAndM (do let φ1' ← φ1.dshiftFastM; ctm (φ1' :: Φ1) Γ1 t1 t2 A1) fun _ => do
                    let T ← A1.dsubst1FastM r1
                    ctm Φ Γ b1 b2 T)
                fun _ => A1.dsubst1FastM r1'
      | _ => pure (.ok none)
  | .fhcom A1 r1 r1' φ1 t1 b1 =>
      match u with
      | .fhcom A2 r2 r2' φ2 t2 b2 => do
          match ← entailsDecM d Φ (.ceq r1 r2) with
          | false => pure (.ok none)
          | true =>
          match ← entailsDecM d Φ (.ceq r1' r2') with
          | false => pure (.ok none)
          | true =>
          match ← cofEqDecM d Φ φ1 φ2 with
          | false => pure (.ok none)
          | true =>
              convNeutResM
                (convAndM (cty Φ Γ A1 A2) fun _ =>
                  convAndM (do
                      let φ1' ← φ1.dshiftFastM
                      let Φ1 ← Φ.dshiftFastM
                      let Γ1 ← Γ.dshiftFastM
                      let A1' ← A1.dshiftFastM
                      ctm (φ1' :: Φ1) Γ1 t1 t2 A1') fun _ =>
                    ctm Φ Γ b1 b2 A1)
                fun _ => pure A1
      | _ => pure (.ok none)
  | .unglue φ1 e1 B1 g1 =>
      match u with
      | .unglue φ2 e2 B2 g2 => do
          match ← andM (φ1.beqM φ2) fun _ => andM (e1.beqM e2) fun _ => B1.beqM B2 with
          | true =>
              CheckOutcome.bindM (cneut Φ Γ g1 g2) fun
                | some _ => pure (.ok (some B1))
                | none => pure (.ok none)
          | false => pure (.ok none)
      | _ => pure (.ok none)
  | _ => pure (.ok none)

/-- The level of each side of a two-part universe code, compared, and the parts converted:
    the shape `convTmCanonCore` repeats for `cSum`, `cPi`, `cSigma` and `cQuot`. `Γa`/`Γb` are
    the contexts of the second parts. -/
@[specialize] def convCode2M {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m) {d n n' : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (l : Lvl) (a1 a2 : Tm d n) (Γ1 Γ2 : Ctx d n') (b1 b2 : Tm d n') :
    m (CheckOutcome Bool) :=
  CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a1) fun
    | none => convNeutBoolM cneut Φ Γ t u
    | some k1 =>
        CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a2) fun
          | none => convNeutBoolM cneut Φ Γ t u
          | some k1' =>
              CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ1 b1) fun
                | none => convNeutBoolM cneut Φ Γ t u
                | some k2 =>
                    CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ2 b2) fun
                      | none => convNeutBoolM cneut Φ Γ t u
                      | some k2' => do
                          match ← andM (Lvl.eqDecM k1 k1') fun _ =>
                              andM (Lvl.eqDecM k2 k2') fun _ => Lvl.eqDecM (.lmax k1 k2) l with
                          | true => convAndM (ctm Φ Γ a1 a2 (.u k1)) fun _ => ctm Φ Γ1 b1 b2 (.u k2)
                          | false => pure (.ok false)

@[specialize] def convTmCanonCoreM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  match A with
  | .bool =>
      match t with
      | .true => match u with | .true => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .false => match u with | .false => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .nat =>
      match natCanon t with
      | .zero =>
          match natCanon u with
          | .zero => pure (.ok true)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .succ k1 =>
          match natCanon u with
          | .succ k2 => ctm Φ Γ k1 k2 .nat
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .sum A1 A2 =>
      match t with
      | .inl a1 => match u with | .inl a2 => ctm Φ Γ a1 a2 A1 | _ => convNeutBoolM cneut Φ Γ t u
      | .inr b1 => match u with | .inr b2 => ctm Φ Γ b1 b2 A2 | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .list A1 =>
      match t with
      | .nil => match u with | .nil => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .cons h1 t1 =>
          match u with
          | .cons h2 t2 => convAndM (ctm Φ Γ h1 h2 A1) fun _ => ctm Φ Γ t1 t2 (.list A1)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .s1 =>
      match t with
      | .base => match u with | .base => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .loop r1 =>
          match u with
          | .loop r2 => do
              match ← entailsDecM d Φ (.ceq r1 r2) with
              | true => pure (.ok true)
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .susp A1 =>
      match t with
      | .north => match u with | .north => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .south => match u with | .south => pure (.ok true) | _ => convNeutBoolM cneut Φ Γ t u
      | .merid a1 r1 =>
          match u with
          | .merid a2 r2 => do
              match ← entailsDecM d Φ (.ceq r1 r2) with
              | true => ctm Φ Γ a1 a2 A1
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .trunc A1 =>
      match t with
      | .inTrunc a1 =>
          match u with
          | .inTrunc a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .squash x1 y1 r1 =>
          match u with
          | .squash x2 y2 r2 => do
              match ← entailsDecM d Φ (.ceq r1 r2) with
              | true => convAndM (ctm Φ Γ x1 x2 (.trunc A1)) fun _ => ctm Φ Γ y1 y2 (.trunc A1)
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .id A1 a0 a1 =>
      match t with
      | .idIn φ1 p1 =>
          match u with
          | .idIn φ2 p2 => do
              match ← cofEqDecM d Φ φ1 φ2 with
              | true => do
                  let A1' ← A1.dshiftFastM
                  ctm Φ Γ p1 p2 (.pathP A1' a0 a1)
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .quot A1 R1 =>
      match t with
      | .quotIn a1 =>
          match u with
          | .quotIn a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .quotEq a01 a11 rel1 r1 =>
          match u with
          | .quotEq a02 a12 rel2 r2 => do
              match ← entailsDecM d Φ (.ceq r1 r2) with
              | true =>
                  convAndM (ctm Φ Γ a01 a02 A1) fun _ =>
                    convAndM (ctm Φ Γ a11 a12 A1) fun _ => do
                      let T ← R1.tsubst2FastM a01 a11
                      ctm Φ Γ rel1 rel2 T
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .quotTrunc x1 y1 p1 q1 r1 s1 =>
          match u with
          | .quotTrunc x2 y2 p2 q2 r2 s2 => do
              match ← andM (entailsDecM d Φ (.ceq r1 r2)) fun _ => entailsDecM d Φ (.ceq s1 s2) with
              | true =>
                  convAndM (ctm Φ Γ x1 x2 (.quot A1 R1)) fun _ =>
                    convAndM (ctm Φ Γ y1 y2 (.quot A1 R1)) fun _ =>
                      convAndM (do
                          let Q ← (Ty.quot A1 R1).dshiftFastM
                          ctm Φ Γ p1 p2 (.pathP Q x1 y1)) fun _ => do
                        let Q ← (Ty.quot A1 R1).dshiftFastM
                        ctm Φ Γ q1 q2 (.pathP Q x1 y1)
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .pushout A1 B1 C1 _ _ =>
      match t with
      | .inlP a1 =>
          match u with
          | .inlP a2 => ctm Φ Γ a1 a2 A1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .inrP b1 =>
          match u with
          | .inrP b2 => ctm Φ Γ b1 b2 B1
          | _ => convNeutBoolM cneut Φ Γ t u
      | .glueP _ _ c1 r1 =>
          match u with
          | .glueP _ _ c2 r2 => do
              match ← entailsDecM d Φ (.ceq r1 r2) with
              | true => ctm Φ Γ c1 c2 C1
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | .u l =>
      match t with
      | .cEmpty l1 =>
          match u with
          | .cEmpty l2 => do let ok ← Lvl.eqDecM l1 l2; pure (.ok ok)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cUnit l1 =>
          match u with
          | .cUnit l2 => do let ok ← Lvl.eqDecM l1 l2; pure (.ok ok)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cBool l1 =>
          match u with
          | .cBool l2 => do let ok ← Lvl.eqDecM l1 l2; pure (.ok ok)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cNat l1 =>
          match u with
          | .cNat l2 => do let ok ← Lvl.eqDecM l1 l2; pure (.ok ok)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cU l1 j1 =>
          match u with
          | .cU l2 j2 => do
              let ok ← andM (Lvl.eqDecM l1 l2) fun _ => Lvl.eqDecM j1 j2
              pure (.ok ok)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cSum a1 b1 =>
          match u with
          | .cSum a2 b2 => convCode2M fuel S ctm cneut Φ Γ t u l a1 a2 Γ Γ b1 b2
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cPi a1 b1 =>
          match u with
          | .cPi a2 b2 =>
              convCode2M fuel S ctm cneut Φ Γ t u l a1 a2 (.snoc Γ (.el a1)) (.snoc Γ (.el a2)) b1 b2
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cSigma a1 b1 =>
          match u with
          | .cSigma a2 b2 =>
              convCode2M fuel S ctm cneut Φ Γ t u l a1 a2 (.snoc Γ (.el a1)) (.snoc Γ (.el a2)) b1 b2
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cPathP a1 u0 v0 =>
          match u with
          | .cPathP a2 u1 v1 =>
              convAndM (do
                  let Φ1 ← Φ.dshiftFastM
                  let Γ1 ← Γ.dshiftFastM
                  ctm Φ1 Γ1 a1 a2 (.u l)) fun _ =>
                convAndM (do let a ← a1.dsubst1FastM .zero; ctm Φ Γ u0 u1 (.el a)) fun _ => do
                  let a ← a1.dsubst1FastM .one
                  ctm Φ Γ v0 v1 (.el a)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cGlue φ1 t1 e1 b1 =>
          match u with
          | .cGlue φ2 t2 e2 b2 => do
              match ← cofEqDecM d Φ φ1 φ2 with
              | true =>
                  convAndM (ctm (φ1 :: Φ) Γ t1 t2 (.u l)) fun _ =>
                    convAndM (ctm Φ Γ b1 b2 (.u l)) fun _ => do
                      let E ← equivTyFastM (.el t1) (.el b1)
                      ctm (φ1 :: Φ) Γ e1 e2 E
              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cList a1 =>
          match u with
          | .cList a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cS1 l1 =>
          match u with
          | .cS1 l2 => do let ok ← Lvl.eqDecM l1 l2; pure (.ok ok)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cSusp a1 =>
          match u with
          | .cSusp a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cTrunc a1 =>
          match u with
          | .cTrunc a2 => ctm Φ Γ a1 a2 (.u l)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cId a1 u0 v0 =>
          match u with
          | .cId a2 u1 v1 =>
              convAndM (ctm Φ Γ a1 a2 (.u l)) fun _ =>
                convAndM (ctm Φ Γ u0 u1 (.el a1)) fun _ =>
                  ctm Φ Γ v0 v1 (.el a1)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cQuot a1 r1 =>
          match u with
          | .cQuot a2 r2 => do
              let A1 ← (Ty.el a1).tshiftFastM
              let A2 ← (Ty.el a2).tshiftFastM
              convCode2M fuel S ctm cneut Φ Γ t u l a1 a2 (.snoc (.snoc Γ (.el a1)) A1)
                (.snoc (.snoc Γ (.el a2)) A2) r1 r2
          | _ => convNeutBoolM cneut Φ Γ t u
      | .cPushout a1 b1 c1 f1 g1 =>
          match u with
          | .cPushout a2 b2 c2 f2 g2 =>
              CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a1) fun
                | none => convNeutBoolM cneut Φ Γ t u
                | some k1 =>
                    CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a2) fun
                      | none => convNeutBoolM cneut Φ Γ t u
                      | some k1' =>
                          CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ b1) fun
                            | none => convNeutBoolM cneut Φ Γ t u
                            | some k2 =>
                                CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ b2) fun
                                  | none => convNeutBoolM cneut Φ Γ t u
                                  | some k2' =>
                                      CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ c1) fun
                                        | none => convNeutBoolM cneut Φ Γ t u
                                        | some k3 =>
                                            CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ c2) fun
                                              | none => convNeutBoolM cneut Φ Γ t u
                                              | some k3' => do
                                                  match ← andM (Lvl.eqDecM k1 k1') fun _ =>
                                                      andM (Lvl.eqDecM k2 k2') fun _ =>
                                                        andM (Lvl.eqDecM k3 k3') fun _ =>
                                                          Lvl.eqDecM (.lmax k1 (.lmax k2 k3)) l with
                                                  | true =>
                                                      convAndM (ctm Φ Γ a1 a2 (.u k1)) fun _ =>
                                                        convAndM (ctm Φ Γ b1 b2 (.u k2)) fun _ =>
                                                          convAndM (ctm Φ Γ c1 c2 (.u k3)) fun _ =>
                                                            convAndM (do
                                                                let A ← (Ty.el a1).tshiftFastM
                                                                ctm Φ Γ f1 f2 (.pi (.el c1) A)) fun _ => do
                                                              let B ← (Ty.el b1).tshiftFastM
                                                              ctm Φ Γ g1 g2 (.pi (.el c1) B)
                                                  | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | .lift a1 =>
          match u with
          | .lift a2 =>
              match l with
              | .succ k => ctm Φ Γ a1 a2 (.u k)
              | _ =>
                  CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a1) fun
                    | none => convNeutBoolM cneut Φ Γ t u
                    | some k1 =>
                        CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a2) fun
                          | none => convNeutBoolM cneut Φ Γ t u
                          | some k2 => do
                              match ← andM (Lvl.eqDecM k1 k2) fun _ => Lvl.eqDecM (.succ k1) l with
                              | true => ctm Φ Γ a1 a2 (.u k1)
                              | false => pure (.ok false)
          | _ => convNeutBoolM cneut Φ Γ t u
      | _ => convNeutBoolM cneut Φ Γ t u
  | _ => convNeutBoolM cneut Φ Γ t u

@[specialize] def convTmCanonM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) := do
  match ← t.beqM u with
  | true => pure (.ok true)
  | false =>
      match t with
      | .split φ1 t1 ψ1 u1 =>
          convAndM (ctm (φ1 :: Φ) Γ t1 u A) fun _ => ctm (ψ1 :: Φ) Γ u1 u A
      | _ =>
          match u with
          | .split φ2 t2 ψ2 u2 =>
              convAndM (ctm (φ2 :: Φ) Γ t t2 A) fun _ => ctm (ψ2 :: Φ) Γ t u2 A
          | _ => convTmCanonCoreM fuel S ctm cneut Φ Γ t u A

@[specialize] def convTmLazyM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A' : Ty d n) : m (CheckOutcome Bool) :=
  CheckOutcome.bindM (whnfTmM fuel false S Φ Γ t) fun t1 =>
    CheckOutcome.bindM (whnfTmM fuel false S Φ Γ u) fun u1 => do
      match ← t1.beqM u1 with
      | true => pure (.ok true)
      | false =>
          CheckOutcome.bindM (whnfTmM fuel true S Φ Γ t1) fun t2 =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ u1) fun u2 =>
              convTmCanonM fuel S ctm cneut Φ Γ t2 u2 A'

/-- The evaluator half of `convNatLit`, run when a literal occurs on either side. -/
@[specialize] def convNatLitEvalM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat)
    (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (k : Unit → m (CheckOutcome Bool)) : m (CheckOutcome Bool) :=
  CheckOutcome.bindM (evalNatLitM fuel S Φ Γ t) fun
    | some a =>
        CheckOutcome.bindM (evalNatLitM fuel S Φ Γ u) fun
          | some b => pure (.ok (if a = b then true else false))
          | none => k ()
    | none => k ()

/-- `convNatLit`'s counted source. -/
@[specialize] def convNatLitM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
    (k : Unit → m (CheckOutcome Bool)) : m (CheckOutcome Bool) := do
  match ← hasLitArgM t with
  | true => convNatLitEvalM fuel S Φ Γ t u k
  | false =>
      match ← hasLitArgM u with
      | true => convNatLitEvalM fuel S Φ Γ t u k
      | false => k ()

@[specialize] def convTmDirectCoreM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) :=
  CheckOutcome.bindM (whnfTyM fuel S Φ Γ A) fun A' =>
    match A' with
    | .unit => pure (.ok true)
    | .pi Dom Cod => do
        let t1 ← t.tshiftFastM
        let u1 ← u.tshiftFastM
        ctm Φ (.snoc Γ Dom) (.app t1 (.var 0)) (.app u1 (.var 0)) Cod
    | .sigma Dom Cod =>
        convAndM (ctm Φ Γ (.fst t) (.fst u) Dom) fun _ => do
          let T ← Cod.tsubst1FastM (.fst t)
          ctm Φ Γ (.snd t) (.snd u) T
    | .pathP Body _ _ => do
        let Φ1 ← Φ.dshiftFastM
        let Γ1 ← Γ.dshiftFastM
        let t1 ← t.dshiftFastM
        let u1 ← u.dshiftFastM
        ctm Φ1 Γ1 (.papp t1 (.var 0)) (.papp u1 (.var 0)) Body
    | .glue φ T e B =>
        convAndM (ctm (φ :: Φ) Γ t u T) fun _ =>
          ctm Φ Γ (.unglue φ e B t) (.unglue φ e B u) B
    | .nat =>
        convNatLitM fuel S Φ Γ t u
          (fun _ => convTmLazyM fuel S ctm cneut Φ Γ t u .nat)
    | .empty | .bool | .sum _ _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _
    | .pushout _ _ _ _ _ | .u _ | .el _ =>
        convTmLazyM fuel S ctm cneut Φ Γ t u A'

/-- The unfolding half of `convTmDirect`: unfold the head constant with the larger index, or
    compare directly. -/
@[specialize] def convTmUnfoldM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    (ctm : ConvTmFnM m) (cneut : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t0 u0 : Tm d n) (A : Ty d n) :
    m (CheckOutcome Bool) := do
  let o1 ← unfoldConstHeadOnceM S t0
  let o2 ← unfoldConstHeadOnceM S u0
  match o1, o2 with
  | some (c1, t1), some (c2, u1) =>
      if c2 < c1 then ctm Φ Γ t1 u0 A
      else if c1 < c2 then ctm Φ Γ t0 u1 A
      else convTmDirectCoreM fuel S ctm cneut Φ Γ t0 u0 A
  | _, _ => convTmDirectCoreM fuel S ctm cneut Φ Γ t0 u0 A

@[specialize] def convTmDirectM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
    (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFnM m) (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) := do
  let t0 ← stripLazyHeadM Φ t
  let u0 ← stripLazyHeadM Φ u
  match ← t0.beqM u0 with
  | true => pure (.ok true)
  | false =>
      match tryFast with
      | true => do
          match ← sameFastHeadM t0 u0 with
          | true =>
              CheckOutcome.bindM (convNeutBoolM cneut Φ Γ t0 u0) fun okFast =>
                match okFast with
                | true => pure (.ok true)
                | false => convTmDirectCoreM fuel S ctmNoFast cneutNoFast Φ Γ t0 u0 A
          | false => convTmUnfoldM fuel S ctm cneut Φ Γ t0 u0 A
      | false => convTmUnfoldM fuel S ctm cneut Φ Γ t0 u0 A

@[specialize] def convTmStepM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
    (fuel : Nat) (S : Sig) (ctm ctmNoFast : ConvTmFnM m) (cneut cneutNoFast : ConvNeutFnM m)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) (A : Ty d n) : m (CheckOutcome Bool) := do
  match ← t.beqM u with
  | true => pure (.ok true)
  | false =>
      match Φ with
      | [] => convTmDirectM tryFast fuel S ctm ctmNoFast cneut cneutNoFast [] Γ t u A
      | φ :: Φ' => do
          let θs ← faceSubstsM d (φ :: Φ')
          convBranchesM θs fun θ => do
            let Γ1 ← Γ.dsubstFastM (.fn θ)
            let t1 ← t.dsubstFastM (.fn θ)
            let u1 ← u.dsubstFastM (.fn θ)
            let A1 ← A.dsubstFastM (.fn θ)
            ctm [] Γ1 t1 u1 A1

/-! ## The fuel recursion -/

mutual
  /-- `convTyWith`'s counted source: one step per call. -/
  @[specialize] def convTyWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
      (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A B : Ty d n) :
      m (CheckOutcome Bool) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convTyStepM tryFast fuel S
          (convTyWithM tryFast fuel S) (convTyWithM false fuel S)
          (convTmWithM tryFast fuel S) (convTmWithM false fuel S)
          (convNeutWithM tryFast fuel S) (convNeutWithM false fuel S) Φ Γ A B
  termination_by structural fuel

  /-- `convTmWith`'s counted source: one step per call. -/
  @[specialize] def convTmWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
      (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n)
      (A : Ty d n) : m (CheckOutcome Bool) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convTmStepM tryFast fuel S
          (convTmWithM tryFast fuel S) (convTmWithM false fuel S)
          (convNeutWithM tryFast fuel S) (convNeutWithM false fuel S) Φ Γ t u A
  termination_by structural fuel

  /-- `convNeutWith`'s counted source: one step per call. -/
  @[specialize] def convNeutWithM {m : Type → Type} [Monad m] [MonadTick m] (tryFast : Bool)
      (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t u : Tm d n) :
      m (CheckOutcome (Option (Ty d n))) := do
    MonadTick.tick
    match fuel with
    | 0 => pure (.outOfFuel .conv)
    | fuel + 1 =>
        convNeutStepM fuel S (convTyWithM tryFast fuel S) (convTmWithM tryFast fuel S)
          (convNeutWithM tryFast fuel S) Φ Γ t u
  termination_by structural fuel
end

/-- Fuel-bounded judgmental type conversion `S ∣ Ψ ∣ Φ ∣ Γ ⊢ A ≡ B`: what production runs, the
    `Id` run of `convTyWithM` (`convTy_eq`, `Conv/Run.lean`). -/
def convTy (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (A B : Ty d n) : CheckOutcome Bool :=
  Id.run (convTyWithM true fuel S Φ Γ A B)

/-- Fuel-bounded type-directed judgmental term conversion `S ∣ Ψ ∣ Φ ∣ Γ ⊢ t ≡ u : A`: the `Id`
    run of `convTmWithM` (`convTm_eq`). -/
def convTm (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) (A : Ty d n) : CheckOutcome Bool :=
  Id.run (convTmWithM true fuel S Φ Γ t u A)

/-- Fuel-bounded structural neutral comparison returning the shared synthesized type: the `Id`
    run of `convNeutWithM` (`convNeut_eq`). -/
def convNeut (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n)
    (t u : Tm d n) : CheckOutcome (Option (Ty d n)) :=
  Id.run (convNeutWithM true fuel S Φ Γ t u)

end Feijoa.Kernel
