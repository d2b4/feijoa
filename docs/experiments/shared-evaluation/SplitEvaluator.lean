import Feijoa.Kernel.Eval.Base
/-! `Kernel.whnfTy` and `Kernel.whnfTm` before they were split into `stepTy`, `stepTm` and `elimTm`,
copied from `16c9a69`, and the proof that the split did not change them. -/
set_option linter.unusedSimpArgs false
namespace Feijoa.Kernel.Before
open Feijoa.Syntax
variable [cmp : GlueCmp]

mutual
  /-- Fuel-bounded face-aware weak-head normalizer for `F3` types.
      Decodes `El` on canonical universe codes (`cEmpty`..`cGlue`, `lift`)
      and reduces `Glue φ T e B` to `T` when `Φ ⊢ φ`. -/
  def whnfTy : Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)
    | 0, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, S, d, _, Φ, Γ, A =>
        match A with
        | .el a =>
            (whnfTm fuel true S Φ Γ a).bind fun a' =>
              match a' with
              | .cEmpty _ => .ok .empty
              | .cUnit _ => .ok .unit
              | .cBool _ => .ok .bool
              | .cNat _ => .ok .nat
              | .cU _ j => .ok (.u j)
              | .cSum x y => .ok (.sum (.el x) (.el y))
              | .cPi x y => .ok (.pi (.el x) (.el y))
              | .cSigma x y => .ok (.sigma (.el x) (.el y))
              | .cPathP x x0 x1 => .ok (.pathP (.el x) x0 x1)
              | .cGlue φ t e b => whnfTy fuel S Φ Γ (.glue φ (.el t) e (.el b))
              | .cList x => .ok (.list (.el x))
              | .cS1 _ => .ok .s1
              | .cTrunc x => .ok (.trunc (.el x))
              | .cId x x0 x1 => .ok (.id (.el x) x0 x1)
              | .cQuot x y => .ok (.quot (.el x) (.el y))
              | .cPushout a b c f g => .ok (.pushout (.el a) (.el b) (.el c) f g)
              | .lift x => whnfTy fuel S Φ Γ (.el x)
              | _ => .ok (.el a')
        | .glue φ T e B =>
            if entailsDec d Φ φ then
              whnfTy fuel S Φ Γ T
            else
              .ok (.glue φ T e B)
        | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _
        | .pathP _ _ _ | .u _ | .list _ | .s1 | .trunc _ | .id _ _ _ | .quot _ _
        | .pushout _ _ _ _ _ => .ok A

  /-- Fuel-bounded face-aware weak-head normalizer for `F3` terms.
      When `unfoldConst = true`, transparent `defDecl` constants unfold;
      eliminator heads always reduce with `unfoldConst = true`. -/
  def whnfTm : Nat → Bool → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)
    | 0, _, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .const c ls =>
        if unfoldConst then
          match S.lookup c with
          | some ⟨_, .defDecl body, u⟩ =>
              if ls.length = u then whnfTm fuel true S Φ Γ (body.lsubst ls).closedShiftFast
              else .ok (.const c ls)
          | _ => .ok (.const c ls)
        else .ok (.const c ls)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .ann e _ => whnfTm fuel unfoldConst S Φ Γ e
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .app f u =>
        let sp := peelApps f [u]
        (whnfTm fuel true S Φ Γ sp.1).bind fun head' =>
          match betaSpineStep head' #[] rfl sp.2 with
          | some (reduced, rem) => whnfTm fuel unfoldConst S Φ Γ (mkApps reduced rem)
          | none => .ok (mkApps head' sp.2)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .fst p =>
        (whnfTm fuel true S Φ Γ p).bind fun p' =>
          match p' with
          | .pair a _ => whnfTm fuel unfoldConst S Φ Γ a
          | _ => .ok (.fst p')
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .snd p =>
        (whnfTm fuel true S Φ Γ p).bind fun p' =>
          match p' with
          | .pair _ b => whnfTm fuel unfoldConst S Φ Γ b
          | _ => .ok (.snd p')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .papp p r =>
        (whnfTm fuel true S Φ Γ p).bind fun p' =>
          match p' with
          | .plam body => whnfTm fuel unfoldConst S Φ Γ (body.dsubst1Fast r)
          | _ =>
              if entailsDec d Φ (.ceq r .zero) then
                (synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ p').bind fun
                  | some Tp =>
                      (decodeIfF3Ty (whnfTy fuel S Φ Γ) Tp).bind fun
                        | .pathP _ a0 _ => whnfTm fuel unfoldConst S Φ Γ a0
                        | _ => .ok (.papp p' r)
                  | none => .ok (.papp p' r)
              else if entailsDec d Φ (.ceq r .one) then
                (synthNeutralTyWith (whnfTy fuel S Φ Γ) S Γ p').bind fun
                  | some Tp =>
                      (decodeIfF3Ty (whnfTy fuel S Φ Γ) Tp).bind fun
                        | .pathP _ _ a1 => whnfTm fuel unfoldConst S Φ Γ a1
                        | _ => .ok (.papp p' r)
                  | none => .ok (.papp p' r)
              else .ok (.papp p' r)
    | fuel + 1, _, S, _, _, Φ, Γ, .emptyRec C s =>
        (whnfTm fuel true S Φ Γ s).bind fun s' =>
          .ok (.emptyRec C s')
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .boolRec C s u0 u1 =>
        (whnfTm fuel true S Φ Γ s).bind fun s' =>
          match s' with
          | .true => whnfTm fuel unfoldConst S Φ Γ u0
          | .false => whnfTm fuel unfoldConst S Φ Γ u1
          | _ => .ok (.boolRec C s' u0 u1)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .natRec C z step s =>
        (whnfTm fuel true S Φ Γ s).bind fun s' =>
          -- A literal scrutinee is read as the constructor it stands for (`natCanon`).
          match natCanon s' with
          | .zero => whnfTm fuel unfoldConst S Φ Γ z
          | .succ k => whnfTm fuel unfoldConst S Φ Γ (step.tsubst2Fast k (.natRec C z step k))
          | _ => .ok (.natRec C z step s')
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .sumRec C u v s =>
        (whnfTm fuel true S Φ Γ s).bind fun s' =>
          match s' with
          | .inl a => whnfTm fuel unfoldConst S Φ Γ (u.tsubst1Fast a)
          | .inr b => whnfTm fuel unfoldConst S Φ Γ (v.tsubst1Fast b)
          | _ => .ok (.sumRec C u v s')
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .listRec C z c xs =>
        (whnfTm fuel true S Φ Γ xs).bind fun xs' =>
          match xs' with
          | .nil => whnfTm fuel unfoldConst S Φ Γ z
          | .cons hd tl => whnfTm fuel unfoldConst S Φ Γ (c.tsubst3Fast hd tl (.listRec C z c tl))
          | _ => .ok (.listRec C z c xs')
    | _ + 1, _, _, d, _, Φ, _, .loop r =>
        if entailsDec d Φ (.ceq r .zero) then .ok .base
        else if entailsDec d Φ (.ceq r .one) then .ok .base
        else .ok (.loop r)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .s1Rec C b l x =>
        (whnfTm fuel true S Φ Γ x).bind fun x' =>
          match x' with
          | .base => whnfTm fuel unfoldConst S Φ Γ b
          | .loop r => whnfTm fuel unfoldConst S Φ Γ (l.dsubst1Fast r)
          | .fhcom .s1 r r' φ u a => whnfTm fuel unfoldConst S Φ Γ (s1RecFhcomReductFast C b l r r' φ u a)
          | _ => .ok (.s1Rec C b l x')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .squash x y r =>
        if entailsDec d Φ (.ceq r .zero) then whnfTm fuel unfoldConst S Φ Γ x
        else if entailsDec d Φ (.ceq r .one) then whnfTm fuel unfoldConst S Φ Γ y
        else .ok (.squash x y r)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .truncRec C f sq x =>
        (whnfTm fuel true S Φ Γ x).bind fun x' =>
          match x' with
          | .inTrunc a => whnfTm fuel unfoldConst S Φ Γ (f.tsubst1Fast a)
          | .squash x0 y0 r =>
              whnfTm fuel unfoldConst S Φ Γ (truncRecSquashReduct C f sq x0 y0 r)
          | .fhcom (.trunc A0) r r' φ u a =>
              whnfTm fuel unfoldConst S Φ Γ (truncRecFhcomReductFast A0 C f sq r r' φ u a)
          | _ => .ok (.truncRec C f sq x')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeTrunc A r r' b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else
          (whnfTm fuel true S Φ Γ b).bind fun b' =>
            match b' with
            | .inTrunc a => .ok (.inTrunc (Tm.coe A r r' a))
            | .squash x y s =>
                whnfTm fuel unfoldConst S Φ Γ (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s)
            | .fhcom (.trunc _) s s' ψ v c =>
                whnfTm fuel unfoldConst S Φ Γ (coeTruncFhcomReductFast A r r' s s' ψ v c)
            | _ => .ok (.coeTrunc A r r' b')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .idRec A a0 C dTerm e =>
        (whnfTm fuel true S Φ Γ e).bind fun e' =>
          match e' with
          | .idIn φ p =>
              if entailsDec d Φ φ then
                whnfTm fuel unfoldConst S Φ Γ dTerm
              else
                whnfTm fuel unfoldConst S Φ Γ (idRecIdInReductFast A a0 C dTerm φ p)
          | .fhcom (.id _ _ a1) r r' φ u a =>
              whnfTm fuel unfoldConst S Φ Γ (idRecFhcomReductFast A a0 a1 C dTerm r r' φ u a)
          | _ => .ok (.idRec A a0 C dTerm e')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeId A a0 a1 r r' b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else
          (whnfTm fuel true S Φ Γ b).bind fun b' =>
            match b' with
            | .idIn φ p =>
                whnfTm fuel unfoldConst S Φ Γ (coeIdIdInReductFast A a0 a1 r r' φ p)
            | .fhcom (.id _ _ _) s s' ψ v c =>
                whnfTm fuel unfoldConst S Φ Γ (coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c)
            | _ => .ok (.coeId A a0 a1 r r' b')
    | _ + 1, _, _, d, _, Φ, _, .quotEq a0 a1 rel r =>
        if entailsDec d Φ (.ceq r .zero) then .ok (.quotIn a0)
        else if entailsDec d Φ (.ceq r .one) then .ok (.quotIn a1)
        else .ok (.quotEq a0 a1 rel r)
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .quotTrunc x y p q r s =>
        if entailsDec d Φ (.ceq r .zero) then whnfTm fuel unfoldConst S Φ Γ (.papp p s)
        else if entailsDec d Φ (.ceq r .one) then whnfTm fuel unfoldConst S Φ Γ (.papp q s)
        else if entailsDec d Φ (.ceq s .zero) then whnfTm fuel unfoldConst S Φ Γ x
        else if entailsDec d Φ (.ceq s .one) then whnfTm fuel unfoldConst S Φ Γ y
        else .ok (.quotTrunc x y p q r s)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .quotRec C f eq tr x =>
        (whnfTm fuel true S Φ Γ x).bind fun x' =>
          match x' with
          | .quotIn a => whnfTm fuel unfoldConst S Φ Γ (f.tsubst1Fast a)
          | .quotEq a0 a1 rel r =>
              whnfTm fuel unfoldConst S Φ Γ (quotRecEqReduct eq a0 a1 rel r)
          | .quotTrunc x0 y0 p q r s =>
              whnfTm fuel unfoldConst S Φ Γ (quotRecTruncReductFast C f eq tr x0 y0 p q r s)
          | .fhcom (.quot A0 R0) r r' φ u a =>
              whnfTm fuel unfoldConst S Φ Γ (quotRecFhcomReductFast A0 R0 C f eq tr r r' φ u a)
          | _ => .ok (.quotRec C f eq tr x')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeQuot A R r r' b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else
          (whnfTm fuel true S Φ Γ b).bind fun b' =>
            match b' with
            | .quotIn a => .ok (.quotIn (Tm.coe A r r' a))
            | .quotEq a0 a1 rel s =>
                whnfTm fuel unfoldConst S Φ Γ (coeQuotEqReductFast A R r r' a0 a1 rel s)
            | .quotTrunc x y p q s1 s2 =>
                whnfTm fuel unfoldConst S Φ Γ (coeQuotTruncReductFast A R r r' x y p q s1 s2)
            | .fhcom (.quot _ _) s s' ψ v c =>
                whnfTm fuel unfoldConst S Φ Γ (coeQuotFhcomReductFast A R r r' s s' ψ v c)
            | _ => .ok (.coeQuot A R r r' b')
    | _ + 1, _, _, d, _, Φ, _, .glueP f g c r =>
        if entailsDec d Φ (.ceq r .zero) then .ok (.inlP (.app f c))
        else if entailsDec d Φ (.ceq r .one) then .ok (.inrP (.app g c))
        else .ok (.glueP f g c r)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .pushoutRec M fl fr fg x =>
        (whnfTm fuel true S Φ Γ x).bind fun x' =>
          match x' with
          | .inlP a => whnfTm fuel unfoldConst S Φ Γ (fl.tsubst1Fast a)
          | .inrP b => whnfTm fuel unfoldConst S Φ Γ (fr.tsubst1Fast b)
          | .glueP _ _ c r => whnfTm fuel unfoldConst S Φ Γ ((fg.dsubst1Fast r).tsubst1Fast c)
          | .fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a =>
              whnfTm fuel unfoldConst S Φ Γ (pushoutRecFhcomReductFast A0 B0 C0 f0 g0 M fl fr fg r r' φ u a)
          | _ => .ok (.pushoutRec M fl fr fg x')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coePushout A B C f g r r' b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else
          (whnfTm fuel true S Φ Γ b).bind fun b' =>
            match b' with
            | .inlP a => .ok (.inlP (Tm.coe A r r' a))
            | .inrP b0 => .ok (.inrP (Tm.coe B r r' b0))
            | .glueP _ _ c s =>
                whnfTm fuel unfoldConst S Φ Γ (coePushoutGlueReductFast A B C f g r r' c s)
            | .fhcom (.pushout _ _ _ _ _) s s' ψ v c =>
                whnfTm fuel unfoldConst S Φ Γ (coePushoutFhcomReductFast A B C f g r r' s s' ψ v c)
            | _ => .ok (.coePushout A B C f g r r' b')
    | _ + 1, _, _, _, _, _, _, .coeHit A r r' b => .ok (.coeHit A r r' b)
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .split φ u ψ v =>
        if entailsDec d Φ φ then
          whnfTm fuel unfoldConst S Φ Γ u
        else if entailsDec d Φ ψ then
          whnfTm fuel unfoldConst S Φ Γ v
        else
          .ok (.split φ u ψ v)
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .com A r r' φ u b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else if entailsDec d Φ φ then
          whnfTm fuel unfoldConst S Φ Γ (u.dsubst1Fast r')
        else
          (whnfTy fuel S Φ.dshiftFast Γ.dshiftFast A).bind fun A' =>
            match A' with
            | .unit => .ok .tt
            | .empty => whnfTm fuel unfoldConst S Φ Γ (.fhcom .empty r r' φ u b)
            | .bool => whnfTm fuel unfoldConst S Φ Γ (.fhcom .bool r r' φ u b)
            | .nat => whnfTm fuel unfoldConst S Φ Γ (.fhcom .nat r r' φ u b)
            | .s1 => whnfTm fuel unfoldConst S Φ Γ (.fhcom .s1 r r' φ u b)
            | .trunc A0 => whnfTm fuel unfoldConst S Φ Γ (comTruncReductFast A0 r r' φ u b)
            | .id A0 a0 a1 => whnfTm fuel unfoldConst S Φ Γ (comIdReductFast A0 a0 a1 r r' φ u b)
            | .quot A0 R0 => whnfTm fuel unfoldConst S Φ Γ (comQuotReductFast A0 R0 r r' φ u b)
            | .pushout A0 B0 C0 f0 g0 =>
                whnfTm fuel unfoldConst S Φ Γ (comPushoutReductFast A0 B0 C0 f0 g0 r r' φ u b)
            | .pi Dom Cod => whnfTm fuel unfoldConst S Φ Γ (comPiReductFast Dom Cod r r' φ u b)
            | .sigma Dom Cod => whnfTm fuel unfoldConst S Φ Γ (comSigmaReductFast Dom Cod r r' φ u b)
            | .pathP Body a0 a1 => whnfTm fuel unfoldConst S Φ Γ (comPathPReductFast Body a0 a1 r r' φ u b)
            | .sum A0 B0 =>
                let fallback : Unit → CheckOutcome (Tm d _) := fun _ =>
                  match tyDown0 (.sum A0 B0) with
                  | some (.sum A1 B1) =>
                      whnfTm fuel unfoldConst S Φ Γ (.fhcom (.sum A1 B1) r r' φ u b)
                  | _ => .ok (.com (.sum A0 B0) r r' φ u b)
                (whnfTm fuel true S Φ Γ b).bind fun b' =>
                  match b' with
                  | .inl b0 =>
                      if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0 r r' φ .abort b0))
                      else
                        (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                          match u' with
                          | .inl u0 => whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0 r r' φ u0 b0))
                          | _ => fallback ()
                  | .inr b0 =>
                      if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0 r r' φ .abort b0))
                      else
                        (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                          match u' with
                          | .inr u0 => whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0 r r' φ u0 b0))
                          | _ => fallback ()
                  | _ => fallback ()
            | .list A0 =>
                let fallback : Unit → CheckOutcome (Tm d _) := fun _ =>
                  match tyDown0 (.list A0) with
                  | some (.list A1) =>
                      whnfTm fuel unfoldConst S Φ Γ (.fhcom (.list A1) r r' φ u b)
                  | _ => .ok (.com (.list A0) r r' φ u b)
                (whnfTm fuel true S Φ Γ b).bind fun b' =>
                  match b' with
                  | .nil =>
                      if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                        .ok .nil
                      else
                        (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                          match u' with
                          | .nil => .ok .nil
                          | _ => fallback ()
                  | .cons bh bt =>
                      if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt))
                      else
                        (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                          match u' with
                          | .cons uh ut =>
                              whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0 r r' φ uh bh) (.com (.list A0) r r' φ ut bt))
                          | _ => fallback ()
                  | _ => fallback ()
            | .u _ => whnfTm fuel unfoldConst S Φ Γ (comUReductFast r r' φ u b)
            | .glue α T0 f0 B0 =>
                whnfTm fuel unfoldConst S Φ Γ (comGlueReductFast α T0 f0 B0 r r' φ (liveTube Φ φ u) b)
            | .el a => .ok (.com (.el a) r r' φ u b)
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .fhcom A r r' φ u b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else if entailsDec d Φ φ then
          whnfTm fuel unfoldConst S Φ Γ (u.dsubst1Fast r')
        else
          match A with
          | .bool =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .true =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      .ok .true
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .bool Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .true => .ok .true
                        | _ => .ok (.fhcom .bool r r' φ u b)
                | .false =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      .ok .false
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .bool Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .false => .ok .false
                        | _ => .ok (.fhcom .bool r r' φ u b)
                | _ => .ok (.fhcom .bool r r' φ u b)
          | .nat =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                -- With no face holding, composition at `Nat` is its cap: a literal cap is returned
                -- whole rather than peeled one `succ` per step (`fhcom_nat_natLit_bot`).
                if isNatLit b' && entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then .ok b'
                else
                match natCanon b' with
                | .zero =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      .ok .zero
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .nat Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match natCanon u' with
                        | .zero => .ok .zero
                        | _ => .ok (.fhcom .nat r r' φ u b)
                | .succ b0 =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ .abort b0))
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .nat Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match natCanon u' with
                        | .succ u0 => whnfTm fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ u0 b0))
                        | _ => .ok (.fhcom .nat r r' φ u b)
                | _ => .ok (.fhcom .nat r r' φ u b)
          | .sum A0 B0 =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .inl b0 =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0.dshiftFast r r' φ .abort b0))
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .inl u0 => whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0.dshiftFast r r' φ u0 b0))
                        | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
                | .inr b0 =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0.dshiftFast r r' φ .abort b0))
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .sum Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .inr u0 => whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0.dshiftFast r r' φ u0 b0))
                        | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
                | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
          | .list A0 =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .nil =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      .ok .nil
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .nil => .ok .nil
                        | _ => .ok (.fhcom (.list A0) r r' φ u b)
                | .cons bh bt =>
                    if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0.dshiftFast r r' φ .abort bh) (.fhcom (.list A0) r r' φ .abort bt))
                    else
                      (whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) .list Φ.dshiftFast u φ.dshiftFast).bind fun u' =>
                        match u' with
                        | .cons uh ut =>
                            whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0.dshiftFast r r' φ uh bh) (.fhcom (.list A0) r r' φ ut bt))
                        | _ => .ok (.fhcom (.list A0) r r' φ u b)
                | _ => .ok (.fhcom (.list A0) r r' φ u b)
          | _ => .ok (.fhcom A r r' φ u b)
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .cGlue φ u e b =>
        if entailsDec d Φ φ then
          whnfTm fuel unfoldConst S Φ Γ u
        else
          .ok (.cGlue φ u e b)
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .glueTm φ U e B u a =>
        if entailsDec d Φ φ then
          whnfTm fuel unfoldConst S Φ Γ u
        else
          .ok (.glueTm φ U e B u a)
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .unglue φ e B g =>
        if entailsDec d Φ φ then
          whnfTm fuel unfoldConst S Φ Γ (.app (.fst e) g)
        else
          (whnfTm fuel true S Φ Γ g).bind fun g' =>
            match g' with
            | .glueTm φ' _ e' B' _ a' =>
                ifSameGlue (fun Φ' Γ' A => whnfTy fuel S Φ' Γ' A)
                  (fun Φ' Γ' t => whnfTm fuel true S Φ' Γ' t) fuel Φ Γ φ e B φ' e' B'
                  (fun _ => whnfTm fuel unfoldConst S Φ Γ a') (fun _ => .ok (.unglue φ e B g'))
            | _ => .ok (.unglue φ e B g')
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .lift a =>
        (whnfTm fuel true S Φ Γ a).bind fun a' =>
          match a' with
          | .cEmpty l => .ok (.cEmpty (.succ l))
          | .cUnit l => .ok (.cUnit (.succ l))
          | .cBool l => .ok (.cBool (.succ l))
          | .cNat l => .ok (.cNat (.succ l))
          | .cU l j => .ok (.cU (.succ l) j)
          | .cSum x y => .ok (.cSum (.lift x) (.lift y))
          | .cPi x y => .ok (.cPi (.lift x) (.lift y))
          | .cSigma x y => .ok (.cSigma (.lift x) (.lift y))
          | .cPathP x x0 x1 => .ok (.cPathP (.lift x) x0 x1)
          | .cGlue φ u e b => whnfTm fuel unfoldConst S Φ Γ (.cGlue φ (.lift u) e (.lift b))
          | .cList x => .ok (.cList (.lift x))
          | .cS1 l => .ok (.cS1 (.succ l))
          | .cTrunc x => .ok (.cTrunc (.lift x))
          | .cId x x0 x1 => .ok (.cId (.lift x) x0 x1)
          | .cQuot x y => .ok (.cQuot (.lift x) (.lift y))
          | .cPushout a b c f g => .ok (.cPushout (.lift a) (.lift b) (.lift c) f g)
          | _ => .ok (.lift a')
    | _ + 1, _, _, _, _, _, _, .var i => .ok (.var i)
    | _ + 1, _, _, _, _, _, _, .tt => .ok .tt
    | _ + 1, _, _, _, _, _, _, .true => .ok .true
    | _ + 1, _, _, _, _, _, _, .false => .ok .false
    | _ + 1, _, _, _, _, _, _, .zero => .ok .zero
    | _ + 1, _, _, _, _, _, _, .natLit k => .ok (.natLit k)
    | _ + 1, _, _, _, _, _, _, .succ k => .ok (.succ k)
    | _ + 1, _, _, _, _, _, _, .inl a => .ok (.inl a)
    | _ + 1, _, _, _, _, _, _, .inr b => .ok (.inr b)
    | _ + 1, _, _, _, _, _, _, .lam A b => .ok (.lam A b)
    | _ + 1, _, _, _, _, _, _, .pair a b => .ok (.pair a b)
    | _ + 1, _, _, _, _, _, _, .plam b => .ok (.plam b)
    | _ + 1, _, _, _, _, _, _, .abort => .ok .abort
    | _ + 1, _, _, _, _, _, _, .cEmpty l => .ok (.cEmpty l)
    | _ + 1, _, _, _, _, _, _, .cUnit l => .ok (.cUnit l)
    | _ + 1, _, _, _, _, _, _, .cBool l => .ok (.cBool l)
    | _ + 1, _, _, _, _, _, _, .cNat l => .ok (.cNat l)
    | _ + 1, _, _, _, _, _, _, .cU l j => .ok (.cU l j)
    | _ + 1, _, _, _, _, _, _, .cSum a b => .ok (.cSum a b)
    | _ + 1, _, _, _, _, _, _, .cPi a b => .ok (.cPi a b)
    | _ + 1, _, _, _, _, _, _, .cSigma a b => .ok (.cSigma a b)
    | _ + 1, _, _, _, _, _, _, .cPathP a a0 a1 => .ok (.cPathP a a0 a1)
    | _ + 1, _, _, _, _, _, _, .nil => .ok .nil
    | _ + 1, _, _, _, _, _, _, .cons h tl => .ok (.cons h tl)
    | _ + 1, _, _, _, _, _, _, .cList a => .ok (.cList a)
    | _ + 1, _, _, _, _, _, _, .base => .ok .base
    | _ + 1, _, _, _, _, _, _, .cS1 l => .ok (.cS1 l)
    | _ + 1, _, _, _, _, _, _, .inTrunc a => .ok (.inTrunc a)
    | _ + 1, _, _, _, _, _, _, .cTrunc a => .ok (.cTrunc a)
    | _ + 1, _, _, _, _, _, _, .idIn φ p => .ok (.idIn φ p)
    | _ + 1, _, _, _, _, _, _, .cId a a0 a1 => .ok (.cId a a0 a1)
    | _ + 1, _, _, _, _, _, _, .quotIn a => .ok (.quotIn a)
    | _ + 1, _, _, _, _, _, _, .cQuot a r => .ok (.cQuot a r)
    | _ + 1, _, _, _, _, _, _, .inlP a => .ok (.inlP a)
    | _ + 1, _, _, _, _, _, _, .inrP b => .ok (.inrP b)
    | _ + 1, _, _, _, _, _, _, .cPushout a b c f g => .ok (.cPushout a b c f g)
end

theorem same : ∀ f : Nat,
    (∀ (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
      Before.whnfTy f S Φ Γ A = Kernel.whnfTy f S Φ Γ A) ∧
    (∀ (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
      Before.whnfTm f u S Φ Γ t = Kernel.whnfTm f u S Φ Γ t)
  | 0 => ⟨fun _ _ _ _ _ _ => by rw [Before.whnfTy, Kernel.whnfTy],
      fun _ _ _ _ _ _ _ => by rw [Before.whnfTm, Kernel.whnfTm]⟩
  | f + 1 => by
    have ⟨hTy, hTm⟩ := same f
    have eTy : @Before.whnfTy cmp f = @Kernel.whnfTy cmp f := by
      funext S d n Φ Γ A; exact hTy S Φ Γ A
    have eTm : @Before.whnfTm cmp f = @Kernel.whnfTm cmp f := by
      funext u S d n Φ Γ t; exact hTm u S Φ Γ t
    constructor
    · intro S d n Φ Γ A
      unfold Before.whnfTy Kernel.whnfTy
      rw [eTy, eTm]
      rfl
    · intro u S d n Φ Γ t
      cases t with
      | unOp op => cases op <;> (unfold Before.whnfTm Kernel.whnfTm; (try simp only [eTy, eTm]); rfl)
      | binOp op => cases op <;> (unfold Before.whnfTm Kernel.whnfTm; (try simp only [eTy, eTm]); rfl)
      | leaf k => cases k <;> rfl
      | cBinder op => cases op <;> rfl
      | dim1 op => cases op <;> (unfold Before.whnfTm Kernel.whnfTm; (try simp only [eTy, eTm]); rfl)
      | triDim1 op => cases op <;> (unfold Before.whnfTm Kernel.whnfTm; (try simp only [eTy, eTm]); rfl)
      | coeHit A => cases A <;> first | rfl | (rename_i op _; cases op <;> first | rfl | (unfold Before.whnfTm Kernel.whnfTm; (try simp only [eTy, eTm]); rfl))
      | _ => first
        | rfl
        | (unfold Before.whnfTm Kernel.whnfTm; (try simp only [eTy, eTm]); rfl)

end Feijoa.Kernel.Before
#print axioms Feijoa.Kernel.Before.same
