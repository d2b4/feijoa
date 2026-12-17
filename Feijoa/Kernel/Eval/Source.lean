import Feijoa.Kernel.Eval.Base
import Feijoa.Syntax.FastSubst.Counted
import Feijoa.Syntax.FastSubst.Reducts
import Feijoa.Syntax.LvlSubst.Counted
import Feijoa.Syntax.TermEq

/-!
# The kernel reducer as a counted source (`Feijoa.Kernel.Eval.Source`, issue #327, ADR-22)

`whnfTyM`/`whnfTmM` are the kernel's weak-head normalizers `whnfTy`/`whnfTm` written once over any
`MonadTick` monad, with one tick per call, and every helper they reach is a counted source:
- `synthNeutralTyWithM`, `decodeIfF3TyM`: neutral type synthesis, one tick per node visited;
- `tyDown0M`: the three passes of `tyDown0`;
- `FaceCtx.dshiftFastM`, `Ctx.dshiftFastM`, `Ctx.lookupFastM`, `Ty.closedShiftFastM` and the
  `Ty` substitution shorthands;
- `lvlListLenEqM`: the `ls.length = u` check, one step per cell;
- the entailment decider `entailsDecM`, `Sig.lookupM`, `{Ty,Tm}.lsubstM`, `{Cof,Ty,Tm}.beqM`, the
  application-spine helpers and the reducts, counted earlier (#124, #321).

Each `CheckOutcome.bind` of the definitions is `CheckOutcome.bindM`, a `match` on the counted
result. Production runs the sources in `Id` (`whnfTyFast`, `whnfTmFast`). The definitions in
`Eval/Base.lean` stay as the ones `Eval/Sound.lean`, `Eval/Mono.lean` and the bridges reason about,
and `Eval/Run.lean` shows the `Id` run equals them at every fuel (`whnfTyFast_eq`,
`whnfTmFast_eq`). `Feijoa/Cost/KernelWhnf.lean` proves the helper sources' counts and values.
-/

namespace Feijoa.Syntax

/-- `FaceCtx.dshiftFast`'s counted source: one step per cell, and the `Cof.dshiftFastM` pass of
    each face. -/
@[specialize] def FaceCtx.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    FaceCtx d → m (FaceCtx (d + 1))
  | [] => do MonadTick.tick; pure []
  | a :: Φ => do
      MonadTick.tick
      let a1 ← a.dshiftFastM
      let Φ1 ← FaceCtx.dshiftFastM Φ
      pure (a1 :: Φ1)

/-- `Ctx.dshiftFast`'s counted source: one step per entry, and each entry's `Ty.dshiftFastM`. -/
@[specialize] def Ctx.dshiftFastM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    {n : Nat} → Ctx d n → m (Ctx (d + 1) n)
  | _, .nil => do MonadTick.tick; pure .nil
  | _, .snoc Γ A => do
      MonadTick.tick
      let Γ1 ← Ctx.dshiftFastM Γ
      let A1 ← A.dshiftFastM
      pure (.snoc Γ1 A1)

/-- `Ctx.lookupFastAux`'s counted source: one step per entry walked past, then one `shiftDTM`.
    The patterns match the context, not its length, so no index equation is eliminated
    (`Nat.Internal.elimOffset`); the empty context is impossible (`k < 0`). -/
@[specialize] def Ctx.lookupFastAuxM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
    ∀ {j : Nat} (shift : Nat), j + shift = n → Ctx d j → (k : Nat) → k < j → m (Ty d n)
  | _, _, _, .nil, _, hk => nomatch hk
  | _, shift, _, .snoc _ A, 0, _ => do
      MonadTick.tick
      A.shiftDTM 0 0 (Nat.le_refl _) 0 (shift + 1) (by omega)
  | _, shift, hm, .snoc Γ _, k + 1, hk => do
      MonadTick.tick
      Ctx.lookupFastAuxM (shift + 1) (by omega) Γ k (Nat.lt_of_succ_lt_succ hk)

/-- `Ctx.lookupFast`'s counted source. -/
@[specialize] def Ctx.lookupFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (Γ : Ctx d n) (x : Fin n) : m (Ty d n) :=
  Ctx.lookupFastAuxM 0 (Nat.add_zero n) Γ x.val x.isLt

/-- `Ty.closedShiftFast`'s counted source, with the three non-overlapping cases of
    `Tm.closedShiftFastM`. -/
@[specialize] def Ty.closedShiftFastM {m : Type → Type} [Monad m] [MonadTick m] :
    {d n : Nat} → Ty 0 0 → m (Ty d n)
  | 0, 0, A => pure A
  | d + 1, n, A => A.shiftDTM 0 0 (Nat.zero_le (d + 1)) 0 0 (Nat.zero_le n)
  | 0, n + 1, A => A.shiftDTM 0 0 (Nat.zero_le 0) 0 0 (Nat.zero_le (n + 1))

/-- `Ty.tsubst1Fast`'s counted source. -/
@[specialize] def Ty.tsubst1FastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d (n + 1)) (u : Tm d n) : m (Ty d n) :=
  A.tsubstFastM (.single u)

/-- `Ty.tsubst2Fast`'s counted source. -/
@[specialize] def Ty.tsubst2FastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d (n + 2)) (u1 u0 : Tm d n) : m (Ty d n) :=
  A.tsubstFastM (.pair2 u1 u0)

/-- `Ty.dsubst1Fast`'s counted source. -/
@[specialize] def Ty.dsubst1FastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) (r : Dim d) : m (Ty d n) :=
  A.dsubstFastM (.single r)

end Feijoa.Syntax

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-- `CheckOutcome.bind` over a monadic result: run `x`, and continue with `f` on `.ok`. -/
@[inline] def CheckOutcome.bindM {m : Type → Type} [Monad m] {α β : Type}
    (x : m (CheckOutcome α)) (f : α → m (CheckOutcome β)) : m (CheckOutcome β) := do
  match ← x with
  | .ok a => f a
  | .error e => pure (.error e)
  | .outOfFuel s => pure (.outOfFuel s)

/-- `ls.length = k` on a level list, counted: one step per cell looked at, and one for the end.
    It stops at the first mismatch instead of computing `List.length`. -/
@[specialize] def lvlListLenEqM {m : Type → Type} [Monad m] [MonadTick m] :
    List Lvl → Nat → m Bool
  | [], 0 => do MonadTick.tick; pure true
  | [], _ + 1 => do MonadTick.tick; pure false
  | _ :: _, 0 => do MonadTick.tick; pure false
  | _ :: rest, k + 1 => do MonadTick.tick; lvlListLenEqM rest k

/-- `tyDown0`'s counted source: one step, then the substitution, the shift back and the
    structural comparison (`Ty.beqM`, which stops at the first difference). -/
@[specialize] def tyDown0M {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty (d + 1) n) : m (Option (Ty d n)) := do
  MonadTick.tick
  let A0 ← A.dsubst1FastM .zero
  let A1 ← A0.dshiftFastM
  match ← A1.beqM A with
  | true => pure (some A0)
  | false => pure none

/-- `decodeIfF3Ty`'s counted source: one step, and the callback on an `El`/`Glue` head. -/
@[specialize] def decodeIfF3TyM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (wTy : Ty d n → m (CheckOutcome (Ty d n))) : Ty d n → m (CheckOutcome (Ty d n))
  | .el a => do MonadTick.tick; wTy (.el a)
  | .glue φ T e B => do MonadTick.tick; wTy (.glue φ T e B)
  | A => do MonadTick.tick; pure (.ok A)

/-- `synthNeutralTyWith`'s counted source: one step per node of the neutral spine, the counted
    lookups and substitutions, and the callback `wTy` where the definition calls it. -/
@[specialize] def synthNeutralTyWithM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (wTy : Ty d n → m (CheckOutcome (Ty d n)))
    (S : Sig) (Γ : Ctx d n) :
    Tm d n → m (CheckOutcome (Option (Ty d n)))
  | .var x => do
      MonadTick.tick
      let A ← Γ.lookupFastM x
      pure (.ok (some A))
  | .const c ls => do
      MonadTick.tick
      match ← S.lookupM c with
      | none => pure (.ok none)
      | some ⟨A, _, u⟩ =>
          match ← lvlListLenEqM ls u with
          | true => do
              let A1 ← A.lsubstM ls
              let A2 ← A1.closedShiftFastM
              pure (.ok (some A2))
          | false => pure (.ok none)
  | .emptyRec C t => do MonadTick.tick; let T ← C.tsubst1FastM t; pure (.ok (some T))
  | .boolRec C t _ _ => do MonadTick.tick; let T ← C.tsubst1FastM t; pure (.ok (some T))
  | .natRec C _ _ t => do MonadTick.tick; let T ← C.tsubst1FastM t; pure (.ok (some T))
  | .sumRec C _ _ t => do MonadTick.tick; let T ← C.tsubst1FastM t; pure (.ok (some T))
  | .listRec C _ _ xs => do MonadTick.tick; let T ← C.tsubst1FastM xs; pure (.ok (some T))
  | .s1Rec C _ _ x => do MonadTick.tick; let T ← C.tsubst1FastM x; pure (.ok (some T))
  | .suspRec C _ _ _ x => do MonadTick.tick; let T ← C.tsubst1FastM x; pure (.ok (some T))
  | .truncRec C _ _ x => do MonadTick.tick; let T ← C.tsubst1FastM x; pure (.ok (some T))
  | .idRec _ _ C _ e => do
      MonadTick.tick
      CheckOutcome.bindM (synthNeutralTyWithM wTy S Γ e) fun
        | none => pure (.ok none)
        | some Te =>
            CheckOutcome.bindM (decodeIfF3TyM wTy Te) fun
              | .id _ _ a1 => do let T ← C.tsubst2FastM a1 e; pure (.ok (some T))
              | _ => pure (.ok none)
  | .quotRec C _ _ _ x => do MonadTick.tick; let T ← C.tsubst1FastM x; pure (.ok (some T))
  | .pushoutRec M _ _ _ x => do MonadTick.tick; let T ← M.tsubst1FastM x; pure (.ok (some T))
  | .coeHit A _ r' _ => do
      MonadTick.tick
      match A with
      | .unOp .susp A' => do let A1 ← A'.dsubst1FastM r'; pure (.ok (some (.susp A1)))
      | .unOp .trunc A' => do let A1 ← A'.dsubst1FastM r'; pure (.ok (some (.trunc A1)))
      | .id A' a0 a1 => do
          let A1 ← A'.dsubst1FastM r'
          let b0 ← a0.dsubst1FastM r'
          let b1 ← a1.dsubst1FastM r'
          pure (.ok (some (.id A1 b0 b1)))
      | .quot A' R => do
          let A1 ← A'.dsubst1FastM r'
          let R1 ← R.dsubst1FastM r'
          pure (.ok (some (.quot A1 R1)))
      | .pushout A' B C f g => do
          let A1 ← A'.dsubst1FastM r'
          let B1 ← B.dsubst1FastM r'
          let C1 ← C.dsubst1FastM r'
          let f1 ← f.dsubst1FastM r'
          let g1 ← g.dsubst1FastM r'
          pure (.ok (some (.pushout A1 B1 C1 f1 g1)))
      | .leaf _ | .unOp .list _ | .sum _ _ | .binder _ _ _ | .pathP _ _ _ | .el _ | .glue _ _ _ _ =>
          pure (.ok none)
  | .app f u => do
      MonadTick.tick
      CheckOutcome.bindM (synthNeutralTyWithM wTy S Γ f) fun
        | none => pure (.ok none)
        | some Tf =>
            CheckOutcome.bindM (decodeIfF3TyM wTy Tf) fun
              | .pi _ B => do let T ← B.tsubst1FastM u; pure (.ok (some T))
              | _ => pure (.ok none)
  | .fst p => do
      MonadTick.tick
      CheckOutcome.bindM (synthNeutralTyWithM wTy S Γ p) fun
        | none => pure (.ok none)
        | some Tp =>
            CheckOutcome.bindM (decodeIfF3TyM wTy Tp) fun
              | .sigma A _ => pure (.ok (some A))
              | _ => pure (.ok none)
  | .snd p => do
      MonadTick.tick
      CheckOutcome.bindM (synthNeutralTyWithM wTy S Γ p) fun
        | none => pure (.ok none)
        | some Tp =>
            CheckOutcome.bindM (decodeIfF3TyM wTy Tp) fun
              | .sigma _ B => do let T ← B.tsubst1FastM (.fst p); pure (.ok (some T))
              | _ => pure (.ok none)
  | .papp p r => do
      MonadTick.tick
      CheckOutcome.bindM (synthNeutralTyWithM wTy S Γ p) fun
        | none => pure (.ok none)
        | some Tp =>
            CheckOutcome.bindM (decodeIfF3TyM wTy Tp) fun
              | .pathP A _ _ => do let T ← A.dsubst1FastM r; pure (.ok (some T))
              | _ => pure (.ok none)
  | .com A _ r' _ _ _ => do MonadTick.tick; let T ← A.dsubst1FastM r'; pure (.ok (some T))
  | .fhcom A _ _ _ _ _ => do MonadTick.tick; pure (.ok (some A))
  | .ann _ A => do MonadTick.tick; pure (.ok (some A))
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cU l _ | .cS1 l => do
      MonadTick.tick; pure (.ok (some (.u l)))
  | .glueTm φ U e B _ _ => do MonadTick.tick; pure (.ok (some (.glue φ U e B)))
  | .unglue _ _ B _ => do MonadTick.tick; pure (.ok (some B))
  | .tt | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .north | .south | .merid _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _
  | .idIn _ _ | .cId _ _ _
  | .quotIn _ | .quotEq _ _ _ _ | .quotTrunc _ _ _ _ _ _ | .cQuot _ _
  | .inlP _ | .inrP _ | .glueP _ _ _ _ | .cPushout _ _ _ _ _ => do
      MonadTick.tick; pure (.ok none)

set_option maxHeartbeats 2000000 in
mutual
  /-- `whnfTy`'s counted source: one tick per call. -/
  @[specialize] def whnfTyM {m : Type → Type} [Monad m] [MonadTick m] :
      Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → m (CheckOutcome (Ty d n))
    | 0, _, _, _, _, _, _ => do MonadTick.tick; pure (.outOfFuel .whnf)
    | fuel + 1, S, d, _, Φ, Γ, A => do
        MonadTick.tick
        match A with
        | .el a =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ a) fun a' =>
              match a' with
              | .cEmpty _ => pure (.ok .empty)
              | .cUnit _ => pure (.ok .unit)
              | .cBool _ => pure (.ok .bool)
              | .cNat _ => pure (.ok .nat)
              | .cU _ j => pure (.ok (.u j))
              | .cSum x y => pure (.ok (.sum (.el x) (.el y)))
              | .cPi x y => pure (.ok (.pi (.el x) (.el y)))
              | .cSigma x y => pure (.ok (.sigma (.el x) (.el y)))
              | .cPathP x x0 x1 => pure (.ok (.pathP (.el x) x0 x1))
              | .cGlue φ t e b => whnfTyM fuel S Φ Γ (.glue φ (.el t) e (.el b))
              | .cList x => pure (.ok (.list (.el x)))
              | .cS1 _ => pure (.ok .s1)
              | .cSusp x => pure (.ok (.susp (.el x)))
              | .cTrunc x => pure (.ok (.trunc (.el x)))
              | .cId x x0 x1 => pure (.ok (.id (.el x) x0 x1))
              | .cQuot x y => pure (.ok (.quot (.el x) (.el y)))
              | .cPushout a b c f g => pure (.ok (.pushout (.el a) (.el b) (.el c) f g))
              | .lift x => whnfTyM fuel S Φ Γ (.el x)
              | _ => pure (.ok (.el a'))
        | .glue φ T e B =>
            match ← entailsDecM d Φ φ with
            | true => whnfTyM fuel S Φ Γ T
            | false => pure (.ok (.glue φ T e B))
        | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _
        | .pathP _ _ _ | .u _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ | .quot _ _
        | .pushout _ _ _ _ _ => pure (.ok A)

  /-- `whnfTm`'s counted source: one tick per call. -/
  @[specialize] def whnfTmM {m : Type → Type} [Monad m] [MonadTick m] :
      Nat → Bool → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → m (CheckOutcome (Tm d n))
    | 0, _, _, _, _, _, _, _ => do MonadTick.tick; pure (.outOfFuel .whnf)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .const c ls => do
        MonadTick.tick
        match unfoldConst with
        | true =>
            match ← S.lookupM c with
            | some ⟨_, .defDecl body, u⟩ =>
                match ← lvlListLenEqM ls u with
                | true => do
                    let b ← body.lsubstM ls
                    let b ← b.closedShiftFastM
                    whnfTmM fuel true S Φ Γ b
                | false => pure (.ok (.const c ls))
            | _ => pure (.ok (.const c ls))
        | false => pure (.ok (.const c ls))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .ann e _ => do
        MonadTick.tick
        whnfTmM fuel unfoldConst S Φ Γ e
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .app f u => do
        MonadTick.tick
        let (hd, args) ← peelAppsM f [u]
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ hd) fun head' => do
          match ← betaSpineStepM head' ⟨[]⟩ (Eq.refl 0) args with
          | some (reduced, rem) => do
              let t ← mkAppsM reduced rem
              whnfTmM fuel unfoldConst S Φ Γ t
          | none => do
              let t ← mkAppsM head' args
              pure (.ok t)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .fst p => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ p) fun p' =>
          match p' with
          | .pair a _ => whnfTmM fuel unfoldConst S Φ Γ a
          | _ => pure (.ok (.fst p'))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .snd p => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ p) fun p' =>
          match p' with
          | .pair _ b => whnfTmM fuel unfoldConst S Φ Γ b
          | _ => pure (.ok (.snd p'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .papp p r => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ p) fun p' =>
          match p' with
          | .plam body => do
              let t ← body.dsubst1FastM r
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => do
              match ← entailsDecM d Φ (.ceq r .zero) with
              | true =>
                  CheckOutcome.bindM (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ p') fun
                    | some Tp =>
                        CheckOutcome.bindM (decodeIfF3TyM (whnfTyM fuel S Φ Γ) Tp) fun
                          | .pathP _ a0 _ => whnfTmM fuel unfoldConst S Φ Γ a0
                          | _ => pure (.ok (.papp p' r))
                    | none => pure (.ok (.papp p' r))
              | false =>
                  match ← entailsDecM d Φ (.ceq r .one) with
                  | true =>
                      CheckOutcome.bindM (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ p') fun
                        | some Tp =>
                            CheckOutcome.bindM (decodeIfF3TyM (whnfTyM fuel S Φ Γ) Tp) fun
                              | .pathP _ _ a1 => whnfTmM fuel unfoldConst S Φ Γ a1
                              | _ => pure (.ok (.papp p' r))
                        | none => pure (.ok (.papp p' r))
                  | false => pure (.ok (.papp p' r))
    | fuel + 1, _, S, _, _, Φ, Γ, .emptyRec C s => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ s) fun s' =>
          pure (.ok (.emptyRec C s'))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .boolRec C s u0 u1 => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ s) fun s' =>
          match s' with
          | .true => whnfTmM fuel unfoldConst S Φ Γ u0
          | .false => whnfTmM fuel unfoldConst S Φ Γ u1
          | _ => pure (.ok (.boolRec C s' u0 u1))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .natRec C z step s => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ s) fun s' =>
          match natCanon s' with
          | .zero => whnfTmM fuel unfoldConst S Φ Γ z
          | .succ k => do
              let t ← step.tsubst2FastM k (.natRec C z step k)
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.natRec C z step s'))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .sumRec C u v s => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ s) fun s' =>
          match s' with
          | .inl a => do let t ← u.tsubst1FastM a; whnfTmM fuel unfoldConst S Φ Γ t
          | .inr b => do let t ← v.tsubst1FastM b; whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.sumRec C u v s'))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .listRec C z c xs => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ xs) fun xs' =>
          match xs' with
          | .nil => whnfTmM fuel unfoldConst S Φ Γ z
          | .cons hd tl => do
              let t ← c.tsubst3FastM hd tl (.listRec C z c tl)
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.listRec C z c xs'))
    | _ + 1, _, _, d, _, Φ, _, .loop r => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r .zero) with
        | true => pure (.ok .base)
        | false =>
            match ← entailsDecM d Φ (.ceq r .one) with
            | true => pure (.ok .base)
            | false => pure (.ok (.loop r))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .s1Rec C b l x => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ x) fun x' =>
          match x' with
          | .base => whnfTmM fuel unfoldConst S Φ Γ b
          | .loop r => do let t ← l.dsubst1FastM r; whnfTmM fuel unfoldConst S Φ Γ t
          | .fhcom .s1 r r' φ u a => do
              let t ← s1RecFhcomReductFastM C b l r r' φ u a
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.s1Rec C b l x'))
    | _ + 1, _, _, d, _, Φ, _, .merid a r => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r .zero) with
        | true => pure (.ok .north)
        | false =>
            match ← entailsDecM d Φ (.ceq r .one) with
            | true => pure (.ok .south)
            | false => pure (.ok (.merid a r))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .suspRec C nTerm sTerm mer x => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ x) fun x' =>
          match x' with
          | .north => whnfTmM fuel unfoldConst S Φ Γ nTerm
          | .south => whnfTmM fuel unfoldConst S Φ Γ sTerm
          | .merid a r => do
              let m1 ← mer.dsubst1FastM r
              let t ← m1.tsubst1FastM a
              whnfTmM fuel unfoldConst S Φ Γ t
          | .fhcom (.susp A0) r r' φ u a => do
              let t ← suspRecFhcomReductFastM A0 C nTerm sTerm mer r r' φ u a
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.suspRec C nTerm sTerm mer x'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeSusp A r r' b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => whnfTmM fuel unfoldConst S Φ Γ b
        | false =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
              match b' with
              | .north => pure (.ok .north)
              | .south => pure (.ok .south)
              | .merid a s => whnfTmM fuel unfoldConst S Φ Γ (.merid (Tm.coe A r r' a) s)
              | .fhcom (.susp _) s s' ψ v c => do
                  let t ← coeSuspFhcomReductFastM A r r' s s' ψ v c
                  whnfTmM fuel unfoldConst S Φ Γ t
              | _ => pure (.ok (.coeSusp A r r' b'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .squash x y r => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r .zero) with
        | true => whnfTmM fuel unfoldConst S Φ Γ x
        | false =>
            match ← entailsDecM d Φ (.ceq r .one) with
            | true => whnfTmM fuel unfoldConst S Φ Γ y
            | false => pure (.ok (.squash x y r))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .truncRec C f sq x => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ x) fun x' =>
          match x' with
          | .inTrunc a => do let t ← f.tsubst1FastM a; whnfTmM fuel unfoldConst S Φ Γ t
          | .squash x0 y0 r =>
              whnfTmM fuel unfoldConst S Φ Γ (truncRecSquashReduct C f sq x0 y0 r)
          | .fhcom (.trunc A0) r r' φ u a => do
              let t ← truncRecFhcomReductFastM A0 C f sq r r' φ u a
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.truncRec C f sq x'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeTrunc A r r' b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => whnfTmM fuel unfoldConst S Φ Γ b
        | false =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
              match b' with
              | .inTrunc a => pure (.ok (.inTrunc (Tm.coe A r r' a)))
              | .squash x y s =>
                  whnfTmM fuel unfoldConst S Φ Γ (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s)
              | .fhcom (.trunc _) s s' ψ v c => do
                  let t ← coeTruncFhcomReductFastM A r r' s s' ψ v c
                  whnfTmM fuel unfoldConst S Φ Γ t
              | _ => pure (.ok (.coeTrunc A r r' b'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .idRec A a0 C dTerm e => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ e) fun e' =>
          match e' with
          | .idIn φ p => do
              match ← entailsDecM d Φ φ with
              | true => whnfTmM fuel unfoldConst S Φ Γ dTerm
              | false => do
                  let t ← idRecIdInReductFastM A a0 C dTerm φ p
                  whnfTmM fuel unfoldConst S Φ Γ t
          | .fhcom (.id _ _ a1) r r' φ u a => do
              let t ← idRecFhcomReductFastM A a0 a1 C dTerm r r' φ u a
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.idRec A a0 C dTerm e'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeId A a0 a1 r r' b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => whnfTmM fuel unfoldConst S Φ Γ b
        | false =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
              match b' with
              | .idIn φ p => do
                  let t ← coeIdIdInReductFastM A a0 a1 r r' φ p
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .fhcom (.id _ _ _) s s' ψ v c => do
                  let t ← coeIdFhcomReductFastM A a0 a1 r r' s s' ψ v c
                  whnfTmM fuel unfoldConst S Φ Γ t
              | _ => pure (.ok (.coeId A a0 a1 r r' b'))
    | _ + 1, _, _, d, _, Φ, _, .quotEq a0 a1 rel r => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r .zero) with
        | true => pure (.ok (.quotIn a0))
        | false =>
            match ← entailsDecM d Φ (.ceq r .one) with
            | true => pure (.ok (.quotIn a1))
            | false => pure (.ok (.quotEq a0 a1 rel r))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .quotTrunc x y p q r s => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r .zero) with
        | true => whnfTmM fuel unfoldConst S Φ Γ (.papp p s)
        | false =>
            match ← entailsDecM d Φ (.ceq r .one) with
            | true => whnfTmM fuel unfoldConst S Φ Γ (.papp q s)
            | false =>
                match ← entailsDecM d Φ (.ceq s .zero) with
                | true => whnfTmM fuel unfoldConst S Φ Γ x
                | false =>
                    match ← entailsDecM d Φ (.ceq s .one) with
                    | true => whnfTmM fuel unfoldConst S Φ Γ y
                    | false => pure (.ok (.quotTrunc x y p q r s))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .quotRec C f eq tr x => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ x) fun x' =>
          match x' with
          | .quotIn a => do let t ← f.tsubst1FastM a; whnfTmM fuel unfoldConst S Φ Γ t
          | .quotEq a0 a1 rel r =>
              whnfTmM fuel unfoldConst S Φ Γ (quotRecEqReduct eq a0 a1 rel r)
          | .quotTrunc x0 y0 p q r s => do
              let t ← quotRecTruncReductFastM C f eq tr x0 y0 p q r s
              whnfTmM fuel unfoldConst S Φ Γ t
          | .fhcom (.quot A0 R0) r r' φ u a => do
              let t ← quotRecFhcomReductFastM A0 R0 C f eq tr r r' φ u a
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.quotRec C f eq tr x'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeQuot A R r r' b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => whnfTmM fuel unfoldConst S Φ Γ b
        | false =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
              match b' with
              | .quotIn a => pure (.ok (.quotIn (Tm.coe A r r' a)))
              | .quotEq a0 a1 rel s => do
                  let t ← coeQuotEqReductFastM A R r r' a0 a1 rel s
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .quotTrunc x y p q s1 s2 => do
                  let t ← coeQuotTruncReductFastM A R r r' x y p q s1 s2
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .fhcom (.quot _ _) s s' ψ v c => do
                  let t ← coeQuotFhcomReductFastM A R r r' s s' ψ v c
                  whnfTmM fuel unfoldConst S Φ Γ t
              | _ => pure (.ok (.coeQuot A R r r' b'))
    | _ + 1, _, _, d, _, Φ, _, .glueP f g c r => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r .zero) with
        | true => pure (.ok (.inlP (.app f c)))
        | false =>
            match ← entailsDecM d Φ (.ceq r .one) with
            | true => pure (.ok (.inrP (.app g c)))
            | false => pure (.ok (.glueP f g c r))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .pushoutRec M fl fr fg x => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ x) fun x' =>
          match x' with
          | .inlP a => do let t ← fl.tsubst1FastM a; whnfTmM fuel unfoldConst S Φ Γ t
          | .inrP b => do let t ← fr.tsubst1FastM b; whnfTmM fuel unfoldConst S Φ Γ t
          | .glueP _ _ c r => do
              let g1 ← fg.dsubst1FastM r
              let t ← g1.tsubst1FastM c
              whnfTmM fuel unfoldConst S Φ Γ t
          | .fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a => do
              let t ← pushoutRecFhcomReductFastM A0 B0 C0 f0 g0 M fl fr fg r r' φ u a
              whnfTmM fuel unfoldConst S Φ Γ t
          | _ => pure (.ok (.pushoutRec M fl fr fg x'))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coePushout A B C f g r r' b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => whnfTmM fuel unfoldConst S Φ Γ b
        | false =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
              match b' with
              | .inlP a => pure (.ok (.inlP (Tm.coe A r r' a)))
              | .inrP b0 => pure (.ok (.inrP (Tm.coe B r r' b0)))
              | .glueP _ _ c s => do
                  let t ← coePushoutGlueReductFastM A B C f g r r' c s
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .fhcom (.pushout _ _ _ _ _) s s' ψ v c => do
                  let t ← coePushoutFhcomReductFastM A B C f g r r' s s' ψ v c
                  whnfTmM fuel unfoldConst S Φ Γ t
              | _ => pure (.ok (.coePushout A B C f g r r' b'))
    | _ + 1, _, _, _, _, _, _, .coeHit A r r' b => do
        MonadTick.tick
        pure (.ok (.coeHit A r r' b))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .split φ u ψ v => do
        MonadTick.tick
        match ← entailsDecM d Φ φ with
        | true => whnfTmM fuel unfoldConst S Φ Γ u
        | false =>
            match ← entailsDecM d Φ ψ with
            | true => whnfTmM fuel unfoldConst S Φ Γ v
            | false => pure (.ok (.split φ u ψ v))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .com A r r' φ u b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => whnfTmM fuel unfoldConst S Φ Γ b
        | false =>
          match ← entailsDecM d Φ φ with
          | true => do
              let t ← u.dsubst1FastM r'
              whnfTmM fuel unfoldConst S Φ Γ t
          | false => do
            let Φ1 ← Φ.dshiftFastM
            let Γ1 ← Γ.dshiftFastM
            CheckOutcome.bindM (whnfTyM fuel S Φ1 Γ1 A) fun A' =>
              match A' with
              | .unit => pure (.ok .tt)
              | .empty => whnfTmM fuel unfoldConst S Φ Γ (.fhcom .empty r r' φ u b)
              | .bool => whnfTmM fuel unfoldConst S Φ Γ (.fhcom .bool r r' φ u b)
              | .nat => whnfTmM fuel unfoldConst S Φ Γ (.fhcom .nat r r' φ u b)
              | .s1 => whnfTmM fuel unfoldConst S Φ Γ (.fhcom .s1 r r' φ u b)
              | .susp A0 => do
                  let t ← comSuspReductFastM A0 r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .trunc A0 => do
                  let t ← comTruncReductFastM A0 r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .id A0 a0 a1 => do
                  let t ← comIdReductFastM A0 a0 a1 r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .quot A0 R0 => do
                  let t ← comQuotReductFastM A0 R0 r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .pushout A0 B0 C0 f0 g0 => do
                  let t ← comPushoutReductFastM A0 B0 C0 f0 g0 r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .pi Dom Cod => do
                  let t ← comPiReductFastM Dom Cod r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .sigma Dom Cod => do
                  let t ← comSigmaReductFastM Dom Cod r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .pathP Body a0 a1 => do
                  let t ← comPathPReductFastM Body a0 a1 r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .sum A0 B0 =>
                  let fallback : Unit → m (CheckOutcome (Tm d _)) := fun _ => do
                    match ← tyDown0M (.sum A0 B0) with
                    | some (.sum A1 B1) =>
                        whnfTmM fuel unfoldConst S Φ Γ (.fhcom (.sum A1 B1) r r' φ u b)
                    | _ => pure (.ok (.com (.sum A0 B0) r r' φ u b))
                  CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
                    match b' with
                    | .inl b0 => do
                        let φ1 ← φ.dshiftFastM
                        match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                        | true => whnfTmM fuel unfoldConst S Φ Γ (.inl (.com A0 r r' φ .abort b0))
                        | false =>
                            CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                              match u' with
                              | .inl u0 => whnfTmM fuel unfoldConst S Φ Γ (.inl (.com A0 r r' φ u0 b0))
                              | _ => fallback ()
                    | .inr b0 => do
                        let φ1 ← φ.dshiftFastM
                        match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                        | true => whnfTmM fuel unfoldConst S Φ Γ (.inr (.com B0 r r' φ .abort b0))
                        | false =>
                            CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                              match u' with
                              | .inr u0 => whnfTmM fuel unfoldConst S Φ Γ (.inr (.com B0 r r' φ u0 b0))
                              | _ => fallback ()
                    | _ => fallback ()
              | .list A0 =>
                  let fallback : Unit → m (CheckOutcome (Tm d _)) := fun _ => do
                    match ← tyDown0M (.list A0) with
                    | some (.list A1) =>
                        whnfTmM fuel unfoldConst S Φ Γ (.fhcom (.list A1) r r' φ u b)
                    | _ => pure (.ok (.com (.list A0) r r' φ u b))
                  CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
                    match b' with
                    | .nil => do
                        let φ1 ← φ.dshiftFastM
                        match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                        | true => pure (.ok .nil)
                        | false =>
                            CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                              match u' with
                              | .nil => pure (.ok .nil)
                              | _ => fallback ()
                    | .cons bh bt => do
                        let φ1 ← φ.dshiftFastM
                        match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                        | true =>
                            whnfTmM fuel unfoldConst S Φ Γ
                              (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt))
                        | false =>
                            CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                              match u' with
                              | .cons uh ut =>
                                  whnfTmM fuel unfoldConst S Φ Γ
                                    (.cons (.com A0 r r' φ uh bh) (.com (.list A0) r r' φ ut bt))
                              | _ => fallback ()
                    | _ => fallback ()
              | .u _ => do
                  let t ← comUReductFastM r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .glue α T0 f0 B0 => do
                  let t ← comGlueReductFastM α T0 f0 B0 r r' φ u b
                  whnfTmM fuel unfoldConst S Φ Γ t
              | .el a => pure (.ok (.com (.el a) r r' φ u b))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .fhcom A r r' φ u b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => whnfTmM fuel unfoldConst S Φ Γ b
        | false =>
          match ← entailsDecM d Φ φ with
          | true => do
              let t ← u.dsubst1FastM r'
              whnfTmM fuel unfoldConst S Φ Γ t
          | false =>
            match A with
            | .bool =>
                CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
                  match b' with
                  | .true => do
                      let φ1 ← φ.dshiftFastM
                      let Φ1 ← Φ.dshiftFastM
                      match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                      | true => pure (.ok .true)
                      | false => do
                          let Γ1 ← Γ.dshiftFastM
                          CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                            match u' with
                            | .true => pure (.ok .true)
                            | _ => pure (.ok (.fhcom .bool r r' φ u b))
                  | .false => do
                      let φ1 ← φ.dshiftFastM
                      let Φ1 ← Φ.dshiftFastM
                      match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                      | true => pure (.ok .false)
                      | false => do
                          let Γ1 ← Γ.dshiftFastM
                          CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                            match u' with
                            | .false => pure (.ok .false)
                            | _ => pure (.ok (.fhcom .bool r r' φ u b))
                  | _ => pure (.ok (.fhcom .bool r r' φ u b))
            | .nat =>
                CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' => do
                  -- With no face holding, composition at `Nat` is its cap: a literal cap is
                  -- returned whole rather than peeled one `succ` per step.
                  let litBot ← match isNatLit b' with
                    | true => do
                        let φ1 ← φ.dshiftFastM
                        let Φ1 ← Φ.dshiftFastM
                        entailsDecM (d + 1) (φ1 :: Φ1) .cbot
                    | false => pure false
                  match litBot with
                  | true => pure (.ok b')
                  | false =>
                    match natCanon b' with
                    | .zero => do
                        let φ1 ← φ.dshiftFastM
                        let Φ1 ← Φ.dshiftFastM
                        match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                        | true => pure (.ok .zero)
                        | false => do
                            let Γ1 ← Γ.dshiftFastM
                            CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                              match natCanon u' with
                              | .zero => pure (.ok .zero)
                              | _ => pure (.ok (.fhcom .nat r r' φ u b))
                    | .succ b0 => do
                        let φ1 ← φ.dshiftFastM
                        let Φ1 ← Φ.dshiftFastM
                        match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                        | true => whnfTmM fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ .abort b0))
                        | false => do
                            let Γ1 ← Γ.dshiftFastM
                            CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                              match natCanon u' with
                              | .succ u0 => whnfTmM fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ u0 b0))
                              | _ => pure (.ok (.fhcom .nat r r' φ u b))
                    | _ => pure (.ok (.fhcom .nat r r' φ u b))
            | .sum A0 B0 =>
                CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
                  match b' with
                  | .inl b0 => do
                      let φ1 ← φ.dshiftFastM
                      let Φ1 ← Φ.dshiftFastM
                      match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                      | true => do
                          let A1 ← A0.dshiftFastM
                          whnfTmM fuel unfoldConst S Φ Γ (.inl (.com A1 r r' φ .abort b0))
                      | false => do
                          let Γ1 ← Γ.dshiftFastM
                          CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                            match u' with
                            | .inl u0 => do
                                let A1 ← A0.dshiftFastM
                                whnfTmM fuel unfoldConst S Φ Γ (.inl (.com A1 r r' φ u0 b0))
                            | _ => pure (.ok (.fhcom (.sum A0 B0) r r' φ u b))
                  | .inr b0 => do
                      let φ1 ← φ.dshiftFastM
                      let Φ1 ← Φ.dshiftFastM
                      match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                      | true => do
                          let B1 ← B0.dshiftFastM
                          whnfTmM fuel unfoldConst S Φ Γ (.inr (.com B1 r r' φ .abort b0))
                      | false => do
                          let Γ1 ← Γ.dshiftFastM
                          CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                            match u' with
                            | .inr u0 => do
                                let B1 ← B0.dshiftFastM
                                whnfTmM fuel unfoldConst S Φ Γ (.inr (.com B1 r r' φ u0 b0))
                            | _ => pure (.ok (.fhcom (.sum A0 B0) r r' φ u b))
                  | _ => pure (.ok (.fhcom (.sum A0 B0) r r' φ u b))
            | .list A0 =>
                CheckOutcome.bindM (whnfTmM fuel true S Φ Γ b) fun b' =>
                  match b' with
                  | .nil => do
                      let φ1 ← φ.dshiftFastM
                      let Φ1 ← Φ.dshiftFastM
                      match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                      | true => pure (.ok .nil)
                      | false => do
                          let Γ1 ← Γ.dshiftFastM
                          CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                            match u' with
                            | .nil => pure (.ok .nil)
                            | _ => pure (.ok (.fhcom (.list A0) r r' φ u b))
                  | .cons bh bt => do
                      let φ1 ← φ.dshiftFastM
                      let Φ1 ← Φ.dshiftFastM
                      match ← entailsDecM (d + 1) (φ1 :: Φ1) .cbot with
                      | true => do
                          let A1 ← A0.dshiftFastM
                          whnfTmM fuel unfoldConst S Φ Γ
                            (.cons (.com A1 r r' φ .abort bh) (.fhcom (.list A0) r r' φ .abort bt))
                      | false => do
                          let Γ1 ← Γ.dshiftFastM
                          CheckOutcome.bindM (whnfTmM fuel true S (φ1 :: Φ1) Γ1 u) fun u' =>
                            match u' with
                            | .cons uh ut => do
                                let A1 ← A0.dshiftFastM
                                whnfTmM fuel unfoldConst S Φ Γ
                                  (.cons (.com A1 r r' φ uh bh) (.fhcom (.list A0) r r' φ ut bt))
                            | _ => pure (.ok (.fhcom (.list A0) r r' φ u b))
                  | _ => pure (.ok (.fhcom (.list A0) r r' φ u b))
            | _ => pure (.ok (.fhcom A r r' φ u b))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .cGlue φ u e b => do
        MonadTick.tick
        match ← entailsDecM d Φ φ with
        | true => whnfTmM fuel unfoldConst S Φ Γ u
        | false => pure (.ok (.cGlue φ u e b))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .glueTm φ U e B u a => do
        MonadTick.tick
        match ← entailsDecM d Φ φ with
        | true => whnfTmM fuel unfoldConst S Φ Γ u
        | false => pure (.ok (.glueTm φ U e B u a))
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .unglue φ e B g => do
        MonadTick.tick
        match ← entailsDecM d Φ φ with
        | true => whnfTmM fuel unfoldConst S Φ Γ (.app (.fst e) g)
        | false =>
            CheckOutcome.bindM (whnfTmM fuel true S Φ Γ g) fun g' =>
              match g' with
              | .glueTm φ' _ e' B' _ a' => do
                  match ← φ.beqM φ' with
                  | true =>
                      match ← e.beqM e' with
                      | true =>
                          match ← B.beqM B' with
                          | true => whnfTmM fuel unfoldConst S Φ Γ a'
                          | false => pure (.ok (.unglue φ e B g'))
                      | false => pure (.ok (.unglue φ e B g'))
                  | false => pure (.ok (.unglue φ e B g'))
              | _ => pure (.ok (.unglue φ e B g'))
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .lift a => do
        MonadTick.tick
        CheckOutcome.bindM (whnfTmM fuel true S Φ Γ a) fun a' =>
          match a' with
          | .cEmpty l => pure (.ok (.cEmpty (.succ l)))
          | .cUnit l => pure (.ok (.cUnit (.succ l)))
          | .cBool l => pure (.ok (.cBool (.succ l)))
          | .cNat l => pure (.ok (.cNat (.succ l)))
          | .cU l j => pure (.ok (.cU (.succ l) j))
          | .cSum x y => pure (.ok (.cSum (.lift x) (.lift y)))
          | .cPi x y => pure (.ok (.cPi (.lift x) (.lift y)))
          | .cSigma x y => pure (.ok (.cSigma (.lift x) (.lift y)))
          | .cPathP x x0 x1 => pure (.ok (.cPathP (.lift x) x0 x1))
          | .cGlue φ u e b => whnfTmM fuel unfoldConst S Φ Γ (.cGlue φ (.lift u) e (.lift b))
          | .cList x => pure (.ok (.cList (.lift x)))
          | .cS1 l => pure (.ok (.cS1 (.succ l)))
          | .cSusp x => pure (.ok (.cSusp (.lift x)))
          | .cTrunc x => pure (.ok (.cTrunc (.lift x)))
          | .cId x x0 x1 => pure (.ok (.cId (.lift x) x0 x1))
          | .cQuot x y => pure (.ok (.cQuot (.lift x) (.lift y)))
          | .cPushout a b c f g => pure (.ok (.cPushout (.lift a) (.lift b) (.lift c) f g))
          | _ => pure (.ok (.lift a'))
    | _ + 1, _, _, _, _, _, _, .var i => do MonadTick.tick; pure (.ok (.var i))
    | _ + 1, _, _, _, _, _, _, .tt => do MonadTick.tick; pure (.ok .tt)
    | _ + 1, _, _, _, _, _, _, .true => do MonadTick.tick; pure (.ok .true)
    | _ + 1, _, _, _, _, _, _, .false => do MonadTick.tick; pure (.ok .false)
    | _ + 1, _, _, _, _, _, _, .zero => do MonadTick.tick; pure (.ok .zero)
    | _ + 1, _, _, _, _, _, _, .natLit k => do MonadTick.tick; pure (.ok (.natLit k))
    | _ + 1, _, _, _, _, _, _, .succ k => do MonadTick.tick; pure (.ok (.succ k))
    | _ + 1, _, _, _, _, _, _, .inl a => do MonadTick.tick; pure (.ok (.inl a))
    | _ + 1, _, _, _, _, _, _, .inr b => do MonadTick.tick; pure (.ok (.inr b))
    | _ + 1, _, _, _, _, _, _, .lam A b => do MonadTick.tick; pure (.ok (.lam A b))
    | _ + 1, _, _, _, _, _, _, .pair a b => do MonadTick.tick; pure (.ok (.pair a b))
    | _ + 1, _, _, _, _, _, _, .plam b => do MonadTick.tick; pure (.ok (.plam b))
    | _ + 1, _, _, _, _, _, _, .abort => do MonadTick.tick; pure (.ok .abort)
    | _ + 1, _, _, _, _, _, _, .cEmpty l => do MonadTick.tick; pure (.ok (.cEmpty l))
    | _ + 1, _, _, _, _, _, _, .cUnit l => do MonadTick.tick; pure (.ok (.cUnit l))
    | _ + 1, _, _, _, _, _, _, .cBool l => do MonadTick.tick; pure (.ok (.cBool l))
    | _ + 1, _, _, _, _, _, _, .cNat l => do MonadTick.tick; pure (.ok (.cNat l))
    | _ + 1, _, _, _, _, _, _, .cU l j => do MonadTick.tick; pure (.ok (.cU l j))
    | _ + 1, _, _, _, _, _, _, .cSum a b => do MonadTick.tick; pure (.ok (.cSum a b))
    | _ + 1, _, _, _, _, _, _, .cPi a b => do MonadTick.tick; pure (.ok (.cPi a b))
    | _ + 1, _, _, _, _, _, _, .cSigma a b => do MonadTick.tick; pure (.ok (.cSigma a b))
    | _ + 1, _, _, _, _, _, _, .cPathP a a0 a1 => do MonadTick.tick; pure (.ok (.cPathP a a0 a1))
    | _ + 1, _, _, _, _, _, _, .nil => do MonadTick.tick; pure (.ok .nil)
    | _ + 1, _, _, _, _, _, _, .cons h tl => do MonadTick.tick; pure (.ok (.cons h tl))
    | _ + 1, _, _, _, _, _, _, .cList a => do MonadTick.tick; pure (.ok (.cList a))
    | _ + 1, _, _, _, _, _, _, .base => do MonadTick.tick; pure (.ok .base)
    | _ + 1, _, _, _, _, _, _, .cS1 l => do MonadTick.tick; pure (.ok (.cS1 l))
    | _ + 1, _, _, _, _, _, _, .north => do MonadTick.tick; pure (.ok .north)
    | _ + 1, _, _, _, _, _, _, .south => do MonadTick.tick; pure (.ok .south)
    | _ + 1, _, _, _, _, _, _, .cSusp a => do MonadTick.tick; pure (.ok (.cSusp a))
    | _ + 1, _, _, _, _, _, _, .inTrunc a => do MonadTick.tick; pure (.ok (.inTrunc a))
    | _ + 1, _, _, _, _, _, _, .cTrunc a => do MonadTick.tick; pure (.ok (.cTrunc a))
    | _ + 1, _, _, _, _, _, _, .idIn φ p => do MonadTick.tick; pure (.ok (.idIn φ p))
    | _ + 1, _, _, _, _, _, _, .cId a a0 a1 => do MonadTick.tick; pure (.ok (.cId a a0 a1))
    | _ + 1, _, _, _, _, _, _, .quotIn a => do MonadTick.tick; pure (.ok (.quotIn a))
    | _ + 1, _, _, _, _, _, _, .cQuot a r => do MonadTick.tick; pure (.ok (.cQuot a r))
    | _ + 1, _, _, _, _, _, _, .inlP a => do MonadTick.tick; pure (.ok (.inlP a))
    | _ + 1, _, _, _, _, _, _, .inrP b => do MonadTick.tick; pure (.ok (.inrP b))
    | _ + 1, _, _, _, _, _, _, .cPushout a b c f g => do MonadTick.tick; pure (.ok (.cPushout a b c f g))
end

/-- What production runs for `whnfTy`: `whnfTyM` in `Id` (`whnfTyFast_eq`, `Eval/Run.lean`). -/
def whnfTyFast (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    CheckOutcome (Ty d n) :=
  Id.run (whnfTyM fuel S Φ Γ A)

/-- What production runs for `whnfTm`: `whnfTmM` in `Id` (`whnfTmFast_eq`, `Eval/Run.lean`). -/
def whnfTmFast (fuel : Nat) (unfoldConst : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d)
    (Γ : Ctx d n) (t : Tm d n) : CheckOutcome (Tm d n) :=
  Id.run (whnfTmM fuel unfoldConst S Φ Γ t)

end Feijoa.Kernel
