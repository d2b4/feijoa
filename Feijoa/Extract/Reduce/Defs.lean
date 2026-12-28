import Feijoa.Rules.CofDec.Defs
import Feijoa.Syntax.FastSubst.Reducts
import Feijoa.Syntax.LvlSubst.Fast
import Feijoa.Syntax.TermEq
import Feijoa.Syntax.LvlSubst.Defs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Complete Constructive Cofibration Satisfaction & Refutation -/

/-- Linear-time `O(|a|)` constructive boolean evaluator for `CofSat ρ a`. -/
def extCofSatBool {k d : Nat} (ρ : DSub k d) : Cof d → Bool
  | .ceq r s => decide (r.subst ρ = s.subst ρ)
  | .cor a b => extCofSatBool ρ a || extCofSatBool ρ b
  | .cand a b => extCofSatBool ρ a && extCofSatBool ρ b
  | .call a => extCofSatBool (DSub.lift ρ) a

/-- `extCofSatBool DSub.id` without the `DSub.lift` closure under `∀` (issue #125):
    `DSub.lift DSub.id = DSub.id`, so the assignment stays the identity
    (`extCofSatIdBool_eq`). `∨` and `∧` short-circuit as `||` and `&&` do, and `Dim.beq` compares
    endpoints in constant time without the derived `DecidableEq` instance's `decide`. -/
def extCofSatIdBool {d : Nat} : Cof d → Bool
  | .ceq r s => r.beq s
  | .cor a b =>
      match extCofSatIdBool a with
      | true => true
      | false => extCofSatIdBool b
  | .cand a b =>
      match extCofSatIdBool a with
      | true => extCofSatIdBool b
      | false => false
  | .call a => extCofSatIdBool a

theorem extCofSatIdBool_ceq {d : Nat} (r s : Dim d) :
    extCofSatIdBool (.ceq r s) = decide (r = s) := Dim.beq_eq_decide r s

theorem extCofSatIdBool_cor {d : Nat} (a b : Cof d) :
    extCofSatIdBool (.cor a b) = (extCofSatIdBool a || extCofSatIdBool b) := by
  show (match extCofSatIdBool a with | true => true | false => extCofSatIdBool b) = _
  cases extCofSatIdBool a <;> rfl

theorem extCofSatIdBool_cand {d : Nat} (a b : Cof d) :
    extCofSatIdBool (.cand a b) = (extCofSatIdBool a && extCofSatIdBool b) := by
  show (match extCofSatIdBool a with | true => extCofSatIdBool b | false => false) = _
  cases extCofSatIdBool a <;> rfl

theorem extCofSatIdBool_call {d : Nat} (a : Cof (d + 1)) :
    extCofSatIdBool (.call a) = extCofSatIdBool a := rfl

/-- Constructive boolean truth value of a 0-dimensional cofibration `φ : Cof 0` (`[] ⊢ φ`). -/
def extCofEval0 (φ : Cof 0) : Bool :=
  extCofSatIdBool φ

def isRefutable0 (φ : Cof 0) : Bool :=
  entailsDec 0 [φ] .cbot

/-! ## 1b. Dropping the tube of a composition on a face that cannot hold (issue #503) -/

/-- Stands for the tube of a composition whose face cannot hold. It has every type under such a face.
    It is not just `abort`, because a `coe` has `abort` for its tube from the start, and `whole` must
    tell the two apart. -/
@[match_pattern] abbrev droppedTube {d n : Nat} : Tm d n := .split .cbot .abort .cbot .abort

/-- The tube `u` of a composition on `φ`, or `droppedTube` if `φ` cannot hold. The `Glue` rule copies
    its tube twice, so a tube that is never used would double in size with each nested `Glue`. -/
def extLiveTube {d n : Nat} (φ : Cof d) (u : Tm (d + 1) n) : Tm (d + 1) n :=
  if entailsDec d [φ] .cbot then droppedTube else u

mutual
  /-- No `droppedTube` occurs in the type. Dropping tubes can make two different terms equal, so a rule
      that compares terms also asks that no tube was dropped in them. To keep the test simple, it is
      false for every `split` with `abort` in both branches. -/
  def _root_.Feijoa.Syntax.Ty.whole {d n : Nat} : Ty d n → Bool
    | .leaf _ => true
    | .unOp _ A => A.whole
    | .sum A B => A.whole && B.whole
    | .binder _ A B => A.whole && B.whole
    | .pathP A a0 a1 => A.whole && a0.whole && a1.whole
    | .el a => a.whole
    | .glue _ T e B => T.whole && e.whole && B.whole
    | .id A a0 a1 => A.whole && a0.whole && a1.whole
    | .quot A R => A.whole && R.whole
    | .pushout A B C f g => A.whole && B.whole && C.whole && f.whole && g.whole

  /-- No `droppedTube` occurs in the term (see `Ty.whole`). -/
  def _root_.Feijoa.Syntax.Tm.whole {d n : Nat} : Tm d n → Bool
    | .var _ => true
    | .const _ _ => true
    | .leaf _ => true
    | .unOp _ t => t.whole
    | .binOp _ a b => a.whole && b.whole
    | .cBinder _ a b => a.whole && b.whole
    | .dim1 _ t _ => t.whole
    | .triDim1 _ a b c _ => a.whole && b.whole && c.whole
    | .coeHit A _ _ b => A.whole && b.whole
    | .emptyRec C t => C.whole && t.whole
    | .boolRec C t u0 u1 => C.whole && t.whole && u0.whole && u1.whole
    | .natRec C z s t => C.whole && z.whole && s.whole && t.whole
    | .sumRec C u v t => C.whole && u.whole && v.whole && t.whole
    | .lam A t => A.whole && t.whole
    | .plam t => t.whole
    | .split _ .abort _ .abort => false
    | .split _ t _ u => t.whole && u.whole
    | .com A _ _ _ t b => A.whole && t.whole && b.whole
    | .fhcom A _ _ _ t b => A.whole && t.whole && b.whole
    | .ann t A => t.whole && A.whole
    | .cPathP a a0 a1 => a.whole && a0.whole && a1.whole
    | .cGlue _ t e b => t.whole && e.whole && b.whole
    | .glueTm _ T e B t a => T.whole && e.whole && B.whole && t.whole && a.whole
    | .unglue _ e B g => e.whole && B.whole && g.whole
    | .listRec C z c xs => C.whole && z.whole && c.whole && xs.whole
    | .loop _ => true
    | .s1Rec C b l x => C.whole && b.whole && l.whole && x.whole
    | .suspRec C nT sT m x => C.whole && nT.whole && sT.whole && m.whole && x.whole
    | .squash x y _ => x.whole && y.whole
    | .truncRec C f sq x => C.whole && f.whole && sq.whole && x.whole
    | .idIn _ p => p.whole
    | .idRec A a0 C dT e => A.whole && a0.whole && C.whole && dT.whole && e.whole
    | .cId a a0 a1 => a.whole && a0.whole && a1.whole
    | .quotTrunc x y p q _ _ => x.whole && y.whole && p.whole && q.whole
    | .quotRec C f eq tr x => C.whole && f.whole && eq.whole && tr.whole && x.whole
    | .cQuot a r => a.whole && r.whole
    | .pushoutRec M fl fr fg x => M.whole && fl.whole && fr.whole && fg.whole && x.whole
    | .cPushout a b c f g => a.whole && b.whole && c.whole && f.whole && g.whole
end

/-! ## 2. Dimension & Binder Unshifting (`tryUnshiftTm0`, `tryUnshiftTyVar0`, for `--lift-bool`) -/

/-- Certified dimension unshift: recovers `t0 : Tm 0 n` from `t : Tm 1 n` when `t` does not
    mention dimension variable `0` (`t0.dshift = t` checked by decidable equality; zero
    `WellFounded.fix` so it reduces directly in Lean's kernel by `rfl`). -/
def tryUnshiftTm0 {n : Nat} (t : Tm 1 n) : Option (Tm 0 n) :=
  let t0 := t.dsubst1Fast .zero
  if t0.dshiftFast = t then some t0 else none

def tryUnshiftTyVar0 {d n : Nat} (C : Ty d (n + 1)) : Option (Ty d n) :=
  let C0 := C.tsubst1Fast .true
  if C0.tshiftFast = C then some C0 else none

/-! ## 4. Fuel-Bounded Open Weak-Head & Type Normalizers (`extWhnfTy`, `extWhnfTm`, `extNormTy`) -/

mutual
  /-- Fuel-bounded open type weak-head normalizer for Stage 1 extraction (zero `Kernel` imports).
      Decodes `El` on canonical universe codes + `lift`, and reduces `Glue` when `φ` holds statically. -/
  def extWhnfTy : Nat → Sig → {d n : Nat} → Ty d n → Option (Ty d n)
    | 0, _, _, _, _ => none
    | fuel + 1, S, _, _, A =>
        match A with
        | .el a =>
            (extWhnfTm fuel S a).bind fun a' =>
              match a' with
              | .cEmpty _ => some .empty
              | .cUnit _ => some .unit
              | .cBool _ => some .bool
              | .cNat _ => some .nat
              | .cU _ j => some (.u j)
              | .cSum x y => some (.sum (.el x) (.el y))
              | .cPi x y => some (.pi (.el x) (.el y))
              | .cSigma x y => some (.sigma (.el x) (.el y))
              | .cPathP x x0 x1 => some (.pathP (.el x) x0 x1)
              | .cGlue φ t e b => extWhnfTy fuel S (.glue φ (.el t) e (.el b))
              | .cList x => some (.list (.el x))
              | .cS1 _ => some .s1
              | .cSusp x => some (.susp (.el x))
              | .cTrunc x => some (.trunc (.el x))
              | .cId x x0 x1 => some (.id (.el x) x0 x1)
              | .cQuot x r => some (.quot (.el x) (.el r))
              | .cPushout a b c f g => some (.pushout (.el a) (.el b) (.el c) f g)
              | .lift x => extWhnfTy fuel S (.el x)
              | _ => some (.el a')
        | .glue φ T e B =>
            if extCofSatIdBool φ then
              extWhnfTy fuel S T
            else
              some (.glue φ T e B)
        | _ => some A

  /-- Fuel-bounded open `defDecl`-only term weak-head normalizer for Stage 1 extraction.
      Unfolds only transparent `defDecl` constants; leaves `opaqueDecl` and `axiomDecl` stuck. -/
  def extWhnfTm : Nat → Sig → {d n : Nat} → Tm d n → Option (Tm d n)
    | 0, _, _, _, _ => none
    | fuel + 1, S, _, _, .const c ls =>
        match S.lookup c with
        | some ⟨_, .defDecl body, u⟩ =>
            if ls.length = u then extWhnfTm fuel S (body.lsubstFast ls).closedShiftFast
            else some (.const c ls)
        | _ => some (.const c ls)
    | fuel + 1, S, _, _, .ann e _ => extWhnfTm fuel S e
    | fuel + 1, S, _, _, .app f u =>
        let sp := peelApps f [u]
        (extWhnfTm fuel S sp.1).bind fun head' =>
          match betaSpineStep head' #[] rfl sp.2 with
          | some (reduced, rem) => extWhnfTm fuel S (mkApps reduced rem)
          | none => some (mkApps head' sp.2)
    | fuel + 1, S, _, _, .fst p =>
        (extWhnfTm fuel S p).bind fun p' =>
          match p' with
          | .pair a _ => extWhnfTm fuel S a
          | _ => some (.fst p')
    | fuel + 1, S, _, _, .snd p =>
        (extWhnfTm fuel S p).bind fun p' =>
          match p' with
          | .pair _ b => extWhnfTm fuel S b
          | _ => some (.snd p')
    | fuel + 1, S, _, _, .papp p r =>
        (extWhnfTm fuel S p).bind fun p' =>
          match p' with
          | .plam body => extWhnfTm fuel S (body.dsubst1Fast r)
          | _ => some (.papp p' r)
    | fuel + 1, S, _, _, .boolRec C s u0 u1 =>
        (extWhnfTm fuel S s).bind fun s' =>
          match s' with
          | .true => extWhnfTm fuel S u0
          | .false => extWhnfTm fuel S u1
          | _ => some (.boolRec C s' u0 u1)
    | fuel + 1, S, _, _, .natRec C z step s =>
        (extWhnfTm fuel S s).bind fun s' =>
          match s' with
          | .zero => extWhnfTm fuel S z
          | .succ k => extWhnfTm fuel S (step.tsubst2Fast k (.natRec C z step k))
          | .natLit 0 => extWhnfTm fuel S z
          | .natLit (k + 1) => extWhnfTm fuel S (step.tsubst2Fast (.natLit k) (.natRec C z step (.natLit k)))
          | _ => some (.natRec C z step s')
    | fuel + 1, S, _, _, .sumRec C u v s =>
        (extWhnfTm fuel S s).bind fun s' =>
          match s' with
          | .inl a => extWhnfTm fuel S (u.tsubst1Fast a)
          | .inr b => extWhnfTm fuel S (v.tsubst1Fast b)
          | _ => some (.sumRec C u v s')
    | fuel + 1, S, _, _, .listRec C z c xs =>
        (extWhnfTm fuel S xs).bind fun xs' =>
          match xs' with
          | .nil => extWhnfTm fuel S z
          | .cons h t => extWhnfTm fuel S (c.tsubst3Fast h t (.listRec C z c t))
          | _ => some (.listRec C z c xs')
    | _ + 1, _, _, _, .loop r =>
        match r with
        | .zero => some .base
        | .one => some .base
        | .var i => some (.loop (.var i))
    | fuel + 1, S, _, _, .s1Rec C b l x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .base => extWhnfTm fuel S b
          | .loop r => extWhnfTm fuel S (l.dsubst1Fast r)
          | .fhcom .s1 r r' φ u a => extWhnfTm fuel S (s1RecFhcomReductFast C b l r r' φ u a)
          | _ => some (.s1Rec C b l x')
    | _ + 1, _, _, _, .merid a r =>
        match r with
        | .zero => some .north
        | .one => some .south
        | .var i => some (.merid a (.var i))
    | fuel + 1, S, _, _, .suspRec C nTerm sTerm m x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .north => extWhnfTm fuel S nTerm
          | .south => extWhnfTm fuel S sTerm
          | .merid a r => extWhnfTm fuel S ((m.dsubst1Fast r).tsubst1Fast a)
          | .fhcom (.susp A0) r r' φ u a =>
              extWhnfTm fuel S (suspRecFhcomReductFast A0 C nTerm sTerm m r r' φ u a)
          | _ => some (.suspRec C nTerm sTerm m x')
    | fuel + 1, S, _, _, .coeSusp A r r' b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .north => some .north
            | .south => some .south
            | .merid a s => extWhnfTm fuel S (.merid (Tm.coe A r r' a) s)
            | .fhcom (.susp _) s s' ψ v c =>
                extWhnfTm fuel S (coeSuspFhcomReductFast A r r' s s' ψ v c)
            | _ => some (.coeSusp A r r' b')
    | fuel + 1, S, _, _, .squash x y r =>
        match r with
        | .zero => extWhnfTm fuel S x
        | .one => extWhnfTm fuel S y
        | .var i => some (.squash x y (.var i))
    | fuel + 1, S, _, _, .truncRec C f sq x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .inTrunc a => extWhnfTm fuel S (f.tsubst1Fast a)
          | .squash x0 y0 r => extWhnfTm fuel S (truncRecSquashReduct C f sq x0 y0 r)
          | .fhcom (.trunc A0) r r' φ u a =>
              extWhnfTm fuel S (truncRecFhcomReductFast A0 C f sq r r' φ u a)
          | _ => some (.truncRec C f sq x')
    | fuel + 1, S, _, _, .coeTrunc A r r' b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .inTrunc a => some (.inTrunc (Tm.coe A r r' a))
            | .squash x y s =>
                extWhnfTm fuel S (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s)
            | .fhcom (.trunc _) s s' ψ v c =>
                extWhnfTm fuel S (coeTruncFhcomReductFast A r r' s s' ψ v c)
            | _ => some (.coeTrunc A r r' b')
    | fuel + 1, S, _, _, .idRec A a0 C dTerm e =>
        (extWhnfTm fuel S e).bind fun e' =>
          match e' with
          | .idIn φ p => extWhnfTm fuel S (idRecIdInReductFast A a0 C dTerm φ p)
          | .fhcom (.id _ _ a1') r r' φ u a =>
              extWhnfTm fuel S (idRecFhcomReductFast A a0 a1' C dTerm r r' φ u a)
          | _ => some (.idRec A a0 C dTerm e')
    | fuel + 1, S, _, _, .coeId A a0 a1 r r' b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .idIn φ p => extWhnfTm fuel S (coeIdIdInReductFast A a0 a1 r r' φ p)
            | .fhcom (.id _ _ _) s s' ψ v c =>
                extWhnfTm fuel S (coeIdFhcomReductFast A a0 a1 r r' s s' ψ v c)
            | _ => some (.coeId A a0 a1 r r' b')
    | fuel + 1, S, _, _, .quotEq a0 a1 rel r =>
        match r with
        | .zero => extWhnfTm fuel S (.quotIn a0)
        | .one => extWhnfTm fuel S (.quotIn a1)
        | .var i => some (.quotEq a0 a1 rel (.var i))
    | fuel + 1, S, _, _, .quotTrunc x y p q r s =>
        match r with
        | .zero => extWhnfTm fuel S (.papp p s)
        | .one => extWhnfTm fuel S (.papp q s)
        | .var i =>
            match s with
            | .zero => extWhnfTm fuel S x
            | .one => extWhnfTm fuel S y
            | .var j => some (.quotTrunc x y p q (.var i) (.var j))
    | fuel + 1, S, _, _, .quotRec C f eq tr x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .quotIn a => extWhnfTm fuel S (f.tsubst1Fast a)
          | .quotEq a0 a1 rel r => extWhnfTm fuel S (quotRecEqReduct eq a0 a1 rel r)
          | .quotTrunc x0 y0 p0 q0 r s =>
              extWhnfTm fuel S (quotRecTruncReductFast C f eq tr x0 y0 p0 q0 r s)
          | .fhcom (.quot A0 R0) r r' φ u a =>
              extWhnfTm fuel S (quotRecFhcomReductFast A0 R0 C f eq tr r r' φ u a)
          | _ => some (.quotRec C f eq tr x')
    | fuel + 1, S, _, _, .coeQuot A R r r' b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .quotIn a => some (.quotIn (Tm.coe A r r' a))
            | .quotEq a0 a1 rel s =>
                extWhnfTm fuel S (coeQuotEqReductFast A R r r' a0 a1 rel s)
            | .quotTrunc x y p q s1 s2 =>
                extWhnfTm fuel S (coeQuotTruncReductFast A R r r' x y p q s1 s2)
            | .fhcom (.quot _ _) s s' ψ v c =>
                extWhnfTm fuel S (coeQuotFhcomReductFast A R r r' s s' ψ v c)
            | _ => some (.coeQuot A R r r' b')
    | fuel + 1, S, _, _, .glueP f g c r =>
        match r with
        | .zero => extWhnfTm fuel S (.inlP (.app f c))
        | .one => extWhnfTm fuel S (.inrP (.app g c))
        | .var i => some (.glueP f g c (.var i))
    | fuel + 1, S, _, _, .pushoutRec M fl fr fg x =>
        (extWhnfTm fuel S x).bind fun x' =>
          match x' with
          | .inlP a => extWhnfTm fuel S (fl.tsubst1Fast a)
          | .inrP b => extWhnfTm fuel S (fr.tsubst1Fast b)
          | .glueP _ _ c r => extWhnfTm fuel S ((fg.dsubst1Fast r).tsubst1Fast c)
          | .fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a =>
              extWhnfTm fuel S (pushoutRecFhcomReductFast A0 B0 C0 f0 g0 M fl fr fg r r' φ u a)
          | _ => some (.pushoutRec M fl fr fg x')
    | fuel + 1, S, _, _, .coePushout A B C f g r r' b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else
          (extWhnfTm fuel S b).bind fun b' =>
            match b' with
            | .inlP a => some (.inlP (Tm.coe A r r' a))
            | .inrP b0 => some (.inrP (Tm.coe B r r' b0))
            | .glueP _ _ c s =>
                extWhnfTm fuel S (coePushoutGlueReductFast A B C f g r r' c s)
            | .fhcom (.pushout _ _ _ _ _) s s' ψ v c =>
                extWhnfTm fuel S (coePushoutFhcomReductFast A B C f g r r' s s' ψ v c)
            | _ => some (.coePushout A B C f g r r' b')
    | _ + 1, _, _, _, .coeHit (A@(.leaf _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.unOp .list _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.sum _ _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.binder _ _ _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.pathP _ _ _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.el _)) r r' b
    | _ + 1, _, _, _, .coeHit (A@(.glue _ _ _ _)) r r' b =>
        some (.coeHit A r r' b)
    | fuel + 1, S, _, _, .split φ u1 ψ u2 =>
        if extCofSatIdBool φ then extWhnfTm fuel S u1
        else if extCofSatIdBool ψ then extWhnfTm fuel S u2
        else some (.split φ u1 ψ u2)
    | fuel + 1, S, _, _, .lift a =>
        (extWhnfTm fuel S a).bind fun a' =>
          match a' with
          | .cEmpty l => some (.cEmpty (.succ l))
          | .cUnit l => some (.cUnit (.succ l))
          | .cBool l => some (.cBool (.succ l))
          | .cNat l => some (.cNat (.succ l))
          | .cU l j => some (.cU (.succ l) j)
          | .cSum x y => some (.cSum (.lift x) (.lift y))
          | .cPi x y => some (.cPi (.lift x) (.lift y))
          | .cSigma x y => some (.cSigma (.lift x) (.lift y))
          | .cPathP x x0 x1 => some (.cPathP (.lift x) x0 x1)
          | .cGlue φ u e b => extWhnfTm fuel S (.cGlue φ (.lift u) e (.lift b))
          | .cList x => some (.cList (.lift x))
          | .cS1 l => some (.cS1 (.succ l))
          | .cSusp x => some (.cSusp (.lift x))
          | .cTrunc x => some (.cTrunc (.lift x))
          | .cId x x0 x1 => some (.cId (.lift x) x0 x1)
          | .cQuot x r => some (.cQuot (.lift x) (.lift r))
          | .cPushout a b c f g => some (.cPushout (.lift a) (.lift b) (.lift c) f g)
          | _ => some (.lift a')
    | fuel + 1, S, _, _, .cGlue φ u e b =>
        if extCofSatIdBool φ then extWhnfTm fuel S u
        else some (.cGlue φ u e b)
    | fuel + 1, S, _, _, .glueTm φ T e B u a =>
        if extCofSatIdBool φ then extWhnfTm fuel S u
        else some (.glueTm φ T e B u a)
    | fuel + 1, S, _, _, .unglue φ e B g =>
        if extCofSatIdBool φ then
          extWhnfTm fuel S (.app (.fst e) g)
        else
          (extWhnfTm fuel S g).bind fun g' =>
            match g' with
            | .glueTm φ' _ e' B' _ a =>
                if φ'.beqFast φ && e'.beqFast e && B'.beqFast B && e.whole && B.whole then
                  extWhnfTm fuel S a
                else some (.unglue φ e B g')
            | _ => some (.unglue φ e B g')
    | fuel + 1, S, _, _, .com A r r' φ u b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else if extCofSatIdBool φ then extWhnfTm fuel S (u.dsubst1Fast r')
        else
          (extWhnfTy fuel S A).bind fun A' =>
            match A' with
            | .u _ => extWhnfTm fuel S (comUReductFast r r' φ u b)
            | .glue α T e B =>
                extWhnfTm fuel S (comGlueReductFast α T e B r r' φ (extLiveTube φ u) b)
            | .pi A1 B1 => extWhnfTm fuel S (comPiReductFast A1 B1 r r' φ u b)
            | .sigma A1 B1 => extWhnfTm fuel S (comSigmaReductFast A1 B1 r r' φ u b)
            | .s1 => extWhnfTm fuel S (.fhcom .s1 r r' φ u b)
            | .susp A0 => extWhnfTm fuel S (comSuspReductFast A0 r r' φ u b)
            | .trunc A0 => extWhnfTm fuel S (comTruncReductFast A0 r r' φ u b)
            | .id A0 a0 a1 => extWhnfTm fuel S (comIdReductFast A0 a0 a1 r r' φ u b)
            | .quot A0 R0 => extWhnfTm fuel S (comQuotReductFast A0 R0 r r' φ u b)
            | .pushout A0 B0 C0 f0 g0 => extWhnfTm fuel S (comPushoutReductFast A0 B0 C0 f0 g0 r r' φ u b)
            | _ => some (.com A' r r' φ u b)
    | fuel + 1, S, _, _, .fhcom A r r' φ u b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else if extCofSatIdBool φ then extWhnfTm fuel S (u.dsubst1Fast r')
        else some (.fhcom A r r' φ u b)
    | _ + 1, _, _, _, .var i => some (.var i)
    | _ + 1, _, _, _, .emptyRec C t => some (.emptyRec C t)
    | _ + 1, _, _, _, .tt => some .tt
    | _ + 1, _, _, _, .true => some .true
    | _ + 1, _, _, _, .false => some .false
    | _ + 1, _, _, _, .zero => some .zero
    | _ + 1, _, _, _, .natLit k => some (.natLit k)
    | _ + 1, _, _, _, .succ k => some (.succ k)
    | _ + 1, _, _, _, .inl a => some (.inl a)
    | _ + 1, _, _, _, .inr b => some (.inr b)
    | _ + 1, _, _, _, .lam A b => some (.lam A b)
    | _ + 1, _, _, _, .pair a b => some (.pair a b)
    | _ + 1, _, _, _, .plam b => some (.plam b)
    | _ + 1, _, _, _, .abort => some .abort
    | _ + 1, _, _, _, .cEmpty l => some (.cEmpty l)
    | _ + 1, _, _, _, .cUnit l => some (.cUnit l)
    | _ + 1, _, _, _, .cBool l => some (.cBool l)
    | _ + 1, _, _, _, .cNat l => some (.cNat l)
    | _ + 1, _, _, _, .cU l j => some (.cU l j)
    | _ + 1, _, _, _, .cSum a b => some (.cSum a b)
    | _ + 1, _, _, _, .cPi a b => some (.cPi a b)
    | _ + 1, _, _, _, .cSigma a b => some (.cSigma a b)
    | _ + 1, _, _, _, .cPathP a a0 a1 => some (.cPathP a a0 a1)
    | _ + 1, _, _, _, .nil => some .nil
    | _ + 1, _, _, _, .cons h tl => some (.cons h tl)
    | _ + 1, _, _, _, .cList a => some (.cList a)
    | _ + 1, _, _, _, .base => some .base
    | _ + 1, _, _, _, .cS1 l => some (.cS1 l)
    | _ + 1, _, _, _, .north => some .north
    | _ + 1, _, _, _, .south => some .south
    | _ + 1, _, _, _, .cSusp a => some (.cSusp a)
    | _ + 1, _, _, _, .inTrunc a => some (.inTrunc a)
    | _ + 1, _, _, _, .cTrunc a => some (.cTrunc a)
    | _ + 1, _, _, _, .idIn φ p => some (.idIn φ p)
    | _ + 1, _, _, _, .cId a a0 a1 => some (.cId a a0 a1)
    | _ + 1, _, _, _, .quotIn a => some (.quotIn a)
    | _ + 1, _, _, _, .cQuot a r => some (.cQuot a r)
    | _ + 1, _, _, _, .inlP a => some (.inlP a)
    | _ + 1, _, _, _, .inrP b => some (.inrP b)
    | _ + 1, _, _, _, .cPushout a b c f g => some (.cPushout a b c f g)
end

def extNormTyAux : Nat → Sig → {d n : Nat} → Ty d n → Option (Ty d n)
  | 0, _, _, _, _ => none
  | fuel + 1, S, _, _, A =>
      if A.isF2Skeleton then some A
      else
        (extWhnfTy (fuel + 1) S A).bind fun A' =>
          match A' with
          | .sum A1 A2 => do
              let B1 ← extNormTyAux fuel S A1
              let B2 ← extNormTyAux fuel S A2
              some (.sum B1 B2)
          | .pi A1 A2 => do
              let B1 ← extNormTyAux fuel S A1
              let B2 ← extNormTyAux fuel S A2
              some (.pi B1 B2)
          | .sigma A1 A2 => do
              let B1 ← extNormTyAux fuel S A1
              let B2 ← extNormTyAux fuel S A2
              some (.sigma B1 B2)
          | .list A1 => do
              let B1 ← extNormTyAux fuel S A1
              some (.list B1)
          | _ => some A'

/-- Normalize a core type `A` into its `F2`-skeleton / weak-head normal form.
    Guaranteed identity (`some A`) on any type with `A.isF2Skeleton = true`. -/
def extNormTy (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) : Option (Ty d n) :=
  if A.isF2Skeleton then some A else extNormTyAux fuel S A


end Feijoa.Extract
