import Feijoa.Rules.CofDec.Defs
import Feijoa.Syntax.FastSubst.Reducts
import Feijoa.Syntax.FastSubst.Counted
import Feijoa.Syntax.LvlSubst.Counted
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

/-- The counted source of `extCofSatIdBool` (issue #124): one `MonadTick.tick` per `Cof` node it
    visits. `∨` and `∧` short-circuit as `||` and `&&` do, and `Dim.beq` compares endpoints in
    constant time without the derived `DecidableEq` instance's `decide`. -/
@[specialize] def extCofSatIdBoolM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    Cof d → m Bool
  | .ceq r s => do MonadTick.tick; pure (r.beq s)
  | .cor a b => do
      MonadTick.tick
      match ← extCofSatIdBoolM a with
      | true => pure true
      | false => extCofSatIdBoolM b
  | .cand a b => do
      MonadTick.tick
      match ← extCofSatIdBoolM a with
      | true => extCofSatIdBoolM b
      | false => pure false
  | .call a => do MonadTick.tick; extCofSatIdBoolM a

/-- `extCofSatBool DSub.id` without the `DSub.lift` closure under `∀` (issue #125):
    `DSub.lift DSub.id = DSub.id`, so the assignment stays the identity
    (`extCofSatIdBool_eq`). `extCofSatIdBoolM` run in `Id`. -/
def extCofSatIdBool {d : Nat} (φ : Cof d) : Bool := Id.run (extCofSatIdBoolM φ)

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
                if φ'.beqFast φ && e'.beqFast e && B'.beqFast B then extWhnfTm fuel S a
                else some (.unglue φ e B g')
            | _ => some (.unglue φ e B g')
    | fuel + 1, S, _, _, .com A r r' φ u b =>
        if Dim.beq r r' then extWhnfTm fuel S b
        else if extCofSatIdBool φ then extWhnfTm fuel S (u.dsubst1Fast r')
        else
          (extWhnfTy fuel S A).bind fun A' =>
            match A' with
            | .u _ => extWhnfTm fuel S (comUReductFast r r' φ u b)
            | .glue α T e B => extWhnfTm fuel S (comGlueReductFast α T e B r r' φ u b)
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


/-! ## 5. Counted Sources of the Reducer (issue #124, row 2)

`extWhnfTyM`/`extWhnfTmM`, `extNormTyAuxM` and `extNormTyM` are the `MonadTick` sources of the
reducer: one tick per call, every helper through its counted source (`Sig.lookupM`,
`Lvl.listLenEqM` for the `ls.length = u` check, `Tm.lsubstM`, `Tm.closedShiftFastM`, the
substitution and reduct sources, `extCofSatIdBoolM`, `{Cof,Ty,Tm}.beqM`, `Ty.isF2SkeletonM`), and
each `Option.bind` of the definitions above written as a `match` on the counted result.
Production runs them in `Id` (`extWhnfTmFast`, `extNormTyFast`). The definitions above stay as the
ones `Reduce/Sound.lean` and `Bridge/ExtractSim.lean` reason about, and `extWhnfTmM_id`,
`extNormTyM_id` (`Reduce/Run.lean`) show that the `Id` run equals them at every fuel. -/

/-- `ls.length = k` on a level list, counted: one step per element looked at, and one for the
    end. It stops at the first mismatch instead of computing `List.length`. -/
@[specialize] def _root_.Feijoa.Syntax.Lvl.listLenEqM {m : Type → Type} [Monad m] [MonadTick m] :
    List Lvl → Nat → m Bool
  | [], 0 => do MonadTick.tick; pure true
  | [], _ + 1 => do MonadTick.tick; pure false
  | _ :: _, 0 => do MonadTick.tick; pure false
  | _ :: rest, k + 1 => do MonadTick.tick; Feijoa.Syntax.Lvl.listLenEqM rest k

/-- `Ty.isF2Skeleton`'s counted source: one step per type node it visits; `sum`/`binder` stop at
    the first component that is not an `F2` skeleton, as `&&` does. -/
@[specialize] def _root_.Feijoa.Syntax.Ty.isF2SkeletonM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
    Ty d n → m Bool
  | .empty | .unit | .bool | .nat | .pathP _ _ _ | .id _ _ _ => do MonadTick.tick; pure true
  | .sum A B => do
      MonadTick.tick
      match ← A.isF2SkeletonM with
      | true => B.isF2SkeletonM
      | false => pure false
  | .binder _ A B => do
      MonadTick.tick
      match ← A.isF2SkeletonM with
      | true => B.isF2SkeletonM
      | false => pure false
  | .list A => do MonadTick.tick; A.isF2SkeletonM
  | .u _ | .el _ | .glue _ _ _ _ | .s1 | .susp _ | .trunc _ | .quot _ _ | .pushout _ _ _ _ _ => do
      MonadTick.tick; pure false

set_option maxHeartbeats 1000000 in
mutual
  /-- `extWhnfTy`'s counted source: one tick per call. -/
  @[specialize] def extWhnfTyM {m : Type → Type} [Monad m] [MonadTick m] :
      Nat → Sig → {d n : Nat} → Ty d n → m (Option (Ty d n))
    | 0, _, _, _, _ => do MonadTick.tick; pure none
    | fuel + 1, S, _, _, A => do
        MonadTick.tick
        match A with
        | .el a =>
            match ← extWhnfTmM fuel S a with
            | none => pure none
            | some a' =>
              match a' with
              | .cEmpty _ => pure (some .empty)
              | .cUnit _ => pure (some .unit)
              | .cBool _ => pure (some .bool)
              | .cNat _ => pure (some .nat)
              | .cU _ j => pure (some (.u j))
              | .cSum x y => pure (some (.sum (.el x) (.el y)))
              | .cPi x y => pure (some (.pi (.el x) (.el y)))
              | .cSigma x y => pure (some (.sigma (.el x) (.el y)))
              | .cPathP x x0 x1 => pure (some (.pathP (.el x) x0 x1))
              | .cGlue φ t e b => extWhnfTyM fuel S (.glue φ (.el t) e (.el b))
              | .cList x => pure (some (.list (.el x)))
              | .cS1 _ => pure (some .s1)
              | .cSusp x => pure (some (.susp (.el x)))
              | .cTrunc x => pure (some (.trunc (.el x)))
              | .cId x x0 x1 => pure (some (.id (.el x) x0 x1))
              | .cQuot x r => pure (some (.quot (.el x) (.el r)))
              | .cPushout a b c f g => pure (some (.pushout (.el a) (.el b) (.el c) f g))
              | .lift x => extWhnfTyM fuel S (.el x)
              | _ => pure (some (.el a'))
        | .glue φ T e B =>
            match ← extCofSatIdBoolM φ with
            | true => extWhnfTyM fuel S T
            | false => pure (some (.glue φ T e B))
        | _ => pure (some A)

  /-- `extWhnfTm`'s counted source: one tick per call. -/
  @[specialize] def extWhnfTmM {m : Type → Type} [Monad m] [MonadTick m] :
      Nat → Sig → {d n : Nat} → Tm d n → m (Option (Tm d n))
    | 0, _, _, _, _ => do MonadTick.tick; pure none
    | fuel + 1, S, _, _, .const c ls => do
        MonadTick.tick
        match ← S.lookupM c with
        | some ⟨_, .defDecl body, u⟩ =>
            match ← Lvl.listLenEqM ls u with
            | true => do
                let b ← body.lsubstM ls
                let b ← b.closedShiftFastM
                extWhnfTmM fuel S b
            | false => pure (some (.const c ls))
        | _ => pure (some (.const c ls))
    | fuel + 1, S, _, _, .ann e _ => do MonadTick.tick; extWhnfTmM fuel S e
    | fuel + 1, S, _, _, .app f u => do
        MonadTick.tick
        let (hd, args) ← peelAppsM f [u]
        match ← extWhnfTmM fuel S hd with
        | none => pure none
        | some head' =>
            match ← betaSpineStepM head' ⟨[]⟩ (Eq.refl 0) args with
            | some (reduced, rem) => do
                let t ← mkAppsM reduced rem
                extWhnfTmM fuel S t
            | none => do
                let t ← mkAppsM head' args
                pure (some t)
    | fuel + 1, S, _, _, .fst p => do
        MonadTick.tick
        match ← extWhnfTmM fuel S p with
        | none => pure none
        | some p' =>
            match p' with
            | .pair a _ => extWhnfTmM fuel S a
            | _ => pure (some (.fst p'))
    | fuel + 1, S, _, _, .snd p => do
        MonadTick.tick
        match ← extWhnfTmM fuel S p with
        | none => pure none
        | some p' =>
            match p' with
            | .pair _ b => extWhnfTmM fuel S b
            | _ => pure (some (.snd p'))
    | fuel + 1, S, _, _, .papp p r => do
        MonadTick.tick
        match ← extWhnfTmM fuel S p with
        | none => pure none
        | some p' =>
            match p' with
            | .plam body => do
                let t ← body.dsubst1FastM r
                extWhnfTmM fuel S t
            | _ => pure (some (.papp p' r))
    | fuel + 1, S, _, _, .boolRec C s u0 u1 => do
        MonadTick.tick
        match ← extWhnfTmM fuel S s with
        | none => pure none
        | some s' =>
            match s' with
            | .true => extWhnfTmM fuel S u0
            | .false => extWhnfTmM fuel S u1
            | _ => pure (some (.boolRec C s' u0 u1))
    | fuel + 1, S, _, _, .natRec C z step s => do
        MonadTick.tick
        match ← extWhnfTmM fuel S s with
        | none => pure none
        | some s' =>
            match s' with
            | .zero => extWhnfTmM fuel S z
            | .succ k => do
                let t ← step.tsubst2FastM k (.natRec C z step k)
                extWhnfTmM fuel S t
            | .natLit 0 => extWhnfTmM fuel S z
            | .natLit (k + 1) => do
                let t ← step.tsubst2FastM (.natLit k) (.natRec C z step (.natLit k))
                extWhnfTmM fuel S t
            | _ => pure (some (.natRec C z step s'))
    | fuel + 1, S, _, _, .sumRec C u v s => do
        MonadTick.tick
        match ← extWhnfTmM fuel S s with
        | none => pure none
        | some s' =>
            match s' with
            | .inl a => do
                let t ← u.tsubst1FastM a
                extWhnfTmM fuel S t
            | .inr b => do
                let t ← v.tsubst1FastM b
                extWhnfTmM fuel S t
            | _ => pure (some (.sumRec C u v s'))
    | fuel + 1, S, _, _, .listRec C z c xs => do
        MonadTick.tick
        match ← extWhnfTmM fuel S xs with
        | none => pure none
        | some xs' =>
            match xs' with
            | .nil => extWhnfTmM fuel S z
            | .cons h t => do
                let t' ← c.tsubst3FastM h t (.listRec C z c t)
                extWhnfTmM fuel S t'
            | _ => pure (some (.listRec C z c xs'))
    | _ + 1, _, _, _, .loop r => do
        MonadTick.tick
        match r with
        | .zero => pure (some .base)
        | .one => pure (some .base)
        | .var i => pure (some (.loop (.var i)))
    | fuel + 1, S, _, _, .s1Rec C b l x => do
        MonadTick.tick
        match ← extWhnfTmM fuel S x with
        | none => pure none
        | some x' =>
            match x' with
            | .base => extWhnfTmM fuel S b
            | .loop r => do
                let t ← l.dsubst1FastM r
                extWhnfTmM fuel S t
            | .fhcom .s1 r r' φ u a => do
                let t ← s1RecFhcomReductFastM C b l r r' φ u a
                extWhnfTmM fuel S t
            | _ => pure (some (.s1Rec C b l x'))
    | _ + 1, _, _, _, .merid a r => do
        MonadTick.tick
        match r with
        | .zero => pure (some .north)
        | .one => pure (some .south)
        | .var i => pure (some (.merid a (.var i)))
    | fuel + 1, S, _, _, .suspRec C nTerm sTerm mer x => do
        MonadTick.tick
        match ← extWhnfTmM fuel S x with
        | none => pure none
        | some x' =>
            match x' with
            | .north => extWhnfTmM fuel S nTerm
            | .south => extWhnfTmM fuel S sTerm
            | .merid a r => do
                let t ← mer.dsubst1FastM r
                let t ← t.tsubst1FastM a
                extWhnfTmM fuel S t
            | .fhcom (.susp A0) r r' φ u a => do
                let t ← suspRecFhcomReductFastM A0 C nTerm sTerm mer r r' φ u a
                extWhnfTmM fuel S t
            | _ => pure (some (.suspRec C nTerm sTerm mer x'))
    | fuel + 1, S, _, _, .coeSusp A r r' b => do
        MonadTick.tick
        match Dim.beq r r' with
        | true => extWhnfTmM fuel S b
        | false =>
            match ← extWhnfTmM fuel S b with
            | none => pure none
            | some b' =>
                match b' with
                | .north => pure (some .north)
                | .south => pure (some .south)
                | .merid a s => extWhnfTmM fuel S (.merid (Tm.coe A r r' a) s)
                | .fhcom (.susp _) s s' ψ v c => do
                    let t ← coeSuspFhcomReductFastM A r r' s s' ψ v c
                    extWhnfTmM fuel S t
                | _ => pure (some (.coeSusp A r r' b'))
    | fuel + 1, S, _, _, .squash x y r => do
        MonadTick.tick
        match r with
        | .zero => extWhnfTmM fuel S x
        | .one => extWhnfTmM fuel S y
        | .var i => pure (some (.squash x y (.var i)))
    | fuel + 1, S, _, _, .truncRec C f sq x => do
        MonadTick.tick
        match ← extWhnfTmM fuel S x with
        | none => pure none
        | some x' =>
            match x' with
            | .inTrunc a => do
                let t ← f.tsubst1FastM a
                extWhnfTmM fuel S t
            | .squash x0 y0 r => extWhnfTmM fuel S (truncRecSquashReduct C f sq x0 y0 r)
            | .fhcom (.trunc A0) r r' φ u a => do
                let t ← truncRecFhcomReductFastM A0 C f sq r r' φ u a
                extWhnfTmM fuel S t
            | _ => pure (some (.truncRec C f sq x'))
    | fuel + 1, S, _, _, .coeTrunc A r r' b => do
        MonadTick.tick
        match Dim.beq r r' with
        | true => extWhnfTmM fuel S b
        | false =>
            match ← extWhnfTmM fuel S b with
            | none => pure none
            | some b' =>
                match b' with
                | .inTrunc a => pure (some (.inTrunc (Tm.coe A r r' a)))
                | .squash x y s =>
                    extWhnfTmM fuel S (.squash (.coeTrunc A r r' x) (.coeTrunc A r r' y) s)
                | .fhcom (.trunc _) s s' ψ v c => do
                    let t ← coeTruncFhcomReductFastM A r r' s s' ψ v c
                    extWhnfTmM fuel S t
                | _ => pure (some (.coeTrunc A r r' b'))
    | fuel + 1, S, _, _, .idRec A a0 C dTerm e => do
        MonadTick.tick
        match ← extWhnfTmM fuel S e with
        | none => pure none
        | some e' =>
            match e' with
            | .idIn φ p => do
                let t ← idRecIdInReductFastM A a0 C dTerm φ p
                extWhnfTmM fuel S t
            | .fhcom (.id _ _ a1') r r' φ u a => do
                let t ← idRecFhcomReductFastM A a0 a1' C dTerm r r' φ u a
                extWhnfTmM fuel S t
            | _ => pure (some (.idRec A a0 C dTerm e'))
    | fuel + 1, S, _, _, .coeId A a0 a1 r r' b => do
        MonadTick.tick
        match Dim.beq r r' with
        | true => extWhnfTmM fuel S b
        | false =>
            match ← extWhnfTmM fuel S b with
            | none => pure none
            | some b' =>
                match b' with
                | .idIn φ p => do
                    let t ← coeIdIdInReductFastM A a0 a1 r r' φ p
                    extWhnfTmM fuel S t
                | .fhcom (.id _ _ _) s s' ψ v c => do
                    let t ← coeIdFhcomReductFastM A a0 a1 r r' s s' ψ v c
                    extWhnfTmM fuel S t
                | _ => pure (some (.coeId A a0 a1 r r' b'))
    | fuel + 1, S, _, _, .quotEq a0 a1 rel r => do
        MonadTick.tick
        match r with
        | .zero => extWhnfTmM fuel S (.quotIn a0)
        | .one => extWhnfTmM fuel S (.quotIn a1)
        | .var i => pure (some (.quotEq a0 a1 rel (.var i)))
    | fuel + 1, S, _, _, .quotTrunc x y p q r s => do
        MonadTick.tick
        match r with
        | .zero => extWhnfTmM fuel S (.papp p s)
        | .one => extWhnfTmM fuel S (.papp q s)
        | .var i =>
            match s with
            | .zero => extWhnfTmM fuel S x
            | .one => extWhnfTmM fuel S y
            | .var j => pure (some (.quotTrunc x y p q (.var i) (.var j)))
    | fuel + 1, S, _, _, .quotRec C f eq tr x => do
        MonadTick.tick
        match ← extWhnfTmM fuel S x with
        | none => pure none
        | some x' =>
            match x' with
            | .quotIn a => do
                let t ← f.tsubst1FastM a
                extWhnfTmM fuel S t
            | .quotEq a0 a1 rel r => extWhnfTmM fuel S (quotRecEqReduct eq a0 a1 rel r)
            | .quotTrunc x0 y0 p0 q0 r s => do
                let t ← quotRecTruncReductFastM C f eq tr x0 y0 p0 q0 r s
                extWhnfTmM fuel S t
            | .fhcom (.quot A0 R0) r r' φ u a => do
                let t ← quotRecFhcomReductFastM A0 R0 C f eq tr r r' φ u a
                extWhnfTmM fuel S t
            | _ => pure (some (.quotRec C f eq tr x'))
    | fuel + 1, S, _, _, .coeQuot A R r r' b => do
        MonadTick.tick
        match Dim.beq r r' with
        | true => extWhnfTmM fuel S b
        | false =>
            match ← extWhnfTmM fuel S b with
            | none => pure none
            | some b' =>
                match b' with
                | .quotIn a => pure (some (.quotIn (Tm.coe A r r' a)))
                | .quotEq a0 a1 rel s => do
                    let t ← coeQuotEqReductFastM A R r r' a0 a1 rel s
                    extWhnfTmM fuel S t
                | .quotTrunc x y p q s1 s2 => do
                    let t ← coeQuotTruncReductFastM A R r r' x y p q s1 s2
                    extWhnfTmM fuel S t
                | .fhcom (.quot _ _) s s' ψ v c => do
                    let t ← coeQuotFhcomReductFastM A R r r' s s' ψ v c
                    extWhnfTmM fuel S t
                | _ => pure (some (.coeQuot A R r r' b'))
    | fuel + 1, S, _, _, .glueP f g c r => do
        MonadTick.tick
        match r with
        | .zero => extWhnfTmM fuel S (.inlP (.app f c))
        | .one => extWhnfTmM fuel S (.inrP (.app g c))
        | .var i => pure (some (.glueP f g c (.var i)))
    | fuel + 1, S, _, _, .pushoutRec M fl fr fg x => do
        MonadTick.tick
        match ← extWhnfTmM fuel S x with
        | none => pure none
        | some x' =>
            match x' with
            | .inlP a => do
                let t ← fl.tsubst1FastM a
                extWhnfTmM fuel S t
            | .inrP b => do
                let t ← fr.tsubst1FastM b
                extWhnfTmM fuel S t
            | .glueP _ _ c r => do
                let t ← fg.dsubst1FastM r
                let t ← t.tsubst1FastM c
                extWhnfTmM fuel S t
            | .fhcom (.pushout A0 B0 C0 f0 g0) r r' φ u a => do
                let t ← pushoutRecFhcomReductFastM A0 B0 C0 f0 g0 M fl fr fg r r' φ u a
                extWhnfTmM fuel S t
            | _ => pure (some (.pushoutRec M fl fr fg x'))
    | fuel + 1, S, _, _, .coePushout A B C f g r r' b => do
        MonadTick.tick
        match Dim.beq r r' with
        | true => extWhnfTmM fuel S b
        | false =>
            match ← extWhnfTmM fuel S b with
            | none => pure none
            | some b' =>
                match b' with
                | .inlP a => pure (some (.inlP (Tm.coe A r r' a)))
                | .inrP b0 => pure (some (.inrP (Tm.coe B r r' b0)))
                | .glueP _ _ c s => do
                    let t ← coePushoutGlueReductFastM A B C f g r r' c s
                    extWhnfTmM fuel S t
                | .fhcom (.pushout _ _ _ _ _) s s' ψ v c => do
                    let t ← coePushoutFhcomReductFastM A B C f g r r' s s' ψ v c
                    extWhnfTmM fuel S t
                | _ => pure (some (.coePushout A B C f g r r' b'))
    | fuel + 1, S, _, _, .split φ u1 ψ u2 => do
        MonadTick.tick
        match ← extCofSatIdBoolM φ with
        | true => extWhnfTmM fuel S u1
        | false =>
            match ← extCofSatIdBoolM ψ with
            | true => extWhnfTmM fuel S u2
            | false => pure (some (.split φ u1 ψ u2))
    | fuel + 1, S, _, _, .lift a => do
        MonadTick.tick
        match ← extWhnfTmM fuel S a with
        | none => pure none
        | some a' =>
            match a' with
            | .cEmpty l => pure (some (.cEmpty (.succ l)))
            | .cUnit l => pure (some (.cUnit (.succ l)))
            | .cBool l => pure (some (.cBool (.succ l)))
            | .cNat l => pure (some (.cNat (.succ l)))
            | .cU l j => pure (some (.cU (.succ l) j))
            | .cSum x y => pure (some (.cSum (.lift x) (.lift y)))
            | .cPi x y => pure (some (.cPi (.lift x) (.lift y)))
            | .cSigma x y => pure (some (.cSigma (.lift x) (.lift y)))
            | .cPathP x x0 x1 => pure (some (.cPathP (.lift x) x0 x1))
            | .cGlue φ u e b => extWhnfTmM fuel S (.cGlue φ (.lift u) e (.lift b))
            | .cList x => pure (some (.cList (.lift x)))
            | .cS1 l => pure (some (.cS1 (.succ l)))
            | .cSusp x => pure (some (.cSusp (.lift x)))
            | .cTrunc x => pure (some (.cTrunc (.lift x)))
            | .cId x x0 x1 => pure (some (.cId (.lift x) x0 x1))
            | .cQuot x r => pure (some (.cQuot (.lift x) (.lift r)))
            | .cPushout a b c f g => pure (some (.cPushout (.lift a) (.lift b) (.lift c) f g))
            | _ => pure (some (.lift a'))
    | fuel + 1, S, _, _, .cGlue φ u e b => do
        MonadTick.tick
        match ← extCofSatIdBoolM φ with
        | true => extWhnfTmM fuel S u
        | false => pure (some (.cGlue φ u e b))
    | fuel + 1, S, _, _, .glueTm φ T e B u a => do
        MonadTick.tick
        match ← extCofSatIdBoolM φ with
        | true => extWhnfTmM fuel S u
        | false => pure (some (.glueTm φ T e B u a))
    | fuel + 1, S, _, _, .unglue φ e B g => do
        MonadTick.tick
        match ← extCofSatIdBoolM φ with
        | true => extWhnfTmM fuel S (.app (.fst e) g)
        | false =>
            match ← extWhnfTmM fuel S g with
            | none => pure none
            | some g' =>
                match g' with
                | .glueTm φ' _ e' B' _ a =>
                    match ← φ'.beqM φ with
                    | false => pure (some (.unglue φ e B g'))
                    | true =>
                        match ← e'.beqM e with
                        | false => pure (some (.unglue φ e B g'))
                        | true =>
                            match ← B'.beqM B with
                            | true => extWhnfTmM fuel S a
                            | false => pure (some (.unglue φ e B g'))
                | _ => pure (some (.unglue φ e B g'))
    | fuel + 1, S, _, _, .com A r r' φ u b => do
        MonadTick.tick
        match Dim.beq r r' with
        | true => extWhnfTmM fuel S b
        | false =>
            match ← extCofSatIdBoolM φ with
            | true => do
                let t ← u.dsubst1FastM r'
                extWhnfTmM fuel S t
            | false =>
                match ← extWhnfTyM fuel S A with
                | none => pure none
                | some A' =>
                    match A' with
                    | .u _ => do
                        let t ← comUReductFastM r r' φ u b
                        extWhnfTmM fuel S t
                    | .glue α T e B => do
                        let t ← comGlueReductFastM α T e B r r' φ u b
                        extWhnfTmM fuel S t
                    | .pi A1 B1 => do
                        let t ← comPiReductFastM A1 B1 r r' φ u b
                        extWhnfTmM fuel S t
                    | .sigma A1 B1 => do
                        let t ← comSigmaReductFastM A1 B1 r r' φ u b
                        extWhnfTmM fuel S t
                    | .s1 => extWhnfTmM fuel S (.fhcom .s1 r r' φ u b)
                    | .susp A0 => do
                        let t ← comSuspReductFastM A0 r r' φ u b
                        extWhnfTmM fuel S t
                    | .trunc A0 => do
                        let t ← comTruncReductFastM A0 r r' φ u b
                        extWhnfTmM fuel S t
                    | .id A0 a0 a1 => do
                        let t ← comIdReductFastM A0 a0 a1 r r' φ u b
                        extWhnfTmM fuel S t
                    | .quot A0 R0 => do
                        let t ← comQuotReductFastM A0 R0 r r' φ u b
                        extWhnfTmM fuel S t
                    | .pushout A0 B0 C0 f0 g0 => do
                        let t ← comPushoutReductFastM A0 B0 C0 f0 g0 r r' φ u b
                        extWhnfTmM fuel S t
                    | _ => pure (some (.com A' r r' φ u b))
    | fuel + 1, S, _, _, .fhcom A r r' φ u b => do
        MonadTick.tick
        match Dim.beq r r' with
        | true => extWhnfTmM fuel S b
        | false =>
            match ← extCofSatIdBoolM φ with
            | true => do
                let t ← u.dsubst1FastM r'
                extWhnfTmM fuel S t
            | false => pure (some (.fhcom A r r' φ u b))
    | _ + 1, _, _, _, .coeHit (.leaf k) r r' b => do
        MonadTick.tick; pure (some (.coeHit (.leaf k) r r' b))
    | _ + 1, _, _, _, .coeHit (.unOp .list A) r r' b => do
        MonadTick.tick; pure (some (.coeHit (.unOp .list A) r r' b))
    | _ + 1, _, _, _, .coeHit (.sum A B) r r' b => do
        MonadTick.tick; pure (some (.coeHit (.sum A B) r r' b))
    | _ + 1, _, _, _, .coeHit (.binder op A B) r r' b => do
        MonadTick.tick; pure (some (.coeHit (.binder op A B) r r' b))
    | _ + 1, _, _, _, .coeHit (.pathP A a0 a1) r r' b => do
        MonadTick.tick; pure (some (.coeHit (.pathP A a0 a1) r r' b))
    | _ + 1, _, _, _, .coeHit (.el a) r r' b => do
        MonadTick.tick; pure (some (.coeHit (.el a) r r' b))
    | _ + 1, _, _, _, .coeHit (.glue φ T e B) r r' b => do
        MonadTick.tick; pure (some (.coeHit (.glue φ T e B) r r' b))
    | _ + 1, _, _, _, .var i => do MonadTick.tick; pure (some (.var i))
    | _ + 1, _, _, _, .emptyRec C t => do MonadTick.tick; pure (some (.emptyRec C t))
    | _ + 1, _, _, _, .tt => do MonadTick.tick; pure (some .tt)
    | _ + 1, _, _, _, .true => do MonadTick.tick; pure (some .true)
    | _ + 1, _, _, _, .false => do MonadTick.tick; pure (some .false)
    | _ + 1, _, _, _, .zero => do MonadTick.tick; pure (some .zero)
    | _ + 1, _, _, _, .natLit k => do MonadTick.tick; pure (some (.natLit k))
    | _ + 1, _, _, _, .succ k => do MonadTick.tick; pure (some (.succ k))
    | _ + 1, _, _, _, .inl a => do MonadTick.tick; pure (some (.inl a))
    | _ + 1, _, _, _, .inr b => do MonadTick.tick; pure (some (.inr b))
    | _ + 1, _, _, _, .lam A b => do MonadTick.tick; pure (some (.lam A b))
    | _ + 1, _, _, _, .pair a b => do MonadTick.tick; pure (some (.pair a b))
    | _ + 1, _, _, _, .plam b => do MonadTick.tick; pure (some (.plam b))
    | _ + 1, _, _, _, .abort => do MonadTick.tick; pure (some .abort)
    | _ + 1, _, _, _, .cEmpty l => do MonadTick.tick; pure (some (.cEmpty l))
    | _ + 1, _, _, _, .cUnit l => do MonadTick.tick; pure (some (.cUnit l))
    | _ + 1, _, _, _, .cBool l => do MonadTick.tick; pure (some (.cBool l))
    | _ + 1, _, _, _, .cNat l => do MonadTick.tick; pure (some (.cNat l))
    | _ + 1, _, _, _, .cU l j => do MonadTick.tick; pure (some (.cU l j))
    | _ + 1, _, _, _, .cSum a b => do MonadTick.tick; pure (some (.cSum a b))
    | _ + 1, _, _, _, .cPi a b => do MonadTick.tick; pure (some (.cPi a b))
    | _ + 1, _, _, _, .cSigma a b => do MonadTick.tick; pure (some (.cSigma a b))
    | _ + 1, _, _, _, .cPathP a a0 a1 => do MonadTick.tick; pure (some (.cPathP a a0 a1))
    | _ + 1, _, _, _, .nil => do MonadTick.tick; pure (some .nil)
    | _ + 1, _, _, _, .cons h tl => do MonadTick.tick; pure (some (.cons h tl))
    | _ + 1, _, _, _, .cList a => do MonadTick.tick; pure (some (.cList a))
    | _ + 1, _, _, _, .base => do MonadTick.tick; pure (some .base)
    | _ + 1, _, _, _, .cS1 l => do MonadTick.tick; pure (some (.cS1 l))
    | _ + 1, _, _, _, .north => do MonadTick.tick; pure (some .north)
    | _ + 1, _, _, _, .south => do MonadTick.tick; pure (some .south)
    | _ + 1, _, _, _, .cSusp a => do MonadTick.tick; pure (some (.cSusp a))
    | _ + 1, _, _, _, .inTrunc a => do MonadTick.tick; pure (some (.inTrunc a))
    | _ + 1, _, _, _, .cTrunc a => do MonadTick.tick; pure (some (.cTrunc a))
    | _ + 1, _, _, _, .idIn φ p => do MonadTick.tick; pure (some (.idIn φ p))
    | _ + 1, _, _, _, .cId a a0 a1 => do MonadTick.tick; pure (some (.cId a a0 a1))
    | _ + 1, _, _, _, .quotIn a => do MonadTick.tick; pure (some (.quotIn a))
    | _ + 1, _, _, _, .cQuot a r => do MonadTick.tick; pure (some (.cQuot a r))
    | _ + 1, _, _, _, .inlP a => do MonadTick.tick; pure (some (.inlP a))
    | _ + 1, _, _, _, .inrP b => do MonadTick.tick; pure (some (.inrP b))
    | _ + 1, _, _, _, .cPushout a b c f g => do MonadTick.tick; pure (some (.cPushout a b c f g))
end

/-- `extNormTyAux`'s counted source: one tick per call. -/
@[specialize] def extNormTyAuxM {m : Type → Type} [Monad m] [MonadTick m] :
    Nat → Sig → {d n : Nat} → Ty d n → m (Option (Ty d n))
  | 0, _, _, _, _ => do MonadTick.tick; pure none
  | fuel + 1, S, _, _, A => do
      MonadTick.tick
      match ← A.isF2SkeletonM with
      | true => pure (some A)
      | false =>
          match ← extWhnfTyM (fuel + 1) S A with
          | none => pure none
          | some A' =>
              match A' with
              | .sum A1 A2 =>
                  match ← extNormTyAuxM fuel S A1 with
                  | none => pure none
                  | some B1 =>
                      match ← extNormTyAuxM fuel S A2 with
                      | none => pure none
                      | some B2 => pure (some (.sum B1 B2))
              | .pi A1 A2 =>
                  match ← extNormTyAuxM fuel S A1 with
                  | none => pure none
                  | some B1 =>
                      match ← extNormTyAuxM fuel S A2 with
                      | none => pure none
                      | some B2 => pure (some (.pi B1 B2))
              | .sigma A1 A2 =>
                  match ← extNormTyAuxM fuel S A1 with
                  | none => pure none
                  | some B1 =>
                      match ← extNormTyAuxM fuel S A2 with
                      | none => pure none
                      | some B2 => pure (some (.sigma B1 B2))
              | .list A1 =>
                  match ← extNormTyAuxM fuel S A1 with
                  | none => pure none
                  | some B1 => pure (some (.list B1))
              | _ => pure (some A')

/-- `extNormTy`'s counted source. -/
@[specialize] def extNormTyM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    {d n : Nat} (A : Ty d n) : m (Option (Ty d n)) := do
  match ← A.isF2SkeletonM with
  | true => pure (some A)
  | false => extNormTyAuxM fuel S A

/-- Production's weak-head term reducer: `extWhnfTmM` run in `Id`, equal to `extWhnfTm`
    (`extWhnfTmFast_eq`). -/
def extWhnfTmFast (fuel : Nat) (S : Sig) {d n : Nat} (t : Tm d n) : Option (Tm d n) :=
  Id.run (extWhnfTmM fuel S t)

/-- Production's type normalizer: `extNormTyM` run in `Id`, equal to `extNormTy`
    (`extNormTyFast_eq`). -/
def extNormTyFast (fuel : Nat) (S : Sig) {d n : Nat} (A : Ty d n) : Option (Ty d n) :=
  Id.run (extNormTyM fuel S A)


end Feijoa.Extract
