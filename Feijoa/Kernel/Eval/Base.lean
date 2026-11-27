import Feijoa.Syntax.FastSubst
import Feijoa.Kernel.Outcome
import Feijoa.Kernel.Cof

/-!
# Fuel-Bounded Weak-Head Reduction & Subject Reduction (`Feijoa.Kernel.Eval`)

Implements for Fragment `F3`:
1. Dimension strengthening `tyDown0` (`dshift_tyDown0`) used to lower constant
   `Sum` families in `com` to `fhcom`.
2. Total, zero-fuel neutral type synthesis `synthNeutralTy` (used to reduce
   open `PathP` endpoints `p @ r ↦ a0/a1` whenever `Φ ⊢ r = 0` or `Φ ⊢ r = 1`).
3. Mutual fuel-bounded face-aware weak-head normalizers `whnfTy` and `whnfTm`
   covering `F1` β/δ/ι, `F2` `split`/`com`/`fhcom`, and `F3` Tarski `El`
   decoding, `Glue` face reduction, `com` in `Glue` and `U l`, `cGlue`/`glueTm`
   face reduction, `unglue` face & β reduction, and `lift` commutation.
4. Mutual subject reduction `whnfTy_sound` and `whnfTm_sound`, strictly within
   `[propext, Quot.sound]`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 0. Dimension Strengthening (`tyDown0`) & Cofibration Helpers -/

private def shiftAt {d : Nat} : (k : Nat) → DSub (d + k + 1) (d + k)
  | 0 => DSub.shift
  | k + 1 => DSub.lift (shiftAt k)

private def dimDownAt {d : Nat} : (k : Nat) → Dim (d + k + 1) → Option (Dim (d + k))
  | 0, r => r.down0
  | _, .zero => some .zero
  | _, .one => some .one
  | k + 1, .var i =>
      Fin.cases (some (.var 0)) (fun j => (dimDownAt k (.var j)).map Dim.dshift) i

private def cofDownAt {d : Nat} (k : Nat) : Cof (d + k + 1) → Option (Cof (d + k))
  | .ceq r s =>
      match dimDownAt k r, dimDownAt k s with
      | some r', some s' => some (.ceq r' s')
      | _, _ => none
  | .cor a b =>
      match cofDownAt k a, cofDownAt k b with
      | some a', some b' => some (.cor a' b')
      | _, _ => none
  | .cand a b =>
      match cofDownAt k a, cofDownAt k b with
      | some a', some b' => some (.cand a' b')
      | _, _ => none
  | .call a => (cofDownAt (k + 1) a).map .call

mutual
  private def tyDownAt {d n : Nat} (k : Nat) : Ty (d + k + 1) n → Option (Ty (d + k) n)
    | .empty => some .empty
    | .unit => some .unit
    | .bool => some .bool
    | .nat => some .nat
    | .sum A B =>
        match tyDownAt k A, tyDownAt k B with
        | some A', some B' => some (.sum A' B')
        | _, _ => none
    | .pi A B =>
        match tyDownAt k A, tyDownAt k B with
        | some A', some B' => some (.pi A' B')
        | _, _ => none
    | .sigma A B =>
        match tyDownAt k A, tyDownAt k B with
        | some A', some B' => some (.sigma A' B')
        | _, _ => none
    | .pathP A a0 a1 =>
        match tyDownAt (k + 1) A, tmDownAt k a0, tmDownAt k a1 with
        | some A', some a0', some a1' => some (.pathP A' a0' a1')
        | _, _, _ => none
    | .u l => some (.u l)
    | .el a => (tmDownAt k a).map .el
    | .glue φ T e B =>
        match cofDownAt k φ, tyDownAt k T, tmDownAt k e, tyDownAt k B with
        | some φ', some T', some e', some B' => some (.glue φ' T' e' B')
        | _, _, _, _ => none
    | .list A => (tyDownAt k A).map .list
    | .s1 => some .s1
    | .susp A => (tyDownAt k A).map .susp
    | .trunc A => (tyDownAt k A).map .trunc
    | .id A a0 a1 =>
        match tyDownAt k A, tmDownAt k a0, tmDownAt k a1 with
        | some A', some a0', some a1' => some (.id A' a0' a1')
        | _, _, _ => none

  private def tmDownAt {d n : Nat} (k : Nat) : Tm (d + k + 1) n → Option (Tm (d + k) n)
    | .var x => some (.var x)
    | .const c ls => some (.const c ls)
    | .emptyRec C t =>
        match tyDownAt k C, tmDownAt k t with
        | some C', some t' => some (.emptyRec C' t')
        | _, _ => none
    | .tt => some .tt
    | .true => some .true
    | .false => some .false
    | .boolRec C t u0 u1 =>
        match tyDownAt k C, tmDownAt k t, tmDownAt k u0, tmDownAt k u1 with
        | some C', some t', some u0', some u1' => some (.boolRec C' t' u0' u1')
        | _, _, _, _ => none
    | .zero => some .zero
    | .natLit k => some (.natLit k)
    | .succ t => (tmDownAt k t).map .succ
    | .natRec C z s t =>
        match tyDownAt k C, tmDownAt k z, tmDownAt k s, tmDownAt k t with
        | some C', some z', some s', some t' => some (.natRec C' z' s' t')
        | _, _, _, _ => none
    | .inl t => (tmDownAt k t).map .inl
    | .inr u => (tmDownAt k u).map .inr
    | .sumRec C u v t =>
        match tyDownAt k C, tmDownAt k u, tmDownAt k v, tmDownAt k t with
        | some C', some u', some v', some t' => some (.sumRec C' u' v' t')
        | _, _, _, _ => none
    | .lam A t =>
        match tyDownAt k A, tmDownAt k t with
        | some A', some t' => some (.lam A' t')
        | _, _ => none
    | .app f u =>
        match tmDownAt k f, tmDownAt k u with
        | some f', some u' => some (.app f' u')
        | _, _ => none
    | .pair t u =>
        match tmDownAt k t, tmDownAt k u with
        | some t', some u' => some (.pair t' u')
        | _, _ => none
    | .fst p => (tmDownAt k p).map .fst
    | .snd p => (tmDownAt k p).map .snd
    | .plam t => (tmDownAt (k + 1) t).map .plam
    | .papp p r =>
        match tmDownAt k p, dimDownAt k r with
        | some p', some r' => some (.papp p' r')
        | _, _ => none
    | .abort => some .abort
    | .split φ t ψ u =>
        match cofDownAt k φ, tmDownAt k t, cofDownAt k ψ, tmDownAt k u with
        | some φ', some t', some ψ', some u' => some (.split φ' t' ψ' u')
        | _, _, _, _ => none
    | .com A r r' φ t b =>
        match tyDownAt (k + 1) A, dimDownAt k r, dimDownAt k r', cofDownAt k φ, tmDownAt (k + 1) t, tmDownAt k b with
        | some A', some r1, some r2, some φ', some t', some b' => some (.com A' r1 r2 φ' t' b')
        | _, _, _, _, _, _ => none
    | .fhcom A r r' φ t b =>
        match tyDownAt k A, dimDownAt k r, dimDownAt k r', cofDownAt k φ, tmDownAt (k + 1) t, tmDownAt k b with
        | some A', some r1, some r2, some φ', some t', some b' => some (.fhcom A' r1 r2 φ' t' b')
        | _, _, _, _, _, _ => none
    | .ann t A =>
        match tmDownAt k t, tyDownAt k A with
        | some t', some A' => some (.ann t' A')
        | _, _ => none
    | .cEmpty l => some (.cEmpty l)
    | .cUnit l => some (.cUnit l)
    | .cBool l => some (.cBool l)
    | .cNat l => some (.cNat l)
    | .cU l j => some (.cU l j)
    | .cSum a b =>
        match tmDownAt k a, tmDownAt k b with
        | some a', some b' => some (.cSum a' b')
        | _, _ => none
    | .cPi a b =>
        match tmDownAt k a, tmDownAt k b with
        | some a', some b' => some (.cPi a' b')
        | _, _ => none
    | .cSigma a b =>
        match tmDownAt k a, tmDownAt k b with
        | some a', some b' => some (.cSigma a' b')
        | _, _ => none
    | .cPathP a a0 a1 =>
        match tmDownAt (k + 1) a, tmDownAt k a0, tmDownAt k a1 with
        | some a', some a0', some a1' => some (.cPathP a' a0' a1')
        | _, _, _ => none
    | .cGlue φ t e b =>
        match cofDownAt k φ, tmDownAt k t, tmDownAt k e, tmDownAt k b with
        | some φ', some t', some e', some b' => some (.cGlue φ' t' e' b')
        | _, _, _, _ => none
    | .lift a => (tmDownAt k a).map .lift
    | .glueTm φ T e B t a =>
        match cofDownAt k φ, tyDownAt k T, tmDownAt k e, tyDownAt k B, tmDownAt k t, tmDownAt k a with
        | some φ', some T', some e', some B', some t', some a' => some (.glueTm φ' T' e' B' t' a')
        | _, _, _, _, _, _ => none
    | .unglue φ e B g =>
        match cofDownAt k φ, tmDownAt k e, tyDownAt k B, tmDownAt k g with
        | some φ', some e', some B', some g' => some (.unglue φ' e' B' g')
        | _, _, _, _ => none
    | .nil => some .nil
    | .cons h t =>
        match tmDownAt k h, tmDownAt k t with
        | some h', some t' => some (.cons h' t')
        | _, _ => none
    | .listRec C z c xs =>
        match tyDownAt k C, tmDownAt k z, tmDownAt k c, tmDownAt k xs with
        | some C', some z', some c', some xs' => some (.listRec C' z' c' xs')
        | _, _, _, _ => none
    | .cList a => (tmDownAt k a).map .cList
    | .base => some .base
    | .loop r => (dimDownAt k r).map .loop
    | .s1Rec C b l x =>
        match tyDownAt k C, tmDownAt k b, tmDownAt (k + 1) l, tmDownAt k x with
        | some C', some b', some l', some x' => some (.s1Rec C' b' l' x')
        | _, _, _, _ => none
    | .cS1 l => some (.cS1 l)
    | .north => some .north
    | .south => some .south
    | .merid a r =>
        match tmDownAt k a, dimDownAt k r with
        | some a', some r' => some (.merid a' r')
        | _, _ => none
    | .suspRec C nTerm sTerm m x =>
        match tyDownAt k C, tmDownAt k nTerm, tmDownAt k sTerm, tmDownAt (k + 1) m, tmDownAt k x with
        | some C', some n', some s', some m', some x' => some (.suspRec C' n' s' m' x')
        | _, _, _, _, _ => none
    | .coeSusp A r r' b =>
        match tyDownAt (k + 1) A, dimDownAt k r, dimDownAt k r', tmDownAt k b with
        | some A', some r1, some r2, some b' => some (.coeSusp A' r1 r2 b')
        | _, _, _, _ => none
    | .cSusp a => (tmDownAt k a).map .cSusp
    | .inTrunc a => (tmDownAt k a).map .inTrunc
    | .squash x y r =>
        match tmDownAt k x, tmDownAt k y, dimDownAt k r with
        | some x', some y', some r' => some (.squash x' y' r')
        | _, _, _ => none
    | .truncRec C f sq x =>
        match tyDownAt k C, tmDownAt k f, tmDownAt k sq, tmDownAt k x with
        | some C', some f', some sq', some x' => some (.truncRec C' f' sq' x')
        | _, _, _, _ => none
    | .coeTrunc A r r' b =>
        match tyDownAt (k + 1) A, dimDownAt k r, dimDownAt k r', tmDownAt k b with
        | some A', some r1, some r2, some b' => some (.coeTrunc A' r1 r2 b')
        | _, _, _, _ => none
    | .cTrunc a => (tmDownAt k a).map .cTrunc
    | .idIn φ p =>
        match cofDownAt k φ, tmDownAt k p with
        | some φ', some p' => some (.idIn φ' p')
        | _, _ => none
    | .idRec A a0 C dTerm e =>
        match tyDownAt k A, tmDownAt k a0, tyDownAt k C, tmDownAt k dTerm, tmDownAt k e with
        | some A', some a0', some C', some d', some e' => some (.idRec A' a0' C' d' e')
        | _, _, _, _, _ => none
    | .coeId A a0 a1 r r' b =>
        match tyDownAt (k + 1) A, tmDownAt (k + 1) a0, tmDownAt (k + 1) a1,
              dimDownAt k r, dimDownAt k r', tmDownAt k b with
        | some A', some a0', some a1', some r1, some r2, some b' =>
            some (.coeId A' a0' a1' r1 r2 b')
        | _, _, _, _, _, _ => none
    | .cId a a0 a1 =>
        match tmDownAt k a, tmDownAt k a0, tmDownAt k a1 with
        | some a', some a0', some a1' => some (.cId a' a0' a1')
        | _, _, _ => none
end

private theorem dimDownAt_sound {d : Nat} :
    ∀ (k : Nat) (r : Dim (d + k + 1)) (r' : Dim (d + k)),
      dimDownAt k r = some r' → r'.subst (shiftAt k) = r
  | 0, r, r', h => Dim.dshift_down0 h
  | _ + 1, .zero, _, h => by cases h; rfl
  | _ + 1, .one, _, h => by cases h; rfl
  | k + 1, .var i, r', h => by
      revert h
      refine Fin.cases ?_ (fun j => ?_) i
      · intro h
        simp only [dimDownAt, Fin.cases_zero, Option.some.injEq] at h
        subst h; rfl
      · intro h
        simp only [dimDownAt, Fin.cases_succ, Option.map_eq_some_iff] at h
        rcases h with ⟨r0, hr0, rfl⟩
        rw [shiftAt, Dim.dshift_subst, dimDownAt_sound k (.var j) r0 hr0]
        rfl

private theorem cofDownAt_sound {d : Nat} :
    ∀ (k : Nat) (a : Cof (d + k + 1)) (a' : Cof (d + k)),
      cofDownAt k a = some a' → a'.dsubst (shiftAt k) = a
  | k, .ceq r s, a', h => by
      simp only [cofDownAt] at h
      cases hr : dimDownAt k r <;> rw [hr] at h
      · cases h
      · cases hs : dimDownAt k s <;> rw [hs] at h
        · cases h
        · cases h
          simp only [Cof.dsubst, dimDownAt_sound k _ _ hr, dimDownAt_sound k _ _ hs]
  | k, .cor a b, a', h => by
      simp only [cofDownAt] at h
      cases ha : cofDownAt k a <;> rw [ha] at h
      · cases h
      · cases hb : cofDownAt k b <;> rw [hb] at h
        · cases h
        · cases h
          simp only [Cof.dsubst, cofDownAt_sound k _ _ ha, cofDownAt_sound k _ _ hb]
  | k, .cand a b, a', h => by
      simp only [cofDownAt] at h
      cases ha : cofDownAt k a <;> rw [ha] at h
      · cases h
      · cases hb : cofDownAt k b <;> rw [hb] at h
        · cases h
        · cases h
          simp only [Cof.dsubst, cofDownAt_sound k _ _ ha, cofDownAt_sound k _ _ hb]
  | k, .call a, a', h => by
      simp only [cofDownAt, Option.map_eq_some_iff] at h
      rcases h with ⟨a0, ha0, rfl⟩
      simp only [Cof.dsubst]
      exact congrArg Cof.call (cofDownAt_sound (k + 1) a a0 ha0)

set_option maxHeartbeats 400000 in
mutual
  private theorem tyDownAt_sound {d : Nat} :
      ∀ {n : Nat} (k : Nat) (A : Ty (d + k + 1) n) (A' : Ty (d + k) n),
        tyDownAt k A = some A' → A'.dsubst (shiftAt k) = A
    | _, _, .empty, _, h => by simp only [tyDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .unit, _, h => by simp only [tyDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .bool, _, h => by simp only [tyDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .nat, _, h => by simp only [tyDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .sum A B, _, h => by
        simp only [tyDownAt] at h
        cases hA : tyDownAt k A <;> rw [hA] at h
        · cases h
        · cases hB : tyDownAt k B <;> rw [hB] at h
          · cases h
          · cases h; simp only [Ty.dsubst, tyDownAt_sound k _ _ hA, tyDownAt_sound k _ _ hB]
    | _, k, .pi A B, _, h => by
        simp only [tyDownAt] at h
        cases hA : tyDownAt k A <;> rw [hA] at h
        · cases h
        · cases hB : tyDownAt k B <;> rw [hB] at h
          · cases h
          · cases h; simp only [Ty.dsubst, tyDownAt_sound k _ _ hA, tyDownAt_sound k _ _ hB]
    | _, k, .sigma A B, _, h => by
        simp only [tyDownAt] at h
        cases hA : tyDownAt k A <;> rw [hA] at h
        · cases h
        · cases hB : tyDownAt k B <;> rw [hB] at h
          · cases h
          · cases h; simp only [Ty.dsubst, tyDownAt_sound k _ _ hA, tyDownAt_sound k _ _ hB]
    | _, k, .pathP A a0 a1, _, h => by
        simp only [tyDownAt] at h
        cases hA : tyDownAt (k + 1) A <;> rw [hA] at h
        · cases h
        · cases h0 : tmDownAt k a0 <;> rw [h0] at h
          · cases h
          · cases h1 : tmDownAt k a1 <;> rw [h1] at h
            · cases h
            · cases h
              have hA' := tyDownAt_sound (k + 1) _ _ hA
              rw [shiftAt] at hA'
              simp only [Ty.dsubst, hA', tmDownAt_sound k _ _ h0, tmDownAt_sound k _ _ h1]
    | _, _, .u _, _, h => by simp only [tyDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .el a, _, h => by
        simp only [tyDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨a0, ha0, rfl⟩
        simp only [Ty.dsubst, tmDownAt_sound k _ _ ha0]
    | _, k, .glue φ T e B, _, h => by
        simp only [tyDownAt] at h
        cases hφ : cofDownAt k φ <;> rw [hφ] at h
        · cases h
        · cases hT : tyDownAt k T <;> rw [hT] at h
          · cases h
          · cases he : tmDownAt k e <;> rw [he] at h
            · cases h
            · cases hB : tyDownAt k B <;> rw [hB] at h
              · cases h
              · cases h
                simp only [Ty.dsubst, cofDownAt_sound k _ _ hφ, tyDownAt_sound k _ _ hT,
                  tmDownAt_sound k _ _ he, tyDownAt_sound k _ _ hB]
    | _, k, .list A, _, h => by
        simp only [tyDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨A0, hA0, rfl⟩
        simp only [Ty.dsubst, tyDownAt_sound k _ _ hA0]
    | _, _, .s1, _, h => by simp only [tyDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .susp A, _, h => by
        simp only [tyDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨A0, hA0, rfl⟩
        simp only [Ty.dsubst, tyDownAt_sound k _ _ hA0]
    | _, k, .trunc A, _, h => by
        simp only [tyDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨A0, hA0, rfl⟩
        simp only [Ty.dsubst, tyDownAt_sound k _ _ hA0]
    | _, k, .id A a0 a1, _, h => by
        simp only [tyDownAt] at h
        cases hA : tyDownAt k A <;> rw [hA] at h
        · cases h
        · cases h0 : tmDownAt k a0 <;> rw [h0] at h
          · cases h
          · cases h1 : tmDownAt k a1 <;> rw [h1] at h
            · cases h
            · cases h
              simp only [Ty.dsubst, tyDownAt_sound k _ _ hA, tmDownAt_sound k _ _ h0,
                tmDownAt_sound k _ _ h1]

  private theorem tmDownAt_sound {d : Nat} :
      ∀ {n : Nat} (k : Nat) (t : Tm (d + k + 1) n) (t' : Tm (d + k) n),
        tmDownAt k t = some t' → t'.dsubst (shiftAt k) = t
    | _, _, .var _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .const _ _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .emptyRec C t, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases ht : tmDownAt k t <;> rw [ht] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ ht]
    | _, _, .tt, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .true, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .false, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .boolRec C t u0 u1, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases ht : tmDownAt k t <;> rw [ht] at h
          · cases h
          · cases h0 : tmDownAt k u0 <;> rw [h0] at h
            · cases h
            · cases h1 : tmDownAt k u1 <;> rw [h1] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ ht,
                  tmDownAt_sound k _ _ h0, tmDownAt_sound k _ _ h1]
    | _, _, .zero, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .natLit _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .succ t, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨t0, ht0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ ht0]
    | _, k, .natRec C z s t, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases hz : tmDownAt k z <;> rw [hz] at h
          · cases h
          · cases hs : tmDownAt k s <;> rw [hs] at h
            · cases h
            · cases ht : tmDownAt k t <;> rw [ht] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ hz,
                  tmDownAt_sound k _ _ hs, tmDownAt_sound k _ _ ht]
    | _, k, .inl t, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨t0, ht0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ ht0]
    | _, k, .inr u, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨u0, hu0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ hu0]
    | _, k, .sumRec C u v t, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases hu : tmDownAt k u <;> rw [hu] at h
          · cases h
          · cases hv : tmDownAt k v <;> rw [hv] at h
            · cases h
            · cases ht : tmDownAt k t <;> rw [ht] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ hu,
                  tmDownAt_sound k _ _ hv, tmDownAt_sound k _ _ ht]
    | _, k, .lam A t, _, h => by
        simp only [tmDownAt] at h
        cases hA : tyDownAt k A <;> rw [hA] at h
        · cases h
        · cases ht : tmDownAt k t <;> rw [ht] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tyDownAt_sound k _ _ hA, tmDownAt_sound k _ _ ht]
    | _, k, .app f u, _, h => by
        simp only [tmDownAt] at h
        cases hf : tmDownAt k f <;> rw [hf] at h
        · cases h
        · cases hu : tmDownAt k u <;> rw [hu] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ hf, tmDownAt_sound k _ _ hu]
    | _, k, .pair t u, _, h => by
        simp only [tmDownAt] at h
        cases ht : tmDownAt k t <;> rw [ht] at h
        · cases h
        · cases hu : tmDownAt k u <;> rw [hu] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ ht, tmDownAt_sound k _ _ hu]
    | _, k, .fst p, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨p0, hp0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ hp0]
    | _, k, .snd p, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨p0, hp0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ hp0]
    | _, k, .plam t, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨t0, ht0, rfl⟩
        simp only [Tm.dsubst]
        exact congrArg Tm.plam (tmDownAt_sound (k + 1) _ _ ht0)
    | _, k, .papp p r, _, h => by
        simp only [tmDownAt] at h
        cases hp : tmDownAt k p <;> rw [hp] at h
        · cases h
        · cases hr : dimDownAt k r <;> rw [hr] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ hp, dimDownAt_sound k _ _ hr]
    | _, _, .abort, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .split φ t ψ u, _, h => by
        simp only [tmDownAt] at h
        cases hφ : cofDownAt k φ <;> rw [hφ] at h
        · cases h
        · cases ht : tmDownAt k t <;> rw [ht] at h
          · cases h
          · cases hψ : cofDownAt k ψ <;> rw [hψ] at h
            · cases h
            · cases hu : tmDownAt k u <;> rw [hu] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, cofDownAt_sound k _ _ hφ, tmDownAt_sound k _ _ ht,
                  cofDownAt_sound k _ _ hψ, tmDownAt_sound k _ _ hu]
    | _, k, .com A r r' φ t b, _, h => by
        simp only [tmDownAt] at h
        cases hA : tyDownAt (k + 1) A <;> rw [hA] at h
        · cases h
        · cases hr : dimDownAt k r <;> rw [hr] at h
          · cases h
          · cases hr' : dimDownAt k r' <;> rw [hr'] at h
            · cases h
            · cases hφ : cofDownAt k φ <;> rw [hφ] at h
              · cases h
              · cases ht : tmDownAt (k + 1) t <;> rw [ht] at h
                · cases h
                · cases hb : tmDownAt k b <;> rw [hb] at h
                  · cases h
                  · cases h
                    have hA' := tyDownAt_sound (k + 1) _ _ hA; rw [shiftAt] at hA'
                    have ht' := tmDownAt_sound (k + 1) _ _ ht; rw [shiftAt] at ht'
                    simp only [Tm.dsubst, hA', dimDownAt_sound k _ _ hr,
                      dimDownAt_sound k _ _ hr', cofDownAt_sound k _ _ hφ,
                      ht', tmDownAt_sound k _ _ hb]
    | _, k, .fhcom A r r' φ t b, _, h => by
        simp only [tmDownAt] at h
        cases hA : tyDownAt k A <;> rw [hA] at h
        · cases h
        · cases hr : dimDownAt k r <;> rw [hr] at h
          · cases h
          · cases hr' : dimDownAt k r' <;> rw [hr'] at h
            · cases h
            · cases hφ : cofDownAt k φ <;> rw [hφ] at h
              · cases h
              · cases ht : tmDownAt (k + 1) t <;> rw [ht] at h
                · cases h
                · cases hb : tmDownAt k b <;> rw [hb] at h
                  · cases h
                  · cases h
                    have ht' := tmDownAt_sound (k + 1) _ _ ht; rw [shiftAt] at ht'
                    simp only [Tm.dsubst, tyDownAt_sound k _ _ hA, dimDownAt_sound k _ _ hr,
                      dimDownAt_sound k _ _ hr', cofDownAt_sound k _ _ hφ,
                      ht', tmDownAt_sound k _ _ hb]
    | _, k, .ann t A, _, h => by
        simp only [tmDownAt] at h
        cases ht : tmDownAt k t <;> rw [ht] at h
        · cases h
        · cases hA : tyDownAt k A <;> rw [hA] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ ht, tyDownAt_sound k _ _ hA]
    | _, _, .cEmpty _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .cUnit _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .cBool _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .cNat _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .cU _ _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .cSum a b, _, h => by
        simp only [tmDownAt] at h
        cases ha : tmDownAt k a <;> rw [ha] at h
        · cases h
        · cases hb : tmDownAt k b <;> rw [hb] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ ha, tmDownAt_sound k _ _ hb]
    | _, k, .cPi a b, _, h => by
        simp only [tmDownAt] at h
        cases ha : tmDownAt k a <;> rw [ha] at h
        · cases h
        · cases hb : tmDownAt k b <;> rw [hb] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ ha, tmDownAt_sound k _ _ hb]
    | _, k, .cSigma a b, _, h => by
        simp only [tmDownAt] at h
        cases ha : tmDownAt k a <;> rw [ha] at h
        · cases h
        · cases hb : tmDownAt k b <;> rw [hb] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ ha, tmDownAt_sound k _ _ hb]
    | _, k, .cPathP a a0 a1, _, h => by
        simp only [tmDownAt] at h
        cases ha : tmDownAt (k + 1) a <;> rw [ha] at h
        · cases h
        · cases h0 : tmDownAt k a0 <;> rw [h0] at h
          · cases h
          · cases h1 : tmDownAt k a1 <;> rw [h1] at h
            · cases h
            · cases h
              have ha' := tmDownAt_sound (k + 1) _ _ ha; rw [shiftAt] at ha'
              simp only [Tm.dsubst, ha', tmDownAt_sound k _ _ h0, tmDownAt_sound k _ _ h1]
    | _, k, .cGlue φ t e b, _, h => by
        simp only [tmDownAt] at h
        cases hφ : cofDownAt k φ <;> rw [hφ] at h
        · cases h
        · cases ht : tmDownAt k t <;> rw [ht] at h
          · cases h
          · cases he : tmDownAt k e <;> rw [he] at h
            · cases h
            · cases hb : tmDownAt k b <;> rw [hb] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, cofDownAt_sound k _ _ hφ, tmDownAt_sound k _ _ ht,
                  tmDownAt_sound k _ _ he, tmDownAt_sound k _ _ hb]
    | _, k, .lift a, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨a0, ha0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ ha0]
    | _, k, .glueTm φ T e B t a, _, h => by
        simp only [tmDownAt] at h
        cases hφ : cofDownAt k φ <;> rw [hφ] at h
        · cases h
        · cases hT : tyDownAt k T <;> rw [hT] at h
          · cases h
          · cases he : tmDownAt k e <;> rw [he] at h
            · cases h
            · cases hB : tyDownAt k B <;> rw [hB] at h
              · cases h
              · cases ht : tmDownAt k t <;> rw [ht] at h
                · cases h
                · cases ha : tmDownAt k a <;> rw [ha] at h
                  · cases h
                  · cases h
                    simp only [Tm.dsubst, cofDownAt_sound k _ _ hφ, tyDownAt_sound k _ _ hT,
                      tmDownAt_sound k _ _ he, tyDownAt_sound k _ _ hB,
                      tmDownAt_sound k _ _ ht, tmDownAt_sound k _ _ ha]
    | _, k, .unglue φ e B g, _, h => by
        simp only [tmDownAt] at h
        cases hφ : cofDownAt k φ <;> rw [hφ] at h
        · cases h
        · cases he : tmDownAt k e <;> rw [he] at h
          · cases h
          · cases hB : tyDownAt k B <;> rw [hB] at h
            · cases h
            · cases hg : tmDownAt k g <;> rw [hg] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, cofDownAt_sound k _ _ hφ, tmDownAt_sound k _ _ he,
                  tyDownAt_sound k _ _ hB, tmDownAt_sound k _ _ hg]
    | _, _, .nil, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .cons hd tl, _, h => by
        simp only [tmDownAt] at h
        cases hhd : tmDownAt k hd <;> rw [hhd] at h
        · cases h
        · cases htl : tmDownAt k tl <;> rw [htl] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ hhd, tmDownAt_sound k _ _ htl]
    | _, k, .listRec C z c xs, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases hz : tmDownAt k z <;> rw [hz] at h
          · cases h
          · cases hc : tmDownAt k c <;> rw [hc] at h
            · cases h
            · cases hxs : tmDownAt k xs <;> rw [hxs] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ hz,
                  tmDownAt_sound k _ _ hc, tmDownAt_sound k _ _ hxs]
    | _, k, .cList a, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨a0, ha0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ ha0]
    | _, _, .base, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .loop r, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨r0, hr0, rfl⟩
        simp only [Tm.dsubst, dimDownAt_sound k _ _ hr0]
    | _, k, .s1Rec C b l x, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases hb : tmDownAt k b <;> rw [hb] at h
          · cases h
          · cases hl : tmDownAt (k + 1) l <;> rw [hl] at h
            · cases h
            · cases hx : tmDownAt k x <;> rw [hx] at h
              · cases h
              · cases h
                have hl' := tmDownAt_sound (k + 1) _ _ hl; rw [shiftAt] at hl'
                simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ hb,
                  hl', tmDownAt_sound k _ _ hx]
    | _, _, .cS1 _, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .north, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, _, .south, _, h => by simp only [tmDownAt, Option.some.injEq] at h; subst h; rfl
    | _, k, .merid a r, _, h => by
        simp only [tmDownAt] at h
        cases ha : tmDownAt k a <;> rw [ha] at h
        · cases h
        · cases hr : dimDownAt k r <;> rw [hr] at h
          · cases h
          · cases h; simp only [Tm.dsubst, tmDownAt_sound k _ _ ha, dimDownAt_sound k _ _ hr]
    | _, k, .suspRec C nTerm sTerm m x, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases hn : tmDownAt k nTerm <;> rw [hn] at h
          · cases h
          · cases hs : tmDownAt k sTerm <;> rw [hs] at h
            · cases h
            · cases hm : tmDownAt (k + 1) m <;> rw [hm] at h
              · cases h
              · cases hx : tmDownAt k x <;> rw [hx] at h
                · cases h
                · cases h
                  have hm' := tmDownAt_sound (k + 1) _ _ hm; rw [shiftAt] at hm'
                  simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ hn,
                    tmDownAt_sound k _ _ hs, hm', tmDownAt_sound k _ _ hx]
    | _, k, .coeSusp A r r' b, _, h => by
        simp only [tmDownAt] at h
        cases hA : tyDownAt (k + 1) A <;> rw [hA] at h
        · cases h
        · cases hr : dimDownAt k r <;> rw [hr] at h
          · cases h
          · cases hr' : dimDownAt k r' <;> rw [hr'] at h
            · cases h
            · cases hb : tmDownAt k b <;> rw [hb] at h
              · cases h
              · cases h
                have hA' := tyDownAt_sound (k + 1) _ _ hA; rw [shiftAt] at hA'
                simp only [Tm.dsubst, hA', dimDownAt_sound k _ _ hr, dimDownAt_sound k _ _ hr',
                  tmDownAt_sound k _ _ hb]
    | _, k, .cSusp a, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨a0, ha0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ ha0]
    | _, k, .inTrunc a, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨a0, ha0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ ha0]
    | _, k, .squash x y r, _, h => by
        simp only [tmDownAt] at h
        cases hx : tmDownAt k x <;> rw [hx] at h
        · cases h
        · cases hy : tmDownAt k y <;> rw [hy] at h
          · cases h
          · cases hr : dimDownAt k r <;> rw [hr] at h
            · cases h
            · cases h
              simp only [Tm.dsubst, tmDownAt_sound k _ _ hx, tmDownAt_sound k _ _ hy,
                dimDownAt_sound k _ _ hr]
    | _, k, .truncRec C f sq x, _, h => by
        simp only [tmDownAt] at h
        cases hC : tyDownAt k C <;> rw [hC] at h
        · cases h
        · cases hf : tmDownAt k f <;> rw [hf] at h
          · cases h
          · cases hsq : tmDownAt k sq <;> rw [hsq] at h
            · cases h
            · cases hx : tmDownAt k x <;> rw [hx] at h
              · cases h
              · cases h
                simp only [Tm.dsubst, tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ hf,
                  tmDownAt_sound k _ _ hsq, tmDownAt_sound k _ _ hx]
    | _, k, .coeTrunc A r r' b, _, h => by
        simp only [tmDownAt] at h
        cases hA : tyDownAt (k + 1) A <;> rw [hA] at h
        · cases h
        · cases hr : dimDownAt k r <;> rw [hr] at h
          · cases h
          · cases hr' : dimDownAt k r' <;> rw [hr'] at h
            · cases h
            · cases hb : tmDownAt k b <;> rw [hb] at h
              · cases h
              · cases h
                have hA' := tyDownAt_sound (k + 1) _ _ hA; rw [shiftAt] at hA'
                simp only [Tm.dsubst, hA', dimDownAt_sound k _ _ hr, dimDownAt_sound k _ _ hr',
                  tmDownAt_sound k _ _ hb]
    | _, k, .cTrunc a, _, h => by
        simp only [tmDownAt, Option.map_eq_some_iff] at h
        rcases h with ⟨a0, ha0, rfl⟩
        simp only [Tm.dsubst, tmDownAt_sound k _ _ ha0]
    | _, k, .idIn φ p, _, h => by
        simp only [tmDownAt] at h
        cases hφ : cofDownAt k φ <;> rw [hφ] at h
        · cases h
        · cases hp : tmDownAt k p <;> rw [hp] at h
          · cases h
          · cases h
            simp only [Tm.dsubst, cofDownAt_sound k _ _ hφ, tmDownAt_sound k _ _ hp]
    | _, k, .idRec A a0 C dTerm e, _, h => by
        simp only [tmDownAt] at h
        cases hA : tyDownAt k A <;> rw [hA] at h
        · cases h
        · cases h0 : tmDownAt k a0 <;> rw [h0] at h
          · cases h
          · cases hC : tyDownAt k C <;> rw [hC] at h
            · cases h
            · cases hd : tmDownAt k dTerm <;> rw [hd] at h
              · cases h
              · cases he : tmDownAt k e <;> rw [he] at h
                · cases h
                · cases h
                  simp only [Tm.dsubst, tyDownAt_sound k _ _ hA, tmDownAt_sound k _ _ h0,
                    tyDownAt_sound k _ _ hC, tmDownAt_sound k _ _ hd, tmDownAt_sound k _ _ he]
    | _, k, .coeId A a0 a1 r r' b, _, h => by
        simp only [tmDownAt] at h
        cases hA : tyDownAt (k + 1) A <;> rw [hA] at h
        · cases h
        · cases h0 : tmDownAt (k + 1) a0 <;> rw [h0] at h
          · cases h
          · cases h1 : tmDownAt (k + 1) a1 <;> rw [h1] at h
            · cases h
            · cases hr : dimDownAt k r <;> rw [hr] at h
              · cases h
              · cases hr' : dimDownAt k r' <;> rw [hr'] at h
                · cases h
                · cases hb : tmDownAt k b <;> rw [hb] at h
                  · cases h
                  · cases h
                    have hA' := tyDownAt_sound (k + 1) _ _ hA; rw [shiftAt] at hA'
                    have h0' := tmDownAt_sound (k + 1) _ _ h0; rw [shiftAt] at h0'
                    have h1' := tmDownAt_sound (k + 1) _ _ h1; rw [shiftAt] at h1'
                    simp only [Tm.dsubst, hA', h0', h1', dimDownAt_sound k _ _ hr,
                      dimDownAt_sound k _ _ hr', tmDownAt_sound k _ _ hb]
    | _, k, .cId a a0 a1, _, h => by
        simp only [tmDownAt] at h
        cases ha : tmDownAt k a <;> rw [ha] at h
        · cases h
        · cases h0 : tmDownAt k a0 <;> rw [h0] at h
          · cases h
          · cases h1 : tmDownAt k a1 <;> rw [h1] at h
            · cases h
            · cases h
              simp only [Tm.dsubst, tmDownAt_sound k _ _ ha, tmDownAt_sound k _ _ h0,
                tmDownAt_sound k _ _ h1]
end

def tyDown0 {d n : Nat} (A : Ty (d + 1) n) : Option (Ty d n) := tyDownAt 0 A

theorem dshift_tyDown0 {d n : Nat} {A : Ty (d + 1) n} {A0 : Ty d n}
    (h : tyDown0 A = some A0) : A0.dshift = A :=
  tyDownAt_sound 0 A A0 h

private theorem faceCtx_dsubst1_dshift {d : Nat} (Φ : FaceCtx d) (r : Dim d) :
    Φ.dshift.dsubst (DSub.single r) = Φ := by
  induction Φ with
  | nil => rfl
  | cons ψ Φ ih =>
      change (ψ.dshift.dsubst1 r) :: (FaceCtx.dsubst (DSub.single r) (FaceCtx.dshift Φ)) = _
      rw [Cof.dsubst1_dshift, ih]

theorem cofEntails_bot_down {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails (φ.dshift :: Φ.dshift) .cbot) : CofEntails (φ :: Φ) .cbot := by
  have h1 := h.dsubst (DSub.single .zero)
  have hΦ : FaceCtx.dsubst (DSub.single .zero) (φ.dshift :: Φ.dshift) = φ :: Φ := by
    change (φ.dshift.dsubst1 .zero) :: (Φ.dshift.dsubst (DSub.single .zero)) = φ :: Φ
    rw [Cof.dsubst1_dshift, faceCtx_dsubst1_dshift]
  rw [hΦ] at h1
  exact h1

private theorem faceEntails_of_entails {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
    (h : CofEntails Φ φ) : FaceEntails Φ (φ :: Φ) := by
  intro χ hm
  cases hm with
  | head => exact h
  | tail _ h' => exact .hyp h'

/-! ## 1. Parameterized Neutral Type Synthesis (Decodes `El`/`Glue` via `wTy`) -/

/-- Only invoke `wTy` on reducible `F3` type heads (`El`/`Glue`), keeping zero-cost
    fast-path synthesis on already-canonical `Π`/`Σ`/`PathP` types. -/
def decodeIfF3Ty {d n : Nat} (wTy : Ty d n → CheckOutcome (Ty d n)) :
    Ty d n → CheckOutcome (Ty d n)
  | .el a => wTy (.el a)
  | .glue φ T e B => wTy (.glue φ T e B)
  | A => .ok A

theorem decodeIfF3Ty_sound {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {wTy : Ty d n → CheckOutcome (Ty d n)}
    (hwTy : ∀ {A A' : Ty d n}, TyWf S Φ Γ A → wTy A = .ok A' → TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A')
    {A A' : Ty d n} (hA : TyWf S Φ Γ A) (h : decodeIfF3Ty wTy A = .ok A') :
    TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A' := by
  cases A with
  | el _ | glue _ _ _ _ => exact hwTy hA h
  | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | list _ | s1 | susp _ | trunc _ | id _ _ _ =>
      cases h; exact ⟨.refl hA, hA⟩

/-- Structural neutral type synthesis parameterized by a monomorphic type weak-head
    normalizer `wTy`, decoding `El`/`Glue` heads on demand so open `PathP` endpoints
    (`p @ 0`, `p @ 1`) reduce even through universe-encoded types like `El (hfiber ...)`. -/
def synthNeutralTyWith {d n : Nat}
    (wTy : Ty d n → CheckOutcome (Ty d n))
    (S : Sig) (Γ : Ctx d n) :
    Tm d n → CheckOutcome (Option (Ty d n))
  | .var x => .ok (some (Γ.lookupFast x))
  | .const c ls =>
      .ok ((S.lookup c).bind fun decl =>
        if ls.length = decl.levelParams then some (decl.ty.lsubst ls).closedShiftFast else none)
  | .emptyRec C t => .ok (some (C.tsubst1Fast t))
  | .boolRec C t _ _ => .ok (some (C.tsubst1Fast t))
  | .natRec C _ _ t => .ok (some (C.tsubst1Fast t))
  | .sumRec C _ _ t => .ok (some (C.tsubst1Fast t))
  | .listRec C _ _ xs => .ok (some (C.tsubst1Fast xs))
  | .s1Rec C _ _ x => .ok (some (C.tsubst1Fast x))
  | .suspRec C _ _ _ x => .ok (some (C.tsubst1Fast x))
  | .coeSusp A _ r' _ => .ok (some (.susp (A.dsubst1Fast r')))
  | .truncRec C _ _ x => .ok (some (C.tsubst1Fast x))
  | .coeTrunc A _ r' _ => .ok (some (.trunc (A.dsubst1Fast r')))
  | .idRec _ _ C _ e =>
      (synthNeutralTyWith wTy S Γ e).bind fun
        | none => .ok none
        | some Te =>
            (decodeIfF3Ty wTy Te).bind fun
              | .id _ _ a1 => .ok (some (C.tsubst2Fast a1 e))
              | _ => .ok none
  | .coeId A a0 a1 _ r' _ => .ok (some (.id (A.dsubst1Fast r') (a0.dsubst1Fast r') (a1.dsubst1Fast r')))
  | .app f u =>
      (synthNeutralTyWith wTy S Γ f).bind fun
        | none => .ok none
        | some Tf =>
            (decodeIfF3Ty wTy Tf).bind fun
              | .pi _ B => .ok (some (B.tsubst1Fast u))
              | _ => .ok none
  | .fst p =>
      (synthNeutralTyWith wTy S Γ p).bind fun
        | none => .ok none
        | some Tp =>
            (decodeIfF3Ty wTy Tp).bind fun
              | .sigma A _ => .ok (some A)
              | _ => .ok none
  | .snd p =>
      (synthNeutralTyWith wTy S Γ p).bind fun
        | none => .ok none
        | some Tp =>
            (decodeIfF3Ty wTy Tp).bind fun
              | .sigma _ B => .ok (some (B.tsubst1Fast (.fst p)))
              | _ => .ok none
  | .papp p r =>
      (synthNeutralTyWith wTy S Γ p).bind fun
        | none => .ok none
        | some Tp =>
            (decodeIfF3Ty wTy Tp).bind fun
              | .pathP A _ _ => .ok (some (A.dsubst1Fast r))
              | _ => .ok none
  | .com A _ r' _ _ _ => .ok (some (A.dsubst1Fast r'))
  | .fhcom A _ _ _ _ _ => .ok (some A)
  | .ann _ A => .ok (some A)
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cU l _ | .cS1 l => .ok (some (.u l))
  | .glueTm φ U e B _ _ => .ok (some (.glue φ U e B))
  | .unglue _ _ B _ => .ok (some B)
  | .tt | .true | .false | .zero | .natLit _ | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .north | .south | .merid _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _
  | .idIn _ _ | .cId _ _ _ => .ok none

theorem synthNeutralTyWith_sound {S : Sig} (hSig : SigWf S)
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {wTy : Ty d n → CheckOutcome (Ty d n)}
    (hwTy : ∀ {A A' : Ty d n}, TyWf S Φ Γ A → wTy A = .ok A' → TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A') :
    ∀ {t : Tm d n} {T T' : Ty d n},
      HasType S Φ Γ t T →
      synthNeutralTyWith wTy S Γ t = .ok (some T') →
      TyEq S Φ Γ T' T
  | .var _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ctx.lookupFast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_var hSig
  | .const _ _, _, _, ht, hs => by
      obtain ⟨decl, hc, hlen, hEq⟩ := ht.inv_const hSig
      simp only [synthNeutralTyWith, hc, Option.bind_some, hlen, ↓reduceIte,
        Ty.closedShiftFast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact hEq
  | .emptyRec _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_emptyRec hSig).2.2
  | .boolRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_boolRec hSig).2.2.2.2
  | .natRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_natRec hSig).2.2.2.2
  | .sumRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := ht.inv_sumRec hSig
      exact hEq
  | .listRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_listRec hSig
      exact hEq
  | .s1Rec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_s1Rec hSig
      exact hEq
  | .suspRec _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, _, hEq⟩ := ht.inv_suspRec hSig
      exact hEq
  | .coeSusp _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      exact (ht.inv_coeSusp hSig).2.2
  | .truncRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.tsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_truncRec hSig
      exact hEq
  | .coeTrunc _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      exact (ht.inv_coeTrunc hSig).2.2
  | .idRec A a0 C dTerm e, _, _, ht, hs => by
      obtain ⟨a1, hA, h0, hC, _, he, hEq⟩ := ht.inv_idRec hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTe, hse, hs⟩ := CheckOutcome.bind_ok hs
      cases mTe with
      | none => cases hs
      | some Te =>
          obtain ⟨Te', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTeEq := synthNeutralTyWith_sound hSig hwTy he hse
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTeEq.tyWfs hSig).1 hwh
          cases Te' with
          | id A' a0' a1' =>
              cases hs; rw [Ty.tsubst2Fast_eq]
              have hIdEq : TyEq S Φ Γ (.id A' a0' a1') (.id A a0 a1) := hWhEq.sym.trans hTeEq
              have hAA : TyEq S Φ Γ A' A := .id_inj_ty hIdEq
              have h11 : TmEq S Φ Γ a1' a1 A := .conv (.id_inj_right hIdEq) hAA
              have ha1' : HasType S Φ Γ a1' A := (h11.hasTypes hSig).1
              have he' : HasType S Φ Γ e (.id A a0 a1') :=
                .conv he (.id (.refl hA) (.refl h0) h11.sym)
              have hCeq : TyEq S Φ Γ (C.tsubst2 a1' e) (C.tsubst2 a1 e) :=
                TyEq.tsubst2_cong hA.ctxWf hC ha1' (by rw [ty_id_motive_tsubst1]; exact he')
                  h11 (by rw [ty_id_motive_tsubst1]; exact .refl he')
              exact hCeq.trans hEq
          | _ => cases hs
  | .coeId _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, Tm.dsubst1Fast_eq,
        CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      exact (ht.inv_coeId hSig).2.2.2.2
  | .app f u, _, _, ht, hs => by
      obtain ⟨A, B, hf, hu, hEq⟩ := ht.inv_app hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTf, hsf, hs⟩ := CheckOutcome.bind_ok hs
      cases mTf with
      | none => cases hs
      | some Tf =>
          obtain ⟨Tf', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTfEq := synthNeutralTyWith_sound hSig hwTy hf hsf
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTfEq.tyWfs hSig).1 hwh
          cases Tf' with
          | pi A' B' =>
              cases hs; rw [Ty.tsubst1Fast_eq]
              have hPiEq : TyEq S Φ Γ (.pi A' B') (.pi A B) := hWhEq.sym.trans hTfEq
              obtain ⟨hAA', hBB'⟩ := hPiEq.pi_inj hSig
              have hu' : HasType S Φ Γ u A' := .conv hu hAA'.sym
              exact (hBB'.tsubst1 hu.ctxWf hu').trans hEq
          | _ => cases hs
  | .fst p, _, _, ht, hs => by
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTp, hsp, hs⟩ := CheckOutcome.bind_ok hs
      cases mTp with
      | none => cases hs
      | some Tp =>
          obtain ⟨Tp', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTpEq := synthNeutralTyWith_sound hSig hwTy hp hsp
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTpEq.tyWfs hSig).1 hwh
          cases Tp' with
          | sigma A' B' =>
              have hSigEq : TyEq S Φ Γ (.sigma A' B') (.sigma A B) := hWhEq.sym.trans hTpEq
              cases hs
              exact (hSigEq.sigma_inj hSig).1.trans hEq
          | _ => cases hs
  | .snd p, _, _, ht, hs => by
      obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTp, hsp, hs⟩ := CheckOutcome.bind_ok hs
      cases mTp with
      | none => cases hs
      | some Tp =>
          obtain ⟨Tp', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTpEq := synthNeutralTyWith_sound hSig hwTy hp hsp
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTpEq.tyWfs hSig).1 hwh
          cases Tp' with
          | sigma A' B' =>
              cases hs; rw [Ty.tsubst1Fast_eq]
              have hSigEq : TyEq S Φ Γ (.sigma A' B') (.sigma A B) := hWhEq.sym.trans hTpEq
              obtain ⟨hAA', hBB'⟩ := hSigEq.sigma_inj hSig
              have hfst : HasType S Φ Γ (.fst p) A' := .conv (.fst hp) hAA'.sym
              exact (hBB'.tsubst1 hp.ctxWf hfst).trans hEq
          | _ => cases hs
  | .papp p r, _, _, ht, hs => by
      obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
      simp only [synthNeutralTyWith] at hs
      obtain ⟨mTp, hsp, hs⟩ := CheckOutcome.bind_ok hs
      cases mTp with
      | none => cases hs
      | some Tp =>
          obtain ⟨Tp', hwh, hs⟩ := CheckOutcome.bind_ok hs
          have hTpEq := synthNeutralTyWith_sound hSig hwTy hp hsp
          obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound hwTy (hTpEq.tyWfs hSig).1 hwh
          cases Tp' with
          | pathP A' a0' a1' =>
              cases hs; rw [Ty.dsubst1Fast_eq]
              have hPathEq : TyEq S Φ Γ (.pathP A' a0' a1') (.pathP A a0 a1) := hWhEq.sym.trans hTpEq
              exact ((hPathEq.pathP_inj hSig).dsubst1 r).trans hEq
          | _ => cases hs
  | .com _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, Ty.dsubst1Fast_eq, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_com hSig).2.2.2.2
  | .fhcom _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_fhcom hSig).2.2.2.2.2
  | .ann _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_ann hSig).2.2
  | .cEmpty _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cEmpty hSig
  | .cUnit _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cUnit hSig
  | .cBool _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cBool hSig
  | .cNat _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cNat hSig
  | .cS1 _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_cS1 hSig
  | .cU _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_cU hSig).2
  | .glueTm _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_glueTm hSig).2.2.2.2.2.2
  | .unglue _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, hEq⟩ := ht.inv_unglue hSig
      exact hEq
  | .tt, _, _, _, hs | .true, _, _, _, hs | .false, _, _, _, hs | .zero, _, _, _, hs
  | .natLit _, _, _, _, hs
  | .succ _, _, _, _, hs | .inl _, _, _, _, hs | .inr _, _, _, _, hs | .lam _ _, _, _, _, hs
  | .pair _ _, _, _, _, hs | .plam _, _, _, _, hs | .abort, _, _, _, hs
  | .split _ _ _ _, _, _, _, hs
  | .cSum _ _, _, _, _, hs | .cPi _ _, _, _, _, hs | .cSigma _ _, _, _, _, hs
  | .cPathP _ _ _, _, _, _, hs | .cGlue _ _ _ _, _, _, _, hs | .lift _, _, _, _, hs
  | .nil, _, _, _, hs | .cons _ _, _, _, _, hs | .cList _, _, _, _, hs
  | .base, _, _, _, hs | .loop _, _, _, _, hs
  | .north, _, _, _, hs | .south, _, _, _, hs | .merid _ _, _, _, _, hs | .cSusp _, _, _, _, hs
  | .inTrunc _, _, _, _, hs | .squash _ _ _, _, _, _, hs | .cTrunc _, _, _, _, hs
  | .idIn _ _, _, _, _, hs | .cId _ _ _, _, _, _, hs => by
      cases hs

/-- A literal as the constructor it stands for (`M10.0n`): `natLit 0` is `zero` and
    `natLit (k + 1)` is `succ (natLit k)` (rules `natLit_zero`, `natLit_succ`); any other term is
    returned unchanged. Kan composition at `Nat` matches on this form of its cap and tube. -/
def natCanon {d n : Nat} : Tm d n → Tm d n
  | .natLit 0 => .zero
  | .natLit (k + 1) => .succ (.natLit k)
  | t => t

/-- Whether a term is a literal (`M10.0n`): the guard of the conversion hook, and of `fhcom` at
    `Nat` returning a literal cap whole when no face holds. -/
def isNatLit {d n : Nat} : Tm d n → Bool
  | .natLit _ => true
  | _ => false

/-- Whether a literal occurs in `t` along an application spine (`M10.0n`): as the term itself,
    under `succ` or an annotation, as an argument of an application, or as the base case or
    scrutinee of a `natRec`. The guard of the conversion hook: syntactic and fuel-free, so it
    chooses which path computes an answer and never changes one. -/
def hasLitArg {d n : Nat} : Tm d n → Bool
  | .natLit _ => true
  | .succ t => hasLitArg t
  | .ann t _ => hasLitArg t
  | .app f a => hasLitArg f || hasLitArg a
  | .natRec _ z _ m => hasLitArg z || hasLitArg m
  | _ => false

/-! ## 2. Mutual Fuel-Bounded Face-Aware Weak-Head Normalizers (`whnfTy`, `whnfTm`) -/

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
              | .cSusp x => .ok (.susp (.el x))
              | .cTrunc x => .ok (.trunc (.el x))
              | .cId x x0 x1 => .ok (.id (.el x) x0 x1)
              | .lift x => whnfTy fuel S Φ Γ (.el x)
              | _ => .ok (.el a')
        | .glue φ T e B =>
            if entailsDec d Φ φ then
              whnfTy fuel S Φ Γ T
            else
              .ok (.glue φ T e B)
        | .empty | .unit | .bool | .nat | .sum _ _ | .pi _ _ | .sigma _ _
        | .pathP _ _ _ | .u _ | .list _ | .s1 | .susp _ | .trunc _ | .id _ _ _ => .ok A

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
        (whnfTm fuel true S Φ Γ f).bind fun f' =>
          match f' with
          | .lam _ body => whnfTm fuel unfoldConst S Φ Γ (body.tsubst1Fast u)
          | _ => .ok (.app f' u)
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
          | .fhcom .s1 r r' φ u a => whnfTm fuel unfoldConst S Φ Γ (s1RecFhcomReduct C b l r r' φ u a)
          | _ => .ok (.s1Rec C b l x')
    | _ + 1, _, _, d, _, Φ, _, .merid a r =>
        if entailsDec d Φ (.ceq r .zero) then .ok .north
        else if entailsDec d Φ (.ceq r .one) then .ok .south
        else .ok (.merid a r)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .suspRec C nTerm sTerm m x =>
        (whnfTm fuel true S Φ Γ x).bind fun x' =>
          match x' with
          | .north => whnfTm fuel unfoldConst S Φ Γ nTerm
          | .south => whnfTm fuel unfoldConst S Φ Γ sTerm
          | .merid a r => whnfTm fuel unfoldConst S Φ Γ ((m.dsubst1Fast r).tsubst1Fast a)
          | .fhcom (.susp A0) r r' φ u a =>
              whnfTm fuel unfoldConst S Φ Γ (suspRecFhcomReduct A0 C nTerm sTerm m r r' φ u a)
          | _ => .ok (.suspRec C nTerm sTerm m x')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeSusp A r r' b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else
          (whnfTm fuel true S Φ Γ b).bind fun b' =>
            match b' with
            | .north => .ok .north
            | .south => .ok .south
            | .merid a s => whnfTm fuel unfoldConst S Φ Γ (.merid (Tm.coe A r r' a) s)
            | .fhcom (.susp _) s s' ψ v c =>
                whnfTm fuel unfoldConst S Φ Γ (coeSuspFhcomReduct A r r' s s' ψ v c)
            | _ => .ok (.coeSusp A r r' b')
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
              whnfTm fuel unfoldConst S Φ Γ (truncRecFhcomReduct A0 C f sq r r' φ u a)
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
                whnfTm fuel unfoldConst S Φ Γ (coeTruncFhcomReduct A r r' s s' ψ v c)
            | _ => .ok (.coeTrunc A r r' b')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .idRec A a0 C dTerm e =>
        (whnfTm fuel true S Φ Γ e).bind fun e' =>
          match e' with
          | .idIn φ p =>
              if entailsDec d Φ φ then
                whnfTm fuel unfoldConst S Φ Γ dTerm
              else
                whnfTm fuel unfoldConst S Φ Γ (idRecIdInReduct A a0 C dTerm φ p)
          | .fhcom (.id _ _ a1) r r' φ u a =>
              whnfTm fuel unfoldConst S Φ Γ (idRecFhcomReduct A a0 a1 C dTerm r r' φ u a)
          | _ => .ok (.idRec A a0 C dTerm e')
    | fuel + 1, unfoldConst, S, d, _, Φ, Γ, .coeId A a0 a1 r r' b =>
        if entailsDec d Φ (.ceq r r') then
          whnfTm fuel unfoldConst S Φ Γ b
        else
          (whnfTm fuel true S Φ Γ b).bind fun b' =>
            match b' with
            | .idIn φ p =>
                whnfTm fuel unfoldConst S Φ Γ (coeIdIdInReduct A a0 a1 r r' φ p)
            | .fhcom (.id _ _ _) s s' ψ v c =>
                whnfTm fuel unfoldConst S Φ Γ (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c)
            | _ => .ok (.coeId A a0 a1 r r' b')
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
          (whnfTy fuel S Φ.dshift Γ.dshiftFast A).bind fun A' =>
            match A' with
            | .unit => .ok .tt
            | .empty => whnfTm fuel unfoldConst S Φ Γ (.fhcom .empty r r' φ u b)
            | .bool => whnfTm fuel unfoldConst S Φ Γ (.fhcom .bool r r' φ u b)
            | .nat => whnfTm fuel unfoldConst S Φ Γ (.fhcom .nat r r' φ u b)
            | .s1 => whnfTm fuel unfoldConst S Φ Γ (.fhcom .s1 r r' φ u b)
            | .susp A0 => whnfTm fuel unfoldConst S Φ Γ (comSuspReduct A0 r r' φ u b)
            | .trunc A0 => whnfTm fuel unfoldConst S Φ Γ (comTruncReduct A0 r r' φ u b)
            | .id A0 a0 a1 => whnfTm fuel unfoldConst S Φ Γ (comIdReduct A0 a0 a1 r r' φ u b)
            | .pi Dom Cod => whnfTm fuel unfoldConst S Φ Γ (comPiReduct Dom Cod r r' φ u b)
            | .sigma Dom Cod => whnfTm fuel unfoldConst S Φ Γ (comSigmaReduct Dom Cod r r' φ u b)
            | .pathP Body a0 a1 => whnfTm fuel unfoldConst S Φ Γ (comPathPReduct Body a0 a1 r r' φ u b)
            | .sum A0 B0 =>
                let fallback : Unit → CheckOutcome (Tm d _) := fun _ =>
                  match tyDown0 (.sum A0 B0) with
                  | some (.sum A1 B1) =>
                      whnfTm fuel unfoldConst S Φ Γ (.fhcom (.sum A1 B1) r r' φ u b)
                  | _ => .ok (.com (.sum A0 B0) r r' φ u b)
                (whnfTm fuel true S Φ Γ b).bind fun b' =>
                  match b' with
                  | .inl b0 =>
                      if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0 r r' φ .abort b0))
                      else
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                          match u' with
                          | .inl u0 => whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0 r r' φ u0 b0))
                          | _ => fallback ()
                  | .inr b0 =>
                      if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0 r r' φ .abort b0))
                      else
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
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
                      if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                        .ok .nil
                      else
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                          match u' with
                          | .nil => .ok .nil
                          | _ => fallback ()
                  | .cons bh bt =>
                      if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt))
                      else
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                          match u' with
                          | .cons uh ut =>
                              whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0 r r' φ uh bh) (.com (.list A0) r r' φ ut bt))
                          | _ => fallback ()
                  | _ => fallback ()
            | .u _ => whnfTm fuel unfoldConst S Φ Γ (comUReduct r r' φ u b)
            | .glue α T0 f0 B0 => whnfTm fuel unfoldConst S Φ Γ (comGlueReduct α T0 f0 B0 r r' φ u b)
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
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .true
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                        match u' with
                        | .true => .ok .true
                        | _ => .ok (.fhcom .bool r r' φ u b)
                | .false =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .false
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                        match u' with
                        | .false => .ok .false
                        | _ => .ok (.fhcom .bool r r' φ u b)
                | _ => .ok (.fhcom .bool r r' φ u b)
          | .nat =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                -- With no face holding, composition at `Nat` is its cap: a literal cap is returned
                -- whole rather than peeled one `succ` per step (`fhcom_nat_natLit_bot`).
                if isNatLit b' && entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then .ok b'
                else
                match natCanon b' with
                | .zero =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .zero
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                        match natCanon u' with
                        | .zero => .ok .zero
                        | _ => .ok (.fhcom .nat r r' φ u b)
                | .succ b0 =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ .abort b0))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                        match natCanon u' with
                        | .succ u0 => whnfTm fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ u0 b0))
                        | _ => .ok (.fhcom .nat r r' φ u b)
                | _ => .ok (.fhcom .nat r r' φ u b)
          | .sum A0 B0 =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .inl b0 =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0.dshiftFast r r' φ .abort b0))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                        match u' with
                        | .inl u0 => whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0.dshiftFast r r' φ u0 b0))
                        | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
                | .inr b0 =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0.dshiftFast r r' φ .abort b0))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                        match u' with
                        | .inr u0 => whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0.dshiftFast r r' φ u0 b0))
                        | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
                | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
          | .list A0 =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .nil =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .nil
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
                        match u' with
                        | .nil => .ok .nil
                        | _ => .ok (.fhcom (.list A0) r r' φ u b)
                | .cons bh bt =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0.dshiftFast r r' φ .abort bh) (.fhcom (.list A0) r r' φ .abort bt))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshiftFast u).bind fun u' =>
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
                if φ = φ' ∧ e = e' ∧ B = B' then
                  whnfTm fuel unfoldConst S Φ Γ a'
                else
                  .ok (.unglue φ e B g')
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
          | .cSusp x => .ok (.cSusp (.lift x))
          | .cTrunc x => .ok (.cTrunc (.lift x))
          | .cId x x0 x1 => .ok (.cId (.lift x) x0 x1)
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
    | _ + 1, _, _, _, _, _, _, .north => .ok .north
    | _ + 1, _, _, _, _, _, _, .south => .ok .south
    | _ + 1, _, _, _, _, _, _, .cSusp a => .ok (.cSusp a)
    | _ + 1, _, _, _, _, _, _, .inTrunc a => .ok (.inTrunc a)
    | _ + 1, _, _, _, _, _, _, .cTrunc a => .ok (.cTrunc a)
    | _ + 1, _, _, _, _, _, _, .idIn φ p => .ok (.idIn φ p)
    | _ + 1, _, _, _, _, _, _, .cId a a0 a1 => .ok (.cId a a0 a1)
end


end Feijoa.Kernel
