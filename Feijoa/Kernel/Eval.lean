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

private def tyDown0 {d n : Nat} (A : Ty (d + 1) n) : Option (Ty d n) := tyDownAt 0 A

private theorem dshift_tyDown0 {d n : Nat} {A : Ty (d + 1) n} {A0 : Ty d n}
    (h : tyDown0 A = some A0) : A0.dshift = A :=
  tyDownAt_sound 0 A A0 h

private theorem faceCtx_dsubst1_dshift {d : Nat} (Φ : FaceCtx d) (r : Dim d) :
    Φ.dshift.dsubst (DSub.single r) = Φ := by
  induction Φ with
  | nil => rfl
  | cons ψ Φ ih =>
      change (ψ.dshift.dsubst1 r) :: (FaceCtx.dsubst (DSub.single r) (FaceCtx.dshift Φ)) = _
      rw [Cof.dsubst1_dshift, ih]

private theorem cofEntails_bot_down {d : Nat} {Φ : FaceCtx d} {φ : Cof d}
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
private def decodeIfF3Ty {d n : Nat} (wTy : Ty d n → CheckOutcome (Ty d n)) :
    Ty d n → CheckOutcome (Ty d n)
  | .el a => wTy (.el a)
  | .glue φ T e B => wTy (.glue φ T e B)
  | A => .ok A

private theorem decodeIfF3Ty_sound {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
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
  | .var x => .ok (some (Γ.lookup x))
  | .const c ls =>
      .ok ((S.lookup c).bind fun decl =>
        if ls.length = decl.levelParams then some (decl.ty.lsubst ls).closedShift else none)
  | .emptyRec C t => .ok (some (C.tsubst1 t))
  | .boolRec C t _ _ => .ok (some (C.tsubst1 t))
  | .natRec C _ _ t => .ok (some (C.tsubst1 t))
  | .sumRec C _ _ t => .ok (some (C.tsubst1 t))
  | .listRec C _ _ xs => .ok (some (C.tsubst1 xs))
  | .s1Rec C _ _ x => .ok (some (C.tsubst1 x))
  | .suspRec C _ _ _ x => .ok (some (C.tsubst1 x))
  | .coeSusp A _ r' _ => .ok (some (.susp (A.dsubst1 r')))
  | .truncRec C _ _ x => .ok (some (C.tsubst1 x))
  | .coeTrunc A _ r' _ => .ok (some (.trunc (A.dsubst1 r')))
  | .idRec _ _ C _ e =>
      (synthNeutralTyWith wTy S Γ e).bind fun
        | none => .ok none
        | some Te =>
            (decodeIfF3Ty wTy Te).bind fun
              | .id _ _ a1 => .ok (some (C.tsubst2 a1 e))
              | _ => .ok none
  | .coeId A a0 a1 _ r' _ => .ok (some (.id (A.dsubst1 r') (a0.dsubst1 r') (a1.dsubst1 r')))
  | .app f u =>
      (synthNeutralTyWith wTy S Γ f).bind fun
        | none => .ok none
        | some Tf =>
            (decodeIfF3Ty wTy Tf).bind fun
              | .pi _ B => .ok (some (B.tsubst1 u))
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
              | .sigma _ B => .ok (some (B.tsubst1 (.fst p)))
              | _ => .ok none
  | .papp p r =>
      (synthNeutralTyWith wTy S Γ p).bind fun
        | none => .ok none
        | some Tp =>
            (decodeIfF3Ty wTy Tp).bind fun
              | .pathP A _ _ => .ok (some (A.dsubst1 r))
              | _ => .ok none
  | .com A _ r' _ _ _ => .ok (some (A.dsubst1 r'))
  | .fhcom A _ _ _ _ _ => .ok (some A)
  | .ann _ A => .ok (some A)
  | .cEmpty l | .cUnit l | .cBool l | .cNat l | .cU l _ | .cS1 l => .ok (some (.u l))
  | .glueTm φ U e B _ _ => .ok (some (.glue φ U e B))
  | .unglue _ _ B _ => .ok (some B)
  | .tt | .true | .false | .zero | .succ _ | .inl _ | .inr _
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
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact ht.inv_var hSig
  | .const _ _, _, _, ht, hs => by
      obtain ⟨decl, hc, hlen, hEq⟩ := ht.inv_const hSig
      simp only [synthNeutralTyWith, hc, Option.bind_some, hlen, ↓reduceIte,
        CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact hEq
  | .emptyRec _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_emptyRec hSig).2.2
  | .boolRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_boolRec hSig).2.2.2.2
  | .natRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs; exact (ht.inv_natRec hSig).2.2.2.2
  | .sumRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, hEq⟩ := ht.inv_sumRec hSig
      exact hEq
  | .listRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_listRec hSig
      exact hEq
  | .s1Rec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_s1Rec hSig
      exact hEq
  | .suspRec _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, _, _, _, hEq⟩ := ht.inv_suspRec hSig
      exact hEq
  | .coeSusp _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      exact (ht.inv_coeSusp hSig).2.2
  | .truncRec _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
      subst hs
      obtain ⟨_, _, _, _, _, _, hEq⟩ := ht.inv_truncRec hSig
      exact hEq
  | .coeTrunc _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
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
              cases hs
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
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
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
              cases hs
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
              cases hs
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
              cases hs
              have hPathEq : TyEq S Φ Γ (.pathP A' a0' a1') (.pathP A a0 a1) := hWhEq.sym.trans hTpEq
              exact ((hPathEq.pathP_inj hSig).dsubst1 r).trans hEq
          | _ => cases hs
  | .com _ _ _ _ _ _, _, _, ht, hs => by
      simp only [synthNeutralTyWith, CheckOutcome.ok.injEq, Option.some.injEq] at hs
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
              if ls.length = u then whnfTm fuel true S Φ Γ (body.lsubst ls).closedShift
              else .ok (.const c ls)
          | _ => .ok (.const c ls)
        else .ok (.const c ls)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .ann e _ => whnfTm fuel unfoldConst S Φ Γ e
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .app f u =>
        (whnfTm fuel true S Φ Γ f).bind fun f' =>
          match f' with
          | .lam _ body => whnfTm fuel unfoldConst S Φ Γ (body.tsubst1 u)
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
          | .plam body => whnfTm fuel unfoldConst S Φ Γ (body.dsubst1 r)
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
          match s' with
          | .zero => whnfTm fuel unfoldConst S Φ Γ z
          | .succ k => whnfTm fuel unfoldConst S Φ Γ (step.tsubst2 k (.natRec C z step k))
          | _ => .ok (.natRec C z step s')
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .sumRec C u v s =>
        (whnfTm fuel true S Φ Γ s).bind fun s' =>
          match s' with
          | .inl a => whnfTm fuel unfoldConst S Φ Γ (u.tsubst1 a)
          | .inr b => whnfTm fuel unfoldConst S Φ Γ (v.tsubst1 b)
          | _ => .ok (.sumRec C u v s')
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .listRec C z c xs =>
        (whnfTm fuel true S Φ Γ xs).bind fun xs' =>
          match xs' with
          | .nil => whnfTm fuel unfoldConst S Φ Γ z
          | .cons hd tl => whnfTm fuel unfoldConst S Φ Γ (c.tsubst3 hd tl (.listRec C z c tl))
          | _ => .ok (.listRec C z c xs')
    | _ + 1, _, _, d, _, Φ, _, .loop r =>
        if entailsDec d Φ (.ceq r .zero) then .ok .base
        else if entailsDec d Φ (.ceq r .one) then .ok .base
        else .ok (.loop r)
    | fuel + 1, unfoldConst, S, _, _, Φ, Γ, .s1Rec C b l x =>
        (whnfTm fuel true S Φ Γ x).bind fun x' =>
          match x' with
          | .base => whnfTm fuel unfoldConst S Φ Γ b
          | .loop r => whnfTm fuel unfoldConst S Φ Γ (l.dsubst1 r)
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
          | .merid a r => whnfTm fuel unfoldConst S Φ Γ ((m.dsubst1 r).tsubst1 a)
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
          | .inTrunc a => whnfTm fuel unfoldConst S Φ Γ (f.tsubst1 a)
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
          whnfTm fuel unfoldConst S Φ Γ (u.dsubst1 r')
        else
          (whnfTy fuel S Φ.dshift Γ.dshift A).bind fun A' =>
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
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                          match u' with
                          | .inl u0 => whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0 r r' φ u0 b0))
                          | _ => fallback ()
                  | .inr b0 =>
                      if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0 r r' φ .abort b0))
                      else
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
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
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                          match u' with
                          | .nil => .ok .nil
                          | _ => fallback ()
                  | .cons bh bt =>
                      if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                        whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt))
                      else
                        (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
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
          whnfTm fuel unfoldConst S Φ Γ (u.dsubst1 r')
        else
          match A with
          | .bool =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .true =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .true
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .true => .ok .true
                        | _ => .ok (.fhcom .bool r r' φ u b)
                | .false =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .false
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .false => .ok .false
                        | _ => .ok (.fhcom .bool r r' φ u b)
                | _ => .ok (.fhcom .bool r r' φ u b)
          | .nat =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .zero =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .zero
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .zero => .ok .zero
                        | _ => .ok (.fhcom .nat r r' φ u b)
                | .succ b0 =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ .abort b0))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .succ u0 => whnfTm fuel unfoldConst S Φ Γ (.succ (.fhcom .nat r r' φ u0 b0))
                        | _ => .ok (.fhcom .nat r r' φ u b)
                | _ => .ok (.fhcom .nat r r' φ u b)
          | .sum A0 B0 =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .inl b0 =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0.dshift r r' φ .abort b0))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .inl u0 => whnfTm fuel unfoldConst S Φ Γ (.inl (.com A0.dshift r r' φ u0 b0))
                        | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
                | .inr b0 =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0.dshift r r' φ .abort b0))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .inr u0 => whnfTm fuel unfoldConst S Φ Γ (.inr (.com B0.dshift r r' φ u0 b0))
                        | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
                | _ => .ok (.fhcom (.sum A0 B0) r r' φ u b)
          | .list A0 =>
              (whnfTm fuel true S Φ Γ b).bind fun b' =>
                match b' with
                | .nil =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      .ok .nil
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .nil => .ok .nil
                        | _ => .ok (.fhcom (.list A0) r r' φ u b)
                | .cons bh bt =>
                    if entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot then
                      whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0.dshift r r' φ .abort bh) (.fhcom (.list A0) r r' φ .abort bt))
                    else
                      (whnfTm fuel true S (φ.dshift :: Φ.dshift) Γ.dshift u).bind fun u' =>
                        match u' with
                        | .cons uh ut =>
                            whnfTm fuel unfoldConst S Φ Γ (.cons (.com A0.dshift r r' φ uh bh) (.fhcom (.list A0) r r' φ ut bt))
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

/-! ## 3. Mutual Subject Reduction & Soundness (`whnfTy_sound`, `whnfTm_sound`) -/

/-- Helper: given a single type step `TyEq S Φ Γ A mid`, compose with an IH call on `mid`. -/
private theorem whnfTy_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A mid A' : Ty d n}
    (hstep : TyEq S Φ Γ A mid)
    (ih : TyWf S Φ Γ mid → TyEq S Φ Γ mid A' ∧ TyWf S Φ Γ A') :
    TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A' := by
  have hmid := (hstep.tyWfs hSig).2
  let ⟨heq, hA'⟩ := ih hmid
  exact ⟨hstep.trans heq, hA'⟩

/-- Helper: given a single step `TmEq S Φ Γ t mid T`, compose with an IH call on `mid`. -/
private theorem whnf_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {t mid t' : Tm d n} {T : Ty d n}
    (hstep : TmEq S Φ Γ t mid T)
    (ih : HasType S Φ Γ mid T → TmEq S Φ Γ mid t' T ∧ HasType S Φ Γ t' T) :
    TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T := by
  have hmid := (hstep.hasTypes hSig).2
  let ⟨heq, ht'⟩ := ih hmid
  exact ⟨hstep.trans heq, ht'⟩

private theorem com_sum_inl_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inl (.com A0 r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 (A0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).1
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0 := .abort hbot' (hA0.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl .abort) (.sum A0 B0) :=
    .absurd hbot' hu (.inl (hA0.faceCons _) (hB0.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 (A0.dsubst1 r) :=
    .absurd hbot (.abort hbot ((hA0.dsubst1 r).faceCons _)) (hb0.faceCons _)
  exact .conv (.com_sum_inl hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_inl_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl u0) (.sum A0 B0))
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inl u0) (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inl (.com A0 r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 (A0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).1
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inl hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 A0 := .conv hu0_raw (hSumU.sum_inj hSig).1
  have hcapInl : TmEq S (φ :: Φ) Γ (.inl (u0.dsubst1 r)) (.inl b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)) :=
    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inl_inj hSig hcapInl
  exact .conv (.com_sum_inl hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_inr_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inr (.com B0 r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 (B0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).2
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort B0 := .abort hbot' (hB0.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr .abort) (.sum A0 B0) :=
    .absurd hbot' hu (.inr (hA0.faceCons _) (hB0.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 (B0.dsubst1 r) :=
    .absurd hbot (.abort hbot ((hB0.dsubst1 r).faceCons _)) (hb0.faceCons _)
  exact .conv (.com_sum_inr hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_inr_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0) (hB0 : TyWf S Φ.dshift Γ.dshift B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr u0) (.sum A0 B0))
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inr u0) (.sum A0 B0))
    (hb : HasType S Φ Γ b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum (A0.dsubst1 r) (B0.dsubst1 r)))
    (hTyEq : TyEq S Φ Γ (.sum (A0.dsubst1 r') (B0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.inr (.com B0 r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 (B0.dsubst1 r) := .conv hb0_raw (hSumB.sum_inj hSig).2
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inr hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 B0 := .conv hu0_raw (hSumU.sum_inj hSig).2
  have hcapInr : TmEq S (φ :: Φ) Γ (.inr (u0.dsubst1 r)) (.inr b0) (.sum (A0.dsubst1 r) (B0.dsubst1 r)) :=
    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inr_inj hSig hcapInr
  exact .conv (.com_sum_inr hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_sum_fhcom_step {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty (d + 1) n} {A' B' : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (hdown : tyDown0 (.sum A0 B0) = some (.sum A' B'))
    (hA : TyWf S Φ.dshift Γ.dshift (.sum A0 B0))
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.sum A0 B0))
    (hb : HasType S Φ Γ b ((Ty.sum A0 B0).dsubst1 r))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b ((Ty.sum A0 B0).dsubst1 r))
    (hTyEq : TyEq S Φ Γ ((Ty.sum A0 B0).dsubst1 r') T) :
    TmEq S Φ Γ (.com (.sum A0 B0) r r' φ u b) (.fhcom (.sum A' B') r r' φ u b) T := by
  have heq : (Ty.sum A' B').dshift = .sum A0 B0 := dshift_tyDown0 hdown
  rw [← heq] at hA hu hb hcap hTyEq ⊢
  rw [Ty.dsubst1_dshift] at hb hcap hTyEq
  have hA' : TyWf S Φ Γ (.sum A' B') := by
    have h := hA.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h
  exact .conv (.com_fhcom rfl hA' hu hb hcap) hTyEq

private theorem fhcom_inl_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inl b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inl (.com A0.dshift r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 A0 := .conv hb0_raw (hSumB.sum_inj hSig).1
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0.dshift := .abort hbot' (hA0.dshift.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl .abort) (Ty.sum A0 B0).dshift :=
    .absurd hbot' hu (.inl (hA0.dshift.faceCons _) (hB0.dshift.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 A0 :=
    .absurd hbot (.abort hbot (hA0.faceCons _)) (hb0.faceCons _)
  exact .conv (.fhcom_inl hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem fhcom_inl_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inl u0) (Ty.sum A0 B0).dshift)
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inl u0) (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inl b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inl b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inl (.com A0.dshift r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inl hSig
  have hb0 : HasType S Φ Γ b0 A0 := .conv hb0_raw (hSumB.sum_inj hSig).1
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inl hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 A0.dshift := .conv hu0_raw (hSumU.sum_inj hSig).1
  have huEqR := huEq.dsubst1_face r
  rw [Ty.dsubst1_dshift] at huEqR
  have hcapInl : TmEq S (φ :: Φ) Γ (.inl (u0.dsubst1 r)) (.inl b0) (.sum A0 B0) :=
    huEqR.sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inl_inj hSig hcapInl
  exact .conv (.fhcom_inl hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem fhcom_inr_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inr b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inr (.com B0.dshift r r' φ .abort b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 B0 := .conv hb0_raw (hSumB.sum_inj hSig).2
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort B0.dshift := .abort hbot' (hB0.dshift.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr .abort) (Ty.sum A0 B0).dshift :=
    .absurd hbot' hu (.inr (hA0.dshift.faceCons _) (hB0.dshift.faceCons _) hab)
  have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 B0 :=
    .absurd hbot (.abort hbot (hB0.faceCons _)) (hb0.faceCons _)
  exact .conv (.fhcom_inr hA0 hB0 hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem fhcom_inr_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 B0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u u0 : Tm (d + 1) n} {b b0 : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0) (hB0 : TyWf S Φ Γ B0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.sum A0 B0).dshift)
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.inr u0) (Ty.sum A0 B0).dshift)
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.inr u0) (Ty.sum A0 B0).dshift)
    (hb : HasType S Φ Γ b (.sum A0 B0))
    (hbEq : TmEq S Φ Γ b (.inr b0) (.sum A0 B0))
    (hb' : HasType S Φ Γ (.inr b0) (.sum A0 B0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.sum A0 B0))
    (hTyEq : TyEq S Φ Γ (.sum A0 B0) T) :
    TmEq S Φ Γ (.fhcom (.sum A0 B0) r r' φ u b) (.inr (.com B0.dshift r r' φ u0 b0)) T := by
  obtain ⟨_, _, _, _, hb0_raw, hSumB⟩ := hb'.inv_inr hSig
  have hb0 : HasType S Φ Γ b0 B0 := .conv hb0_raw (hSumB.sum_inj hSig).2
  obtain ⟨_, _, _, _, hu0_raw, hSumU⟩ := hu'.inv_inr hSig
  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 B0.dshift := .conv hu0_raw (hSumU.sum_inj hSig).2
  have huEqR := huEq.dsubst1_face r
  rw [Ty.dsubst1_dshift] at huEqR
  have hcapInr : TmEq S (φ :: Φ) Γ (.inr (u0.dsubst1 r)) (.inr b0) (.sum A0 B0) :=
    huEqR.sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcap0 := TmEq.inr_inj hSig hcapInr
  exact .conv (.fhcom_inr hA0 hB0 hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq

private theorem com_list_cons_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.list A0))
    (hb : HasType S Φ Γ b (.list (A0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list (A0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list (A0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list (A0.dsubst1 r)))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.list (A0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.list A0) r r' φ u b)
      (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh (A0.dsubst1 r) := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list (A0.dsubst1 r)) := .conv hbt_raw hListB
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have habh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0 := .abort hbot' (hA0.faceCons _)
  have habt : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort (.list A0) := .abort hbot' (.list (hA0.faceCons _))
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons .abort .abort) (.list A0) :=
    .absurd hbot' hu (.cons habh habt)
  have hcaph : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bh (A0.dsubst1 r) :=
    .absurd hbot (.abort hbot ((hA0.dsubst1 r).faceCons _)) (hbh.faceCons _)
  have hcapt : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bt (.list (A0.dsubst1 r)) :=
    .absurd hbot (.abort hbot (.list ((hA0.dsubst1 r).faceCons _))) (hbt.faceCons _)
  exact .conv (.com_list_cons hA0 hu habh habt huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

private theorem com_list_cons_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {u uh ut : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ.dshift Γ.dshift A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.list A0))
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons uh ut) (.list A0))
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.cons uh ut) (.list A0))
    (hb : HasType S Φ Γ b (.list (A0.dsubst1 r)))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list (A0.dsubst1 r)))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list (A0.dsubst1 r)))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list (A0.dsubst1 r)))
    (hTyEq : TyEq S Φ Γ (.list (A0.dsubst1 r')) T) :
    TmEq S Φ Γ (.com (.list A0) r r' φ u b)
      (.cons (.com A0 r r' φ uh bh) (.com (.list A0) r r' φ ut bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh (A0.dsubst1 r) := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list (A0.dsubst1 r)) := .conv hbt_raw hListB
  obtain ⟨_, _, huh_raw, hut_raw, hListU⟩ := hu'.inv_cons hSig
  have huh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift uh A0 := .conv huh_raw hListU.list_inj
  have hut : HasType S (φ.dshift :: Φ.dshift) Γ.dshift ut (.list A0) := .conv hut_raw hListU
  have hcapCons : TmEq S (φ :: Φ) Γ (.cons (uh.dsubst1 r) (ut.dsubst1 r)) (.cons bh bt) (.list (A0.dsubst1 r)) :=
    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcaph := TmEq.cons_inj_head hSig hcapCons
  have hcapt := TmEq.cons_inj_tail hSig hcapCons
  exact .conv (.com_list_cons hA0 hu huh hut huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

private theorem com_list_fhcom_step {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty (d + 1) n} {A' : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b : Tm d n} {T : Ty d n}
    (hdown : tyDown0 (.list A0) = some (.list A'))
    (hA : TyWf S Φ.dshift Γ.dshift (.list A0))
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.list A0))
    (hb : HasType S Φ Γ b ((Ty.list A0).dsubst1 r))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b ((Ty.list A0).dsubst1 r))
    (hTyEq : TyEq S Φ Γ ((Ty.list A0).dsubst1 r') T) :
    TmEq S Φ Γ (.com (.list A0) r r' φ u b) (.fhcom (.list A') r r' φ u b) T := by
  have heq : (Ty.list A').dshift = .list A0 := dshift_tyDown0 hdown
  rw [← heq] at hA hu hb hcap hTyEq ⊢
  rw [Ty.dsubst1_dshift] at hb hcap hTyEq
  have hA' : TyWf S Φ Γ (.list A') := by
    have h := hA.dsubst1 .zero; rw [Ty.dsubst1_dshift] at h; exact h
  exact .conv (.com_fhcom rfl hA' hu hb hcap) hTyEq

private theorem fhcom_cons_bot_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.list A0).dshift)
    (hb : HasType S Φ Γ b (.list A0))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list A0))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list A0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list A0))
    (hbot' : CofEntails (φ.dshift :: Φ.dshift) .cbot)
    (hTyEq : TyEq S Φ Γ (.list A0) T) :
    TmEq S Φ Γ (.fhcom (.list A0) r r' φ u b)
      (.cons (.com A0.dshift r r' φ .abort bh) (.fhcom (.list A0) r r' φ .abort bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh A0 := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list A0) := .conv hbt_raw hListB
  have hbot : CofEntails (φ :: Φ) .cbot := cofEntails_bot_down hbot'
  have habh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort A0.dshift := .abort hbot' (hA0.dshift.faceCons _)
  have habt : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort (Ty.list A0).dshift :=
    .abort hbot' ((TyWf.list hA0).dshift.faceCons _)
  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons .abort .abort) (Ty.list A0).dshift :=
    .absurd hbot' hu (.cons habh habt)
  have hcaph : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bh A0 :=
    .absurd hbot (.abort hbot (hA0.faceCons _)) (hbh.faceCons _)
  have hcapt : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) bt (.list A0) :=
    .absurd hbot (.abort hbot ((TyWf.list hA0).faceCons _)) (hbt.faceCons _)
  exact .conv (.fhcom_cons hA0 hu habh habt huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

private theorem fhcom_cons_step {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {A0 : Ty d n} {r r' : Dim d} {φ : Cof d} {u uh ut : Tm (d + 1) n} {b bh bt : Tm d n} {T : Ty d n}
    (hA0 : TyWf S Φ Γ A0)
    (hu : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (Ty.list A0).dshift)
    (huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.cons uh ut) (Ty.list A0).dshift)
    (hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift (.cons uh ut) (Ty.list A0).dshift)
    (hb : HasType S Φ Γ b (.list A0))
    (hbEq : TmEq S Φ Γ b (.cons bh bt) (.list A0))
    (hb' : HasType S Φ Γ (.cons bh bt) (.list A0))
    (hcap : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (.list A0))
    (hTyEq : TyEq S Φ Γ (.list A0) T) :
    TmEq S Φ Γ (.fhcom (.list A0) r r' φ u b)
      (.cons (.com A0.dshift r r' φ uh bh) (.fhcom (.list A0) r r' φ ut bt)) T := by
  obtain ⟨_, _, hbh_raw, hbt_raw, hListB⟩ := hb'.inv_cons hSig
  have hbh : HasType S Φ Γ bh A0 := .conv hbh_raw hListB.list_inj
  have hbt : HasType S Φ Γ bt (.list A0) := .conv hbt_raw hListB
  obtain ⟨_, _, huh_raw, hut_raw, hListU⟩ := hu'.inv_cons hSig
  have huh : HasType S (φ.dshift :: Φ.dshift) Γ.dshift uh A0.dshift := .conv huh_raw hListU.list_inj
  have hut : HasType S (φ.dshift :: Φ.dshift) Γ.dshift ut (Ty.list A0).dshift := .conv hut_raw hListU
  have huEqR := huEq.dsubst1_face r
  rw [Ty.dsubst1_dshift] at huEqR
  have hcapCons : TmEq S (φ :: Φ) Γ (.cons (uh.dsubst1 r) (ut.dsubst1 r)) (.cons bh bt) (.list A0) :=
    huEqR.sym.trans (hcap.trans (hbEq.faceCons φ))
  have hcaph := TmEq.cons_inj_head hSig hcapCons
  have hcapt := TmEq.cons_inj_tail hSig hcapCons
  exact .conv (.fhcom_cons hA0 hu huh hut huEq hb hbh hbt hbEq hcap hcaph hcapt) hTyEq

set_option maxHeartbeats 400000 in
mutual
  theorem whnfTy_sound {S : Sig} (hSig : SigWf S) :
      ∀ (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n},
        TyWf S Φ Γ A →
        whnfTy fuel S Φ Γ A = .ok A' →
        TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A'
    | 0, _, _, _, _, _, _, _, h => nomatch h
    | fuel + 1, d, _, Φ, Γ, A, A', hA, h => by
        cases A with
        | el a =>
            simp only [whnfTy] at h
            obtain ⟨a', ha_ok, h⟩ := CheckOutcome.bind_ok h
            cases hA with
            | el ha =>
                obtain ⟨haEq, ha'⟩ := whnfTm_sound hSig fuel true ha ha_ok
                have hCong : TyEq S Φ Γ (.el a) (.el a') := .el_cong haEq
                cases a' with
                | cEmpty l' =>
                    cases h
                    have hstep := hCong.trans (.el_cEmpty l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cUnit l' =>
                    cases h
                    have hstep := hCong.trans (.el_cUnit l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cBool l' =>
                    cases h
                    have hstep := hCong.trans (.el_cBool l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cNat l' =>
                    cases h
                    have hstep := hCong.trans (.el_cNat l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cU l' j =>
                    cases h
                    have hstep := hCong.trans (.el_cU (ha'.inv_cU hSig).1 ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cSum x y =>
                    cases h
                    obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cSum hSig
                    have hstep := hCong.trans (.el_cSum hx hy)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cPi x y =>
                    cases h
                    obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cPi hSig
                    have hstep := hCong.trans (.el_cPi hx hy)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cSigma x y =>
                    cases h
                    obtain ⟨_, _, hx, hy, _⟩ := ha'.inv_cSigma hSig
                    have hstep := hCong.trans (.el_cSigma hx hy)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cPathP x x0 x1 =>
                    cases h
                    obtain ⟨_, hx, hx0, hx1, _⟩ := ha'.inv_cPathP hSig
                    have hstep := hCong.trans (.el_cPathP hx hx0 hx1)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cGlue φ t e b =>
                    obtain ⟨_, ht, hb, he, _⟩ := ha'.inv_cGlue hSig
                    exact whnfTy_step hSig (hCong.trans (.el_cGlue ht hb he))
                      (fun hm => whnfTy_sound hSig fuel hm h)
                | cList x =>
                    cases h
                    obtain ⟨_, hx, _⟩ := ha'.inv_cList hSig
                    have hstep := hCong.trans (.el_cList hx)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cS1 l' =>
                    cases h
                    have hstep := hCong.trans (.el_cS1 l' ha'.ctxWf)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cSusp x =>
                    cases h
                    obtain ⟨_, hx, _⟩ := ha'.inv_cSusp hSig
                    have hstep := hCong.trans (.el_cSusp hx)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cTrunc x =>
                    cases h
                    obtain ⟨_, hx, _⟩ := ha'.inv_cTrunc hSig
                    have hstep := hCong.trans (.el_cTrunc hx)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | cId x x0 x1 =>
                    cases h
                    obtain ⟨_, hx, hx0, hx1, _⟩ := ha'.inv_cId hSig
                    have hstep := hCong.trans (.el_cId hx hx0 hx1)
                    exact ⟨hstep, (hstep.tyWfs hSig).2⟩
                | lift x =>
                    obtain ⟨_, hx, _⟩ := ha'.inv_lift hSig
                    exact whnfTy_step hSig (hCong.trans (.el_lift hx))
                      (fun hm => whnfTy_sound hSig fuel hm h)
                | _ =>
                    cases h
                    exact ⟨hCong, (hCong.tyWfs hSig).2⟩
        | glue φ T e B =>
            simp only [whnfTy] at h
            cases hA with
            | glue hT hB he =>
                split at h
                · next hφ =>
                    exact whnfTy_step hSig (.glue_face (entailsDec_sound Φ φ hφ) hT hB he)
                      (fun hm => whnfTy_sound hSig fuel hm h)
                · cases h; exact ⟨.refl (.glue hT hB he), .glue hT hB he⟩
        | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _ | pathP _ _ _ | u _ | list _ | s1 | susp _ | trunc _ | id _ _ _ =>
            cases h; exact ⟨.refl hA, hA⟩

  theorem whnfTm_sound {S : Sig} (hSig : SigWf S) :
      ∀ (fuel : Nat) (unfoldConst : Bool) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
        {t t' : Tm d n} {T : Ty d n},
        HasType S Φ Γ t T →
        whnfTm fuel unfoldConst S Φ Γ t = .ok t' →
        TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T
    | 0, _, _, _, _, _, _, _, _, _, h => nomatch h
    | fuel + 1, unfoldConst, d, n, Φ, Γ, t, t', T, ht, h => by
      cases t with
      | const c ls =>
          simp only [whnfTm] at h
          cases unfoldConst with
          | true =>
              simp only [↓reduceIte] at h
              obtain ⟨decl, hc, hlen, hTyEq⟩ := ht.inv_const hSig
              rw [hc] at h
              cases decl with
              | mk A kind u =>
                  cases kind with
                  | defDecl body =>
                      simp only [hlen, ↓reduceIte] at h
                      have hstep : TmEq S Φ Γ (.const c ls) (body.lsubst ls).closedShift T :=
                        .conv (.const_delta ht.ctxWf hc hlen) hTyEq
                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel true hm h)
                  | opaqueDecl _ => cases h; exact ⟨.refl ht, ht⟩
                  | axiomDecl => cases h; exact ⟨.refl ht, ht⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases h; exact ⟨.refl ht, ht⟩
      | ann e A =>
          simp only [whnfTm] at h
          obtain ⟨hA, he, hTyEq⟩ := ht.inv_ann hSig
          have hstep : TmEq S Φ Γ (.ann e A) e T := .conv (.ann_beta hA he) hTyEq
          exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
      | app f u =>
          simp only [whnfTm] at h
          obtain ⟨f', hf_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hf, hu, hTyEq⟩ := ht.inv_app hSig
          obtain ⟨hfEq, hf'⟩ := whnfTm_sound hSig fuel true hf hf_ok
          have hCong : TmEq S Φ Γ (.app f u) (.app f' u) T :=
            .conv (.app_cong hfEq (.refl hu)) hTyEq
          cases f' with
          | lam A' body =>
              obtain ⟨B', hA', hbody, hPiEq⟩ := hf'.inv_lam hSig
              obtain ⟨hA'A, hB'B⟩ := hPiEq.pi_inj hSig
              have hu' : HasType S Φ Γ u A' := .conv hu hA'A.sym
              have hBeta : TmEq S Φ Γ (.app (.lam A' body) u) (body.tsubst1 u) (B'.tsubst1 u) :=
                .pi_beta hA' hbody hu'
              have hBConv : TyEq S Φ Γ (B'.tsubst1 u) T :=
                (hB'B.tsubst1 hu.ctxWf hu').trans hTyEq
              have hstep : TmEq S Φ Γ (.app f u) (body.tsubst1 u) T :=
                hCong.trans (.conv hBeta hBConv)
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | fst p =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_fst hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.fst p) (.fst p') T := .conv (.fst_cong hpEq) hTyEq
          cases p' with
          | pair a b =>
              obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
              obtain ⟨hA'A, _⟩ := hSigEq.sigma_inj hSig
              have hBeta : TmEq S Φ Γ (.fst (.pair a b)) a T :=
                .conv (.sigma_fst_beta hA' hB' ha hb) (hA'A.trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | snd p =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hp, hTyEq⟩ := ht.inv_snd hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.snd p) (.snd p') T := .conv (.snd_cong hpEq) hTyEq
          cases p' with
          | pair a b =>
              obtain ⟨A', B', hA', hB', ha, hb, hSigEq⟩ := hp'.inv_pair hSig
              obtain ⟨hA'A, hB'B⟩ := hSigEq.sigma_inj hSig
              have hBeta : TmEq S Φ Γ (.snd (.pair a b)) b (B'.tsubst1 a) :=
                .sigma_snd_beta hA' hB' ha hb
              have hBwf := (hSigEq.tyWfs hSig).2
              have hBwf2 : TyWf S Φ (.snoc Γ A) B := by cases hBwf with | sigma _ hB => exact hB
              have hFstPair : TmEq S Φ Γ (.fst (.pair a b)) a A :=
                .conv (.sigma_fst_beta hA' hB' ha hb) hA'A
              have hFstP : TmEq S Φ Γ (.fst p) a A := (TmEq.fst_cong hpEq).trans hFstPair
              have hBConv1 : TyEq S Φ Γ (B'.tsubst1 a) (B.tsubst1 a) := hB'B.tsubst1 ha.ctxWf ha
              have hBConv2 : TyEq S Φ Γ (B.tsubst1 (.fst p)) (B.tsubst1 a) :=
                TyEq.tsubst1_cong hp.ctxWf hBwf2 (.fst hp) hFstP
              have hBConv : TyEq S Φ Γ (B'.tsubst1 a) T :=
                hBConv1.trans (hBConv2.sym.trans hTyEq)
              exact whnf_step hSig (hCong.trans (.conv hBeta hBConv))
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ =>
              cases h
              exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | papp p r =>
          simp only [whnfTm] at h
          obtain ⟨p', hp_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, a0, a1, hp, hTyEq⟩ := ht.inv_papp hSig
          obtain ⟨hpEq, hp'⟩ := whnfTm_sound hSig fuel true hp hp_ok
          have hCong : TmEq S Φ Γ (.papp p r) (.papp p' r) T :=
            .conv (.papp_cong hpEq (.refl r)) hTyEq
          have hA : TyWf S Φ.dshift Γ.dshift A := by
            cases hp'.tyWf hSig with | pathP hA _ _ => exact hA
          have hOther :
              (if entailsDec d Φ (.ceq r .zero) then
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
               else .ok (.papp p' r)) = .ok t' →
              TmEq S Φ Γ (.papp p r) t' T ∧ HasType S Φ Γ t' T := by
            intro ho
            cases h0 : entailsDec d Φ (.ceq r .zero) with
            | true =>
                simp only [h0, ↓reduceIte] at ho
                have hr0 := entailsDec_sound Φ (.ceq r .zero) h0
                obtain ⟨mTp, hst, ho⟩ := CheckOutcome.bind_ok ho
                cases mTp with
                | none => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
                | some Tp =>
                    obtain ⟨Tp', hwh, ho⟩ := CheckOutcome.bind_ok ho
                    have hTpEq := synthNeutralTyWith_sound hSig (fun hA' hw => whnfTy_sound hSig fuel hA' hw) hp' hst
                    obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound (fun hA' hw => whnfTy_sound hSig fuel hA' hw) (hTpEq.tyWfs hSig).1 hwh
                    cases Tp' with
                    | pathP A' a0' a1' =>
                        have hPathEq : TyEq S Φ Γ (.pathP A' a0' a1') (.pathP A a0 a1) := hWhEq.sym.trans hTpEq
                        have hp'' : HasType S Φ Γ p' (.pathP A' a0' a1') := .conv hp' hPathEq.sym
                        have hpz : TmEq S Φ Γ (.papp p' r) (.papp p' .zero) (A.dsubst1 r) :=
                          .papp_cong (.refl hp') hr0
                        have hEnd : TmEq S Φ Γ (.papp p' .zero) a0' (A.dsubst1 r) :=
                          .conv (.papp_zero hp'') (((hPathEq.pathP_inj hSig).dsubst1 .zero).trans (hA.dsubst1_cong hr0).sym)
                        exact whnf_step hSig (hCong.trans (.conv (hpz.trans hEnd) hTyEq))
                          (fun hm => whnfTm_sound hSig fuel unfoldConst hm ho)
                    | _ => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | false =>
                simp only [h0, Bool.false_eq_true, ↓reduceIte] at ho
                cases h1 : entailsDec d Φ (.ceq r .one) with
                | true =>
                    simp only [h1, ↓reduceIte] at ho
                    have hr1 := entailsDec_sound Φ (.ceq r .one) h1
                    obtain ⟨mTp, hst, ho⟩ := CheckOutcome.bind_ok ho
                    cases mTp with
                    | none => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
                    | some Tp =>
                        obtain ⟨Tp', hwh, ho⟩ := CheckOutcome.bind_ok ho
                        have hTpEq := synthNeutralTyWith_sound hSig (fun hA' hw => whnfTy_sound hSig fuel hA' hw) hp' hst
                        obtain ⟨hWhEq, _⟩ := decodeIfF3Ty_sound (fun hA' hw => whnfTy_sound hSig fuel hA' hw) (hTpEq.tyWfs hSig).1 hwh
                        cases Tp' with
                        | pathP A' a0' a1' =>
                            have hPathEq : TyEq S Φ Γ (.pathP A' a0' a1') (.pathP A a0 a1) := hWhEq.sym.trans hTpEq
                            have hp'' : HasType S Φ Γ p' (.pathP A' a0' a1') := .conv hp' hPathEq.sym
                            have hpo : TmEq S Φ Γ (.papp p' r) (.papp p' .one) (A.dsubst1 r) :=
                              .papp_cong (.refl hp') hr1
                            have hEnd : TmEq S Φ Γ (.papp p' .one) a1' (A.dsubst1 r) :=
                              .conv (.papp_one hp'') (((hPathEq.pathP_inj hSig).dsubst1 .one).trans (hA.dsubst1_cong hr1).sym)
                            exact whnf_step hSig (hCong.trans (.conv (hpo.trans hEnd) hTyEq))
                              (fun hm => whnfTm_sound hSig fuel unfoldConst hm ho)
                        | _ => cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
                | false =>
                    simp only [h1, Bool.false_eq_true, ↓reduceIte] at ho
                    cases ho; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          cases p' with
          | plam body =>
              obtain ⟨A', a0', a1', hA', hbody, h0', h1', hPathEq⟩ := hp'.inv_plam hSig
              have hA'A := hPathEq.pathP_inj hSig
              have hBeta : TmEq S Φ Γ (.papp (.plam body) r) (body.dsubst1 r) T :=
                .conv (.papp_plam r hA' hbody h0' h1') ((hA'A.dsubst1 r).trans hTyEq)
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => exact hOther h
      | emptyRec C s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hs, hTyEq⟩ := ht.inv_emptyRec hSig
          obtain ⟨hsEq, _⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.emptyRec C s) (.emptyRec C s') T :=
            .conv (.emptyRec_cong (.refl hC) hsEq) hTyEq
          cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | boolRec C s u0 u1 =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hs, h0, h1, hTyEq⟩ := ht.inv_boolRec hSig
          obtain ⟨hsEq, _⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.boolRec C s u0 u1) (.boolRec C s' u0 u1) T :=
            .conv (.boolRec_cong (.refl hC) hsEq (.refl h0) (.refl h1)) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | true =>
              have hBeta : TmEq S Φ Γ (.boolRec C .true u0 u1) u0 T :=
                .conv (.boolRec_true hC h0 h1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | false =>
              have hBeta : TmEq S Φ Γ (.boolRec C .false u0 u1) u1 T :=
                .conv (.boolRec_false hC h0 h1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | natRec C z step s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hz, hstep, hs, hTyEq⟩ := ht.inv_natRec hSig
          obtain ⟨hsEq, hs'⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.natRec C z step s) (.natRec C z step s') T :=
            .conv (.natRec_cong hC (.refl hC) (.refl hz) (.refl hstep) hsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | zero =>
              have hBeta : TmEq S Φ Γ (.natRec C z step .zero) z T :=
                .conv (.natRec_zero hC hz hstep) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | succ k =>
              have hk : HasType S Φ Γ k .nat := (hs'.inv_succ hSig).1
              have hBeta : TmEq S Φ Γ (.natRec C z step (.succ k)) (step.tsubst2 k (.natRec C z step k)) T :=
                .conv (.natRec_succ hC hz hstep hk) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | sumRec C u v s =>
          simp only [whnfTm] at h
          obtain ⟨s', hs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, B, hA, hB, hC, hu, hv, hs, hTyEq⟩ := ht.inv_sumRec hSig
          obtain ⟨hsEq, hs'⟩ := whnfTm_sound hSig fuel true hs hs_ok
          have hCong : TmEq S Φ Γ (.sumRec C u v s) (.sumRec C u v s') T :=
            .conv (.sumRec_cong hA hB (.refl hC) (.refl hu) (.refl hv) hsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 s') T :=
            (TyEq.tsubst1_cong hs.ctxWf hC hs hsEq).sym.trans hTyEq
          cases s' with
          | inl a =>
              obtain ⟨A', B', _, _, ha, hSumEq⟩ := hs'.inv_inl hSig
              have ha' : HasType S Φ Γ a A := .conv ha (hSumEq.sum_inj hSig).1
              have hBeta : TmEq S Φ Γ (.sumRec C u v (.inl a)) (u.tsubst1 a) T :=
                .conv (.sumRec_inl hA hB hC hu hv ha') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | inr b =>
              obtain ⟨A', B', _, _, hb, hSumEq⟩ := hs'.inv_inr hSig
              have hb' : HasType S Φ Γ b B := .conv hb (hSumEq.sum_inj hSig).2
              have hBeta : TmEq S Φ Γ (.sumRec C u v (.inr b)) (v.tsubst1 b) T :=
                .conv (.sumRec_inr hA hB hC hu hv hb') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | listRec C z c xs =>
          simp only [whnfTm] at h
          obtain ⟨xs', hxs_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hz, hc, hxs, hTyEq⟩ := ht.inv_listRec hSig
          obtain ⟨hxsEq, hxs'⟩ := whnfTm_sound hSig fuel true hxs hxs_ok
          have hCong : TmEq S Φ Γ (.listRec C z c xs) (.listRec C z c xs') T :=
            .conv (.listRec_cong hA hC (.refl hC) (.refl hz) (.refl hc) hxsEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 xs') T :=
            (TyEq.tsubst1_cong hxs.ctxWf hC hxs hxsEq).sym.trans hTyEq
          cases xs' with
          | nil =>
              have hBeta : TmEq S Φ Γ (.listRec C z c .nil) z T :=
                .conv (.listRec_nil hA hC hz hc) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | cons hd tl =>
              obtain ⟨A', _, hhd, htl, hListEq⟩ := hxs'.inv_cons hSig
              have hhd' : HasType S Φ Γ hd A := .conv hhd hListEq.list_inj
              have htl' : HasType S Φ Γ tl (.list A) := .conv htl hListEq
              have hBeta : TmEq S Φ Γ (.listRec C z c (.cons hd tl))
                  (c.tsubst3 hd tl (.listRec C z c tl)) T :=
                .conv (.listRec_cons hA hC hz hc hhd' htl') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | loop r =>
          simp only [whnfTm] at h
          have hTyEq := ht.inv_loop hSig
          have hΓ := ht.ctxWf
          split at h
          · next h0 =>
              cases h
              have hstep : TmEq S Φ Γ (.loop r) .base T :=
                .conv ((TmEq.loop_cong hΓ (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.loop_zero hΓ)) hTyEq
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · split at h
            · next h1 =>
                cases h
                have hstep : TmEq S Φ Γ (.loop r) .base T :=
                  .conv ((TmEq.loop_cong hΓ (entailsDec_sound Φ (.ceq r .one) h1)).trans (.loop_one hΓ)) hTyEq
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · cases h; exact ⟨.refl ht, ht⟩
      | s1Rec C b l x =>
          simp only [whnfTm] at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨hC, hb, hl, hl0, hl1, hx, hTyEq⟩ := ht.inv_s1Rec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.s1Rec C b l x) (.s1Rec C b l x') T :=
            .conv (.s1Rec_cong hC (.refl hC) (.refl hb) (.refl hl) hl0 hl1 hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          cases x' with
          | base =>
              have hBeta : TmEq S Φ Γ (.s1Rec C b l .base) b T :=
                .conv (.s1Rec_base hC hb hl hl0 hl1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | loop r =>
              have hBeta : TmEq S Φ Γ (.s1Rec C b l (.loop r)) (l.dsubst1 r) T :=
                .conv (.s1Rec_loop r hC hb hl hl0 hl1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | fhcom A r r' φ u a =>
              cases A with
              | s1 =>
                  obtain ⟨_, _, hu, ha, hcap, _⟩ := hx'.inv_fhcom hSig
                  have hBeta : TmEq S Φ Γ (.s1Rec C b l (.fhcom .s1 r r' φ u a))
                      (s1RecFhcomReduct C b l r r' φ u a) T :=
                    .conv (.s1Rec_fhcom hC hb hl hl0 hl1 hu ha hcap) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | merid a r =>
          simp only [whnfTm] at h
          obtain ⟨A, _, ha, hTyEq⟩ := ht.inv_merid hSig
          split at h
          · next h0 =>
              cases h
              have hstep : TmEq S Φ Γ (.merid a r) .north T :=
                .conv ((TmEq.merid_cong (.refl ha) (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.merid_zero ha)) hTyEq
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          · split at h
            · next h1 =>
                cases h
                have hstep : TmEq S Φ Γ (.merid a r) .south T :=
                  .conv ((TmEq.merid_cong (.refl ha) (entailsDec_sound Φ (.ceq r .one) h1)).trans (.merid_one ha)) hTyEq
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            · cases h; exact ⟨.refl ht, ht⟩
      | suspRec C nTerm sTerm m x =>
          simp only [whnfTm] at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hn, hs, hm, hm0, hm1, hx, hTyEq⟩ := ht.inv_suspRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.suspRec C nTerm sTerm m x) (.suspRec C nTerm sTerm m x') T :=
            .conv (.suspRec_cong hA hC (.refl hC) (.refl hn) (.refl hs) (.refl hm) hm0 hm1 hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          cases x' with
          | north =>
              have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m .north) nTerm T :=
                .conv (.suspRec_north hA hC hn hs hm hm0 hm1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | south =>
              have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m .south) sTerm T :=
                .conv (.suspRec_south hA hC hn hs hm hm0 hm1) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | merid a r =>
              obtain ⟨A0, _, ha0, hSuspEq⟩ := hx'.inv_merid hSig
              have ha : HasType S Φ Γ a A := .conv ha0 (.susp_inj hSuspEq)
              have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m (.merid a r)) ((m.dsubst1 r).tsubst1 a) T :=
                .conv (.suspRec_merid r hA hC hn hs hm hm0 hm1 ha) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | fhcom A_fh r r' φ u a =>
              cases A_fh with
              | susp A0 =>
                  obtain ⟨_, hSuspA0, hu, ha, hcap, hSuspEq⟩ := hx'.inv_fhcom hSig
                  have hA0 := hSuspA0.inv_susp
                  have hA0A : TyEq S Φ Γ A0 A := .susp_inj hSuspEq
                  have hC0 : TyWf S Φ (.snoc Γ (.susp A0)) C := hC.ctxConv1 hSuspA0 hSuspEq
                  have hm_0 : HasType S Φ.dshift (.snoc Γ.dshift A0.dshift) m (C.dshift.tsubst TSub.suspMerid) :=
                    hm.ctxConv1 hA0.dshift hA0A.dshift
                  have hm0_0 : TmEq S Φ (.snoc Γ A0) (m.dsubst1 .zero) nTerm.tshift (C.tsubst1 .north).tshift :=
                    hm0.ctxConv1 hA0 hA0A
                  have hm1_0 : TmEq S Φ (.snoc Γ A0) (m.dsubst1 .one) sTerm.tshift (C.tsubst1 .south).tshift :=
                    hm1.ctxConv1 hA0 hA0A
                  have hBeta : TmEq S Φ Γ (.suspRec C nTerm sTerm m (.fhcom (.susp A0) r r' φ u a))
                      (suspRecFhcomReduct A0 C nTerm sTerm m r r' φ u a) T :=
                    .conv (.suspRec_fhcom hA0 hC0 hn hs hm_0 hm0_0 hm1_0 hu ha hcap) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | coeSusp A r r' b =>
          simp only [whnfTm] at h
          obtain ⟨hA, hb, hTyEq⟩ := ht.inv_coeSusp hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coeSusp A r r' b) b T :=
                .conv (.coeSusp_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coeSusp A r r' b) (.coeSusp A r r' b') T :=
              .conv (.coeSusp_cong (.refl hA) (.refl r) (.refl r') hbEq) hTyEq
            cases b' with
            | north =>
                cases h
                have hstep := hCong.trans (.conv (.coeSusp_north hA) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            | south =>
                cases h
                have hstep := hCong.trans (.conv (.coeSusp_south hA) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            | merid a s =>
                obtain ⟨A0, _, ha0, hSuspEq⟩ := hb'.inv_merid hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 (.susp_inj hSuspEq)
                have hstep := hCong.trans (.conv (.coeSusp_merid hA ha) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            | fhcom A_fh s s' ψ v c =>
                cases A_fh with
                | susp A0 =>
                    obtain ⟨_, _, hv, hc, hcap, hSuspEq⟩ := hb'.inv_fhcom hSig
                    have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.susp (A.dsubst1 r).dshift) :=
                      .conv hv (hSuspEq.dshift.faceCons _)
                    have hc' : HasType S Φ Γ c (.susp (A.dsubst1 r)) := .conv hc hSuspEq
                    have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.susp (A.dsubst1 r)) :=
                      .conv hcap (hSuspEq.faceCons _)
                    have hFhEq : TmEq S Φ Γ (.fhcom (.susp A0) s s' ψ v c)
                        (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c) (.susp (A.dsubst1 r)) :=
                      .conv (.fhcom_cong rfl rfl hSuspEq (.refl s) (.refl s') (CofEq.refl Φ ψ) (.refl hv) (.refl hc) hcap) hSuspEq
                    have hCong2 : TmEq S Φ Γ (.coeSusp A r r' (.fhcom (.susp A0) s s' ψ v c))
                        (.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c)) T :=
                      .conv (.coeSusp_cong (.refl hA) (.refl r) (.refl r') hFhEq) hTyEq
                    have hBeta : TmEq S Φ Γ (.coeSusp A r r' (.fhcom (.susp (A.dsubst1 r)) s s' ψ v c))
                        (coeSuspFhcomReduct A r r' s s' ψ v c) T :=
                      .conv (.coeSusp_fhcom hA hv' hc' hcap') hTyEq
                    exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                      (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
                | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | squash x y r =>
          simp only [whnfTm] at h
          obtain ⟨A, _, hx, hy, hTyEq⟩ := ht.inv_squash hSig
          split at h
          · next h0 =>
              have hstep : TmEq S Φ Γ (.squash x y r) x T :=
                .conv ((TmEq.squash_cong (.refl hx) (.refl hy) (entailsDec_sound Φ (.ceq r .zero) h0)).trans (.squash_zero hx hy)) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · split at h
            · next h1 =>
                have hstep : TmEq S Φ Γ (.squash x y r) y T :=
                  .conv ((TmEq.squash_cong (.refl hx) (.refl hy) (entailsDec_sound Φ (.ceq r .one) h1)).trans (.squash_one hx hy)) hTyEq
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            · cases h; exact ⟨.refl ht, ht⟩
      | truncRec C f sq x =>
          simp only [whnfTm] at h
          obtain ⟨x', hx_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨A, hA, hC, hf, hsq, hx, hTyEq⟩ := ht.inv_truncRec hSig
          obtain ⟨hxEq, hx'⟩ := whnfTm_sound hSig fuel true hx hx_ok
          have hCong : TmEq S Φ Γ (.truncRec C f sq x) (.truncRec C f sq x') T :=
            .conv (.truncRec_cong hA hC (.refl hC) (.refl hf) (.refl hsq) hxEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst1 x') T :=
            (TyEq.tsubst1_cong hx.ctxWf hC hx hxEq).sym.trans hTyEq
          cases x' with
          | inTrunc a =>
              obtain ⟨A0, _, ha0, hTruncEq⟩ := hx'.inv_inTrunc hSig
              have ha : HasType S Φ Γ a A := .conv ha0 (.trunc_inj hTruncEq)
              have hBeta : TmEq S Φ Γ (.truncRec C f sq (.inTrunc a)) (f.tsubst1 a) T :=
                .conv (.truncRec_inTrunc hA hC hf hsq ha) hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | squash x0 y0 r =>
              obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hx'.inv_squash hSig
              have hx0' : HasType S Φ Γ x0 (.trunc A) := .conv hx0 hTruncEq
              have hy0' : HasType S Φ Γ y0 (.trunc A) := .conv hy0 hTruncEq
              have hBeta : TmEq S Φ Γ (.truncRec C f sq (.squash x0 y0 r)) (truncRecSquashReduct C f sq x0 y0 r) T :=
                .conv (.truncRec_squash r hA hC hf hsq hx0' hy0') hCConv
              exact whnf_step hSig (hCong.trans hBeta)
                (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | fhcom A_fh r r' φ u a =>
              cases A_fh with
              | trunc A0 =>
                  obtain ⟨_, hTruncA0, hu, ha, hcap, hTruncEq⟩ := hx'.inv_fhcom hSig
                  have hA0 := hTruncA0.inv_trunc
                  have hA0A : TyEq S Φ Γ A0 A := .trunc_inj hTruncEq
                  have hC0 : TyWf S Φ (.snoc Γ (.trunc A0)) C := hC.ctxConv1 hTruncA0 hTruncEq
                  have hf_0 : HasType S Φ (.snoc Γ A0) f (C.tsubst TSub.inTruncSub) :=
                    hf.ctxConv1 hA0 hA0A
                  have hsq_0 : HasType S Φ Γ sq (truncSqTy A0 C) :=
                    .conv hsq (truncSqTy_tyEq hA0 hA0A hC0 (.refl hC0)).sym
                  have hBeta : TmEq S Φ Γ (.truncRec C f sq (.fhcom (.trunc A0) r r' φ u a))
                      (truncRecFhcomReduct A0 C f sq r r' φ u a) T :=
                    .conv (.truncRec_fhcom hA0 hC0 hf_0 hsq_0 hu ha hcap) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | coeTrunc A r r' b =>
          simp only [whnfTm] at h
          obtain ⟨hA, hb, hTyEq⟩ := ht.inv_coeTrunc hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coeTrunc A r r' b) b T :=
                .conv (.coeTrunc_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coeTrunc A r r' b) (.coeTrunc A r r' b') T :=
              .conv (.coeTrunc_cong (.refl hA) (.refl r) (.refl r') hbEq) hTyEq
            cases b' with
            | inTrunc a =>
                cases h
                obtain ⟨A0, _, ha0, hTruncEq⟩ := hb'.inv_inTrunc hSig
                have ha : HasType S Φ Γ a (A.dsubst1 r) := .conv ha0 (.trunc_inj hTruncEq)
                have hstep := hCong.trans (.conv (.coeTrunc_inTrunc hA ha) hTyEq)
                exact ⟨hstep, (hstep.hasTypes hSig).2⟩
            | squash x y s =>
                obtain ⟨A0, _, hx0, hy0, hTruncEq⟩ := hb'.inv_squash hSig
                have hx : HasType S Φ Γ x (.trunc (A.dsubst1 r)) := .conv hx0 hTruncEq
                have hy : HasType S Φ Γ y (.trunc (A.dsubst1 r)) := .conv hy0 hTruncEq
                have hstep := hCong.trans (.conv (.coeTrunc_squash hA hx hy) hTyEq)
                exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            | fhcom A_fh s s' ψ v c =>
                cases A_fh with
                | trunc A0 =>
                    obtain ⟨_, _, hv, hc, hcap, hTruncEq⟩ := hb'.inv_fhcom hSig
                    have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v (.trunc (A.dsubst1 r).dshift) :=
                      .conv hv (hTruncEq.dshift.faceCons _)
                    have hc' : HasType S Φ Γ c (.trunc (A.dsubst1 r)) := .conv hc hTruncEq
                    have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.trunc (A.dsubst1 r)) :=
                      .conv hcap (hTruncEq.faceCons _)
                    have hFhEq : TmEq S Φ Γ (.fhcom (.trunc A0) s s' ψ v c)
                        (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c) (.trunc (A.dsubst1 r)) :=
                      .conv (.fhcom_cong rfl rfl hTruncEq (.refl s) (.refl s') (CofEq.refl Φ ψ) (.refl hv) (.refl hc) hcap) hTruncEq
                    have hCong2 : TmEq S Φ Γ (.coeTrunc A r r' (.fhcom (.trunc A0) s s' ψ v c))
                        (.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c)) T :=
                      .conv (.coeTrunc_cong (.refl hA) (.refl r) (.refl r') hFhEq) hTyEq
                    have hBeta : TmEq S Φ Γ (.coeTrunc A r r' (.fhcom (.trunc (A.dsubst1 r)) s s' ψ v c))
                        (coeTruncFhcomReduct A r r' s s' ψ v c) T :=
                      .conv (.coeTrunc_fhcom hA hv' hc' hcap') hTyEq
                    exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                      (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
                | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | idRec A a0 C dTerm e =>
          simp only [whnfTm] at h
          obtain ⟨e', he_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨a1, hA, h0, hC, hd, he, hTyEq⟩ := ht.inv_idRec hSig
          have h1 : HasType S Φ Γ a1 A := (he.tyWf hSig).inv_id.2.2
          obtain ⟨heEq, he'⟩ := whnfTm_sound hSig fuel true he he_ok
          have hCong : TmEq S Φ Γ (.idRec A a0 C dTerm e) (.idRec A a0 C dTerm e') T :=
            .conv (.idRec_cong hA (.refl hA) h0 (.refl h0) hC (.refl hC) (.refl hd) heEq) hTyEq
          have hCConv : TyEq S Φ Γ (C.tsubst2 a1 e') T :=
            (TyEq.tsubst2_cong hA.ctxWf hC h1 (by rw [ty_id_motive_tsubst1]; exact he)
              (.refl h1) (by rw [ty_id_motive_tsubst1]; exact heEq)).sym.trans hTyEq
          cases e' with
          | idIn φ p =>
              obtain ⟨A', a0', a1', _, _, _, hp', hc', hIdEq⟩ := he'.inv_idIn hSig
              have hAA : TyEq S Φ Γ A' A := .id_inj_ty hIdEq
              have h00 : TmEq S Φ Γ a0' a0 A' := .id_inj_left hIdEq
              have h11 : TmEq S Φ Γ a1' a1 A' := .id_inj_right hIdEq
              have hp : HasType S Φ Γ p (.pathP A.dshift a0 a1) :=
                .conv hp' (.pathP hAA.dshift (by rw [Ty.dsubst1_dshift]; exact h00)
                  (by rw [Ty.dsubst1_dshift]; exact h11))
              have hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0)) a0.dshift A.dshift :=
                .conv (hc'.trans (h00.dshift.faceCons _)) (hAA.dshift.faceCons _)
              dsimp only at h
              split at h
              · next hφ =>
                  have hBeta : TmEq S Φ Γ (.idRec A a0 C dTerm (.idIn φ p)) dTerm T :=
                    .conv (.idRec_idIn_face hSig (entailsDec_sound Φ φ hφ) hA h0 h1 hC hd hp hc) hCConv
                  exact whnf_step hSig (hCong.trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              · have hBeta : TmEq S Φ Γ (.idRec A a0 C dTerm (.idIn φ p))
                    (idRecIdInReduct A a0 C dTerm φ p) T :=
                  .conv (.idRec_idIn hA h0 h1 hC hd hp hc) hCConv
                exact whnf_step hSig (hCong.trans hBeta)
                  (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          | fhcom A_fh r r' φ u a =>
              cases A_fh with
              | id A_f a0_f a1_f =>
                  obtain ⟨_, hId_f, hu, ha, hcap, hIdEq⟩ := he'.inv_fhcom hSig
                  have hAA : TyEq S Φ Γ A_f A := .id_inj_ty hIdEq
                  have h00 : TmEq S Φ Γ a0_f a0 A_f := .id_inj_left hIdEq
                  have h11 : TmEq S Φ Γ a1_f a1 A_f := .id_inj_right hIdEq
                  have ha1_f : HasType S Φ Γ a1_f A := .conv hId_f.inv_id.2.2 hAA
                  have h11A : TmEq S Φ Γ a1_f a1 A := .conv h11 hAA
                  have hId_mid : TyEq S Φ Γ (.id A_f a0_f a1_f) (.id A a0 a1_f) :=
                    .id hAA h00 (.refl hId_f.inv_id.2.2)
                  have hId_a1 : TyEq S Φ Γ (.id A a0 a1_f) (.id A a0 a1) :=
                    .id (.refl hA) (.refl h0) h11A
                  have hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u (.id A.dshift a0.dshift a1_f.dshift) :=
                    .conv hu (hId_mid.dshift.faceCons _)
                  have ha' : HasType S Φ Γ a (.id A a0 a1_f) := .conv ha hId_mid
                  have hcap' : TmEq S (φ :: Φ) Γ (u.dsubst1 r) a (.id A a0 a1_f) :=
                    .conv hcap (hId_mid.faceCons _)
                  have hFhEq : TmEq S Φ Γ (.fhcom (.id A_f a0_f a1_f) r r' φ u a)
                      (.fhcom (.id A a0 a1_f) r r' φ u a) (.id A a0 a1) :=
                    .conv (.fhcom_cong rfl rfl hId_mid (.refl r) (.refl r') (CofEq.refl Φ φ)
                      (.refl hu) (.refl ha) hcap) hIdEq
                  have hCong2 : TmEq S Φ Γ (.idRec A a0 C dTerm (.fhcom (.id A_f a0_f a1_f) r r' φ u a))
                      (.idRec A a0 C dTerm (.fhcom (.id A a0 a1_f) r r' φ u a)) T :=
                    .conv (.idRec_cong hA (.refl hA) h0 (.refl h0) hC (.refl hC) (.refl hd) hFhEq) hCConv
                  have hFh_a1f : HasType S Φ Γ (.fhcom (.id A a0 a1_f) r r' φ u a) (.id A a0 a1_f) :=
                    .fhcom rfl (.id hA h0 ha1_f) hu' ha' hcap'
                  have hCConv2 : TyEq S Φ Γ (C.tsubst2 a1_f (.fhcom (.id A a0 a1_f) r r' φ u a)) T := by
                    have hC_step := TyEq.tsubst2_cong hA.ctxWf hC ha1_f
                      (by rw [ty_id_motive_tsubst1]; exact hFh_a1f) h11A
                      (by rw [ty_id_motive_tsubst1]; exact .refl hFh_a1f)
                    have hC_e := TyEq.tsubst2_cong hA.ctxWf hC h1
                      (by rw [ty_id_motive_tsubst1]; exact .conv hFh_a1f hId_a1) (.refl h1)
                      (by rw [ty_id_motive_tsubst1]; exact hFhEq.sym)
                    exact (hC_step.trans hC_e).trans hCConv
                  have hBeta : TmEq S Φ Γ (.idRec A a0 C dTerm (.fhcom (.id A a0 a1_f) r r' φ u a))
                      (idRecFhcomReduct A a0 a1_f C dTerm r r' φ u a) T :=
                    .conv (.idRec_fhcom hA h0 ha1_f hC hd hu' ha' hcap') hCConv2
                  exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                    (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
              | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
          | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | coeId A a0 a1 r r' b =>
          simp only [whnfTm] at h
          obtain ⟨hA, h0, h1, hb, hTyEq⟩ := ht.inv_coeId hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.coeId A a0 a1 r r' b) b T :=
                .conv (.coeId_refl (entailsDec_sound Φ (.ceq r r') hrr') hA h0 h1 hb) hTyEq
              exact whnf_step hSig hstep (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
          · obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
            have hCong : TmEq S Φ Γ (.coeId A a0 a1 r r' b) (.coeId A a0 a1 r r' b') T :=
              .conv (.coeId_cong (.refl hA) (.refl h0) (.refl h1) (.refl r) (.refl r') hbEq) hTyEq
            cases b' with
            | idIn φ p =>
                obtain ⟨A', a0', a1', _, _, _, hp', hc', hIdEq⟩ := hb'.inv_idIn hSig
                have hAA : TyEq S Φ Γ A' (A.dsubst1 r) := .id_inj_ty hIdEq
                have h00 : TmEq S Φ Γ a0' (a0.dsubst1 r) A' := .id_inj_left hIdEq
                have h11 : TmEq S Φ Γ a1' (a1.dsubst1 r) A' := .id_inj_right hIdEq
                have hp : HasType S Φ Γ p (.pathP (A.dsubst1 r).dshift (a0.dsubst1 r) (a1.dsubst1 r)) :=
                  .conv hp' (.pathP hAA.dshift (by rw [Ty.dsubst1_dshift]; exact h00)
                    (by rw [Ty.dsubst1_dshift]; exact h11))
                have hc : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift (.papp p.dshift (.var 0))
                    (a0.dsubst1 r).dshift (A.dsubst1 r).dshift :=
                  .conv (hc'.trans (h00.dshift.faceCons _)) (hAA.dshift.faceCons _)
                have hBeta : TmEq S Φ Γ (.coeId A a0 a1 r r' (.idIn φ p))
                    (coeIdIdInReduct A a0 a1 r r' φ p) T :=
                  .conv (.coeId_idIn hA h0 h1 hp hc) hTyEq
                exact whnf_step hSig (hCong.trans hBeta)
                  (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
            | fhcom A_fh s s' ψ v c =>
                cases A_fh with
                | id A0 x0 x1 =>
                    obtain ⟨_, _, hv, hc, hcap, hIdEq⟩ := hb'.inv_fhcom hSig
                    have hv' : HasType S (ψ.dshift :: Φ.dshift) Γ.dshift v
                        (.id (A.dsubst1 r).dshift (a0.dsubst1 r).dshift (a1.dsubst1 r).dshift) :=
                      .conv hv (hIdEq.dshift.faceCons _)
                    have hc' : HasType S Φ Γ c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
                      .conv hc hIdEq
                    have hcap' : TmEq S (ψ :: Φ) Γ (v.dsubst1 s) c (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
                      .conv hcap (hIdEq.faceCons _)
                    have hFhEq : TmEq S Φ Γ (.fhcom (.id A0 x0 x1) s s' ψ v c)
                        (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c)
                        (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) :=
                      .conv (.fhcom_cong rfl rfl hIdEq (.refl s) (.refl s') (CofEq.refl Φ ψ)
                        (.refl hv) (.refl hc) hcap) hIdEq
                    have hCong2 : TmEq S Φ Γ (.coeId A a0 a1 r r' (.fhcom (.id A0 x0 x1) s s' ψ v c))
                        (.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c)) T :=
                      .conv (.coeId_cong (.refl hA) (.refl h0) (.refl h1) (.refl r) (.refl r') hFhEq) hTyEq
                    have hBeta : TmEq S Φ Γ
                        (.coeId A a0 a1 r r' (.fhcom (.id (A.dsubst1 r) (a0.dsubst1 r) (a1.dsubst1 r)) s s' ψ v c))
                        (coeIdFhcomReduct A a0 a1 r r' s s' ψ v c) T :=
                      .conv (.coeId_fhcom hA h0 h1 hv' hc' hcap') hTyEq
                    exact whnf_step hSig ((hCong.trans hCong2).trans hBeta)
                      (fun hmid => whnfTm_sound hSig fuel unfoldConst hmid h)
                | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | split φ u ψ v =>
          simp only [whnfTm] at h
          obtain ⟨_, hT, hu, hv, hov⟩ := ht.inv_split hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.split φ u ψ v) u T :=
                .split_l (entailsDec_sound Φ φ hφ) hT hu hv hov
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · split at h
            · next hψ =>
                have hstep : TmEq S Φ Γ (.split φ u ψ v) v T :=
                  .split_r (entailsDec_sound Φ ψ hψ) hT hu hv hov
                exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
            · cases h; exact ⟨.refl ht, ht⟩
      | com A r r' φ u b =>
          simp only [whnfTm] at h
          obtain ⟨hA, hu, hb, hcap, hTyEq⟩ := ht.inv_com hSig
          split at h
          · next hrr' =>
              have hstep : TmEq S Φ Γ (.com A r r' φ u b) b T :=
                .conv (.com_refl (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · split at h
            · next hφ =>
                have hstep : TmEq S Φ Γ (.com A r r' φ u b) (u.dsubst1 r') T :=
                  .conv (.com_face (entailsDec_sound Φ φ hφ) hA hu hb hcap) hTyEq
                exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
            · obtain ⟨A', hA_ok, h⟩ := CheckOutcome.bind_ok h
              obtain ⟨hAEq, hA'⟩ := whnfTy_sound hSig fuel hA hA_ok
              have hComCong : TmEq S Φ Γ (.com A r r' φ u b) (.com A' r r' φ u b) T :=
                .conv (.com_cong hAEq (.refl r) (.refl r') (CofEq.refl Φ φ) (.refl hu) (.refl hb) hcap) hTyEq
              have hu' : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u A' := .conv hu (hAEq.faceCons _)
              have hb' : HasType S Φ Γ b (A'.dsubst1 r) := .conv hb (hAEq.dsubst1 r)
              have hcap' : TmEq S (φ :: Φ) Γ (u.dsubst1 r) b (A'.dsubst1 r) :=
                .conv hcap ((hAEq.dsubst1 r).faceCons _)
              have hTyEq' : TyEq S Φ Γ (A'.dsubst1 r') T := (hAEq.sym.dsubst1 r').trans hTyEq
              cases A' with
              | unit =>
                  cases h
                  have hstep : TmEq S Φ Γ (.com .unit r r' φ u b) .tt T :=
                    .conv (.com_unit hu' hb' hcap') hTyEq'
                  have hall := hComCong.trans hstep
                  exact ⟨hall, (hall.hasTypes hSig).2⟩
              | empty =>
                  have hstep : TmEq S Φ Γ (.com .empty r r' φ u b) (.fhcom .empty r r' φ u b) T :=
                    .conv (.com_fhcom (A := .empty) rfl (.empty hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | bool =>
                  have hstep : TmEq S Φ Γ (.com .bool r r' φ u b) (.fhcom .bool r r' φ u b) T :=
                    .conv (.com_fhcom (A := .bool) rfl (.bool hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | nat =>
                  have hstep : TmEq S Φ Γ (.com .nat r r' φ u b) (.fhcom .nat r r' φ u b) T :=
                    .conv (.com_fhcom (A := .nat) rfl (.nat hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | s1 =>
                  have hstep : TmEq S Φ Γ (.com .s1 r r' φ u b) (.fhcom .s1 r r' φ u b) T :=
                    .conv (.com_fhcom (A := .s1) rfl (.s1 hb'.ctxWf) hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | susp A0 =>
                  cases hA' with
                  | susp hA0 =>
                      have hstep : TmEq S Φ Γ (.com (.susp A0) r r' φ u b) (comSuspReduct A0 r r' φ u b) T :=
                        .conv (.com_susp hA0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | trunc A0 =>
                  cases hA' with
                  | trunc hA0 =>
                      have hstep : TmEq S Φ Γ (.com (.trunc A0) r r' φ u b) (comTruncReduct A0 r r' φ u b) T :=
                        .conv (.com_trunc hA0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | id A0 a0 a1 =>
                  cases hA' with
                  | id hA0 ha0 ha1 =>
                      have hstep : TmEq S Φ Γ (.com (.id A0 a0 a1) r r' φ u b) (comIdReduct A0 a0 a1 r r' φ u b) T :=
                        .conv (.com_id hA0 ha0 ha1 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | pi Dom Cod =>
                  cases hA' with
                  | pi hDom hCod =>
                      have hstep : TmEq S Φ Γ (.com (.pi Dom Cod) r r' φ u b) (comPiReduct Dom Cod r r' φ u b) T :=
                        .conv (.com_pi hDom hCod hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | sigma Dom Cod =>
                  cases hA' with
                  | sigma hDom hCod =>
                      have hstep : TmEq S Φ Γ (.com (.sigma Dom Cod) r r' φ u b) (comSigmaReduct Dom Cod r r' φ u b) T :=
                        .conv (.com_sigma hDom hCod hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | pathP Body a0 a1 =>
                  cases hA' with
                  | pathP hBody ha0 ha1 =>
                      have hstep : TmEq S Φ Γ (.com (.pathP Body a0 a1) r r' φ u b) (comPathPReduct Body a0 a1 r r' φ u b) T :=
                        .conv (.com_pathP hBody ha0 ha1 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | sum A0 B0 =>
                  have hFallback :
                      (match tyDown0 (.sum A0 B0) with
                       | some (.sum A1 B1) => whnfTm fuel unfoldConst S Φ Γ (.fhcom (.sum A1 B1) r r' φ u b)
                       | _ => .ok (.com (.sum A0 B0) r r' φ u b)) = .ok t' →
                      TmEq S Φ Γ (.com A r r' φ u b) t' T ∧ HasType S Φ Γ t' T := by
                    intro hf
                    cases hdown : tyDown0 (.sum A0 B0) with
                    | none => rw [hdown] at hf; cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                    | some Ty' =>
                        rw [hdown] at hf
                        cases Ty' with
                        | sum A1 B1 =>
                            have hstep := com_sum_fhcom_step hdown hA' hu' hb' hcap' hTyEq'
                            exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm hf)
                        | _ => cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                  cases hA' with
                  | sum hA0 hB0 =>
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, hb''⟩ := whnfTm_sound hSig fuel true hb' hb_ok
                      cases b' with
                      | inl b0 =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_sum_inl_bot_step hSig hA0 hB0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | inl u0 =>
                                  dsimp only at h
                                  have hstep := com_sum_inl_step hSig hA0 hB0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => dsimp only at h; exact hFallback h
                      | inr b0 =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_sum_inr_bot_step hSig hA0 hB0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | inr u0 =>
                                  dsimp only at h
                                  have hstep := com_sum_inr_step hSig hA0 hB0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => dsimp only at h; exact hFallback h
                      | _ => dsimp only at h; exact hFallback h
              | list A0 =>
                  have hFallback :
                      (match tyDown0 (.list A0) with
                       | some (.list A1) => whnfTm fuel unfoldConst S Φ Γ (.fhcom (.list A1) r r' φ u b)
                       | _ => .ok (.com (.list A0) r r' φ u b)) = .ok t' →
                      TmEq S Φ Γ (.com A r r' φ u b) t' T ∧ HasType S Φ Γ t' T := by
                    intro hf
                    cases hdown : tyDown0 (.list A0) with
                    | none => rw [hdown] at hf; cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                    | some Ty' =>
                        rw [hdown] at hf
                        cases Ty' with
                        | list A1 =>
                            have hstep := com_list_fhcom_step hdown hA' hu' hb' hcap' hTyEq'
                            exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm hf)
                        | _ => cases hf; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
                  cases hA' with
                  | list hA0 =>
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, hb''⟩ := whnfTm_sound hSig fuel true hb' hb_ok
                      cases b' with
                      | nil =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h; cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .nil (.list A0) :=
                                .absurd hbot' hu' (.nil (hA0.faceCons _))
                              have hstep := hComCong.trans (.conv (.com_list_nil (r := r) (r' := r') hA0 hu' huEq hb' hbEq) hTyEq')
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | nil =>
                                  cases h
                                  have hstep := hComCong.trans (.conv (.com_list_nil (r := r) (r' := r') hA0 hu' huEq hb' hbEq) hTyEq')
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => dsimp only at h; exact hFallback h
                      | cons bh bt =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hstep := com_list_cons_bot_step hSig hA0 hu' hb' hbEq hb'' hcap'
                                (entailsDec_sound _ .cbot hbot) hTyEq'
                              exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu''⟩ := whnfTm_sound hSig fuel true hu' hu_ok
                              cases u' with
                              | cons uh ut =>
                                  dsimp only at h
                                  have hstep := com_list_cons_step hSig hA0 hu' huEq hu'' hb' hbEq hb'' hcap' hTyEq'
                                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => dsimp only at h; exact hFallback h
                      | _ => dsimp only at h; exact hFallback h
              | u l =>
                  have hstep : TmEq S Φ Γ (.com (.u l) r r' φ u b) (comUReduct r r' φ u b) T :=
                    .conv (.com_u hb'.ctxWf hu' hb' hcap') hTyEq'
                  exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | glue α T0 f0 B0 =>
                  cases hA' with
                  | glue hT0 hB0 hf0 =>
                      have hstep : TmEq S Φ Γ (.com (.glue α T0 f0 B0) r r' φ u b)
                          (comGlueReduct α T0 f0 B0 r r' φ u b) T :=
                        .conv (.com_glue hT0 hB0 hf0 hu' hb' hcap') hTyEq'
                      exact whnf_step hSig (hComCong.trans hstep) (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | el a =>
                  cases h; exact ⟨hComCong, (hComCong.hasTypes hSig).2⟩
      | fhcom A r r' φ u b =>
          simp only [whnfTm] at h
          obtain ⟨hd, hA, hu, hb, hcap, hTyEq⟩ := ht.inv_fhcom hSig
          cases hrr' : entailsDec d Φ (.ceq r r') with
          | true =>
              simp only [hrr', ↓reduceIte] at h
              have hstep : TmEq S Φ Γ (.fhcom A r r' φ u b) b T :=
                .conv (.fhcom_refl hd (entailsDec_sound Φ (.ceq r r') hrr') hA hu hb hcap) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | false =>
              simp only [hrr', Bool.false_eq_true, ↓reduceIte] at h
              cases hφ : entailsDec d Φ φ with
              | true =>
                  simp only [hφ, ↓reduceIte] at h
                  have hstep : TmEq S Φ Γ (.fhcom A r r' φ u b) (u.dsubst1 r') T :=
                    .conv (.fhcom_face hd (entailsDec_sound Φ φ hφ) hA hu hb hcap) hTyEq
                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
              | false =>
                  simp only [hφ, Bool.false_eq_true, ↓reduceIte] at h
                  cases A with
                  | bool =>
                      dsimp only at h
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, _⟩ := whnfTm_sound hSig fuel true hb hb_ok
                      cases b' with
                      | true =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .true .bool :=
                                .absurd hbot' hu (.true hu.ctxWf)
                              have hstep := TmEq.conv (.fhcom_true (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              cases u' with
                              | true =>
                                  cases h
                                  have hstep := TmEq.conv (.fhcom_true (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | false =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .false .bool :=
                                .absurd hbot' hu (.false hu.ctxWf)
                              have hstep := TmEq.conv (.fhcom_false (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              cases u' with
                              | false =>
                                  cases h
                                  have hstep := TmEq.conv (.fhcom_false (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | _ => cases h; exact ⟨.refl ht, ht⟩
                  | nat =>
                      dsimp only at h
                      obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                      obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
                      cases b' with
                      | zero =>
                          dsimp only at h
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              cases h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .zero .nat :=
                                .absurd hbot' hu (.zero hu.ctxWf)
                              have hstep := TmEq.conv (.fhcom_zero (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              cases u' with
                              | zero =>
                                  cases h
                                  have hstep := TmEq.conv (.fhcom_zero (r := r) (r' := r') hu hb huEq hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | succ b0 =>
                          dsimp only at h
                          have hb0 : HasType S Φ Γ b0 .nat := (hb'.inv_succ hSig).1
                          cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                          | true =>
                              simp only [hbot, ↓reduceIte] at h
                              have hbot' := entailsDec_sound _ .cbot hbot
                              have hbot0 := cofEntails_bot_down hbot'
                              have hab : HasType S (φ.dshift :: Φ.dshift) Γ.dshift .abort .nat :=
                                .abort hbot' (.nat hu.ctxWf)
                              have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u (.succ .abort) .nat :=
                                .absurd hbot' hu (.succ hab)
                              have hcap0 : TmEq S (φ :: Φ) Γ (Tm.abort.dsubst1 r) b0 .nat :=
                                .absurd hbot0 (.abort hbot0 (.nat (hb0.ctxWf.faceCons _))) (hb0.faceCons _)
                              have hstep := TmEq.conv (.fhcom_succ (r' := r') hu hab huEq hb hb0 hbEq hcap hcap0) hTyEq
                              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                          | false =>
                              simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                              obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                              obtain ⟨huEq, hu'⟩ := whnfTm_sound hSig fuel true hu hu_ok
                              cases u' with
                              | succ u0 =>
                                  dsimp only at h
                                  have hu0 : HasType S (φ.dshift :: Φ.dshift) Γ.dshift u0 .nat :=
                                    (hu'.inv_succ hSig).1
                                  have hcapSucc : TmEq S (φ :: Φ) Γ (.succ (u0.dsubst1 r)) (.succ b0) .nat :=
                                    (huEq.dsubst1_face r).sym.trans (hcap.trans (hbEq.faceCons φ))
                                  have hcap0 := TmEq.succ_inj hSig hcapSucc
                                  have hstep := TmEq.conv (.fhcom_succ (r' := r') hu hu0 huEq hb hb0 hbEq hcap hcap0) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | _ => cases h; exact ⟨.refl ht, ht⟩
                      | _ => cases h; exact ⟨.refl ht, ht⟩
                  | sum A0 B0 =>
                      dsimp only at h
                      cases hA with
                      | sum hA0 hB0 =>
                          obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                          obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
                          cases b' with
                          | inl b0 =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_inl_bot_step (r' := r') hSig hA0 hB0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | inl u0 =>
                                      dsimp only at h
                                      have hstep := fhcom_inl_step (r' := r') hSig hA0 hB0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | inr b0 =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_inr_bot_step (r' := r') hSig hA0 hB0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | inr u0 =>
                                      dsimp only at h
                                      have hstep := fhcom_inr_step (r' := r') hSig hA0 hB0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | _ => cases h; exact ⟨.refl ht, ht⟩
                  | list A0 =>
                      dsimp only at h
                      cases hA with
                      | list hA0 =>
                          obtain ⟨b', hb_ok, h⟩ := CheckOutcome.bind_ok h
                          obtain ⟨hbEq, hb'⟩ := whnfTm_sound hSig fuel true hb hb_ok
                          cases b' with
                          | nil =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h; cases h
                                  have hbot' := entailsDec_sound _ .cbot hbot
                                  have huEq : TmEq S (φ.dshift :: Φ.dshift) Γ.dshift u .nil (Ty.list A0).dshift :=
                                    .absurd hbot' hu (.nil (hA0.dshift.faceCons _))
                                  have hstep := TmEq.conv (.fhcom_nil (r := r) (r' := r') hA0 hu huEq hb hbEq) hTyEq
                                  exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, _⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | nil =>
                                      cases h
                                      have hstep := TmEq.conv (.fhcom_nil (r := r) (r' := r') hA0 hu huEq hb hbEq) hTyEq
                                      exact ⟨hstep, (hstep.hasTypes hSig).2⟩
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | cons bh bt =>
                              dsimp only at h
                              cases hbot : entailsDec (d + 1) (φ.dshift :: Φ.dshift) .cbot with
                              | true =>
                                  simp only [hbot, ↓reduceIte] at h
                                  have hstep := fhcom_cons_bot_step (r' := r') hSig hA0 hu hb hbEq hb' hcap
                                    (entailsDec_sound _ .cbot hbot) hTyEq
                                  exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                              | false =>
                                  simp only [hbot, Bool.false_eq_true, ↓reduceIte] at h
                                  obtain ⟨u', hu_ok, h⟩ := CheckOutcome.bind_ok h
                                  obtain ⟨huEq, hu'⟩ := whnfTm_sound hSig fuel true hu hu_ok
                                  cases u' with
                                  | cons uh ut =>
                                      dsimp only at h
                                      have hstep := fhcom_cons_step (r' := r') hSig hA0 hu huEq hu' hb hbEq hb' hcap hTyEq
                                      exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                                  | _ => cases h; exact ⟨.refl ht, ht⟩
                          | _ => cases h; exact ⟨.refl ht, ht⟩
                  | _ => cases h; exact ⟨.refl ht, ht⟩
      | cGlue φ u e b =>
          simp only [whnfTm] at h
          obtain ⟨l, hu, hb, he, hTyEq⟩ := ht.inv_cGlue hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.cGlue φ u e b) u T :=
                .conv (.cGlue_face (entailsDec_sound Φ φ hφ) hu hb he) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨.refl ht, ht⟩
      | glueTm φ U e B u a =>
          simp only [whnfTm] at h
          obtain ⟨hU, hB, he, hu, ha, hbd, hTyEq⟩ := ht.inv_glueTm hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.glueTm φ U e B u a) u T :=
                .conv (.glueTm_face (entailsDec_sound Φ φ hφ) hU hB he hu ha hbd) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · cases h; exact ⟨.refl ht, ht⟩
      | unglue φ e B g =>
          simp only [whnfTm] at h
          obtain ⟨U, hU, hB, he, hg, hTyEq⟩ := ht.inv_unglue hSig
          split at h
          · next hφ =>
              have hstep : TmEq S Φ Γ (.unglue φ e B g) (.app (.fst e) g) T :=
                .conv (.unglue_face (entailsDec_sound Φ φ hφ) hU hB he hg) hTyEq
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          · obtain ⟨g', hg_ok, h⟩ := CheckOutcome.bind_ok h
            obtain ⟨hgEq, hg'⟩ := whnfTm_sound hSig fuel true hg hg_ok
            have hCong : TmEq S Φ Γ (.unglue φ e B g) (.unglue φ e B g') T :=
              .conv (.unglue_cong (CofEq.refl Φ φ) hU (.refl hB) (.refl he) hgEq) hTyEq
            cases g' with
            | glueTm φ' U' e' B' u' a' =>
                dsimp only at h
                split at h
                · next hmatch =>
                    rcases hmatch with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hU', hB', he', hu', ha', hbd', _⟩ := hg'.inv_glueTm hSig
                    have hBeta : TmEq S Φ Γ (.unglue φ e B (.glueTm φ U' e B u' a')) a' T :=
                      .conv (.unglue_beta hU' hB' he' hu' ha' hbd') hTyEq
                    exact whnf_step hSig (hCong.trans hBeta)
                      (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
                · cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
            | _ => cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | lift a =>
          simp only [whnfTm] at h
          obtain ⟨l, ha, hTyEq⟩ := ht.inv_lift hSig
          obtain ⟨a', ha_ok, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨haEq, ha'⟩ := whnfTm_sound hSig fuel true ha ha_ok
          have hCong : TmEq S Φ Γ (.lift a) (.lift a') T :=
            .conv (.lift_cong haEq) hTyEq
          cases a' with
          | cEmpty l' =>
              cases h
              have hU := ha'.inv_cEmpty hSig
              have hstep := hCong.trans (.conv (.lift_cEmpty l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cUnit l' =>
              cases h
              have hU := ha'.inv_cUnit hSig
              have hstep := hCong.trans (.conv (.lift_cUnit l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cBool l' =>
              cases h
              have hU := ha'.inv_cBool hSig
              have hstep := hCong.trans (.conv (.lift_cBool l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cNat l' =>
              cases h
              have hU := ha'.inv_cNat hSig
              have hstep := hCong.trans (.conv (.lift_cNat l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cU l' j =>
              cases h
              obtain ⟨hjl, hU⟩ := ha'.inv_cU hSig
              have hstep := hCong.trans (.conv (.lift_cU hjl ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cSum x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cSum hSig
              have hstep := hCong.trans (.conv (.lift_cSum hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cPi x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cPi hSig
              have hstep := hCong.trans (.conv (.lift_cPi hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cSigma x y =>
              cases h
              obtain ⟨_, _, hx, hy, hU⟩ := ha'.inv_cSigma hSig
              have hstep := hCong.trans (.conv (.lift_cSigma hx hy) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cPathP x x0 x1 =>
              cases h
              obtain ⟨_, hx, hx0, hx1, hU⟩ := ha'.inv_cPathP hSig
              have hstep := hCong.trans (.conv (.lift_cPathP hx hx0 hx1) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cGlue φ u e b =>
              obtain ⟨_, hu, hb, he, hU⟩ := ha'.inv_cGlue hSig
              have hstep := hCong.trans (.conv (.lift_cGlue hu hb he) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact whnf_step hSig hstep (fun hm => whnfTm_sound hSig fuel unfoldConst hm h)
          | cList x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cList hSig
              have hstep := hCong.trans (.conv (.lift_cList hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cS1 l' =>
              cases h
              have hU := ha'.inv_cS1 hSig
              have hstep := hCong.trans (.conv (.lift_cS1 l' ha'.ctxWf) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cSusp x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cSusp hSig
              have hstep := hCong.trans (.conv (.lift_cSusp hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cTrunc x =>
              cases h
              obtain ⟨_, hx, hU⟩ := ha'.inv_cTrunc hSig
              have hstep := hCong.trans (.conv (.lift_cTrunc hx) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | cId x x0 x1 =>
              cases h
              obtain ⟨_, hx, hx0, hx1, hU⟩ := ha'.inv_cId hSig
              have hstep := hCong.trans (.conv (.lift_cId hx hx0 hx1) ((TyEq.u_succ_cong hU).trans hTyEq))
              exact ⟨hstep, (hstep.hasTypes hSig).2⟩
          | _ =>
              cases h; exact ⟨hCong, (hCong.hasTypes hSig).2⟩
      | var _ | tt | true | false | zero | succ _ | inl _ | inr _
      | lam _ _ | pair _ _ | plam _ | abort
      | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
      | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _
      | nil | cons _ _ | cList _ | base | cS1 _
      | north | south | cSusp _ | inTrunc _ | cTrunc _
      | idIn _ _ | cId _ _ _ =>
          cases h; exact ⟨.refl ht, ht⟩
end

/-! ## 4. Fuel Monotonicity (`whnfTy_mono`, `whnfTm_mono`) -/

private theorem decodeIfF3Ty_mono {d n : Nat} {w₁ w₂ : Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeLe (w₁ A) (w₂ A)) (A : Ty d n) :
    OutcomeLe (decodeIfF3Ty w₁ A) (decodeIfF3Ty w₂ A) := by
  cases A with
  | el a => exact hw (.el a)
  | glue φ T e B => exact hw (.glue φ T e B)
  | _ => exact .refl _

theorem synthNeutralTyWith_mono {d n : Nat} {w₁ w₂ : Ty d n → CheckOutcome (Ty d n)}
    (hw : ∀ A, OutcomeLe (w₁ A) (w₂ A)) (S : Sig) (Γ : Ctx d n) :
    ∀ (t : Tm d n), OutcomeLe (synthNeutralTyWith w₁ S Γ t) (synthNeutralTyWith w₂ S Γ t)
  | .app f _ =>
      (synthNeutralTyWith_mono hw S Γ f).bind fun
        | none => .refl _
        | some Tf => (decodeIfF3Ty_mono hw Tf).bind fun _ => .refl _
  | .fst p =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .snd p =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .papp p _ =>
      (synthNeutralTyWith_mono hw S Γ p).bind fun
        | none => .refl _
        | some Tp => (decodeIfF3Ty_mono hw Tp).bind fun _ => .refl _
  | .idRec _ _ _ _ e =>
      (synthNeutralTyWith_mono hw S Γ e).bind fun
        | none => .refl _
        | some Te => (decodeIfF3Ty_mono hw Te).bind fun _ => .refl _
  | .var _ | .const _ _ | .emptyRec _ _ | .boolRec _ _ _ _ | .natRec _ _ _ _
  | .sumRec _ _ _ _ | .listRec _ _ _ _ | .s1Rec _ _ _ _ | .suspRec _ _ _ _ _ | .coeSusp _ _ _ _
  | .truncRec _ _ _ _ | .coeTrunc _ _ _ _ | .coeId _ _ _ _ _ _
  | .com _ _ _ _ _ _ | .fhcom _ _ _ _ _ _ | .ann _ _
  | .cEmpty _ | .cUnit _ | .cBool _ | .cNat _ | .cS1 _ | .cU _ _
  | .glueTm _ _ _ _ _ _ | .unglue _ _ _ _
  | .tt | .true | .false | .zero | .succ _ | .inl _ | .inr _
  | .lam _ _ | .pair _ _ | .plam _ | .abort | .split _ _ _ _
  | .cSum _ _ | .cPi _ _ | .cSigma _ _ | .cPathP _ _ _ | .cGlue _ _ _ _ | .lift _
  | .nil | .cons _ _ | .cList _ | .base | .loop _
  | .north | .south | .merid _ _ | .cSusp _
  | .inTrunc _ | .squash _ _ _ | .cTrunc _ | .idIn _ _ | .cId _ _ _ => .refl _

theorem whnf_mono (S : Sig) :
    ∀ (f₁ : Nat) {f₂ : Nat}, f₁ ≤ f₂ →
      (∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n),
        OutcomeLe (whnfTy f₁ S Φ Γ A) (whnfTy f₂ S Φ Γ A)) ∧
      (∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n),
        OutcomeLe (whnfTm f₁ u S Φ Γ t) (whnfTm f₂ u S Φ Γ t))
  | 0, _, _ => ⟨fun {_ _} _ _ _ => trivial, fun _ {_ _} _ _ _ => trivial⟩
  | f₁ + 1, 0, hle => absurd hle (Nat.not_succ_le_zero _)
  | f₁ + 1, f₂ + 1, hle => by
      have ⟨ihTy, ihTm⟩ := whnf_mono S f₁ (Nat.le_of_succ_le_succ hle)
      refine ⟨?_, ?_⟩
      · intro d n Φ Γ A
        cases A with
        | el a =>
            simp only [whnfTy]
            refine (ihTm true Φ Γ a).bind fun a' => ?_
            cases a' <;> first | exact .refl _ | exact ihTy Φ Γ _
        | glue φ T e B =>
            simp only [whnfTy]
            exact .ite (ihTy Φ Γ T) (.refl _)
        | empty | unit | bool | nat | sum _ _ | pi _ _ | sigma _ _
        | pathP _ _ _ | u _ | list _ | s1 | susp _ | trunc _ | id _ _ _ => exact .refl _
      · intro u d n Φ Γ t
        cases t with
        | const c ls =>
            simp only [whnfTm]
            refine .ite ?_ (.refl _)
            cases S.lookup c with
            | none => exact .refl _
            | some dcl =>
                cases dcl with
                | mk ty kind up =>
                    cases kind with
                    | defDecl body => exact .ite (ihTm true Φ Γ _) (.refl _)
                    | opaqueDecl _ => exact .refl _
                    | axiomDecl => exact .refl _
        | ann e _ =>
            simp only [whnfTm]; exact ihTm u Φ Γ e
        | app f arg =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ f).bind fun f' => ?_
            cases f' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | fst p =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            cases p' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | snd p =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            cases p' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | papp p r =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ p).bind fun p' => ?_
            have hfb : ∀ q : Tm d n,
                OutcomeLe
                  (if entailsDec d Φ (.ceq r .zero) then
                    (synthNeutralTyWith (whnfTy f₁ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₁ S Φ Γ) Tp).bind fun
                            | .pathP _ a0 _ => whnfTm f₁ u S Φ Γ a0
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else if entailsDec d Φ (.ceq r .one) then
                    (synthNeutralTyWith (whnfTy f₁ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₁ S Φ Γ) Tp).bind fun
                            | .pathP _ _ a1 => whnfTm f₁ u S Φ Γ a1
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else .ok (.papp q r))
                  (if entailsDec d Φ (.ceq r .zero) then
                    (synthNeutralTyWith (whnfTy f₂ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₂ S Φ Γ) Tp).bind fun
                            | .pathP _ a0 _ => whnfTm f₂ u S Φ Γ a0
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else if entailsDec d Φ (.ceq r .one) then
                    (synthNeutralTyWith (whnfTy f₂ S Φ Γ) S Γ q).bind fun
                      | some Tp =>
                          (decodeIfF3Ty (whnfTy f₂ S Φ Γ) Tp).bind fun
                            | .pathP _ _ a1 => whnfTm f₂ u S Φ Γ a1
                            | _ => .ok (.papp q r)
                      | none => .ok (.papp q r)
                   else .ok (.papp q r)) := by
              intro q
              refine .ite ?_ (.ite ?_ (.refl _))
              · refine (synthNeutralTyWith_mono (ihTy Φ Γ) S Γ q).bind fun o => ?_
                cases o with
                | none => exact .refl _
                | some Tp =>
                    refine (decodeIfF3Ty_mono (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                    cases Tp' <;> first | exact .refl _ | exact ihTm u Φ Γ _
              · refine (synthNeutralTyWith_mono (ihTy Φ Γ) S Γ q).bind fun o => ?_
                cases o with
                | none => exact .refl _
                | some Tp =>
                    refine (decodeIfF3Ty_mono (ihTy Φ Γ) Tp).bind fun Tp' => ?_
                    cases Tp' <;> first | exact .refl _ | exact ihTm u Φ Γ _
            cases p' with
            | plam body => exact ihTm u Φ Γ _
            | _ => exact hfb _
        | emptyRec C s =>
            simp only [whnfTm]
            exact (ihTm true Φ Γ s).bind fun _ => .refl _
        | boolRec C s u0 u1 =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            cases s' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | natRec C z step s =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            cases s' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | sumRec C u0 v0 s =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ s).bind fun s' => ?_
            cases s' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | listRec C z c xs =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ xs).bind fun xs' => ?_
            cases xs' <;> first | exact .refl _ | exact ihTm u Φ Γ _
        | loop r =>
            simp only [whnfTm]; exact .refl _
        | s1Rec C b l x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            cases x' with
            | base => exact ihTm u Φ Γ b
            | loop r => exact ihTm u Φ Γ (l.dsubst1 r)
            | fhcom A r r' φ u0 a =>
                cases A <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | merid a r =>
            simp only [whnfTm]; exact .refl _
        | suspRec C nTerm sTerm m x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            cases x' with
            | north => exact ihTm u Φ Γ nTerm
            | south => exact ihTm u Φ Γ sTerm
            | merid a r => exact ihTm u Φ Γ ((m.dsubst1 r).tsubst1 a)
            | fhcom A r r' φ u0 a =>
                cases A <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | coeSusp A r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            cases b' with
            | merid a s => exact ihTm u Φ Γ _
            | fhcom A0 s s' ψ v c =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | squash x y r =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ x) (.ite (ihTm u Φ Γ y) (.refl _))
        | truncRec C f sq x =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ x).bind fun x' => ?_
            cases x' with
            | inTrunc a => exact ihTm u Φ Γ (f.tsubst1 a)
            | squash x0 y0 r => exact ihTm u Φ Γ (truncRecSquashReduct C f sq x0 y0 r)
            | fhcom A r r' φ u0 a =>
                cases A <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | coeTrunc A r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            cases b' with
            | squash x y s => exact ihTm u Φ Γ _
            | fhcom A0 s s' ψ v c =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | idRec A a0 C dTerm e =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ e).bind fun e' => ?_
            cases e' with
            | idIn φ p => exact .ite (ihTm u Φ Γ dTerm) (ihTm u Φ Γ _)
            | fhcom A0 r r' φ u0 a =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | coeId A a0 a1 r r' b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) ?_
            refine (ihTm true Φ Γ b).bind fun b' => ?_
            cases b' with
            | idIn φ p => exact ihTm u Φ Γ _
            | fhcom A0 s s' ψ v c =>
                cases A0 <;> first | exact .refl _ | exact ihTm u Φ Γ _
            | _ => exact .refl _
        | split φ t1 ψ t2 =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.ite (ihTm u Φ Γ t2) (.refl _))
        | com A r r' φ t1 b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1 r')) ?_)
            refine (ihTy Φ.dshift Γ.dshift A).bind fun A' => ?_
            cases A' with
            | unit | el _ => exact .refl _
            | empty | bool | nat | s1 | susp _ | trunc _ | id _ _ _ | pi _ _ | sigma _ _ | pathP _ _ _
            | u _ | glue _ _ _ _ => exact ihTm u Φ Γ _
            | sum A0 B0 =>
                have hfb : OutcomeLe
                    (match tyDown0 (.sum A0 B0) with
                     | some (.sum A1 B1) => whnfTm f₁ u S Φ Γ (.fhcom (.sum A1 B1) r r' φ t1 b)
                     | _ => .ok (.com (.sum A0 B0) r r' φ t1 b))
                    (match tyDown0 (.sum A0 B0) with
                     | some (.sum A1 B1) => whnfTm f₂ u S Φ Γ (.fhcom (.sum A1 B1) r r' φ t1 b)
                     | _ => .ok (.com (.sum A0 B0) r r' φ t1 b)) := by
                  cases tyDown0 (.sum A0 B0) with
                  | none => exact .refl _
                  | some T' => cases T' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | inl b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' with
                    | inl u0 => exact ihTm u Φ Γ _
                    | _ => exact hfb
                | inr b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' with
                    | inr u0 => exact ihTm u Φ Γ _
                    | _ => exact hfb
                | _ => exact hfb
            | list A0 =>
                have hfb : OutcomeLe
                    (match tyDown0 (.list A0) with
                     | some (.list A1) => whnfTm f₁ u S Φ Γ (.fhcom (.list A1) r r' φ t1 b)
                     | _ => .ok (.com (.list A0) r r' φ t1 b))
                    (match tyDown0 (.list A0) with
                     | some (.list A1) => whnfTm f₂ u S Φ Γ (.fhcom (.list A1) r r' φ t1 b)
                     | _ => .ok (.com (.list A0) r r' φ t1 b)) := by
                  cases tyDown0 (.list A0) with
                  | none => exact .refl _
                  | some T' => cases T' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | nil =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' with
                    | nil => exact .refl _
                    | _ => exact hfb
                | cons bh bt =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' with
                    | cons uh ut => exact ihTm u Φ Γ _
                    | _ => exact hfb
                | _ => exact hfb
        | fhcom A r r' φ t1 b =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ b) (.ite (ihTm u Φ Γ (t1.dsubst1 r')) ?_)
            cases A with
            | bool =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | true | false =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' <;> exact .refl _
                | _ => exact .refl _
            | nat =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | zero =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' <;> exact .refl _
                | succ b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | _ => exact .refl _
            | sum A0 B0 =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | inl b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | inr b0 =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | _ => exact .refl _
            | list A0 =>
                refine (ihTm true Φ Γ b).bind fun b' => ?_
                cases b' with
                | nil =>
                    refine .ite (.refl _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' <;> exact .refl _
                | cons bh bt =>
                    refine .ite (ihTm u Φ Γ _) ?_
                    refine (ihTm true (φ.dshift :: Φ.dshift) Γ.dshift t1).bind fun u' => ?_
                    cases u' <;> first | exact .refl _ | exact ihTm u Φ Γ _
                | _ => exact .refl _
            | _ => exact .refl _
        | cGlue φ t1 e b =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.refl _)
        | glueTm φ U e B t1 a =>
            simp only [whnfTm]
            exact .ite (ihTm u Φ Γ t1) (.refl _)
        | unglue φ e B g =>
            simp only [whnfTm]
            refine .ite (ihTm u Φ Γ _) ?_
            refine (ihTm true Φ Γ g).bind fun g' => ?_
            cases g' with
            | glueTm _ _ _ _ _ a' => exact .ite (ihTm u Φ Γ a') (.refl _)
            | _ => exact .refl _
        | lift a =>
            simp only [whnfTm]
            refine (ihTm true Φ Γ a).bind fun a' => ?_
            cases a' with
            | cGlue _ _ _ _ => exact ihTm u Φ Γ _
            | _ => exact .refl _
        | var _ | tt | true | false | zero | succ _ | inl _ | inr _
        | lam _ _ | pair _ _ | plam _ | abort
        | cEmpty _ | cUnit _ | cBool _ | cNat _ | cU _ _
        | cSum _ _ | cPi _ _ | cSigma _ _ | cPathP _ _ _
        | nil | cons _ _ | cList _ | base | cS1 _
        | north | south | cSusp _ | inTrunc _ | cTrunc _ | idIn _ _ | cId _ _ _ => exact .refl _

theorem whnfTy_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (whnfTy f₁ S Φ Γ A) (whnfTy f₂ S Φ Γ A) :=
  (whnf_mono S f₁ hle).1 Φ Γ A

theorem whnfTm_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (u : Bool) (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (whnfTm f₁ u S Φ Γ t) (whnfTm f₂ u S Φ Γ t) :=
  (whnf_mono S f₁ hle).2 u Φ Γ t

theorem whnfTy_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}
    (h : whnfTy f₁ S Φ Γ A = .ok A') : whnfTy f₂ S Φ Γ A = .ok A' :=
  (whnfTy_mono hle S Φ Γ A).ok_eq h

theorem whnfTm_mono_ok {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {u : Bool} {S : Sig} {d n : Nat}
    {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n}
    (h : whnfTm f₁ u S Φ Γ t = .ok t') : whnfTm f₂ u S Φ Γ t = .ok t' :=
  (whnfTm_mono hle u S Φ Γ t).ok_eq h

end Feijoa.Kernel
