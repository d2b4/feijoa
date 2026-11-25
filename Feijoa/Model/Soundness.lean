import Feijoa.Model.Interp
import Feijoa.Rules.Stability

/-!
# Fragment `F1`–`F5c` Core Consistency, Disjointness, Adequacy & `S¹` Non-Triviality (`Feijoa.Model.Soundness`)

Corollaries of `interp_hasType`, `interp_tyEq`, `interp_tmEq`, and `sigWf_sound` for
assumption-free well-formed `F1`–`F5c` signatures (complemented by `HitSoundness.lean`
for `Susp`/`Trunc`/`Id` corollaries):

- `consistency`: `¬ HasType S [] .nil t .empty`
- `bool_disjoint`: `¬ TmEq S [] .nil .true .false .bool`
- `nat_injective`: `TmEq S [] .nil (ofNat m) (ofNat n) .nat → m = n`
- `adequacy_bool` & `adequacy_bool_eq`: every closed `Bool` term evaluates to a unique
  canonical Lean `Bool` (`(Psh.bool).obj 0`)
- `adequacy_nat` & `adequacy_nat_eq`: every closed `Nat` term evaluates to a unique
  canonical Lean `Nat` (`(Psh.nat).obj 0`)
- `adequacy_list`, `adequacy_list_eq` & `list_nil_cons_disjoint`
- `sum_inl_inr_disjoint`: `¬ TmEq S [] .nil (.inl a) (.inr b) (.sum A B)`
- `ObsTy`, `EvalObs`, `evalObs_det`, `evalObs_ofHost`, `adequacy_obs`, `adequacy_obs_eq`,
  `adequacy_unit`, `adequacy_pair`, `adequacy_sum`: full recursive adequacy for arbitrary
  nested first-order observable types (`Unit`, `Bool`, `Nat`, `Pair`, `Sum`, `List`)
- `path_bool_disjoint`: `¬ HasType S [] .nil p (.pathP .bool .true .false)`
- `universe_level_disjoint`: `¬ Lvl.Eqv l1 l2 → ¬ TyEq S [] .nil (.u l1) (.u l2)`
- `path_empty_bool_disjoint`: `¬ HasType S [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0))`
- `circle_loop_ne_refl` & `circle_loop_refl_path_empty` (`¬ UIP` for `PathP` on `S¹`)

All proofs stay strictly within `[propext, Quot.sound]` (zero `Classical.choice`, zero Mathlib).
-/

namespace Feijoa.Model

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 1. Canonical Ground Numerals & Evaluation Predicates -/

def ofBool {d n : Nat} : Bool → Tm d n
  | true => .true
  | false => .false

def ofNat {d n : Nat} : Nat → Tm d n
  | 0 => .zero
  | m + 1 => .succ (ofNat m)

/-- Closed `Bool` term `t` evaluates in `S` to a canonical boolean in `(Psh.bool).obj 0`. -/
def EvalBool (S : Sig) (t : Tm 0 0) (b : (Psh.bool).obj 0) : Prop :=
  Steps S t (ofBool b)

/-- Closed `Nat` term `t` evaluates in `S` to a canonical natural number in `(Psh.nat).obj 0`. -/
def EvalNat (S : Sig) (t : Tm 0 0) : (Psh.nat).obj 0 → Prop
  | 0 => Steps S t .zero
  | n + 1 => ∃ u : Tm 0 0, Steps S t (.succ u) ∧ EvalNat S u n

theorem evalBool_det {S : Sig} {t : Tm 0 0} {b1 b2 : Bool}
    (h1 : EvalBool S t b1) (h2 : EvalBool S t b2) : b1 = b2 := by
  cases b1 <;> cases b2
  · rfl
  · cases steps_det_nf h1 h2 not_step_false not_step_true
  · cases steps_det_nf h1 h2 not_step_true not_step_false
  · rfl

theorem evalNat_det {S : Sig} :
    ∀ {m n : Nat} {t : Tm 0 0}, EvalNat S t m → EvalNat S t n → m = n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, h0, ⟨_, hs, _⟩ => by
      cases steps_det_nf h0 hs not_step_zero not_step_succ
  | _ + 1, 0, _, ⟨_, hs, _⟩, h0 => by
      cases steps_det_nf hs h0 not_step_succ not_step_zero
  | m + 1, n + 1, _, ⟨u1, hs1, h1⟩, ⟨u2, hs2, h2⟩ => by
      have heq := steps_det_nf hs1 hs2 not_step_succ not_step_succ
      cases heq
      exact congrArg Nat.succ (evalNat_det h1 h2)

theorem evalNat_ofNat {S : Sig} : ∀ (n : Nat), EvalNat S (ofNat n) n
  | 0 => .refl
  | n + 1 => ⟨ofNat n, .refl, evalNat_ofNat n⟩

private theorem natPerN_evalNat {S : Sig} :
    ∀ {n : Nat} {t1 t2 : Tm 0 0}, (NatPerN S n (d := 0)).rel DSub.id t1 t2 →
      EvalNat S t1 n ∧ EvalNat S t2 n
  | 0, _, _, h => by
      have ⟨h1, h2⟩ := h DSub.id
      rw [Tm.dsubst_id] at h1 h2
      exact ⟨h1, h2⟩
  | _ + 1, _, _, h => by
      obtain ⟨v1, v2, hs1, hs2, hv⟩ := h DSub.id
      rw [Tm.dsubst_id] at hs1 hs2
      obtain ⟨h1, h2⟩ := natPerN_evalNat hv
      exact ⟨⟨v1, hs1, h1⟩, ⟨v2, hs2, h2⟩⟩

private theorem natPer_exists_evalNat {S : Sig} {t1 t2 : Tm 0 0}
    (h : (NatPer S (d := 0)).rel DSub.id t1 t2) :
    ∃ n : Nat, EvalNat S t1 n ∧ EvalNat S t2 n := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, natPerN_evalNat hn⟩

theorem closed_eval {S : Sig} {l : Nat} {t u : Tm 0 0} {A : Ty 0 0} {R : CubPer 0}
    (h : TmEqOk S [] .nil t u A) (hA : SemTyAt S l A A R) :
    R.rel DSub.id t u := by
  have hA' : SemTyAt S l ((A.dsubst DSub.id).tsubst TSub.id) ((A.dsubst DSub.id).tsubst TSub.id) R := by
    rw [Ty.dsubst_id, Ty.tsubst_id]; exact hA
  have hr := h (k := 0) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id)
    (faceSat_nil _) trivial hA'
  rw [Tm.dsubst_id, Tm.tsubst_id, Tm.dsubst_id, Tm.tsubst_id] at hr
  exact hr

/-! ## 2. Headline `F3` Soundness, Consistency, Disjointness & Adequacy Theorems -/

/-- **Logical consistency of full Fragment `F3`:** no closed term inhabits `Empty`
    in an assumption-free well-formed `F3` signature. -/
theorem consistency {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (t : Tm 0 0), ¬ HasType S [] .nil t .empty := by
  intro t ht
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  exact closed_eval htOk (semTyAt_empty (l := 0))

/-- **Boolean constructor disjointness (`F3`):** `true` and `false` are not judgmentally
    equal at `Bool` in any assumption-free well-formed `F3` signature. -/
theorem bool_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ¬ TmEq S (d := 0) [] .nil .true .false .bool := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hr := closed_eval hEqOk (semTyAt_bool (l := 0))
  rcases hr with htrue | hfalse
  · have ⟨_, hft⟩ := htrue DSub.id
    rw [Tm.dsubst_id] at hft
    cases steps_nf_eq hft not_step_false
  · have ⟨htf, _⟩ := hfalse DSub.id
    rw [Tm.dsubst_id] at htf
    cases steps_nf_eq htf not_step_true

/-- **Natural-number numeral injectivity (`F3`):** equal closed numerals at `Nat`
    represent the same Lean natural number. -/
theorem nat_injective {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {m n : Nat} (heq : TmEq S (d := 0) [] .nil (ofNat m) (ofNat n) .nat) : m = n := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hnat := closed_eval hEqOk (semTyAt_nat (l := 0))
  obtain ⟨k, hm, hn⟩ := natPer_exists_evalNat hnat
  have hmk := evalNat_det (evalNat_ofNat m) hm
  have hnk := evalNat_det (evalNat_ofNat n) hn
  exact hmk.trans hnk.symm

/-- **Ground `Bool` adequacy (`F3`):** every closed term of type `Bool` evaluates to
    a canonical Lean `Bool` value (unique by `evalBool_det`). -/
theorem adequacy_bool {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t : Tm 0 0} (ht : HasType S [] .nil t .bool) :
    ∃ b : Bool, EvalBool S t b := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  have hr := closed_eval htOk (semTyAt_bool (l := 0))
  rcases hr with htrue | hfalse
  · have ⟨ht1, _⟩ := htrue DSub.id
    rw [Tm.dsubst_id] at ht1
    exact ⟨true, ht1⟩
  · have ⟨ht0, _⟩ := hfalse DSub.id
    rw [Tm.dsubst_id] at ht0
    exact ⟨false, ht0⟩

/-- **Ground `Bool` equational adequacy (`F3`):** judgmentally equal closed `Bool`
    terms evaluate to the exact same Lean `Bool`. -/
theorem adequacy_bool_eq {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t u : Tm 0 0} (heq : TmEq S [] .nil t u .bool) :
    ∃ b : Bool, EvalBool S t b ∧ EvalBool S u b := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hr := closed_eval hEqOk (semTyAt_bool (l := 0))
  rcases hr with htrue | hfalse
  · have ⟨ht1, hu1⟩ := htrue DSub.id
    rw [Tm.dsubst_id] at ht1 hu1
    exact ⟨true, ht1, hu1⟩
  · have ⟨ht0, hu0⟩ := hfalse DSub.id
    rw [Tm.dsubst_id] at ht0 hu0
    exact ⟨false, ht0, hu0⟩

/-- **Ground `Nat` adequacy (`F3`):** every closed term of type `Nat` evaluates to
    a canonical Lean `Nat` numeral (unique by `evalNat_det`). -/
theorem adequacy_nat {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t : Tm 0 0} (ht : HasType S [] .nil t .nat) :
    ∃ n : Nat, EvalNat S t n := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  have hnat := closed_eval htOk (semTyAt_nat (l := 0))
  obtain ⟨n, hn, _⟩ := natPer_exists_evalNat hnat
  exact ⟨n, hn⟩

/-- **Ground `Nat` equational adequacy (`F3`):** judgmentally equal closed `Nat`
    terms evaluate to the exact same Lean `Nat`. -/
theorem adequacy_nat_eq {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t u : Tm 0 0} (heq : TmEq S [] .nil t u .nat) :
    ∃ n : Nat, EvalNat S t n ∧ EvalNat S u n := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hnat := closed_eval hEqOk (semTyAt_nat (l := 0))
  exact natPer_exists_evalNat hnat

/-- **Cubical path endpoint soundness (`F3`):** there is no closed path between `true`
    and `false` in `Bool` under an assumption-free `F3` signature. -/
theorem path_bool_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0), ¬ HasType S [] .nil p (.pathP .bool .true .false) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  have hPathTy : SemTyAt S 0 (d := 0) (.pathP .bool .true .false) (.pathP .bool .true .false)
      (PathPPer (BoolPer S) .true .false) :=
    semTyAt_pathP (semTyAt_bool (l := 0))
      (Or.inl fun _ => by simp only [Tm.dsubst]; exact ⟨.refl, .refl⟩)
      (Or.inr fun _ => by simp only [Tm.dsubst]; exact ⟨.refl, .refl⟩)
  have ⟨hLine, h0, h1⟩ := closed_eval hpOk hPathTy
  have h1Cube := hLine (DSub.closed (d := 1)) (.var 0)
  have hDsub0 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .zero) =
      Tm.papp p .zero := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.zero : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  have hDsub1 : (Tm.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)).dsubst (DSub.single .one) =
      Tm.papp p .one := by
    simp only [Tm.dsubst, Tm.dsubst_comp, Dim.subst, DSub.single]
    congr 1
    have hcomp : DSub.comp (DSub.single (.one : Dim 0)) (DSub.closed (d := 1)) = DSub.id :=
      funext fun x => Fin.elim0 x
    rw [hcomp, Tm.dsubst_id]
  rcases h1Cube with hAllTrue | hAllFalse
  · have ⟨hp1True, _⟩ := hAllTrue (DSub.single .one)
    rw [hDsub1] at hp1True
    rcases h1 with h1t | h1f
    · have ⟨_, hft⟩ := h1t DSub.id
      rw [Tm.dsubst_id, Tm.dsubst_id] at hft
      cases steps_nf_eq hft not_step_false
    · have ⟨hp1False, _⟩ := h1f DSub.id
      rw [Tm.dsubst_id] at hp1False
      cases steps_det_nf hp1True hp1False not_step_true not_step_false
  · have ⟨hp0False, _⟩ := hAllFalse (DSub.single .zero)
    rw [hDsub0] at hp0False
    rcases h0 with h0t | h0f
    · have ⟨hp0True, _⟩ := h0t DSub.id
      rw [Tm.dsubst_id] at hp0True
      cases steps_det_nf hp0True hp0False not_step_true not_step_false
    · have ⟨_, htf⟩ := h0f DSub.id
      rw [Tm.dsubst_id, Tm.dsubst_id] at htf
      cases steps_nf_eq htf not_step_true

/-- **Predicative universe level separation (`F3` + `F5b`):** semantically distinct Tarski
    universe levels `U l1` and `U l2` (`¬ Lvl.Eqv l1 l2`, including open polymorphic level
    expressions) are never judgmentally equal in an assumption-free well-formed signature. -/
theorem universe_level_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {l1 l2 : Lvl} (hne : ¬ Lvl.Eqv l1 l2) :
    ¬ TyEq S (d := 0) [] .nil (.u l1) (.u l2) := by
  intro heq
  obtain ⟨ρ, hρ⟩ := Lvl.exists_ne_of_not_eqv hne
  let f : Nat → Lvl := fun i => Lvl.ofNat (ρ i)
  have heq' : TyEq S (d := 0) [] .nil (.u (l1.lmap f)) (.u (l2.lmap f)) := by
    simpa only [Ctx.lmap, Ty.lmap] using heq.lmap f
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hTyEq⟩ := interp_tyEq (SigPrefix.refl S) hSigOk heq'
  obtain ⟨_, hR⟩ := hTyEq (k := 0) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id)
    (faceSat_nil _) trivial
  rw [Ty.dsubst_id, Ty.tsubst_id, Ty.dsubst_id, Ty.tsubst_id] at hR
  have hEv := (semTyAt_u_inj hR).1
  simp only [Lvl.eval0, Lvl.eval_lmap, f, Lvl.eval_ofNat] at hEv
  exact hρ hEv

/-- **Univalent universe path separation (`F3`):** no closed path in `U 0` connects
    the codes `cEmpty 0` and `cBool 0` under an assumption-free `F3` signature
    (transporting `true` backwards along `El (p @ i)` would inhabit `Empty`). -/
theorem path_empty_bool_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0), ¬ HasType S [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) := by
  intro p hp
  have hp1 : HasType S [] .nil (p.dsubst DSub.shift) (.pathP (.u 0) (.cEmpty 0) (.cBool 0)) :=
    hp.dsubst DSub.shift
  have hpi : HasType S [] .nil (.papp (p.dsubst DSub.shift) (.var 0)) (.u 0) :=
    .papp hp1 (.var 0)
  have hEl : TyWf S [] .nil (.el (.papp (p.dsubst DSub.shift) (.var 0))) :=
    .el hpi
  have hd0 : (Ty.el (.papp (p.dsubst DSub.shift) (.var 0))).dsubst1 .zero =
      .el (.papp p .zero) := by
    simp only [Ty.dsubst1, Ty.dsubst, Tm.dsubst, Tm.dsubst_comp, DSub.single_shift,
      Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero]
  have hd1 : (Ty.el (.papp (p.dsubst DSub.shift) (.var 0))).dsubst1 .one =
      .el (.papp p .one) := by
    simp only [Ty.dsubst1, Ty.dsubst, Tm.dsubst, Tm.dsubst_comp, DSub.single_shift,
      Tm.dsubst_id, Dim.subst, DSub.single, Fin.cases_zero]
  have h0eq : TyEq S [] .nil ((Ty.el (.papp (p.dsubst DSub.shift) (.var 0))).dsubst1 .zero) .empty := by
    rw [hd0]
    exact .trans (.el_cong (.papp_zero hp)) (.el_cEmpty 0 .nil)
  have h1eq : TyEq S [] .nil ((Ty.el (.papp (p.dsubst DSub.shift) (.var 0))).dsubst1 .one) .bool := by
    rw [hd1]
    exact .trans (.el_cong (.papp_one hp)) (.el_cBool 0 .nil)
  have hTrue : HasType S [] .nil .true
      ((Ty.el (.papp (p.dsubst DSub.shift) (.var 0))).dsubst1 .one) :=
    .conv (.true .nil) (.sym h1eq)
  have hTube : HasType S [Cof.cbot.dshift] .nil
      .abort
      (.el (.papp (p.dsubst DSub.shift) (.var 0))) :=
    .abort (.hyp (List.Mem.head _)) (hEl.faceCons Cof.cbot.dshift)
  have hCap : TmEq S [.cbot] .nil
      ((Tm.abort).dsubst1 .one)
      .true
      ((Ty.el (.papp (p.dsubst DSub.shift) (.var 0))).dsubst1 .one) :=
    .absurd (.hyp (List.Mem.head _))
      (by
        have h := hTube.dsubst (DSub.single .one)
        simpa only [FaceCtx.dsubst, List.map, Cof.dshift, Cof.cbot, Cof.dsubst, Dim.subst,
          Ctx.dsubst, Tm.dsubst1, Ty.dsubst1] using h)
      (hTrue.faceCons .cbot)
  have hCom : HasType S [] .nil
      (.com (.el (.papp (p.dsubst DSub.shift) (.var 0))) .one .zero .cbot
        .abort
        .true)
      ((Ty.el (.papp (p.dsubst DSub.shift) (.var 0))).dsubst1 .zero) :=
    .com hEl hTube hTrue hCap
  exact consistency hAF hSig _ (.conv hCom h0eq)


/-! ## 3. Polymorphic `List` Canonical Evaluation, Disjointness & Adequacy -/

def ofListNat {d n : Nat} : List Nat → Tm d n
  | [] => .nil
  | x :: xs => .cons (ofNat x) (ofListNat xs)

/-- Closed `List Nat` term `t` evaluates in `S` to a canonical Lean `List Nat`. -/
def EvalListNat (S : Sig) (t : Tm 0 0) : List Nat → Prop
  | [] => Steps S t .nil
  | x :: xs => ∃ h r : Tm 0 0, Steps S t (.cons h r) ∧ EvalNat S h x ∧ EvalListNat S r xs

theorem evalListNat_det {S : Sig} :
    ∀ {xs ys : List Nat} {t : Tm 0 0}, EvalListNat S t xs → EvalListNat S t ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h0, ⟨_, _, hs, _, _⟩ => by
      cases steps_det_nf h0 hs not_step_nil not_step_cons
  | _ :: _, [], _, ⟨_, _, hs, _, _⟩, h0 => by
      cases steps_det_nf hs h0 not_step_cons not_step_nil
  | _ :: _, _ :: _, _, ⟨h1, r1, hs1, hh1, hr1⟩, ⟨h2, r2, hs2, hh2, hr2⟩ => by
      cases steps_det_nf hs1 hs2 not_step_cons not_step_cons
      rw [evalNat_det hh1 hh2, evalListNat_det hr1 hr2]

theorem evalListNat_ofListNat {S : Sig} : ∀ (xs : List Nat), EvalListNat S (ofListNat xs) xs
  | [] => .refl
  | x :: xs => ⟨ofNat x, ofListNat xs, .refl, evalNat_ofNat x, evalListNat_ofListNat xs⟩

private theorem listPerN_nat_evalListNat {S : Sig} :
    ∀ {n : Nat} {t1 t2 : Tm 0 0},
      (ListPerN S n (NatPer S (d := 0))).rel DSub.id t1 t2 →
      ∃ xs : List Nat, EvalListNat S t1 xs ∧ EvalListNat S t2 xs
  | 0, _, _, h => by
      have ⟨h1, h2⟩ := h DSub.id
      rw [Tm.dsubst_id] at h1 h2
      exact ⟨[], h1, h2⟩
  | n + 1, _, _, ⟨h1, h2, r1, r2, hh, hr, hst⟩ => by
      obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst DSub.id
      rw [Tm.dsubst_id] at hs1 hs2
      rw [DSub.id_comp, Tm.dsubst_id] at hvh1 hvh2 hvr1 hvr2
      have hNv : PerValid S (NatPer S (d := 0)) := perValid_nat
      have hTv := perValid_listPerN n hNv
      have hvh12 := hNv.trans hvh1 (hNv.trans hh (hNv.sym hvh2))
      have hvr12 := hTv.trans hvr1 (hTv.trans hr (hTv.sym hvr2))
      obtain ⟨x, hx1, hx2⟩ := natPer_exists_evalNat hvh12
      obtain ⟨xs, hxs1, hxs2⟩ := listPerN_nat_evalListNat hvr12
      exact ⟨x :: xs, ⟨vh1, vr1, hs1, hx1, hxs1⟩, ⟨vh2, vr2, hs2, hx2, hxs2⟩⟩

private theorem listPer_nat_exists_evalListNat {S : Sig} {t1 t2 : Tm 0 0}
    (h : (ListPer S (NatPer S (d := 0))).rel DSub.id t1 t2) :
    ∃ xs : List Nat, EvalListNat S t1 xs ∧ EvalListNat S t2 xs := by
  obtain ⟨n, hn⟩ := h
  exact listPerN_nat_evalListNat hn

/-- **Ground `List Nat` adequacy:** every closed term of type `List Nat` evaluates to
    a canonical Lean `List Nat` (unique by `evalListNat_det`). -/
theorem adequacy_list {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t : Tm 0 0} (ht : HasType S [] .nil t (.list .nat)) :
    ∃ xs : List Nat, EvalListNat S t xs := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  have hlist := closed_eval htOk (semTyAt_list (semTyAt_nat (l := 0)))
  obtain ⟨xs, hxs, _⟩ := listPer_nat_exists_evalListNat hlist
  exact ⟨xs, hxs⟩

/-- **Ground `List Nat` equational adequacy:** judgmentally equal closed `List Nat`
    terms evaluate to the exact same Lean `List Nat`. -/
theorem adequacy_list_eq {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t u : Tm 0 0} (heq : TmEq S [] .nil t u (.list .nat)) :
    ∃ xs : List Nat, EvalListNat S t xs ∧ EvalListNat S u xs := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hlist := closed_eval hEqOk (semTyAt_list (semTyAt_nat (l := 0)))
  exact listPer_nat_exists_evalListNat hlist

/-- **List constructor disjointness:** `nil` and `cons h t` are never judgmentally equal
    at `List A` in any assumption-free well-formed signature. -/
theorem list_nil_cons_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {A : Ty 0 0} {h t : Tm 0 0} :
    ¬ TmEq S [] .nil .nil (.cons h t) (.list A) := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, ⟨l, hL⟩, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  obtain ⟨R, hR⟩ := hL (k := 0) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
  rw [Ty.dsubst_id, Ty.tsubst_id] at hR
  obtain ⟨RA, _, hEqR⟩ := semTyAt_list_inj hR
  subst hEqR
  have hr := closed_eval hEqOk hR
  obtain ⟨n, hn⟩ := hr
  cases n with
  | zero =>
    have ⟨_, h2⟩ := hn DSub.id
    rw [Tm.dsubst_id] at h2
    cases steps_nf_eq h2 not_step_cons
  | succ _ =>
    obtain ⟨_, _, _, _, _, _, hst⟩ := hn
    obtain ⟨_, _, _, _, hs1, _, _, _, _, _⟩ := hst DSub.id
    rw [Tm.dsubst_id] at hs1
    cases steps_nf_eq hs1 not_step_nil

/-! ## 3b. Arbitrary First-Order Observable-Type Adequacy (`ObsTy`) & Sum Disjointness -/

/-- First-order observable ground types matching all 6 `DataTy` shapes (`Unit`, `Bool`,
    `Nat`, non-dependent `Pair`, `Sum`, `List`) under arbitrary nesting. -/
inductive ObsTy : Type where
  | unit
  | bool
  | nat
  | pair (A B : ObsTy)
  | sum (A B : ObsTy)
  | list (A : ObsTy)
  deriving DecidableEq, Repr

/-- Constant dependent `FamPer` ignoring the index term. -/
def constFamPer {d : Nat} (R : CubPer d) : FamPer d where
  rel {_} ψ _ t1 t2 := R.rel ψ t1 t2

/-- Embed an observable type into Feijoa core `Ty d n` (closed under all dimension/term vars). -/
def ObsTy.toTy {d n : Nat} : ObsTy → Ty d n
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .pair A B => .sigma A.toTy B.toTy
  | .sum A B => .sum A.toTy B.toTy
  | .list A => .list A.toTy

/-- Canonical Lean host type for an observable type `τ`. -/
def ObsTy.Host : ObsTy → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => Nat
  | .pair A B => A.Host × B.Host
  | .sum A B => Sum A.Host B.Host
  | .list A => List A.Host

/-- Structurally recursive list embedding helper for `ObsTy.ofHost`. -/
def ofHostList {d n : Nat} {α : Type} (f : α → Tm d n) : List α → Tm d n
  | [] => .nil
  | x :: xs => .cons (f x) (ofHostList f xs)

/-- Canonical numeral/constructor embedding for host values of `τ`. -/
def ObsTy.ofHost {d n : Nat} : (τ : ObsTy) → τ.Host → Tm d n
  | .unit, _ => .tt
  | .bool, b => ofBool b
  | .nat, k => ofNat k
  | .pair A B, (a, b) => .pair (A.ofHost a) (B.ofHost b)
  | .sum A _, .inl a => .inl (A.ofHost a)
  | .sum _ B, .inr b => .inr (B.ofHost b)
  | .list A, xs => ofHostList (A.ofHost) xs

/-- Canonical cubical PER for an observable type `τ` at cube dimension `d`. -/
def ObsTy.toPer (S : Sig) {d : Nat} : ObsTy → CubPer d
  | .unit => UnitPer S
  | .bool => BoolPer S
  | .nat => NatPer S
  | .pair A B => SigmaPer (A.toPer S) (constFamPer (B.toPer S))
  | .sum A B => SumPer S (A.toPer S) (B.toPer S)
  | .list A => ListPer S (A.toPer S)

/-- Structurally recursive list evaluation helper for `EvalObs`. -/
def EvalObsList (S : Sig) {α : Type} (E : Tm 0 0 → α → Prop) : Tm 0 0 → List α → Prop
  | t, [] => Steps S t .nil
  | t, x :: xs => ∃ h r : Tm 0 0, Steps S t (.cons h r) ∧ E h x ∧ EvalObsList S E r xs

/-- Canonical operational evaluation of a closed term `t : τ.toTy` to a Lean host value
    `v : τ.Host` (`Pair` is observed negatively via `.fst`/`.snd`, matching `Σ`-η). -/
def EvalObs (S : Sig) : (τ : ObsTy) → Tm 0 0 → τ.Host → Prop
  | .unit, t, () => Steps S t .tt
  | .bool, t, b => EvalBool S t b
  | .nat, t, n => EvalNat S t n
  | .pair A B, t, (a, b) => EvalObs S A (.fst t) a ∧ EvalObs S B (.snd t) b
  | .sum A _, t, .inl a => ∃ u : Tm 0 0, Steps S t (.inl u) ∧ EvalObs S A u a
  | .sum _ B, t, .inr b => ∃ u : Tm 0 0, Steps S t (.inr u) ∧ EvalObs S B u b
  | .list A, t, xs => EvalObsList S (EvalObs S A) t xs

private theorem evalObsList_det {S : Sig} {α : Type} {E : Tm 0 0 → α → Prop}
    (hdet : ∀ (t : Tm 0 0) (a1 a2 : α), E t a1 → E t a2 → a1 = a2) :
    ∀ {xs ys : List α} {t : Tm 0 0},
      EvalObsList S E t xs → EvalObsList S E t ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h0, ⟨_, _, hs, _, _⟩ => by
      cases steps_det_nf h0 hs not_step_nil not_step_cons
  | _ :: _, [], _, ⟨_, _, hs, _, _⟩, h0 => by
      cases steps_det_nf hs h0 not_step_cons not_step_nil
  | _ :: _, _ :: _, _, ⟨h1, r1, hs1, hh1, hr1⟩, ⟨h2, r2, hs2, hh2, hr2⟩ => by
      cases steps_det_nf hs1 hs2 not_step_cons not_step_cons
      have ha := hdet h1 _ _ hh1 hh2
      have hxs := evalObsList_det (E := E) hdet hr1 hr2
      rw [ha, hxs]

/-- Determinism of `EvalObs`: every closed observable term evaluates to at most one host value. -/
theorem evalObs_det {S : Sig} :
    ∀ {τ : ObsTy} {t : Tm 0 0} {v1 v2 : τ.Host},
      EvalObs S τ t v1 → EvalObs S τ t v2 → v1 = v2
  | .unit, _, (), (), _, _ => rfl
  | .bool, _, _, _, h1, h2 => evalBool_det h1 h2
  | .nat, _, _, _, h1, h2 => evalNat_det h1 h2
  | .pair _ _, _, (_, _), (_, _), ⟨h1a, h1b⟩, ⟨h2a, h2b⟩ => by
      rw [evalObs_det h1a h2a, evalObs_det h1b h2b]
  | .sum _ _, _, .inl _, .inl _, ⟨_, hs1, h1⟩, ⟨_, hs2, h2⟩ => by
      cases steps_det_nf hs1 hs2 not_step_inl not_step_inl
      exact congrArg Sum.inl (evalObs_det h1 h2)
  | .sum _ _, _, .inl _, .inr _, ⟨_, hs1, _⟩, ⟨_, hs2, _⟩ => by
      cases steps_det_nf hs1 hs2 not_step_inl not_step_inr
  | .sum _ _, _, .inr _, .inl _, ⟨_, hs1, _⟩, ⟨_, hs2, _⟩ => by
      cases steps_det_nf hs1 hs2 not_step_inr not_step_inl
  | .sum _ _, _, .inr _, .inr _, ⟨_, hs1, h1⟩, ⟨_, hs2, h2⟩ => by
      cases steps_det_nf hs1 hs2 not_step_inr not_step_inr
      exact congrArg Sum.inr (evalObs_det h1 h2)
  | .list A, _, _, _, h1, h2 =>
      evalObsList_det (E := EvalObs S A) (fun _ _ _ ha hb => evalObs_det ha hb) h1 h2

private theorem evalNat_of_steps {S : Sig} :
    ∀ {n : Nat} {t t' : Tm 0 0}, Steps S t t' → EvalNat S t' n → EvalNat S t n
  | 0, _, _, h, h0 => h.trans h0
  | _ + 1, _, _, h, ⟨u, hs, hu⟩ => ⟨u, h.trans hs, hu⟩

private theorem evalObsList_of_steps {S : Sig} {α : Type} {E : Tm 0 0 → α → Prop} :
    ∀ {xs : List α} {t t' : Tm 0 0},
      Steps S t t' → EvalObsList S E t' xs → EvalObsList S E t xs
  | [], _, _, h, h0 => h.trans h0
  | _ :: _, _, _, h, ⟨hd, tl, hs, hhd, htl⟩ => ⟨hd, tl, h.trans hs, hhd, htl⟩

theorem evalObs_of_steps {S : Sig} :
    ∀ {τ : ObsTy} {t t' : Tm 0 0} {v : τ.Host},
      Steps S t t' → EvalObs S τ t' v → EvalObs S τ t v
  | .unit, _, _, (), h, h' => h.trans h'
  | .bool, _, _, _, h, h' => h.trans h'
  | .nat, _, _, _, h, h' => evalNat_of_steps h h'
  | .pair _ _, _, _, (_, _), h, ⟨ha, hb⟩ =>
      ⟨evalObs_of_steps (steps_fst h) ha, evalObs_of_steps (steps_snd h) hb⟩
  | .sum _ _, _, _, .inl _, h, ⟨u, hs, hu⟩ => ⟨u, h.trans hs, hu⟩
  | .sum _ _, _, _, .inr _, h, ⟨u, hs, hu⟩ => ⟨u, h.trans hs, hu⟩
  | .list _, _, _, _, h, h' => evalObsList_of_steps h h'

private theorem evalObsList_ofHost {S : Sig} (A : ObsTy)
    (ihA : ∀ a : A.Host, EvalObs S A (A.ofHost a) a) :
    ∀ xs : List A.Host, EvalObsList S (EvalObs S A) (ofHostList A.ofHost xs) xs
  | [] => .refl
  | x :: xs => ⟨A.ofHost x, ofHostList A.ofHost xs, .refl, ihA x, evalObsList_ofHost A ihA xs⟩

/-- Every canonical host embedding `τ.ofHost v` evaluates back to `v`. -/
theorem evalObs_ofHost {S : Sig} :
    ∀ (τ : ObsTy) (v : τ.Host), EvalObs S τ (τ.ofHost v) v
  | .unit, () => .refl
  | .bool, _ => .refl
  | .nat, n => evalNat_ofNat n
  | .pair A B, (a, b) =>
      ⟨evalObs_of_steps (Steps.single (.fst_pair _ _)) (evalObs_ofHost A a),
       evalObs_of_steps (Steps.single (.snd_pair _ _)) (evalObs_ofHost B b)⟩
  | .sum A _, .inl a => ⟨A.ofHost a, .refl, evalObs_ofHost A a⟩
  | .sum _ B, .inr b => ⟨B.ofHost b, .refl, evalObs_ofHost B b⟩
  | .list A, xs => evalObsList_ofHost A (evalObs_ofHost A) xs

private theorem ObsTy.toTy_dsubst {k d n : Nat} (σ : DSub k d) :
    ∀ (τ : ObsTy), (τ.toTy (d := d) (n := n)).dsubst σ = τ.toTy
  | .unit => rfl
  | .bool => rfl
  | .nat => rfl
  | .pair A B => by
      simp only [ObsTy.toTy, Ty.dsubst, ObsTy.toTy_dsubst σ A, ObsTy.toTy_dsubst σ B]
  | .sum A B => by
      simp only [ObsTy.toTy, Ty.dsubst, ObsTy.toTy_dsubst σ A, ObsTy.toTy_dsubst σ B]
  | .list A => by
      simp only [ObsTy.toTy, Ty.dsubst, ObsTy.toTy_dsubst σ A]

private theorem ObsTy.toTy_tsubst {d m n : Nat} (γ : TSub d m n) :
    ∀ (τ : ObsTy), (τ.toTy (d := d) (n := n)).tsubst γ = τ.toTy
  | .unit => rfl
  | .bool => rfl
  | .nat => rfl
  | .pair A B => by
      simp only [ObsTy.toTy, Ty.tsubst, ObsTy.toTy_tsubst γ A, ObsTy.toTy_tsubst (TSub.lift γ) B]
  | .sum A B => by
      simp only [ObsTy.toTy, Ty.tsubst, ObsTy.toTy_tsubst γ A, ObsTy.toTy_tsubst γ B]
  | .list A => by
      simp only [ObsTy.toTy, Ty.tsubst, ObsTy.toTy_tsubst γ A]

private theorem constFamPer_res {k d : Nat} (R : CubPer d) (ψ : DSub k d) :
    (constFamPer R).res ψ = constFamPer (R.res ψ) := by
  ext m τ a t1 t2; rfl

private theorem ObsTy.toPer_res (S : Sig) {k d : Nat} (ψ : DSub k d) :
    ∀ (τ : ObsTy), (τ.toPer S (d := d)).res ψ = τ.toPer S (d := k)
  | .unit => by ext m τ t1 t2; rfl
  | .bool => by ext m τ t1 t2; rfl
  | .nat => by
      ext m τ t1 t2
      simp only [ObsTy.toPer, CubPer.res_rel, NatPer]
      constructor <;> (rintro ⟨n, hn⟩; exact ⟨n, by cases n <;> exact hn⟩)
  | .pair A B => by
      simp only [ObsTy.toPer, sigmaPer_res, constFamPer_res,
        ObsTy.toPer_res S ψ A, ObsTy.toPer_res S ψ B]
  | .sum A B => by
      simp only [ObsTy.toPer, sumPer_res,
        ObsTy.toPer_res S ψ A, ObsTy.toPer_res S ψ B]
  | .list A => by
      simp only [ObsTy.toPer, listPer_res, ObsTy.toPer_res S ψ A]

private theorem obsTy_semTyAt {S : Sig} {l : Nat} :
    ∀ {d : Nat} (τ : ObsTy), SemTyAt S l (d := d) τ.toTy τ.toTy (τ.toPer S)
  | _, .unit => semTyAt_unit
  | _, .bool => semTyAt_bool
  | _, .nat => semTyAt_nat
  | d, .pair A B =>
      semTyAt_sigma (obsTy_semTyAt A) fun {k} ψ {a1 a2} _ => by
        have hTy : ((B.toTy (d := d) (n := 1)).dsubst ψ).tsubst1 a1 = B.toTy := by
          rw [ObsTy.toTy_dsubst, Ty.tsubst1, ObsTy.toTy_tsubst]
        have hTy2 : ((B.toTy (d := d) (n := 1)).dsubst ψ).tsubst1 a2 = B.toTy := by
          rw [ObsTy.toTy_dsubst, Ty.tsubst1, ObsTy.toTy_tsubst]
        have hPer : (constFamPer (B.toPer S (d := d))).at ψ a1 = B.toPer S (d := k) := by
          ext m ρ u1 u2
          have hres := congrArg (fun R => R.rel ρ u1 u2) (ObsTy.toPer_res S ψ B)
          simp only [FamPer.at_rel, constFamPer, CubPer.res_rel] at hres ⊢
          rw [hres]
        rw [hTy, hTy2, hPer]
        exact obsTy_semTyAt B
  | _, .sum A B => semTyAt_sum (obsTy_semTyAt A) (obsTy_semTyAt B)
  | _, .list A => semTyAt_list (obsTy_semTyAt A)

private theorem listPerN_obs_evalObsList {S : Sig} {A : ObsTy}
    (hAv : PerValid S (A.toPer S (d := 0)))
    (ihA : ∀ {t1 t2 : Tm 0 0}, (A.toPer S (d := 0)).rel DSub.id t1 t2 →
      ∃ a : A.Host, EvalObs S A t1 a ∧ EvalObs S A t2 a) :
    ∀ {n : Nat} {t1 t2 : Tm 0 0},
      (ListPerN S n (A.toPer S (d := 0))).rel DSub.id t1 t2 →
      ∃ xs : List A.Host,
        EvalObsList S (EvalObs S A) t1 xs ∧ EvalObsList S (EvalObs S A) t2 xs
  | 0, _, _, h => by
      have ⟨h1, h2⟩ := h DSub.id
      rw [Tm.dsubst_id] at h1 h2
      exact ⟨[], h1, h2⟩
  | n + 1, _, _, ⟨h1, h2, r1, r2, hh, hr, hst⟩ => by
      obtain ⟨vh1, vh2, vr1, vr2, hs1, hs2, hvh1, hvh2, hvr1, hvr2⟩ := hst DSub.id
      rw [Tm.dsubst_id] at hs1 hs2
      rw [DSub.id_comp, Tm.dsubst_id] at hvh1 hvh2 hvr1 hvr2
      have hTv := perValid_listPerN n hAv
      have hvh12 := hAv.trans hvh1 (hAv.trans hh (hAv.sym hvh2))
      have hvr12 := hTv.trans hvr1 (hTv.trans hr (hTv.sym hvr2))
      obtain ⟨x, hx1, hx2⟩ := ihA hvh12
      obtain ⟨xs, hxs1, hxs2⟩ := listPerN_obs_evalObsList hAv ihA hvr12
      exact ⟨x :: xs, ⟨vh1, vr1, hs1, hx1, hxs1⟩, ⟨vh2, vr2, hs2, hx2, hxs2⟩⟩

private theorem obsPer_exists_evalObs {S : Sig} :
    ∀ (τ : ObsTy) {t1 t2 : Tm 0 0},
      (τ.toPer S (d := 0)).rel DSub.id t1 t2 →
      ∃ v : τ.Host, EvalObs S τ t1 v ∧ EvalObs S τ t2 v
  | .unit, _, _, h => by
      have ⟨h1, h2⟩ := h DSub.id
      rw [Tm.dsubst_id] at h1 h2
      exact ⟨(), h1, h2⟩
  | .bool, _, _, h => by
      rcases h with ht | hf
      · have ⟨h1, h2⟩ := ht DSub.id
        rw [Tm.dsubst_id] at h1 h2
        exact ⟨true, h1, h2⟩
      · have ⟨h1, h2⟩ := hf DSub.id
        rw [Tm.dsubst_id] at h1 h2
        exact ⟨false, h1, h2⟩
  | .nat, _, _, h => natPer_exists_evalNat h
  | .pair A B, _, _, ⟨hfst, hsnd⟩ => by
      obtain ⟨a, ha1, ha2⟩ := obsPer_exists_evalObs A hfst
      obtain ⟨b, hb1, hb2⟩ := obsPer_exists_evalObs B hsnd
      exact ⟨(a, b), ⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
  | .sum A B, _, _, h => by
      have hAv : PerValid S (A.toPer S (d := 0)) := semTyAt_valid (obsTy_semTyAt (l := 0) A)
      have hBv : PerValid S (B.toPer S (d := 0)) := semTyAt_valid (obsTy_semTyAt (l := 0) B)
      rcases h with ⟨a1, a2, ha, hst⟩ | ⟨b1, b2, hb, hst⟩
      · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hst DSub.id
        rw [Tm.dsubst_id] at hs1 hs2
        rw [DSub.id_comp, Tm.dsubst_id] at hv1 hv2
        have hv12 := hAv.trans hv1 (hAv.trans ha (hAv.sym hv2))
        obtain ⟨a, ha1, ha2⟩ := obsPer_exists_evalObs A hv12
        exact ⟨.inl a, ⟨v1, hs1, ha1⟩, ⟨v2, hs2, ha2⟩⟩
      · obtain ⟨v1, v2, hs1, hs2, hv1, hv2⟩ := hst DSub.id
        rw [Tm.dsubst_id] at hs1 hs2
        rw [DSub.id_comp, Tm.dsubst_id] at hv1 hv2
        have hv12 := hBv.trans hv1 (hBv.trans hb (hBv.sym hv2))
        obtain ⟨b, hb1, hb2⟩ := obsPer_exists_evalObs B hv12
        exact ⟨.inr b, ⟨v1, hs1, hb1⟩, ⟨v2, hs2, hb2⟩⟩
  | .list A, _, _, ⟨n, hn⟩ => by
      have hAv : PerValid S (A.toPer S (d := 0)) := semTyAt_valid (obsTy_semTyAt (l := 0) A)
      exact listPerN_obs_evalObsList hAv (obsPer_exists_evalObs A) hn

/-- **Sum constructor disjointness:** `inl a` and `inr b` are never judgmentally equal
    at `Sum A B` in any assumption-free well-formed signature. -/
theorem sum_inl_inr_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {A B : Ty 0 0} {a b : Tm 0 0} :
    ¬ TmEq S [] .nil (.inl a) (.inr b) (.sum A B) := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, ⟨l, hL⟩, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  obtain ⟨R, hR⟩ := hL (k := 0) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id) (faceSat_nil _) trivial
  rw [Ty.dsubst_id, Ty.tsubst_id] at hR
  obtain ⟨RA, RB, _, _, hEqR⟩ := semTyAt_sum_inj hR
  subst hEqR
  have hr := closed_eval hEqOk hR
  rcases hr with ⟨_, _, _, hst⟩ | ⟨_, _, _, hst⟩
  · obtain ⟨_, _, _, hs2, _, _⟩ := hst DSub.id
    rw [Tm.dsubst_id] at hs2
    cases steps_nf_eq hs2 not_step_inr
  · obtain ⟨_, _, hs1, _, _, _⟩ := hst DSub.id
    rw [Tm.dsubst_id] at hs1
    cases steps_nf_eq hs1 not_step_inl

/-- **Full arbitrary observable-type adequacy (`ObsTy`):** every closed term of any
    arbitrarily nested first-order data type (`Unit`, `Bool`, `Nat`, `Pair`, `Sum`, `List`)
    evaluates to a canonical Lean host value (unique by `evalObs_det`). -/
theorem adequacy_obs {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    (τ : ObsTy) {t : Tm 0 0} (ht : HasType S [] .nil t τ.toTy) :
    ∃ v : τ.Host, EvalObs S τ t v := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  have hrel := closed_eval htOk (obsTy_semTyAt (l := 0) τ)
  obtain ⟨v, hv, _⟩ := obsPer_exists_evalObs τ hrel
  exact ⟨v, hv⟩

/-- **Full arbitrary observable-type equational adequacy (`ObsTy`):** judgmentally equal
    closed terms of any observable type `τ` evaluate to the exact same Lean host value. -/
theorem adequacy_obs_eq {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    (τ : ObsTy) {t u : Tm 0 0} (heq : TmEq S [] .nil t u τ.toTy) :
    ∃ v : τ.Host, EvalObs S τ t v ∧ EvalObs S τ u v := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hrel := closed_eval hEqOk (obsTy_semTyAt (l := 0) τ)
  exact obsPer_exists_evalObs τ hrel

/-- Ground `Unit` adequacy corollary. -/
theorem adequacy_unit {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t : Tm 0 0} (ht : HasType S [] .nil t .unit) : Steps S t .tt := by
  obtain ⟨u, h⟩ := adequacy_obs hAF hSig .unit ht
  exact h

/-- Ground `Pair` (`A × B`) adequacy corollary for observable `A, B`. -/
theorem adequacy_pair {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    (A B : ObsTy) {t : Tm 0 0} (ht : HasType S [] .nil t (ObsTy.pair A B).toTy) :
    ∃ (a : A.Host) (b : B.Host), EvalObs S A (.fst t) a ∧ EvalObs S B (.snd t) b := by
  obtain ⟨⟨a, b⟩, ha, hb⟩ := adequacy_obs hAF hSig (.pair A B) ht
  exact ⟨a, b, ha, hb⟩

/-- Ground `Sum` (`A + B`) adequacy corollary for observable `A, B`. -/
theorem adequacy_sum {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    (A B : ObsTy) {t : Tm 0 0} (ht : HasType S [] .nil t (ObsTy.sum A B).toTy) :
    (∃ (a : A.Host) (u : Tm 0 0), Steps S t (.inl u) ∧ EvalObs S A u a) ∨
    (∃ (b : B.Host) (u : Tm 0 0), Steps S t (.inr u) ∧ EvalObs S B u b) := by
  obtain ⟨v, hv⟩ := adequacy_obs hAF hSig (.sum A B) ht
  cases v with
  | inl a => obtain ⟨u, hs, hu⟩ := hv; exact Or.inl ⟨a, u, hs, hu⟩
  | inr b => obtain ⟨u, hs, hu⟩ := hv; exact Or.inr ⟨b, u, hs, hu⟩

/-! ## 4. Circle HIT (`S¹`) Non-Triviality (`loop ≠ refl`) -/

theorem finBool_choice :
    ∀ {k : Nat} {β : Type} {P : (Fin k → Bool) → β → Prop},
      (∀ v : Fin k → Bool, ∃ y : β, P v y) →
      ∃ f : (Fin k → Bool) → β, ∀ v : Fin k → Bool, P v (f v)
  | 0, _, _, h => by
      obtain ⟨y, hy⟩ := h Fin.elim0
      refine ⟨fun _ => y, fun v => ?_⟩
      have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
      subst hv; exact hy
  | k + 1, _, P, h => by
      obtain ⟨f0, hf0⟩ := finBool_choice (k := k) (P := fun v y => P (Fin.cases false v) y)
        (fun v => h (Fin.cases false v))
      obtain ⟨f1, hf1⟩ := finBool_choice (k := k) (P := fun v y => P (Fin.cases true v) y)
        (fun v => h (Fin.cases true v))
      refine ⟨fun v => if v 0 then f1 (fun i => v i.succ) else f0 (fun i => v i.succ), fun v => ?_⟩
      cases hv0 : v 0 with
      | false =>
        have hv : v = Fin.cases false (fun i => v i.succ) := by
          funext i; refine Fin.cases hv0 (fun _ => rfl) i
        simpa only [hv0, Bool.false_eq_true, ↓reduceIte] using hv ▸ hf0 (fun i => v i.succ)
      | true =>
        have hv : v = Fin.cases true (fun i => v i.succ) := by
          funext i; refine Fin.cases hv0 (fun _ => rfl) i
        simpa only [hv0, ↓reduceIte] using hv ▸ hf1 (fun i => v i.succ)

def pt {k : Nat} (v : Fin k → Bool) : DSub 0 k :=
  fun i => if v i then .one else .zero

def evalDim {k : Nat} (v : Fin k → Bool) : Dim k → Bool
  | .zero => false
  | .one => true
  | .var i => v i

def evalDSub {m k : Nat} (τ : DSub m k) (w : Fin m → Bool) : Fin k → Bool :=
  fun i => evalDim w (τ i)

theorem evalDim_subst {m k : Nat} (τ : DSub m k) (w : Fin m → Bool) :
    ∀ (r : Dim k), evalDim (evalDSub τ w) r = evalDim w (r.subst τ)
  | .zero => rfl
  | .one => rfl
  | .var _ => rfl

theorem evalDSub_id {k : Nat} (w : Fin k → Bool) : evalDSub DSub.id w = w := by
  funext i; rfl

theorem evalDSub_comp {p m k : Nat} (σ : DSub p m) (τ : DSub m k) (w : Fin p → Bool) :
    evalDSub (DSub.comp σ τ) w = evalDSub τ (evalDSub σ w) := by
  funext i
  simp only [evalDSub, DSub.comp, evalDim_subst]

theorem pt_evalDSub {m k : Nat} (τ : DSub m k) (w : Fin m → Bool) :
    pt (evalDSub τ w) = DSub.comp (pt w) τ := by
  funext i
  simp only [pt, evalDSub, DSub.comp]
  have haux : ∀ r : Dim m,
      (if evalDim w r = true then Dim.one else Dim.zero) = Dim.subst (pt w) r := by
    intro r; cases r <;> rfl
  exact haux (τ i)

theorem cofSatBool_pt_evalDSub {m k : Nat} (τ : DSub m k) (w : Fin m → Bool) (φ : Cof k) :
    cofSatBool (pt (evalDSub τ w)) φ = cofSatBool (pt w) (φ.dsubst τ) := by
  cases h1 : cofSatBool (pt (evalDSub τ w)) φ <;> cases h2 : cofSatBool (pt w) (φ.dsubst τ)
  · rfl
  · have hsat : CofSat (pt (evalDSub τ w)) φ := by
      rw [pt_evalDSub]
      exact (cofSat_dsubst (pt w) τ φ).mp ((cofSatBool_iff (pt w) (φ.dsubst τ)).mp h2)
    have ht := (cofSatBool_iff (pt (evalDSub τ w)) φ).mpr hsat
    rw [h1] at ht; cases ht
  · have hsat : CofSat (pt w) (φ.dsubst τ) := by
      rw [cofSat_dsubst, ← pt_evalDSub]
      exact (cofSatBool_iff (pt (evalDSub τ w)) φ).mp h1
    have ht := (cofSatBool_iff (pt w) (φ.dsubst τ)).mpr hsat
    rw [h2] at ht; cases ht
  · rfl

theorem evalDSub_single {m : Nat} (r : Dim m) (w : Fin m → Bool) :
    evalDSub (DSub.single r) w = Fin.cases (evalDim w r) w := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem evalDSub_lift_pt {m : Nat} (w : Fin m → Bool) (b : Fin 1 → Bool) :
    evalDSub (DSub.lift (pt w)) b = Fin.cases (b 0) w := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [evalDSub, DSub.lift, Fin.cases_succ, pt]
  cases w j <;> rfl

def CoEq {k : Nat} (α β : (Fin k → Bool) → Int) : Prop :=
  ∃ c : Int, ∀ v : Fin k → Bool, α v = β v + c

theorem CoEq.refl {k : Nat} (α : (Fin k → Bool) → Int) : CoEq α α :=
  ⟨0, fun v => by omega⟩

theorem CoEq.symm {k : Nat} {α β : (Fin k → Bool) → Int} (h : CoEq α β) : CoEq β α := by
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, fun v => by have := hc v; omega⟩

theorem CoEq.trans {k : Nat} {α β γ : (Fin k → Bool) → Int}
    (h1 : CoEq α β) (h2 : CoEq β γ) : CoEq α γ := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  exact ⟨c1 + c2, fun v => by have := hc1 v; have := hc2 v; omega⟩

theorem CoEq.comp {m k : Nat} (τ : DSub m k) {α β : (Fin k → Bool) → Int} (h : CoEq α β) :
    CoEq (fun w => α (evalDSub τ w)) (fun w => β (evalDSub τ w)) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun w => hc (evalDSub τ w)⟩

/-- Constructive 0-cochain invariant on `S¹` terms: assigns to every `k`-cube term `t`
    a vertex integer function `α : (Fin k → Bool) → Int` unique up to a global constant shift.
    `base` has constant cochain `0`, `loop i` has step cochain `v i ↦ 1/0`, and stuck `com S1`
    adds the tube's endpoint difference `α_tube(v, r') - α_tube(v, r)` on satisfied faces. -/
inductive S1Eval (S : Sig) : {k : Nat} → ((Fin k → Bool) → Int) → Tm k 0 → Prop where
  | base {k : Nat} {t : Tm k 0} :
      Steps S t .base → S1Eval S (fun _ => 0) t
  | loop {k : Nat} (i : Fin k) {t : Tm k 0} :
      Steps S t (.loop (.var i)) → S1Eval S (fun v => if v i then 1 else 0) t
  | com {k : Nat} {r r' : Dim k} {φ : Cof k} {tb : Tm (k + 1) 0} {a t : Tm k 0}
      {α_a : (Fin k → Bool) → Int} {α_tube : (Fin k → Bool) → (Fin 1 → Bool) → Int} :
      Steps S t (.com .s1 r r' φ tb a) →
      r ≠ r' →
      cofEvalId φ = false →
      S1Eval S α_a a →
      (∀ v : Fin k → Bool, CofSat (pt v) φ →
        S1Eval S (α_tube v) (tb.dsubst (DSub.lift (pt v)))) →
      S1Eval S (fun v => α_a v + if cofSatBool (pt v) φ then
        α_tube v (fun _ => evalDim v r') - α_tube v (fun _ => evalDim v r) else 0) t
  | coEq {k : Nat} {α β : (Fin k → Bool) → Int} {t : Tm k 0} :
      CoEq α β → S1Eval S α t → S1Eval S β t

theorem S1Eval_expand {S : Sig} {k : Nat} {α : (Fin k → Bool) → Int} {t u : Tm k 0}
    (hs : Steps S t u) (h : S1Eval S α u) : S1Eval S α t := by
  induction h with
  | base h0 => exact .base (hs.trans h0)
  | loop i h0 => exact .loop i (hs.trans h0)
  | com h0 hne hφ ha ht => exact .com (hs.trans h0) hne hφ ha ht
  | coEq hEq _ ih => exact .coEq hEq (ih hs)

theorem S1Eval_unique {S : Sig} {k : Nat} {α1 α2 : (Fin k → Bool) → Int} {t : Tm k 0}
    (h1 : S1Eval S α1 t) (h2 : S1Eval S α2 t) : CoEq α1 α2 := by
  induction h1 with
  | coEq hEq _ ih =>
    exact hEq.symm.trans (ih h2)
  | base hs1 =>
    induction h2 with
    | base _ => exact CoEq.refl _
    | loop _ hs2 => cases steps_det_nf hs1 hs2 not_step_base not_step_loop_var
    | com hs2 hne2 hφ2 _ _ => cases steps_det_nf hs1 hs2 not_step_base (not_step_com_s1 hne2 hφ2)
    | coEq hEq _ ih2 => exact (ih2 hs1).trans hEq
  | loop i hs1 =>
    induction h2 with
    | base hs2 => cases steps_det_nf hs1 hs2 not_step_loop_var not_step_base
    | loop j hs2 =>
      have heq := steps_det_nf hs1 hs2 not_step_loop_var not_step_loop_var
      cases heq; exact CoEq.refl _
    | com hs2 hne2 hφ2 _ _ =>
      cases steps_det_nf hs1 hs2 not_step_loop_var (not_step_com_s1 hne2 hφ2)
    | coEq hEq _ ih2 => exact (ih2 i hs1).trans hEq
  | com hs1 hne1 hφ1 ha1 ht1 iha iht =>
    induction h2 with
    | base hs2 => cases steps_det_nf hs1 hs2 (not_step_com_s1 hne1 hφ1) not_step_base
    | loop _ hs2 => cases steps_det_nf hs1 hs2 (not_step_com_s1 hne1 hφ1) not_step_loop_var
    | coEq hEq _ ih2 => exact (ih2 hs1 hne1 hφ1 ha1 ht1 iha iht).trans hEq
    | @com _ r2 r2' φ2 _ _ _ _ _ hs2 hne2 hφ2 ha2 ht2 _ _ =>
      have heq := steps_det_nf hs1 hs2 (not_step_com_s1 hne1 hφ1) (not_step_com_s1 hne2 hφ2)
      cases heq
      obtain ⟨ca, hca⟩ := iha ha2
      refine ⟨ca, fun v => ?_⟩
      cases hfv : cofSatBool (pt v) φ2 with
      | true =>
        have hsat := (cofSatBool_iff (pt v) φ2).mp hfv
        obtain ⟨cv, hcv⟩ := iht v hsat (ht2 v hsat)
        have hr' := hcv (fun _ => evalDim v r2')
        have hr := hcv (fun _ => evalDim v r2)
        have ha' := hca v
        dsimp only
        simp only [hfv, ↓reduceIte, hr', hr, ha']
        omega
      | false =>
        dsimp only
        simp only [hfv, Bool.false_eq_true, ↓reduceIte, hca v]
        omega

theorem dsubExt_shift_var0 {p k : Nat} (τ : DSub p k) :
    dsubExt (DSub.comp DSub.shift τ) (.var 0) = DSub.lift τ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

private theorem s1ComSub_eval {S : Sig} {k p : Nat}
    {r r' : Dim k} {φ : Cof k} {tb : Tm (k + 1) 0} {a : Tm k 0}
    {α_a : (Fin k → Bool) → Int}
    {α_tube : (Fin k → Bool) → (Fin 1 → Bool) → Int}
    (ha : ∀ {q : Nat} (σ : DSub q k),
      S1Eval S (fun w => α_a (evalDSub σ w)) (a.dsubst σ))
    (ht_v : ∀ v : Fin k → Bool, CofSat (pt v) φ →
      S1Eval S (α_tube v) (tb.dsubst (DSub.lift (pt v))))
    (ht_all : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ β : (Fin (q + 1) → Bool) → Int, ∀ {m : Nat} (δ : DSub m (q + 1)),
        S1Eval S (fun w => β (evalDSub δ w)) ((tb.dsubst (DSub.lift σ)).dsubst δ))
    (hbd : ∀ {q : Nat} (σ : DSub q k), CofSat σ φ →
      ∃ γ : (Fin q → Bool) → Int,
        S1Eval S γ ((tb.dsubst1 r).dsubst σ) ∧ S1Eval S γ (a.dsubst σ))
    (τ : DSub p k) :
    S1Eval S
      (fun w =>
        α_a (evalDSub τ w) +
          if cofSatBool (pt (evalDSub τ w)) φ then
            α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r') -
              α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r)
          else 0)
      ((Tm.com .s1 r r' φ tb a).dsubst τ) := by
  by_cases hrr : r.subst τ = r'.subst τ
  · have hstep : Steps S ((Tm.com .s1 r r' φ tb a).dsubst τ) (a.dsubst τ) :=
      Steps.single (Step.com_refl .s1 _ _ _ _ _ hrr)
    have hEqFun :
        (fun w : Fin p → Bool =>
          α_a (evalDSub τ w) +
            if cofSatBool (pt (evalDSub τ w)) φ then
              α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r') -
                α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r)
            else 0) =
        (fun w => α_a (evalDSub τ w)) := by
      funext w
      simp only [evalDim_subst, hrr]
      split <;> omega
    rw [hEqFun]
    exact S1Eval_expand hstep (ha τ)
  · cases hφt : cofEvalId (φ.dsubst τ) with
    | true =>
      have hτ : CofSat τ φ := (cofEvalId_dsubst_iff τ φ).mp hφt
      have hstep : Steps S ((Tm.com .s1 r r' φ tb a).dsubst τ) ((tb.dsubst1 r').dsubst τ) := by
        simp only [Tm.dsubst, Ty.dsubst]
        rw [Tm.dsubst1_dsubst]
        exact Steps.single (Step.com_face .s1 _ _ _ _ _ hrr hφt)
      obtain ⟨β, hβ⟩ := ht_all τ hτ
      have hsub : ∀ s : Dim k,
          (tb.dsubst (DSub.lift τ)).dsubst (DSub.single (s.subst τ)) = (tb.dsubst1 s).dsubst τ := by
        intro s
        rw [Tm.dsubst1_dsubst]
      have hEndR' : S1Eval S (fun w => β (Fin.cases (evalDim w (r'.subst τ)) w))
          ((tb.dsubst1 r').dsubst τ) := by
        have h0 := hβ (DSub.single (r'.subst τ))
        rw [hsub r'] at h0
        simpa only [evalDSub_single] using h0
      have hEndR : S1Eval S (fun w => β (Fin.cases (evalDim w (r.subst τ)) w))
          ((tb.dsubst1 r).dsubst τ) := by
        have h0 := hβ (DSub.single (r.subst τ))
        rw [hsub r] at h0
        simpa only [evalDSub_single] using h0
      obtain ⟨γ, hγ1, hγ2⟩ := hbd τ hτ
      obtain ⟨c, hc⟩ := (S1Eval_unique (ha τ) hγ2).trans (S1Eval_unique hγ1 hEndR)
      have hCoEq : CoEq
          (fun w => β (Fin.cases (evalDim w (r'.subst τ)) w))
          (fun w =>
            α_a (evalDSub τ w) +
              if cofSatBool (pt (evalDSub τ w)) φ then
                α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r') -
                  α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r)
              else 0) := by
        refine ⟨-c, fun w => ?_⟩
        have hsat_w : CofSat (pt (evalDSub τ w)) φ := by
          rw [pt_evalDSub]
          exact cofSat_mono (pt w) τ φ hτ
        have hbool_w : cofSatBool (pt (evalDSub τ w)) φ = true :=
          (cofSatBool_iff (pt (evalDSub τ w)) φ).mpr hsat_w
        have hT1 : S1Eval S (α_tube (evalDSub τ w))
            (tb.dsubst (DSub.lift (pt (evalDSub τ w)))) := ht_v (evalDSub τ w) hsat_w
        have hT2 : S1Eval S (fun b : Fin 1 → Bool => β (Fin.cases (b 0) w))
            (tb.dsubst (DSub.lift (pt (evalDSub τ w)))) := by
          have h0 := hβ (DSub.lift (pt w))
          rw [Tm.dsubst_comp, DSub.lift_comp, ← pt_evalDSub] at h0
          simpa only [evalDSub_lift_pt] using h0
        obtain ⟨cw, hcw⟩ := S1Eval_unique hT1 hT2
        have hcw1 := hcw (fun _ => evalDim w (r'.subst τ))
        have hcw0 := hcw (fun _ => evalDim w (r.subst τ))
        have hcw_a := hc w
        dsimp only at hcw1 hcw0 hcw_a ⊢
        simp only [hbool_w, ↓reduceIte, evalDim_subst]
        omega
      exact S1Eval_expand hstep (.coEq hCoEq hEndR')
    | false =>
      have hsub_tube : ∀ v : Fin p → Bool, CofSat (pt v) (φ.dsubst τ) →
          S1Eval S (α_tube (evalDSub τ v))
            ((tb.dsubst (DSub.lift τ)).dsubst (DSub.lift (pt v))) := by
        intro v hv
        rw [Tm.dsubst_comp, DSub.lift_comp, ← pt_evalDSub]
        have hsat : CofSat (pt (evalDSub τ v)) φ := by
          rw [pt_evalDSub]
          exact (cofSat_dsubst (pt v) τ φ).mp hv
        exact ht_v (evalDSub τ v) hsat
      have hCom := S1Eval.com (S := S) (t := (Tm.com .s1 r r' φ tb a).dsubst τ)
        (α_a := fun w => α_a (evalDSub τ w))
        (α_tube := fun w => α_tube (evalDSub τ w))
        .refl hrr hφt (ha τ) hsub_tube
      have hEqFun :
          (fun w : Fin p → Bool =>
            α_a (evalDSub τ w) +
              if cofSatBool (pt w) (φ.dsubst τ) then
                α_tube (evalDSub τ w) (fun _ => evalDim w (r'.subst τ)) -
                  α_tube (evalDSub τ w) (fun _ => evalDim w (r.subst τ))
              else 0) =
          (fun w : Fin p → Bool =>
            α_a (evalDSub τ w) +
              if cofSatBool (pt (evalDSub τ w)) φ then
                α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r') -
                  α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r)
              else 0) := by
        funext w
        simp only [cofSatBool_pt_evalDSub, evalDim_subst]
      rwa [hEqFun] at hCom

/-- Natural 0-cochain invariant on `S1Rel`: every `S1Rel`-related pair of `k`-cubes
    shares a single vertex integer function `α : (Fin k → Bool) → Int` that commutes
    (up to `CoEq`) with ALL cube restrictions `τ : DSub m k`. -/
def S1Nat (S : Sig) {k : Nat} (t1 t2 : Tm k 0) : Prop :=
  ∃ α : (Fin k → Bool) → Int,
    ∀ {m : Nat} (τ : DSub m k),
      S1Eval S (fun w => α (evalDSub τ w)) (t1.dsubst τ) ∧
      S1Eval S (fun w => α (evalDSub τ w)) (t2.dsubst τ)

theorem S1Rel_cochain_nat {S : Sig} {k : Nat} {t1 t2 : Tm k 0} (h : S1Rel S t1 t2) :
    S1Nat S t1 t2 := by
  refine S1Rel.ind (fun {m} u1 u2 => S1Nat S u1 u2)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · refine ⟨fun _ => 0, fun τ => ⟨.base .refl, .base .refl⟩⟩
  · intro m i
    refine ⟨fun v => if v i then 1 else 0, fun τ => ?_⟩
    simp only [Tm.dsubst, Dim.subst, evalDSub]
    have haux : ∀ {q : Nat} (r : Dim q),
        S1Eval S (fun w => if evalDim w r = true then 1 else 0) (.loop r) := by
      intro q r
      cases r with
      | zero => exact .base (Steps.single .loop_zero)
      | one => exact .coEq ⟨-1, fun _ => by simp only [evalDim, ↓reduceIte]; omega⟩ (.base (Steps.single .loop_one))
      | var j => exact .loop j .refl
    exact ⟨haux (τ i), haux (τ i)⟩
  · intro m r r' φ1 φ2 tb1 tb2 a1 a2 _ _ hφ iht _ iha ihbd1 ihbd2
    obtain ⟨α_a, ha⟩ := iha
    have hTubeEx : ∀ v : Fin m → Bool, ∃ α_v : (Fin 1 → Bool) → Int,
        CofSat (pt v) φ1 →
          S1Eval S α_v (tb1.dsubst (DSub.lift (pt v))) ∧
          S1Eval S α_v (tb2.dsubst (DSub.lift (pt v))) := by
      intro v
      cases hbv : cofSatBool (pt v) φ1 with
      | false =>
        refine ⟨fun _ => 0, fun hsat => ?_⟩
        have ht := (cofSatBool_iff (pt v) φ1).mpr hsat
        rw [hbv] at ht; cases ht
      | true =>
        have hsat := (cofSatBool_iff (pt v) φ1).mp hbv
        have hSh := cofSat_mono DSub.shift (pt v) φ1 hsat
        obtain ⟨α_v, hα_v⟩ := (iht (DSub.comp DSub.shift (pt v)) (.var 0) hSh).2
        have ⟨hv1, hv2⟩ := hα_v DSub.id
        rw [dsubExt_shift_var0, Tm.dsubst_id] at hv1 hv2
        have hEqId : (fun w => α_v (evalDSub DSub.id w)) = α_v := by
          funext w; rw [evalDSub_id]
        rw [hEqId] at hv1 hv2
        exact ⟨α_v, fun _ => ⟨hv1, hv2⟩⟩
    obtain ⟨α_tube, hα_tube⟩ := finBool_choice hTubeEx
    have hBoolEq : ∀ v : Fin m → Bool, cofSatBool (pt v) φ1 = cofSatBool (pt v) φ2 := fun v => by
      cases h1 : cofSatBool (pt v) φ1 <;> cases h2 : cofSatBool (pt v) φ2
      · rfl
      · have hsat1 := (hφ (pt v)).mpr ((cofSatBool_iff (pt v) φ2).mp h2)
        have ht := (cofSatBool_iff (pt v) φ1).mpr hsat1
        rw [h1] at ht; cases ht
      · have hsat2 := (hφ (pt v)).mp ((cofSatBool_iff (pt v) φ1).mp h1)
        have ht := (cofSatBool_iff (pt v) φ2).mpr hsat2
        rw [h2] at ht; cases ht
      · rfl
    refine ⟨fun v => α_a v + if cofSatBool (pt v) φ1 then
        α_tube v (fun _ => evalDim v r') - α_tube v (fun _ => evalDim v r) else 0, fun τ => ?_⟩
    constructor
    · exact s1ComSub_eval
        (fun σ => (ha σ).1)
        (fun v hv => (hα_tube v hv).1)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 hσ
          obtain ⟨β, hβ⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hβ
          exact ⟨β, fun δ => (hβ δ).1⟩)
        (fun σ hσ => by
          obtain ⟨γ, hγ⟩ := (ihbd1 σ hσ).2
          have ⟨h1, h2⟩ := hγ DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨fun w => γ (evalDSub DSub.id w), h1, h2⟩)
        τ
    · have h2 := s1ComSub_eval (r' := r') (φ := φ2) (tb := tb2) (a := a2)
        (fun σ => (ha σ).2)
        (fun v hv => (hα_tube v ((hφ (pt v)).mpr hv)).2)
        (fun σ hσ => by
          have hSh := cofSat_mono DSub.shift σ φ1 ((hφ σ).mpr hσ)
          obtain ⟨β, hβ⟩ := (iht (DSub.comp DSub.shift σ) (.var 0) hSh).2
          rw [dsubExt_shift_var0] at hβ
          exact ⟨β, fun δ => (hβ δ).2⟩)
        (fun σ hσ => by
          obtain ⟨γ, hγ⟩ := (ihbd2 σ ((hφ σ).mpr hσ)).2
          have ⟨h1, h2⟩ := hγ DSub.id
          rw [Tm.dsubst_id] at h1 h2
          exact ⟨fun w => γ (evalDSub DSub.id w), h1, h2⟩)
        τ
      have hFunEq :
          (fun w =>
            α_a (evalDSub τ w) +
              if cofSatBool (pt (evalDSub τ w)) φ2 then
                α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r') -
                  α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r)
              else 0) =
          (fun w =>
            α_a (evalDSub τ w) +
              if cofSatBool (pt (evalDSub τ w)) φ1 then
                α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r') -
                  α_tube (evalDSub τ w) (fun _ => evalDim (evalDSub τ w) r)
              else 0) := by
        funext w; rw [hBoolEq (evalDSub τ w)]
      rwa [hFunEq] at h2
  · intro m u1 u2 u1' u2' _ ih' hexp
    obtain ⟨α', hα'⟩ := ih'
    refine ⟨α', fun τ => ?_⟩
    obtain ⟨v1, v2, hs1, hs2, _, ⟨α1, hα1⟩, _, ⟨α2, hα2⟩⟩ := hexp τ
    have ⟨hv1, hv1'⟩ := hα1 DSub.id
    have ⟨hv2, hv2'⟩ := hα2 DSub.id
    rw [Tm.dsubst_id] at hv1 hv1' hv2 hv2'
    have ⟨h1', h2'⟩ := hα' τ
    exact ⟨S1Eval_expand hs1 (.coEq (S1Eval_unique hv1' h1') hv1),
           S1Eval_expand hs2 (.coEq (S1Eval_unique hv2' h2') hv2)⟩
  · intro _ _ _ _ ⟨α, hα⟩
    exact ⟨α, fun τ => ⟨(hα τ).2, (hα τ).1⟩⟩
  · intro _ _ _ _ _ _ ⟨α1, hα1⟩ ⟨α2, hα2⟩
    have h21 := (hα1 DSub.id).2
    have h22 := (hα2 DSub.id).1
    rw [Tm.dsubst_id] at h21 h22
    have hId1 : (fun w => α1 (evalDSub DSub.id w)) = α1 := by funext w; rw [evalDSub_id]
    have hId2 : (fun w => α2 (evalDSub DSub.id w)) = α2 := by funext w; rw [evalDSub_id]
    rw [hId1] at h21; rw [hId2] at h22
    have hEq := S1Eval_unique h22 h21
    exact ⟨α1, fun τ => ⟨(hα1 τ).1, .coEq (hEq.comp τ) (hα2 τ).2⟩⟩

theorem S1Rel_cochain {S : Sig} {k : Nat} {t1 t2 : Tm k 0} (h : S1Rel S t1 t2) :
    ∃ α : (Fin k → Bool) → Int, S1Eval S α t1 ∧ S1Eval S α t2 := by
  obtain ⟨α, hα⟩ := S1Rel_cochain_nat h
  have ⟨h1, h2⟩ := hα DSub.id
  rw [Tm.dsubst_id] at h1 h2
  have hId : (fun w => α (evalDSub DSub.id w)) = α := by funext w; rw [evalDSub_id]
  rw [hId] at h1 h2
  exact ⟨α, h1, h2⟩

/-- **Circle HIT non-triviality (`S¹`):** the fundamental loop `<i> loop i` is not
    judgmentally equal to the constant path `<i> base` in `PathP (_. S1) base base`
    under any assumption-free well-formed signature. -/
theorem circle_loop_ne_refl {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ¬ TmEq S (d := 0) [] .nil (.plam (.loop (.var 0))) (.plam .base) (.pathP .s1 .base .base) := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hPathTy : SemTyAt S 0 (d := 0) (.pathP .s1 .base .base) (.pathP .s1 .base .base)
      (PathPPer (S1Per S) .base .base) :=
    semTyAt_pathP (semTyAt_s1 (l := 0)) S1Rel.base S1Rel.base
  have ⟨hLine, _, _⟩ := closed_eval hEqOk hPathTy
  have h1 : S1Rel S (.papp (.plam (.loop (.var 0))) (.var (0 : Fin 1)))
      (.papp (.plam .base) (.var (0 : Fin 1))) := by
    have h0 := hLine (DSub.closed (d := 1)) (.var (0 : Fin 1))
    simpa only [S1Per, Tm.dsubst, Dim.subst, DSub.lift, Fin.cases_zero] using h0
  obtain ⟨α, hL, hR⟩ := S1Rel_cochain h1
  have hLoop : S1Eval S (fun v : Fin 1 → Bool => if v 0 then 1 else 0)
      (.papp (.plam (.loop (.var 0))) (.var (0 : Fin 1))) :=
    .loop (0 : Fin 1) (Steps.single (.papp_plam _ _))
  have hBase : S1Eval S (fun _ : Fin 1 → Bool => 0)
      (.papp (.plam .base) (.var (0 : Fin 1))) :=
    .base (Steps.single (.papp_plam _ _))
  obtain ⟨c, hc⟩ := (S1Eval_unique hLoop hL).trans (S1Eval_unique hR hBase)
  have h0 := hc (fun _ => false)
  have h1 := hc (fun _ => true)
  simp at h0 h1
  omega

theorem s1Rel_loop_dim {S : Sig} {m : Nat} : ∀ (r : Dim m), S1Rel S (.loop r) (.loop r)
  | .zero => S1Rel.coh_exp S1Rel.base fun _ =>
      .mk (Steps.single .loop_zero) (Steps.single .loop_zero) S1Rel.base S1Rel.base
  | .one => S1Rel.coh_exp S1Rel.base fun _ =>
      .mk (Steps.single .loop_one) (Steps.single .loop_one) S1Rel.base S1Rel.base
  | .var j => S1Rel.loop j

/-- **Circle HIT failure of UIP (`S¹` path separation):** in any assumption-free
    well-formed signature `S`, there is no closed inhabitant of the higher path type
    `PathP (_. PathP (_. S1) base base) (<i> loop i) (<i> base)` joining the
    fundamental loop to reflexivity. -/
theorem circle_loop_refl_path_empty {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0),
      ¬ HasType S (d := 0) [] .nil p
        (.pathP (.pathP .s1 .base .base) (.plam (.loop (.var 0))) (.plam .base)) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  have hInnerTy : SemTyAt S 0 (d := 1) (.pathP .s1 .base .base) (.pathP .s1 .base .base)
      (PathPPer (S1Per S (d := 2)) .base .base) :=
    semTyAt_pathP (semTyAt_s1 (l := 0)) S1Rel.base S1Rel.base
  have hLoopRefl : (PathPPer (S1Per S (d := 2)) .base .base).rel (DSub.single .zero)
      (.plam (.loop (.var 0))) (.plam (.loop (.var 0))) := by
    refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
    · refine S1Rel.coh_exp (s1Rel_loop_dim r) fun δ => ?_
      have hstep : Steps S
          ((Tm.papp ((Tm.plam (.loop (.var 0))).dsubst τ) r).dsubst δ)
          (.loop (r.subst δ)) := by
        simpa only [Tm.dsubst, Tm.dsubst1, Dim.subst, DSub.lift, DSub.single, Fin.cases_zero] using
          Steps.single (S := S) (Step.papp_plam (.loop (.var 0)) (r.subst δ))
      exact .mk hstep hstep (s1Rel_loop_dim (r.subst δ)) (s1Rel_loop_dim (r.subst δ))
    · exact S1Rel.coh_exp S1Rel.base fun δ =>
        .mk ((Steps.single (Step.papp_plam (.loop (.var 0)) .zero)).trans (Steps.single .loop_zero))
            .refl S1Rel.base S1Rel.base
    · exact S1Rel.coh_exp S1Rel.base fun δ =>
        .mk ((Steps.single (Step.papp_plam (.loop (.var 0)) .one)).trans (Steps.single .loop_one))
            .refl S1Rel.base S1Rel.base
  have hBaseRefl : (PathPPer (S1Per S (d := 2)) .base .base).rel (DSub.single .one)
      (.plam .base) (.plam .base) := by
    refine ⟨fun {m} τ r => ?_, ?_, ?_⟩
    · exact S1Rel.coh_exp S1Rel.base fun δ =>
        .mk (Steps.single (Step.papp_plam .base (r.subst δ)))
            (Steps.single (Step.papp_plam .base (r.subst δ)))
            S1Rel.base S1Rel.base
    · exact S1Rel.coh_exp S1Rel.base fun δ =>
        .mk (Steps.single (Step.papp_plam .base .zero)) .refl S1Rel.base S1Rel.base
    · exact S1Rel.coh_exp S1Rel.base fun δ =>
        .mk (Steps.single (Step.papp_plam .base .one)) .refl S1Rel.base S1Rel.base
  have hOuterTy := semTyAt_pathP hInnerTy hLoopRefl hBaseRefl
  have ⟨hLineOut, hEnd0Out, hEnd1Out⟩ := closed_eval hpOk hOuterTy
  -- Form the 2-cube `q(i, j) := (p @ i) @ j` (`i = var 0`, `j = var 1`).
  let q : Tm 2 0 := .papp (.papp (p.dsubst (DSub.closed (d := 2))) (.var 0)) (.var 1)
  have hq : S1Rel S q q := by
    have h0 := (hLineOut (DSub.closed (d := 2)) (.var (0 : Fin 2))).1 DSub.id (.var (1 : Fin 2))
    simpa only [q, S1Per, Tm.dsubst_id] using h0
  obtain ⟨α, hα⟩ := S1Rel_cochain_nat hq
  have hcompClosed : ∀ (δ : DSub 1 2), DSub.comp δ (DSub.closed (d := 2)) = DSub.closed (d := 1) :=
    fun _ => funext fun k => Fin.elim0 k
  -- Edge 1 (`i = 0`, `j = var 0`): `q[0/i] ~ loop (var 0)` ⇒ `α(false, true) - α(false, false) = 1`.
  let τ0 : DSub 1 2 := fun k => Fin.cases .zero (fun _ => .var 0) k
  have hEq0 : q.dsubst τ0 = .papp ((Tm.papp p .zero).dsubst (DSub.closed (d := 1))) (.var 0) := by
    simp only [q, τ0, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRel0 : S1Rel S (q.dsubst τ0) (.papp (.plam (.loop (.var 0))) (.var (0 : Fin 1))) := by
    rw [hEq0]
    have h0 := hEnd0Out.1 (DSub.closed (d := 1)) (.var (0 : Fin 1))
    simpa only [S1Per, Tm.dsubst, Dim.subst, DSub.lift, Fin.cases_zero] using h0
  obtain ⟨α0, hα0L, hα0R⟩ := S1Rel_cochain hRel0
  have hLoop1 : S1Eval S (fun w : Fin 1 → Bool => if w 0 then 1 else 0)
      (.papp (.plam (.loop (.var 0))) (.var (0 : Fin 1))) :=
    .loop (0 : Fin 1) (Steps.single (.papp_plam _ _))
  obtain ⟨c0, hc0⟩ := (S1Eval_unique (hα τ0).1 hα0L).trans (S1Eval_unique hα0R hLoop1)
  -- Edge 2 (`i = 1`, `j = var 0`): `q[1/i] ~ base` ⇒ `α(true, true) - α(true, false) = 0`.
  let τ1 : DSub 1 2 := fun k => Fin.cases .one (fun _ => .var 0) k
  have hEq1 : q.dsubst τ1 = .papp ((Tm.papp p .one).dsubst (DSub.closed (d := 1))) (.var 0) := by
    simp only [q, τ1, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRel1 : S1Rel S (q.dsubst τ1) (.papp (.plam .base) (.var (0 : Fin 1))) := by
    rw [hEq1]
    have h0 := hEnd1Out.1 (DSub.closed (d := 1)) (.var (0 : Fin 1))
    simpa only [S1Per, Tm.dsubst, Dim.subst, DSub.lift, Fin.cases_zero] using h0
  obtain ⟨α1, hα1L, hα1R⟩ := S1Rel_cochain hRel1
  have hBase1 : S1Eval S (fun _ : Fin 1 → Bool => 0) (.papp (.plam .base) (.var (0 : Fin 1))) :=
    .base (Steps.single (.papp_plam _ _))
  obtain ⟨c1, hc1⟩ := (S1Eval_unique (hα τ1).1 hα1L).trans (S1Eval_unique hα1R hBase1)
  -- Edge 3 (`i = var 0`, `j = 0`): `q[0/j] ~ base` ⇒ `α(true, false) - α(false, false) = 0`.
  let σ0 : DSub 1 2 := fun k => Fin.cases (.var 0) (fun _ => .zero) k
  have hEq2 : q.dsubst σ0 = .papp (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) .zero := by
    simp only [q, σ0, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRel2 : S1Rel S (q.dsubst σ0) .base := by
    rw [hEq2]
    have h0 := (hLineOut (DSub.closed (d := 1)) (.var (0 : Fin 1))).2.1
    simpa only [S1Per, Tm.dsubst] using h0
  obtain ⟨α2, hα2L, hα2R⟩ := S1Rel_cochain hRel2
  obtain ⟨c2, hc2⟩ := (S1Eval_unique (hα σ0).1 hα2L).trans (S1Eval_unique hα2R (.base .refl))
  -- Edge 4 (`i = var 0`, `j = 1`): `q[1/j] ~ base` ⇒ `α(true, true) - α(false, true) = 0`.
  let σ1 : DSub 1 2 := fun k => Fin.cases (.var 0) (fun _ => .one) k
  have hEq3 : q.dsubst σ1 = .papp (.papp (p.dsubst (DSub.closed (d := 1))) (.var 0)) .one := by
    simp only [q, σ1, Tm.dsubst, Tm.dsubst_comp, hcompClosed, Dim.subst]; rfl
  have hRel3 : S1Rel S (q.dsubst σ1) .base := by
    rw [hEq3]
    have h0 := (hLineOut (DSub.closed (d := 1)) (.var (0 : Fin 1))).2.2
    simpa only [S1Per, Tm.dsubst] using h0
  obtain ⟨α3, hα3L, hα3R⟩ := S1Rel_cochain hRel3
  obtain ⟨c3, hc3⟩ := (S1Eval_unique (hα σ1).1 hα3L).trans (S1Eval_unique hα3R (.base .refl))
  -- Sum around the 4 corners of the square: 1 = 0, contradiction!
  let v00 : Fin 2 → Bool := fun k => Fin.cases false (fun _ => false) k
  let v01 : Fin 2 → Bool := fun k => Fin.cases false (fun _ => true) k
  let v10 : Fin 2 → Bool := fun k => Fin.cases true (fun _ => false) k
  let v11 : Fin 2 → Bool := fun k => Fin.cases true (fun _ => true) k
  have h00_0 : evalDSub τ0 (fun _ => false) = v00 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h01_0 : evalDSub τ0 (fun _ => true) = v01 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h10_1 : evalDSub τ1 (fun _ => false) = v10 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h11_1 : evalDSub τ1 (fun _ => true) = v11 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h00_2 : evalDSub σ0 (fun _ => false) = v00 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h10_2 : evalDSub σ0 (fun _ => true) = v10 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h01_3 : evalDSub σ1 (fun _ => false) = v01 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have h11_3 : evalDSub σ1 (fun _ => true) = v11 := by
    funext k; refine Fin.cases rfl (fun j => ?_) k; cases j using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have e0a := hc0 (fun _ => false)
  have e0b := hc0 (fun _ => true)
  have e1a := hc1 (fun _ => false)
  have e1b := hc1 (fun _ => true)
  have e2a := hc2 (fun _ => false)
  have e2b := hc2 (fun _ => true)
  have e3a := hc3 (fun _ => false)
  have e3b := hc3 (fun _ => true)
  dsimp only at e0a e0b e1a e1b e2a e2b e3a e3b
  rw [h00_0] at e0a; simp only [Bool.false_eq_true, ↓reduceIte] at e0a
  rw [h01_0] at e0b; simp only [↓reduceIte] at e0b
  rw [h10_1] at e1a
  rw [h11_1] at e1b
  rw [h00_2] at e2a
  rw [h10_2] at e2b
  rw [h01_3] at e3a
  rw [h11_3] at e3b
  omega

end Feijoa.Model
