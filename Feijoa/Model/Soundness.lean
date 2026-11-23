import Feijoa.Model.Interp
import Feijoa.Rules.Stability

/-!
# Fragment `F3` Consistency, Disjointness & Adequacy (`Feijoa.Model.Soundness`)

Corollaries of `interp_hasType`, `interp_tyEq`, `interp_tmEq`, and `sigWf_sound` for
assumption-free full `F3` signatures (including predicative Tarski universes `U l`/`El`/`lift`,
`Glue`/`glue`/`unglue`, dependent `com`, Cohen `fhcom`, `split`, `abort`, `PathP`, `Π`/`Σ` βη):

- `consistency`: `¬ HasType S [] .nil t .empty`
- `bool_disjoint`: `¬ TmEq S [] .nil .true .false .bool`
- `nat_injective`: `TmEq S [] .nil (ofNat m) (ofNat n) .nat → m = n`
- `adequacy_bool` & `adequacy_bool_eq`: every closed `Bool` term evaluates to a unique
  canonical Lean `Bool` (`(Psh.bool).obj 0`)
- `adequacy_nat` & `adequacy_nat_eq`: every closed `Nat` term evaluates to a unique
  canonical Lean `Nat` (`(Psh.nat).obj 0`)
- `path_bool_disjoint`: `¬ HasType S [] .nil p (.pathP .bool .true .false)`
- `universe_level_disjoint`: `l1 ≠ l2 → ¬ TyEq S [] .nil (.u l1) (.u l2)`
- `path_empty_bool_disjoint`: `¬ HasType S [] .nil p (.pathP (.u 0) (.cEmpty 0) (.cBool 0))`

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

private theorem closed_eval {S : Sig} {l : Nat} {t u : Tm 0 0} {A : Ty 0 0} {R : CubPer 0}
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

/-- **Predicative universe level separation (`F3`):** distinct Tarski universe levels
    `U l1` and `U l2` (`l1 ≠ l2`) are never judgmentally equal in an assumption-free
    well-formed `F3` signature. -/
theorem universe_level_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {l1 l2 : Nat} (hne : l1 ≠ l2) :
    ¬ TyEq S (d := 0) [] .nil (.u l1) (.u l2) := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, l, hTyEq⟩ := interp_tyEq (SigPrefix.refl S) hSigOk heq
  obtain ⟨R, hR⟩ := hTyEq (k := 0) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id)
    (faceSat_nil _) trivial
  rw [Ty.dsubst_id, Ty.tsubst_id, Ty.dsubst_id, Ty.tsubst_id] at hR
  exact hne (semTyAt_u_inj hR).1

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

/-! ## 4. Circle HIT (`S¹`) Non-Triviality (`loop ≠ refl`) -/

private theorem finBool_choice :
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

private def pt {k : Nat} (v : Fin k → Bool) : DSub 0 k :=
  fun i => if v i then .one else .zero

private def evalDim {k : Nat} (v : Fin k → Bool) : Dim k → Bool
  | .zero => false
  | .one => true
  | .var i => v i

private def CoEq {k : Nat} (α β : (Fin k → Bool) → Int) : Prop :=
  ∃ c : Int, ∀ v : Fin k → Bool, α v = β v + c

private theorem CoEq.refl {k : Nat} (α : (Fin k → Bool) → Int) : CoEq α α :=
  ⟨0, fun v => by omega⟩

private theorem CoEq.symm {k : Nat} {α β : (Fin k → Bool) → Int} (h : CoEq α β) : CoEq β α := by
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, fun v => by have := hc v; omega⟩

private theorem CoEq.trans {k : Nat} {α β γ : (Fin k → Bool) → Int}
    (h1 : CoEq α β) (h2 : CoEq β γ) : CoEq α γ := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  exact ⟨c1 + c2, fun v => by have := hc1 v; have := hc2 v; omega⟩

/-- Constructive 0-cochain invariant on `S¹` terms: assigns to every `k`-cube term `t`
    a vertex integer function `α : (Fin k → Bool) → Int` unique up to a global constant shift.
    `base` has constant cochain `0`, `loop i` has step cochain `v i ↦ 1/0`, and stuck `com S1`
    adds the tube's endpoint difference `α_tube(v, r') - α_tube(v, r)` on satisfied faces. -/
private inductive S1Eval (S : Sig) : {k : Nat} → ((Fin k → Bool) → Int) → Tm k 0 → Prop where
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

private theorem S1Eval_expand {S : Sig} {k : Nat} {α : (Fin k → Bool) → Int} {t u : Tm k 0}
    (hs : Steps S t u) (h : S1Eval S α u) : S1Eval S α t := by
  induction h with
  | base h0 => exact .base (hs.trans h0)
  | loop i h0 => exact .loop i (hs.trans h0)
  | com h0 hne hφ ha ht => exact .com (hs.trans h0) hne hφ ha ht
  | coEq hEq _ ih => exact .coEq hEq (ih hs)

private theorem S1Eval_unique {S : Sig} {k : Nat} {α1 α2 : (Fin k → Bool) → Int} {t : Tm k 0}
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

private theorem dsubExt_shift_var0_pt {k : Nat} (v : Fin k → Bool) :
    dsubExt (DSub.comp DSub.shift (pt v)) (.var 0) = DSub.lift (pt v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [dsubExt, DSub.comp, DSub.lift, Fin.cases_succ, Dim.subst_comp, DSub.comp_assoc,
    DSub.single_shift, DSub.id_comp]

private theorem S1Rel_cochain {S : Sig} {k : Nat} {t1 t2 : Tm k 0} (h : S1Rel S t1 t2) :
    ∃ α : (Fin k → Bool) → Int, S1Eval S α t1 ∧ S1Eval S α t2 := by
  refine S1Rel.ind (fun {m} u1 u2 => ∃ α : (Fin m → Bool) → Int, S1Eval S α u1 ∧ S1Eval S α u2)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact ⟨fun _ => 0, .base .refl, .base .refl⟩
  · intro m i
    exact ⟨fun v => if v i then 1 else 0, .loop i .refl, .loop i .refl⟩
  · intro m r r' φ1 φ2 tb1 tb2 a1 a2 hne hφ1 hφ iht _ iha _ _
    obtain ⟨α_a, ha1, ha2⟩ := iha
    have hφ2 : cofEvalId φ2 = false := by
      cases hc : cofEvalId φ2 with
      | false => rfl
      | true =>
        have h1 : CofSat DSub.id φ1 := (hφ DSub.id).mpr ((cofEvalId_iff φ2).mp hc)
        have h1t : cofEvalId φ1 = true := (cofEvalId_iff φ1).mpr h1
        rw [hφ1] at h1t; cases h1t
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
        obtain ⟨α_v, hv1, hv2⟩ := (iht (DSub.comp DSub.shift (pt v)) (.var 0) hSh).2
        rw [dsubExt_shift_var0_pt] at hv1 hv2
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
        α_tube v (fun _ => evalDim v r') - α_tube v (fun _ => evalDim v r) else 0,
      .com .refl hne hφ1 ha1 (fun v hv => (hα_tube v hv).1), ?_⟩
    have h2 := S1Eval.com (S := S) (t := .com .s1 r r' φ2 tb2 a2) (α_a := α_a) (α_tube := α_tube)
      .refl hne hφ2 ha2 (fun v hv => (hα_tube v ((hφ (pt v)).mpr hv)).2)
    have hFunEq : (fun v : Fin m → Bool => α_a v + if cofSatBool (pt v) φ2 then
          α_tube v (fun _ => evalDim v r') - α_tube v (fun _ => evalDim v r) else 0) =
        (fun v : Fin m → Bool => α_a v + if cofSatBool (pt v) φ1 then
          α_tube v (fun _ => evalDim v r') - α_tube v (fun _ => evalDim v r) else 0) := by
      funext v; rw [hBoolEq v]
    rwa [hFunEq] at h2
  · intro m u1 u2 u1' u2' _ ih' hexp
    obtain ⟨α', hu1', hu2'⟩ := ih'
    obtain ⟨v1, v2, hs1, hs2, _, ⟨α1, hv1, hv1'⟩, _, ⟨α2, hv2, hv2'⟩⟩ := hexp DSub.id
    rw [Tm.dsubst_id] at hs1 hs2 hv1' hv2'
    exact ⟨α',
      S1Eval_expand hs1 (.coEq (S1Eval_unique hv1' hu1') hv1),
      S1Eval_expand hs2 (.coEq (S1Eval_unique hv2' hu2') hv2)⟩
  · intro _ _ _ _ ⟨α, h1, h2⟩
    exact ⟨α, h2, h1⟩
  · intro _ _ _ _ _ _ ⟨α1, h1, h2⟩ ⟨α2, h2', h3⟩
    exact ⟨α1, h1, .coEq (S1Eval_unique h2' h2) h3⟩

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

end Feijoa.Model
