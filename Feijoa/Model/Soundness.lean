import Feijoa.Model.Interp

/-!
# Fragment `F1` Consistency, Disjointness & Adequacy (`Feijoa.Model.Soundness`)

Corollaries of `interp_sound` + `sigWf_sound` for assumption-free `F1` signatures:
- `consistency`: `¬ HasType S .nil t .empty`
- `bool_disjoint`: `¬ TmEq S .nil .true .false .bool`
- `nat_injective`: `TmEq S .nil (ofNat m) (ofNat n) .nat → m = n`
- `adequacy_bool` & `adequacy_bool_eq`: every closed `Bool` term evaluates to a unique
  canonical Lean `Bool` (`(Psh.bool).obj 0`)
- `adequacy_nat` & `adequacy_nat_eq`: every closed `Nat` term evaluates to a unique
  canonical Lean `Nat` (`(Psh.nat).obj 0`)
- `path_bool_disjoint`: `¬ HasType S .nil p (.pathP .bool .true .false)` (cubical
  path endpoints respect ground constructor disjointness)

All proofs stay strictly within `[propext, Quot.sound]`.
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

theorem natRel_exists_evalNat {S : Sig} {t1 t2 : Tm 0 0} (h : NatRel S 0 t1 t2) :
    ∃ n : Nat, EvalNat S t1 n ∧ EvalNat S t2 n := by
  induction h with
  | zero h1 h2 => exact ⟨0, h1, h2⟩
  | succ h1 h2 _ ih =>
      obtain ⟨n, hn1, hn2⟩ := ih
      exact ⟨n + 1, ⟨_, h1, hn1⟩, ⟨_, h2, hn2⟩⟩

private theorem closed_ty_eval {S : Sig} {t u : Tm 0 0} {A : Ty 0 0}
    (h : TmEqOk S .nil t u A) : TyRel S A t u := by
  have hr := h (k := 0) (ρ := DSub.id) (σ1 := TSub.id) (σ2 := TSub.id) trivial
  rw [Ty.dsubst_id, Ty.tsubst_id, Tm.dsubst_id, Tm.tsubst_id, Tm.dsubst_id, Tm.tsubst_id] at hr
  exact hr

/-! ## 2. Headline Soundness, Consistency & Adequacy Theorems -/

/-- **Logical consistency of Fragment `F1`:** no closed term inhabits `Empty`
    in an assumption-free well-formed signature. -/
theorem consistency {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (t : Tm 0 0), ¬ HasType S .nil t .empty := by
  intro t ht
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  have hr := closed_ty_eval htOk
  exact (tyRel_empty t t).mp hr

/-- **Boolean constructor disjointness:** `true` and `false` are not judgmentally
    equal at `Bool` in any assumption-free well-formed signature. -/
theorem bool_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ¬ TmEq S (d := 0) .nil .true .false .bool := by
  intro heq
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hr := (tyRel_bool .true .false).mp (closed_ty_eval hEqOk)
  rcases hr with ⟨_, hft⟩ | ⟨htf, _⟩
  · cases steps_nf_eq hft not_step_false
  · cases steps_nf_eq htf not_step_true

/-- **Natural-number numeral injectivity:** equal closed numerals at `Nat`
    represent the same Lean natural number. -/
theorem nat_injective {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {m n : Nat} (heq : TmEq S (d := 0) .nil (ofNat m) (ofNat n) .nat) : m = n := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hnat := (tyRel_nat (ofNat m) (ofNat n)).mp (closed_ty_eval hEqOk)
  obtain ⟨k, hm, hn⟩ := natRel_exists_evalNat hnat
  have hmk := evalNat_det (evalNat_ofNat m) hm
  have hnk := evalNat_det (evalNat_ofNat n) hn
  exact hmk.trans hnk.symm

/-- **Ground `Bool` adequacy:** every closed term of type `Bool` evaluates to
    a canonical Lean `Bool` value (unique by `evalBool_det`). -/
theorem adequacy_bool {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t : Tm 0 0} (ht : HasType S .nil t .bool) :
    ∃ b : Bool, EvalBool S t b := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  have hr := (tyRel_bool t t).mp (closed_ty_eval htOk)
  rcases hr with ⟨htrue, _⟩ | ⟨hfalse, _⟩
  · exact ⟨true, htrue⟩
  · exact ⟨false, hfalse⟩

/-- **Ground `Bool` equational adequacy:** judgmentally equal closed `Bool`
    terms evaluate to the exact same Lean `Bool`. -/
theorem adequacy_bool_eq {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t u : Tm 0 0} (heq : TmEq S .nil t u .bool) :
    ∃ b : Bool, EvalBool S t b ∧ EvalBool S u b := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hr := (tyRel_bool t u).mp (closed_ty_eval hEqOk)
  rcases hr with ⟨ht1, hu1⟩ | ⟨ht0, hu0⟩
  · exact ⟨true, ht1, hu1⟩
  · exact ⟨false, ht0, hu0⟩

/-- **Ground `Nat` adequacy:** every closed term of type `Nat` evaluates to
    a canonical Lean `Nat` numeral (unique by `evalNat_det`). -/
theorem adequacy_nat {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t : Tm 0 0} (ht : HasType S .nil t .nat) :
    ∃ n : Nat, EvalNat S t n := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, htOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk ht
  have hnat := (tyRel_nat t t).mp (closed_ty_eval htOk)
  obtain ⟨n, hn, _⟩ := natRel_exists_evalNat hnat
  exact ⟨n, hn⟩

/-- **Ground `Nat` equational adequacy:** judgmentally equal closed `Nat`
    terms evaluate to the exact same Lean `Nat`. -/
theorem adequacy_nat_eq {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S)
    {t u : Tm 0 0} (heq : TmEq S .nil t u .nat) :
    ∃ n : Nat, EvalNat S t n ∧ EvalNat S u n := by
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, hEqOk⟩ := interp_tmEq (SigPrefix.refl S) hSigOk heq
  have hnat := (tyRel_nat t u).mp (closed_ty_eval hEqOk)
  exact natRel_exists_evalNat hnat

/-- **Cubical path endpoint soundness:** there is no closed path between `true`
    and `false` in `Bool` under an assumption-free signature. -/
theorem path_bool_disjoint {S : Sig} (hAF : AssumptionFree S) (hSig : SigWf S) :
    ∀ (p : Tm 0 0), ¬ HasType S .nil p (.pathP .bool .true .false) := by
  intro p hp
  have hSigOk := sigWf_sound hAF hSig
  have ⟨_, _, _, hpOk⟩ := interp_hasType (SigPrefix.refl S) hSigOk hp
  have hr := (tyRel_pathP .bool .true .false p p).mp (closed_ty_eval hpOk)
  obtain ⟨hmid, h0, h1⟩ := hr
  have hline := (tyRel_bool _ _).mp hmid
  rcases hline with ⟨ht, _⟩ | ⟨hf, _⟩
  · have h1_true : Steps S (.papp p .one) .true := by
      have hs := steps_dsubst (DSub.single .one) ht
      simp only [Tm.dsubst, Tm.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero] at hs
      exact hs
    rcases (tyRel_bool _ _).mp h1 with ⟨_, hft⟩ | ⟨h1_false, _⟩
    · cases steps_nf_eq hft not_step_false
    · cases steps_det_nf h1_true h1_false not_step_true not_step_false
  · have h0_false : Steps S (.papp p .zero) .false := by
      have hs := steps_dsubst (DSub.single .zero) hf
      simp only [Tm.dsubst, Tm.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero] at hs
      exact hs
    rcases (tyRel_bool _ _).mp h0 with ⟨h0_true, _⟩ | ⟨_, htf⟩
    · cases steps_det_nf h0_true h0_false not_step_true not_step_false
    · cases steps_nf_eq htf not_step_true

end Feijoa.Model
