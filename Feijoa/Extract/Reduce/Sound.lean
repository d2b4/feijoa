import Feijoa.Rules.CofDec
import Feijoa.Rules.Inversion
import Feijoa.Syntax.FastSubst
import Feijoa.Syntax.LvlSubst
import Feijoa.Kernel.Eval.Sound
import Feijoa.Extract.Reduce.Defs

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

theorem extCofSatBool_iff {k d : Nat} (ρ : DSub k d) :
    ∀ (a : Cof d), extCofSatBool ρ a = true ↔ CofSat ρ a
  | .ceq r s => by simp [extCofSatBool, CofSat]
  | .cor a b => by
      simp only [extCofSatBool, CofSat, Bool.or_eq_true, extCofSatBool_iff ρ a, extCofSatBool_iff ρ b]
  | .cand a b => by
      simp only [extCofSatBool, CofSat, Bool.and_eq_true, extCofSatBool_iff ρ a, extCofSatBool_iff ρ b]
  | .call a => by
      simp only [extCofSatBool, CofSat, extCofSatBool_iff (DSub.lift ρ) a]

theorem extCofSatIdBool_eq {d : Nat} :
    ∀ (a : Cof d), extCofSatIdBool a = extCofSatBool DSub.id a
  | .ceq r s => by simp only [extCofSatIdBool_ceq, extCofSatBool, Dim.subst_id]
  | .cor a b => by
      simp only [extCofSatIdBool_cor, extCofSatBool, extCofSatIdBool_eq a, extCofSatIdBool_eq b]
  | .cand a b => by
      simp only [extCofSatIdBool_cand, extCofSatBool, extCofSatIdBool_eq a, extCofSatIdBool_eq b]
  | .call a => by
      simp only [extCofSatIdBool_call, extCofSatBool, DSub.lift_id, extCofSatIdBool_eq a]

theorem extCofSatBool_id_sound :
    ∀ {d : Nat} {a : Cof d}, extCofSatBool (DSub.id (d := d)) a = true → CofEntails (d := d) [] a
  | _, .ceq r s, h => by
      simp only [extCofSatBool, Dim.subst_id, decide_eq_true_eq] at h
      subst h
      exact .refl r
  | _, .cor a b, h => by
      simp only [extCofSatBool, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact .or_l (extCofSatBool_id_sound ha)
      · exact .or_r (extCofSatBool_id_sound hb)
  | _, .cand a b, h => by
      simp only [extCofSatBool, Bool.and_eq_true] at h
      exact .and_intro (extCofSatBool_id_sound h.1) (extCofSatBool_id_sound h.2)
  | d, .call a, h => by
      simp only [extCofSatBool, DSub.lift_id] at h
      exact .all_intro (extCofSatBool_id_sound (d := d + 1) h)

theorem extCofSatBool_id_complete {d : Nat} {a : Cof d} (h : CofEntails (d := d) [] a) :
    extCofSatBool (DSub.id (d := d)) a = true :=
  (extCofSatBool_iff DSub.id a).2 (cofEntails_models h DSub.id fun _ hm => nomatch hm)

theorem extCofSatBool_id_iff {d : Nat} (a : Cof d) :
    extCofSatBool (DSub.id (d := d)) a = true ↔ CofEntails (d := d) [] a :=
  ⟨extCofSatBool_id_sound, extCofSatBool_id_complete⟩

/-- `extCofEval0` is `extCofSatBool DSub.id`, run without the `DSub.lift` closure. -/
theorem extCofEval0_eq (φ : Cof 0) : extCofEval0 φ = extCofSatBool DSub.id φ :=
  extCofSatIdBool_eq φ

theorem extCofEval0_sound {φ : Cof 0} (h : extCofEval0 φ = true) :
    CofEntails (d := 0) [] φ :=
  extCofSatBool_id_sound (by rw [← extCofSatIdBool_eq]; exact h)

theorem extCofEval0_complete {φ : Cof 0} (h : CofEntails (d := 0) [] φ) :
    extCofEval0 φ = true := by
  show extCofSatIdBool φ = true
  rw [extCofSatIdBool_eq]; exact extCofSatBool_id_complete h

theorem extCofEval0_iff (φ : Cof 0) :
    extCofEval0 φ = true ↔ CofEntails (d := 0) [] φ :=
  ⟨extCofEval0_sound, extCofEval0_complete⟩

/-- Complete constructive refutation check for 0-dimensional cofibrations (`[φ] ⊢ ⊥`). -/
theorem isRefutable0_sound {φ : Cof 0} (h : isRefutable0 φ = true) :
    CofEntails (d := 0) [φ] .cbot :=
  entailsDec_sound [φ] .cbot h

theorem isRefutable0_complete {φ : Cof 0} (h : CofEntails (d := 0) [φ] .cbot) :
    isRefutable0 φ = true :=
  entailsDec_complete [φ] .cbot h

theorem isRefutable0_iff (φ : Cof 0) :
    isRefutable0 φ = true ↔ CofEntails (d := 0) [φ] .cbot :=
  ⟨isRefutable0_sound, isRefutable0_complete⟩

theorem tryUnshiftTm0_sound {n : Nat} {t : Tm 1 n} {t0 : Tm 0 n}
    (h : tryUnshiftTm0 t = some t0) : t0.dshift = t := by
  unfold tryUnshiftTm0 at h
  simp only [Tm.dsubst1Fast_eq, Tm.dshiftFast_eq] at h
  by_cases heq : (t.dsubst1 .zero).dshift = t
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    subst h; exact heq
  · simp [heq] at h

/-- Certified check that a type `C : Ty d (n + 1)` is independent of term variable `0`,
    returning `some C0` with `C0.tshift = C`. -/
theorem tryUnshiftTyVar0_sound {d n : Nat} {C : Ty d (n + 1)} {C0 : Ty d n}
    (h : tryUnshiftTyVar0 C = some C0) : C0.tshift = C := by
  unfold tryUnshiftTyVar0 at h
  simp only [Ty.tsubst1Fast_eq, Ty.tshiftFast_eq] at h
  by_cases heq : (C.tsubst1 .true).tshift = C
  · simp only [heq, ↓reduceIte, Option.some.injEq] at h
    subst h; exact heq
  · simp [heq] at h

/-! ## 3. The kernel's evaluator gives equal terms and types -/

open Feijoa.Kernel

theorem extWhnfTm_sound {S : Sig} (hSig : SigWf S) {fuel d n : Nat} {Γ : Ctx d n} {t t' : Tm d n}
    {T : Ty d n} (ht : HasType S [] Γ t T) (h : extWhnfTm fuel S Γ t = some t') :
    TmEq S [] Γ t t' T ∧ HasType S [] Γ t' T := by
  unfold extWhnfTm at h
  split at h
  · next hw => cases h; exact whnfTm_sound (cmp := .evaluated) hSig fuel true ht hw
  · cases h

theorem extWhnfTy_sound {S : Sig} (hSig : SigWf S) {fuel d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    (hA : TyWf S [] Γ A) (h : extWhnfTy fuel S Γ A = some A') :
    TyEq S [] Γ A A' ∧ TyWf S [] Γ A' := by
  unfold extWhnfTy at h
  split at h
  · next hw => cases h; exact whnfTy_sound (cmp := .evaluated) hSig fuel hA hw
  · cases h

/-- An `unglue` computes on a `glueTm` whose annotations `extSameGlue` accepts. -/
theorem extSameGlue_beta {S : Sig} (hSig : SigWf S) {fuel d n : Nat} {Γ : Ctx d n} {φ φ' : Cof d}
    {e e' t a : Tm d n} {U B B' T : Ty d n} (h : extSameGlue fuel S Γ φ e B φ' e' B' = some true)
    (ht : HasType S [] Γ (.unglue φ e B (.glueTm φ' U e' B' t a)) T) :
    TmEq S [] Γ (.unglue φ e B (.glueTm φ' U e' B' t a)) a T := by
  unfold extSameGlue at h
  split at h
  · next hw =>
      cases h
      exact sameGlueWith_beta hSig (fun hA h => whnfTy_sound (cmp := .evaluated) hSig fuel hA h)
        (fun ht h => whnfTm_sound (cmp := .evaluated) hSig fuel true ht h) hw ht
  · cases h

theorem isShaped_of_f2 {d n : Nat} : ∀ {A : Ty d n}, A.isF2Skeleton = true → isShaped A = true
  | .empty, _ | .unit, _ | .bool, _ | .nat, _ | .pathP _ _ _, _ | .id _ _ _, _ => rfl
  | .sum _ _, h | .pi _ _, h | .sigma _ _, h => by
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at h
      simp only [isShaped, isShaped_of_f2 h.1, isShaped_of_f2 h.2, Bool.and_self]
  | .list _, h => by
      simp only [Ty.isF2Skeleton] at h
      simp only [isShaped, isShaped_of_f2 h]

theorem extNormTy_id_of_f2 (fuel : Nat) (S : Sig) {d n : Nat} (Γ : Ctx d n) {A : Ty d n}
    (hf2 : A.isF2Skeleton = true) : extNormTy fuel S Γ A = some A := by
  simp [extNormTy, isShaped_of_f2 hf2]

private theorem extNormTyAux_sound {S : Sig} (hSig : SigWf S) : ∀ (fuel : Nat) {d n : Nat}
    {Γ : Ctx d n} {A A' : Ty d n}, TyWf S [] Γ A → extNormTyAux fuel S Γ A = some A' →
    TyEq S [] Γ A A'
  | 0, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, _, _, _, A, A', hA, h => by
      simp only [extNormTyAux] at h
      split at h
      · cases h; exact .refl hA
      · obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hAW, hWwf⟩ := extWhnfTy_sound hSig hA hW
        refine hAW.trans ?_
        split at h
        · cases hWwf with | sum h1 h2 =>
          obtain ⟨B1, hB1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨B2, hB2, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact .sum (extNormTyAux_sound hSig fuel h1 hB1) (extNormTyAux_sound hSig fuel h2 hB2)
        · cases hWwf with | pi h1 h2 =>
          obtain ⟨B1, hB1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨B2, hB2, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact .pi h1 (extNormTyAux_sound hSig fuel h1 hB1) (extNormTyAux_sound hSig fuel h2 hB2)
        · cases hWwf with | sigma h1 h2 =>
          obtain ⟨B1, hB1, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨B2, hB2, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact .sigma h1 (extNormTyAux_sound hSig fuel h1 hB1)
            (extNormTyAux_sound hSig fuel h2 hB2)
        · obtain ⟨B1, hB1, h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact .list (extNormTyAux_sound hSig fuel hWwf.inv_list hB1)
        · cases h; exact .refl hWwf

theorem extNormTy_sound {S : Sig} (hSig : SigWf S) {fuel d n : Nat} {Γ : Ctx d n} {A A' : Ty d n}
    (h : extNormTy fuel S Γ A = some A') (hA : TyWf S [] Γ A) :
    TyEq S [] Γ A A' ∧ TyWf S [] Γ A' := by
  have hEq : TyEq S [] Γ A A' := by
    unfold extNormTy at h
    split at h
    · cases h; exact .refl hA
    · exact extNormTyAux_sound hSig fuel hA h
  exact ⟨hEq, (hEq.tyWfs hSig).2⟩

/-! ## 4. The rewritings that lowering does itself

Lowering takes some redexes apart without evaluating them, so that it can go on with their parts.
Each of these rewritings is an equality of the rules. -/

section Rewriting

variable {S : Sig} (hSig : SigWf S) {d n : Nat} {Γ : Ctx d n} {T : Ty d n}

include hSig

theorem tmEq_app_lam {A : Ty d n} {b : Tm d (n + 1)} {u : Tm d n}
    (ht : HasType S [] Γ (.app (.lam A b) u) T) :
    TmEq S [] Γ (.app (.lam A b) u) (b.tsubst1 u) T := by
  obtain ⟨A0, B, hf, hu, hEq⟩ := ht.inv_app hSig
  obtain ⟨B', hA', hbody, hpi⟩ := hf.inv_lam hSig
  obtain ⟨hA'A, hB'B⟩ := hpi.pi_inj hSig
  have hu' : HasType S [] Γ u A := .conv hu hA'A.sym
  exact ((TmEq.pi_beta hA' hbody hu').conv (hB'B.tsubst1 ht.ctxWf hu')).conv hEq

theorem tmEq_app_fun {f f' u : Tm d n} (ht : HasType S [] Γ (.app f u) T)
    (hf : ∀ {A}, HasType S [] Γ f A → TmEq S [] Γ f f' A) :
    TmEq S [] Γ (.app f u) (.app f' u) T := by
  obtain ⟨A, B, hfTy, hu, hEq⟩ := ht.inv_app hSig
  exact (TmEq.app_cong (hf hfTy) (.refl hu)).conv hEq

theorem tmEq_fst {p p' : Tm d n} (ht : HasType S [] Γ (.fst p) T)
    (hp : ∀ {A}, HasType S [] Γ p A → TmEq S [] Γ p p' A) :
    TmEq S [] Γ (.fst p) (.fst p') T := by
  obtain ⟨A, B, hpTy, hEq⟩ := ht.inv_fst hSig
  exact (TmEq.fst_cong (hp hpTy)).conv hEq

theorem tmEq_snd {p p' : Tm d n} (ht : HasType S [] Γ (.snd p) T)
    (hp : ∀ {A}, HasType S [] Γ p A → TmEq S [] Γ p p' A) :
    TmEq S [] Γ (.snd p) (.snd p') T := by
  obtain ⟨A, B, hpTy, hEq⟩ := ht.inv_snd hSig
  exact (TmEq.snd_cong (hp hpTy)).conv hEq

theorem tmEq_fst_pair {a b : Tm d n} (ht : HasType S [] Γ (.fst (.pair a b)) T) :
    TmEq S [] Γ (.fst (.pair a b)) a T := by
  obtain ⟨A, B, hp, hEq⟩ := ht.inv_fst hSig
  obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
  obtain ⟨hA'A, _⟩ := hsig.sigma_inj hSig
  exact ((TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A).conv hEq

theorem tmEq_snd_pair {a b : Tm d n} (ht : HasType S [] Γ (.snd (.pair a b)) T) :
    TmEq S [] Γ (.snd (.pair a b)) b T := by
  obtain ⟨A, B, hp, hEq⟩ := ht.inv_snd hSig
  obtain ⟨A', B', hA', hB', ht1, ht2, hsig⟩ := hp.inv_pair hSig
  obtain ⟨hA'A, hB'B⟩ := hsig.sigma_inj hSig
  have hBwf : TyWf S [] (.snoc Γ A) B := by cases hp.tyWf hSig with | sigma _ h => exact h
  have hfst := (TmEq.sigma_fst_beta hA' hB' ht1 ht2).conv hA'A
  exact (((TmEq.sigma_snd_beta hA' hB' ht1 ht2).conv (hB'B.tsubst1 ht.ctxWf ht1)).conv
    (TyEq.tsubst1_cong ht.ctxWf hBwf (.fst hp) hfst).sym).conv hEq

theorem tmEq_papp {p p' : Tm d n} {r : Dim d} (ht : HasType S [] Γ (.papp p r) T)
    (hp : ∀ {A}, HasType S [] Γ p A → TmEq S [] Γ p p' A) :
    TmEq S [] Γ (.papp p r) (.papp p' r) T := by
  obtain ⟨A, a0, a1, hpTy, hEq⟩ := ht.inv_papp hSig
  exact (TmEq.papp_cong (hp hpTy) (.refl _)).conv hEq

theorem tmEq_unglue {φ : Cof d} {B : Ty d n} {e g g' : Tm d n}
    (ht : HasType S [] Γ (.unglue φ e B g) T)
    (hg : ∀ {A}, HasType S [] Γ g A → TmEq S [] Γ g g' A) :
    TmEq S [] Γ (.unglue φ e B g) (.unglue φ e B g') T := by
  obtain ⟨T0, hT0, hB, he, hgTy, hEq⟩ := ht.inv_unglue hSig
  exact (TmEq.unglue_cong (CofEq.refl [] φ) hT0 (.refl hB) (.refl he) (hg hgTy)).conv hEq

theorem tmEq_papp_plam {b : Tm (d + 1) n} {r : Dim d} (ht : HasType S [] Γ (.papp (.plam b) r) T) :
    TmEq S [] Γ (.papp (.plam b) r) (b.dsubst1 r) T := by
  obtain ⟨A, a0, a1, hp, hEq⟩ := ht.inv_papp hSig
  obtain ⟨A', a0', a1', hA', hbody, h0, h1, hpath⟩ := hp.inv_plam hSig
  exact ((TmEq.papp_plam r hA' hbody h0 h1).conv ((hpath.pathP_inj hSig).dsubst1 r)).conv hEq

theorem tmEq_split_l {φ ψ : Cof d} {t u : Tm d n} (hφ : CofEntails [] φ)
    (ht : HasType S [] Γ (.split φ t ψ u) T) : TmEq S [] Γ (.split φ t ψ u) t T := by
  obtain ⟨_, hT, ht1, hu1, hov⟩ := ht.inv_split hSig
  exact .split_l hφ hT ht1 hu1 hov

theorem tmEq_split_r {φ ψ : Cof d} {t u : Tm d n} (hψ : CofEntails [] ψ)
    (ht : HasType S [] Γ (.split φ t ψ u) T) : TmEq S [] Γ (.split φ t ψ u) u T := by
  obtain ⟨_, hT, ht1, hu1, hov⟩ := ht.inv_split hSig
  exact .split_r hψ hT ht1 hu1 hov

theorem tmEq_glueTm_face {φ : Cof d} {A B : Ty d n} {e t a : Tm d n} (hφ : CofEntails [] φ)
    (ht : HasType S [] Γ (.glueTm φ A e B t a) T) : TmEq S [] Γ (.glueTm φ A e B t a) t T := by
  obtain ⟨hA, hB, he, h1, h2, h3, hEq⟩ := ht.inv_glueTm hSig
  exact (TmEq.glueTm_face hφ hA hB he h1 h2 h3).conv hEq

theorem tmEq_unglue_face {φ : Cof d} {B : Ty d n} {e g : Tm d n} (hφ : CofEntails [] φ)
    (ht : HasType S [] Γ (.unglue φ e B g) T) :
    TmEq S [] Γ (.unglue φ e B g) (.app (.fst e) g) T := by
  obtain ⟨_, hA, hB, he, hg, hEq⟩ := ht.inv_unglue hSig
  exact (TmEq.unglue_face hφ hA hB he hg).conv hEq

/-- A composition may be taken along an equal line. -/
theorem tmEq_com_line {A A' : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n}
    {b : Tm d n} (hA : TyWf S [] Γ.dshift A → TyEq S [] Γ.dshift A A')
    (ht : HasType S [] Γ (.com A r r' φ t b) T) :
    TmEq S [] Γ (.com A r r' φ t b) (.com A' r r' φ t b) T := by
  obtain ⟨hAwf, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
  exact (TmEq.com_cong (hA hAwf) (.refl _) (.refl _) (CofEq.refl [] φ) (.refl ht1) (.refl hb)
    hcap).conv hEq

theorem tmEq_com_refl {A : Ty (d + 1) n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : HasType S [] Γ (.com A r r φ t b) T) : TmEq S [] Γ (.com A r r φ t b) b T := by
  obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
  exact (TmEq.com_refl (.refl r) hA ht1 hb hcap).conv hEq

theorem tmEq_com_face {A : Ty (d + 1) n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails [] φ) (ht : HasType S [] Γ (.com A r r' φ t b) T) :
    TmEq S [] Γ (.com A r r' φ t b) (t.dsubst1 r') T := by
  obtain ⟨hA, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
  exact (TmEq.com_face hφ hA ht1 hb hcap).conv hEq

theorem tmEq_com_u {l : Lvl} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : HasType S [] Γ (.com (.u l) r r' φ t b) T) :
    TmEq S [] Γ (.com (.u l) r r' φ t b) (comUReduct r r' φ t b) T := by
  obtain ⟨_, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
  exact (TmEq.com_u (r' := r') ht.ctxWf ht1 hb hcap).conv hEq

theorem tmEq_com_pi {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n} (ht : HasType S [] Γ (.com (.pi A B) r r' φ t b) T) :
    TmEq S [] Γ (.com (.pi A B) r r' φ t b) (comPiReduct A B r r' φ t b) T := by
  obtain ⟨hPi, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
  cases hPi with | pi hA hB => exact (TmEq.com_pi hA hB ht1 hb hcap).conv hEq

theorem tmEq_com_sigma {A : Ty (d + 1) n} {B : Ty (d + 1) (n + 1)} {r r' : Dim d} {φ : Cof d}
    {t : Tm (d + 1) n} {b : Tm d n} (ht : HasType S [] Γ (.com (.sigma A B) r r' φ t b) T) :
    TmEq S [] Γ (.com (.sigma A B) r r' φ t b) (comSigmaReduct A B r r' φ t b) T := by
  obtain ⟨hSi, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
  cases hSi with | sigma hA hB => exact (TmEq.com_sigma hA hB ht1 hb hcap).conv hEq

/-- The `Glue` rule, after dropping a tube that no face can reach (`liveTube`). -/
theorem tmEq_com_glue {α φ : Cof _} {A B : Ty (d + 1) n} {e : Tm (d + 1) n} {r r' : Dim d}
    {t : Tm (d + 1) n} {b : Tm d n} (ht : HasType S [] Γ (.com (.glue α A e B) r r' φ t b) T) :
    TmEq S [] Γ (.com (.glue α A e B) r r' φ t b)
      (comGlueReduct α A e B r r' φ (liveTube [] φ t) b) T := by
  obtain ⟨hGlue, ht1, hb, hcap, hEq⟩ := ht.inv_com hSig
  obtain ⟨ht1', hcap', hLive⟩ := com_liveTube (r' := r') hGlue ht1 hb hcap
  obtain ⟨hA, hB, he⟩ := hGlue.inv_glue
  exact (hLive.trans (TmEq.com_glue hA hB he ht1' hb hcap')).conv hEq

theorem tmEq_fhcom_refl {A : Ty d n} {r : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (ht : HasType S [] Γ (.fhcom A r r φ t b) T) : TmEq S [] Γ (.fhcom A r r φ t b) b T := by
  obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
  exact (TmEq.fhcom_refl hd (.refl r) hA ht1 hb hcap).conv hEq

theorem tmEq_fhcom_face {A : Ty d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n} {b : Tm d n}
    (hφ : CofEntails [] φ) (ht : HasType S [] Γ (.fhcom A r r' φ t b) T) :
    TmEq S [] Γ (.fhcom A r r' φ t b) (t.dsubst1 r') T := by
  obtain ⟨hd, hA, ht1, hb, hcap, hEq⟩ := ht.inv_fhcom hSig
  exact (TmEq.fhcom_face (r' := r') hd hφ hA ht1 hb hcap).conv hEq

end Rewriting

end Feijoa.Extract
