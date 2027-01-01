import Feijoa.Extract.Reduce.Sound
import Feijoa.Extract.Residualize.Base
import Feijoa.Extract.Residualize.PartOfCall

/-!
# Lowering a part of a call: soundness

The types that `spineTy` and `callTy` read are the types of the terms, and what `partOfCall` and
`partAt` lower in place of a part of a call is equal to it.
-/

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

variable {S : Sig} (hSig : SigWf S)

include hSig

/-! ## The type of a call -/

/-- The type from the declaration is the type of the term. -/
theorem spineTy_sound {n : Nat} {Γ : Ctx 0 n} (f : Tm 0 n) :
    ∀ {T P : Ty 0 n}, HasType S [] Γ f T → spineTy S f = some P → TyEq S [] Γ P T := by
  fun_induction spineTy S f with
  | case1 c ls =>
      intro T P hf h
      obtain ⟨decl, hl, _, hEq⟩ := hf.inv_const hSig
      simp only [hl, Option.map_some, Option.some.injEq, Ty.closedShiftFast_eq] at h
      exact h ▸ hEq
  | case2 f u A B hs ih =>
      intro T P hf h
      obtain ⟨A0, B0, hf0, hu, hEq⟩ := hf.inv_app hSig
      simp only [Option.some.injEq, Ty.tsubst1Fast_eq] at h
      subst h
      obtain ⟨hA, hB⟩ := (ih hf0 hs).pi_inj hSig
      exact (hB.tsubst1 hf.ctxWf (.conv hu hA.sym)).trans hEq
  | case3 => intro T P _ h; cases h
  | case4 => intro T P _ h; cases h

theorem tmEq_withSpineTy {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {f f' : Tm 0 n} {T : Ty 0 n}
    (hf : HasType S [] Γ f T) (heq : TmEq S [] Γ f f' T) :
    TmEq S [] Γ f (withSpineTy fin fuel S Γ f f') T := by
  unfold withSpineTy
  split
  · split
    · next A B hs =>
        split
        · obtain ⟨P, hP, hN⟩ := Option.bind_eq_some_iff.mp hs
          have hPT := spineTy_sound hSig f hf hP
          obtain ⟨hPA, hwf⟩ := extNormTy_sound hSig hN (hPT.tyWfs hSig).1
          have hAT := hPA.sym.trans hPT
          have hf' := HasType.conv (heq.hasTypes hSig).2 hAT.sym
          exact heq.trans ((TmEq.ann_beta hwf hf').sym.conv hAT)
        · exact heq
    · exact heq
  · exact heq

theorem asPi_sound {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {P A : Ty 0 n} {B : Ty 0 (n + 1)}
    (hP : TyWf S [] Γ P) (h : asPi fin fuel S Γ P = some (A, B)) : TyEq S [] Γ P (.pi A B) := by
  unfold asPi at h
  split at h
  · cases h; exact .refl hP
  · split at h
    · next hN => cases h; exact (extNormTy_sound hSig hN hP).1
    · cases h

theorem asSigma_sound {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {P A : Ty 0 n} {B : Ty 0 (n + 1)}
    (hP : TyWf S [] Γ P) (h : asSigma fin fuel S Γ P = some (A, B)) : TyEq S [] Γ P (.sigma A B) := by
  unfold asSigma at h
  split at h
  · cases h; exact .refl hP
  · split at h
    · next hN => cases h; exact (extNormTy_sound hSig hN hP).1
    · cases h

theorem callTy_sound {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} (t : Tm 0 n) :
    ∀ {T P : Ty 0 n}, HasType S [] Γ t T → callTy fin fuel S Γ t = some P → TyEq S [] Γ P T := by
  fun_induction callTy fin fuel S Γ t with
  | case1 t A =>
      intro T P ht h
      cases h
      exact (ht.inv_ann hSig).2.2
  | case2 f u A B hs ih =>
      intro T P ht h
      obtain ⟨A0, B0, hf0, hu, hEq⟩ := ht.inv_app hSig
      obtain ⟨Q, hQ, hN⟩ := Option.bind_eq_some_iff.mp hs
      have hQT := ih hf0 hQ
      simp only [Option.some.injEq, Ty.tsubst1Fast_eq] at h
      subst h
      obtain ⟨hA, hB⟩ := ((asPi_sound hSig (hQT.tyWfs hSig).1 hN).sym.trans hQT).pi_inj hSig
      exact (hB.tsubst1 ht.ctxWf (.conv hu hA.sym)).trans hEq
  | case3 => intro T P _ h; cases h
  | case4 p A B hs ih =>
      intro T P ht h
      obtain ⟨A0, B0, hp0, hEq⟩ := ht.inv_fst hSig
      obtain ⟨Q, hQ, hN⟩ := Option.bind_eq_some_iff.mp hs
      have hQT := ih hp0 hQ
      cases h
      exact (((asSigma_sound hSig (hQT.tyWfs hSig).1 hN).sym.trans hQT).sigma_inj hSig).1.trans hEq
  | case5 => intro T P _ h; cases h
  | case6 p A B hs ih =>
      intro T P ht h
      obtain ⟨A0, B0, hp0, hEq⟩ := ht.inv_snd hSig
      obtain ⟨Q, hQ, hN⟩ := Option.bind_eq_some_iff.mp hs
      have hQT := ih hp0 hQ
      simp only [Option.some.injEq, Ty.tsubst1Fast_eq] at h
      subst h
      have hS := (asSigma_sound hSig (hQT.tyWfs hSig).1 hN).sym.trans hQT
      exact ((hS.sigma_inj hSig).2.tsubst1 ht.ctxWf (.fst (.conv hp0 hS.sym))).trans hEq
  | case7 => intro T P _ h; cases h
  | case8 => intro T P ht h; exact spineTy_sound hSig _ ht h

theorem sndTy_sound {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {p : Tm 0 n} {T C : Ty 0 n}
    (hp : HasType S [] Γ p T) (h : sndTy fin fuel S Γ p = some C) :
    ∃ A, TyEq S [] Γ (.sigma A C.tshift) T := by
  unfold sndTy at h
  split at h
  · next A B hs =>
      obtain ⟨Q, hQ, hN⟩ := Option.bind_eq_some_iff.mp hs
      have hQT := callTy_sound hSig p hp hQ
      refine ⟨A, ?_⟩
      rw [tryUnshiftTyVar0_sound h]
      exact (extNormTy_sound hSig hN (hQT.tyWfs hSig).1).1.sym.trans hQT
  · cases h

/-! ## Unfolding a call -/

/-- What a step says about the call `t` of type `T`. -/
def HeadStep.Sound (S : Sig) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (T : Ty 0 n) : HeadStep n → Prop
  | .go t' => TmEq S [] Γ t t' T
  | .bind A q v => HasType S [] Γ v A ∧ HasType S [] (.snoc Γ A) q T.tshift ∧
      TmEq S [] Γ t (q.tsubst1 v) T
  | .part | .whole => True

omit hSig in
/-- A step of `t` is a step of `f t`, for a context `f` that respects equality and types. -/
theorem HeadStep.Sound.map {n : Nat} {Γ : Ctx 0 n} {t : Tm 0 n} {T U : Ty 0 n} {f : Tm 0 n → Tm 0 n}
    {g : Tm 0 (n + 1) → Tm 0 (n + 1)} {r : HeadStep n}
    (h : r.Sound S Γ t T)
    (hf : ∀ {t'}, TmEq S [] Γ t t' T → TmEq S [] Γ (f t) (f t') U)
    (hg : ∀ {A q}, TyWf S [] Γ A → HasType S [] (.snoc Γ A) q T.tshift →
      HasType S [] (.snoc Γ A) (g q) U.tshift)
    (hsub : ∀ (q : Tm 0 (n + 1)) (v : Tm 0 n), (g q).tsubst1 v = f (q.tsubst1 v))
    (hwf : ∀ {v A}, HasType S [] Γ v A → TyWf S [] Γ A) :
    (r.map f g).Sound S Γ (f t) U := by
  cases r with
  | go t' => exact hf h
  | bind A q v =>
      obtain ⟨hv, hq, hEq⟩ := h
      exact ⟨hv, hg (hwf hv) hq, by rw [hsub]; exact hf hEq⟩
  | part => trivial
  | whole => trivial

theorem sndTy_eq {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {p : Tm 0 n} {T C : Ty 0 n}
    (ht : HasType S [] Γ (.snd p) T) (hC : sndTy fin fuel S Γ p = some C) : TyEq S [] Γ C T := by
  obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_snd hSig
  obtain ⟨F, hF⟩ := sndTy_sound hSig hp hC
  have h := (hF.sigma_inj hSig).2.tsubst1 ht.ctxWf (.fst (.conv hp hF.sym))
  rw [Ty.tsubst1_tshift] at h
  exact h.trans hEq

/-- If the type of `snd p` does not depend on `fst p`, it is the type of `snd q` for every `q` of the
    type of `p`. -/
theorem hasType_snd_shift {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {p : Tm 0 n} {q : Tm 0 (n + 1)}
    {A P T C : Ty 0 n} (hp : HasType S [] Γ p P) (hC : sndTy fin fuel S Γ p = some C)
    (hq : HasType S [] (.snoc Γ A) q P.tshift) (ht : HasType S [] Γ (.snd p) T) :
    HasType S [] (.snoc Γ A) (.snd q) T.tshift := by
  have hA : TyWf S [] Γ A := by cases hq.ctxWf with | snoc _ h => exact h
  obtain ⟨F, hF⟩ := sndTy_sound hSig hp hC
  have h := HasType.snd (.conv hq (hF.sym.tshift ht.ctxWf hA))
  have hE : (C.tshift.tren (TRen.lift TRen.shift)).tsubst1 (.fst q) = C.tshift := by
    have h0 : C.tshift.tren (TRen.lift TRen.shift) = C.tshift.tshift := by
      rw [Ty.tshift, Ty.tren_comp, Ty.tshift, Ty.tren_comp]; rfl
    rw [h0, Ty.tsubst1_tshift]
  exact .conv (hE ▸ h) ((sndTy_eq hSig ht hC).tshift ht.ctxWf hA)

theorem headStep_sound {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} (t : Tm 0 n) :
    ∀ {T : Ty 0 n}, HasType S [] Γ t T → (headStep fin fuel S Γ t).Sound S Γ t T := by
  have hWf : ∀ {v A}, HasType S [] Γ v A → TyWf S [] Γ A := fun h => h.tyWf hSig
  -- A term equal to `b`, which has the type `A`, is equal to `b` with that annotation.
  have hAnn : ∀ {t b : Tm 0 n} {A T : Ty 0 n}, TmEq S [] Γ t b A → TyEq S [] Γ A T →
      TmEq S [] Γ t (.ann b A) T := fun h hAT =>
    (h.trans (TmEq.ann_beta (hWf (h.hasTypes hSig).2) (h.hasTypes hSig).2).sym).conv hAT
  have hUnann : ∀ {b : Tm 0 n} {A T : Ty 0 n}, HasType S [] Γ (.ann b A) T → TmEq S [] Γ (.ann b A) b T :=
    fun h => (TmEq.ann_beta (h.inv_ann hSig).1 (h.inv_ann hSig).2.1).conv (h.inv_ann hSig).2.2
  -- What typing says about an annotated function that is applied
  have hBeta : ∀ {A P F : Ty 0 n} {b : Tm 0 (n + 1)} {B : Ty 0 (n + 1)} {u : Tm 0 n} {T : Ty 0 n},
      HasType S [] Γ (.app (.ann (.lam A b) P) u) T → asPi fin fuel S Γ P = some (F, B) →
      HasType S [] Γ u A ∧ HasType S [] (.snoc Γ A) b B ∧ TyEq S [] Γ (B.tsubst1 u) T ∧
        TmEq S [] Γ (.app (.ann (.lam A b) P) u) (b.tsubst1 u) (B.tsubst1 u) := by
    intro A P F b B u T ht hP
    obtain ⟨A0, B0, hf, hu, hEq⟩ := ht.inv_app hSig
    obtain ⟨hPwf, hlam, hPT⟩ := hf.inv_ann hSig
    obtain ⟨B', hA, hb, hPi⟩ := hlam.inv_lam hSig
    have hPB := asPi_sound hSig hPwf hP
    obtain ⟨_, hB'⟩ := (hPi.trans hPB).pi_inj hSig
    obtain ⟨hAA0, hBB0⟩ := (hPi.trans hPT).pi_inj hSig
    have hu' : HasType S [] Γ u A := .conv hu hAA0.sym
    have hb' : HasType S [] (.snoc Γ A) b B := .conv hb hB'
    have hB'T := (hBB0.tsubst1 ht.ctxWf hu').trans hEq
    refine ⟨hu', hb', (hB'.sym.tsubst1 ht.ctxWf hu').trans hB'T, ?_⟩
    have h := (TmEq.app_cong ((TmEq.ann_beta hPwf hlam).conv hPi.sym) (.refl hu')).trans
      (TmEq.pi_beta hA hb hu')
    exact h.conv (hB'.tsubst1 ht.ctxWf hu')
  have hFstAnn : ∀ {p : Tm 0 n} {P T : Ty 0 n}, HasType S [] Γ (.fst (.ann p P)) T →
      TmEq S [] Γ (.fst (.ann p P)) (.fst p) T := fun h => tmEq_fst hSig h hUnann
  have hSndAnn : ∀ {p : Tm 0 n} {P T : Ty 0 n}, HasType S [] Γ (.snd (.ann p P)) T →
      TmEq S [] Γ (.snd (.ann p P)) (.snd p) T := fun h => tmEq_snd hSig h hUnann
  fun_induction headStep fin fuel S Γ t with
  | case1 c ls A body u hl =>
      intro T ht
      obtain ⟨decl, hl', hlen, hEq⟩ := ht.inv_const hSig
      rw [hl] at hl'; cases hl'
      simp only [HeadStep.Sound, Tm.closedShiftFast_eq, Ty.closedShiftFast_eq]
      exact hAnn (TmEq.const_delta ht.ctxWf hl hlen) hEq
  | case2 | case3 | case4 | case5 | case6 | case7 | case8 | case9 | case14 | case15 | case17 | case27 | case29 =>
      intro T _; trivial
  | case10 t A' A =>
      intro T ht
      obtain ⟨_, ht', hAT⟩ := ht.inv_ann hSig
      exact hAnn ((hUnann (.conv ht hAT.sym)).trans (hUnann ht')) hAT
  | case11 t A _ ih =>
      intro T ht
      obtain ⟨hA, ht', hAT⟩ := ht.inv_ann hSig
      refine (ih ht').map (U := T) (fun h => (TmEq.ann_cong (.refl hA) h).conv hAT) ?_ ?_ hWf
      · intro A' q hA' hq
        rw [Ty.tshiftFast_eq]
        exact .conv (.ann (hA'.tshift ht.ctxWf hA) hq) (hAT.tshift ht.ctxWf hA')
      · intro q v
        simp only [Ty.tshiftFast_eq, Tm.tsubst1, Tm.tsubst]
        exact congrArg _ (Ty.tsubst1_tshift A v)
  | case12 A b P u F B hP _ =>
      intro T ht
      obtain ⟨_, _, hBT, h⟩ := hBeta ht hP
      simp only [HeadStep.Sound, Tm.tsubst1Fast_eq, Ty.tsubst1Fast_eq]
      exact hAnn h hBT
  | case13 A b P u F B hP _ B0 hB0 =>
      intro T ht
      obtain ⟨hu, hb, hBT, h⟩ := hBeta ht hP
      refine ⟨hu, ?_, hAnn h hBT⟩
      have hB := tryUnshiftTyVar0_sound hB0
      subst hB
      rw [Ty.tsubst1_tshift] at hBT
      exact .conv (.ann (hb.tyWf hSig) hb) (hBT.tshift ht.ctxWf (hWf hu))
  | case16 A b u _ =>
      intro T ht
      simp only [HeadStep.Sound, Tm.tsubst1Fast_eq]
      exact tmEq_app_lam hSig ht
  | case18 f u _ _ ih =>
      intro T ht
      obtain ⟨A0, B0, hf, hu, hEq⟩ := ht.inv_app hSig
      refine (ih hf).map (U := T) (fun h => (TmEq.app_cong h (.refl hu)).conv hEq) ?_ ?_ hWf
      · intro A q hA hq
        have h := HasType.app hq (hu.tshift ht.ctxWf hA)
        rw [Tm.tshiftFast_eq]
        refine .conv h ?_
        have hE : (B0.tsubst1 u).tshift = (B0.tren (TRen.lift TRen.shift)).tsubst1 u.tshift :=
          Ty.tsubst1_tren _ _ _
        exact hE ▸ hEq.tshift ht.ctxWf hA
      · intro q v
        simp only [Tm.tshiftFast_eq, Tm.tsubst1, Tm.tsubst]
        exact congrArg _ (Tm.tsubst1_tshift u v)
  | case19 a b => intro T ht; exact tmEq_fst_pair hSig ht
  | case20 a b P A B hP =>
      intro T ht
      have h1 := hFstAnn ht
      have h := h1.trans (tmEq_fst_pair hSig (h1.hasTypes hSig).2)
      obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_fst hSig
      obtain ⟨hPwf, _, hPT⟩ := hp.inv_ann hSig
      have hAT := (((asSigma_sound hSig hPwf hP).sym.trans hPT).sigma_inj hSig).1.trans hEq
      exact hAnn (h.conv hAT.sym) hAT
  | case21 a b P _ =>
      intro T ht
      have h1 := hFstAnn ht
      exact h1.trans (tmEq_fst_pair hSig (h1.hasTypes hSig).2)
  | case22 p _ _ ih =>
      intro T ht
      obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_fst hSig
      refine (ih hp).map (U := T) (fun h => (TmEq.fst_cong h).conv hEq) ?_ ?_ hWf
      · intro A q hA hq
        exact .conv (.fst hq) (hEq.tshift ht.ctxWf hA)
      · intro q v; rfl
  | case23 a b => intro T ht; exact tmEq_snd_pair hSig ht
  | case24 a b P A B hP =>
      intro T ht
      have h1 := hSndAnn ht
      have h := h1.trans (tmEq_snd_pair hSig (h1.hasTypes hSig).2)
      obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨hPwf, _, hPT⟩ := hp.inv_ann hSig
      have hS := (asSigma_sound hSig hPwf hP).sym.trans hPT
      obtain ⟨_, hBB0⟩ := hS.sigma_inj hSig
      have hp' : HasType S [] Γ (.ann (.pair a b) P) (.sigma A B) := .conv hp hS.sym
      have hFst := HasType.fst hp'
      have hFstEq := (hFstAnn hFst).trans (tmEq_fst_pair hSig ((hFstAnn hFst).hasTypes hSig).2)
      have hBT := (TyEq.tsubst1_cong ht.ctxWf (hBB0.tyWfs hSig).1 hFst hFstEq).sym.trans
        ((hBB0.tsubst1 ht.ctxWf hFst).trans hEq)
      simp only [HeadStep.Sound, Ty.tsubst1Fast_eq]
      exact hAnn (h.conv hBT.sym) hBT
  | case25 a b P _ =>
      intro T ht
      have h1 := hSndAnn ht
      exact h1.trans (tmEq_snd_pair hSig (h1.hasTypes hSig).2)
  | case26 p _ _ A q v hs hC ih =>
      intro T ht
      obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_snd hSig
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hC
      have h := ih hp
      rw [hs] at h
      obtain ⟨hv, hq, hpq⟩ := h
      exact ⟨hv, hasType_snd_shift hSig hp hC hq ht, (TmEq.snd_cong hpq).conv hEq⟩
  | case28 p _ _ hs ih =>
      intro T ht
      obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_snd hSig
      have h := ih hp
      cases hr : headStep fin fuel S Γ p with
      | go t' => rw [hr] at h; exact (TmEq.snd_cong h).conv hEq
      | bind A q v => exact (hs A q v hr).elim
      | part => trivial
      | whole => trivial

theorem callHead_sound {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {first : Bool} : ∀ (k : Nat) {t : Tm 0 n} {T : Ty 0 n},
    HasType S [] Γ t T → (callHead fin fuel S Γ first k t).Sound S Γ t T
  | 0, _, _, _ => trivial
  | k + 1, t, T, ht => by
      have h := headStep_sound hSig (fin := fin) (fuel := fuel) t ht
      -- Going on with a term that `t` equals
      have hGo : ∀ {p' : Tm 0 n}, TmEq S [] Γ t p' T → (callHead fin fuel S Γ first k p').Sound S Γ t T := by
        intro p' h
        have h' := callHead_sound (fin := fin) (fuel := fuel) (first := first) k (h.hasTypes hSig).2
        revert h'
        cases callHead fin fuel S Γ first k p' with
        | go t' => exact fun h' => TmEq.trans h h'
        | bind A q v => exact fun ⟨hv, hq, hEq⟩ => ⟨hv, hq, TmEq.trans h hEq⟩
        | part => exact id
        | whole => exact id
      unfold callHead
      split
      · next p' hs => rw [hs] at h; exact hGo h
      · next A q v hs =>
          rw [hs] at h
          split
          · exact h
          · rw [Tm.tsubst1Fast_eq]; exact hGo h.2.2
      · next r _ _ => exact h

/-- An argument that is bound at the type of the term is the argument substituted. -/
theorem tmEq_bindAt {n : Nat} {Γ : Ctx 0 n} {A C : Ty 0 n} {v : Tm 0 n} {t : Tm 0 (n + 1)}
    (hv : HasType S [] Γ v A) (ht : HasType S [] (.snoc Γ A) t C.tshift) :
    TmEq S [] Γ (bindAt A v t C) (t.tsubst1 v) C := by
  have hA := hv.tyWf hSig
  have hlam := HasType.lam hA ht
  have hann := TmEq.ann_beta (hlam.tyWf hSig) hlam
  have h := (TmEq.app_cong hann (.refl hv)).trans (TmEq.pi_beta hA ht hv)
  rw [Ty.tsubst1_tshift] at h
  rw [bindAt, Ty.tshiftFast_eq]
  exact h

theorem partOfCall_fst {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {p t : Tm 0 n} {T : Ty 0 n}
    (ht : HasType S [] Γ (.fst p) T)
    (h : partOfCall fin fuel S Γ true (callTy fin fuel S Γ (.fst p)) p = .shared t) :
    TmEq S [] Γ (.fst p) t T := by
  obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_fst hSig
  have hs := callHead_sound hSig (fin := fin) (fuel := fuel) (first := true) fuel hp
  unfold partOfCall at h
  split at h
  · next A q v hr =>
      rw [hr] at hs
      obtain ⟨hv, hq, hpq⟩ := hs
      split at h
      · next C hC =>
          split at h
          · cases h
            have hCT := callTy_sound hSig _ ht hC
            have hAC := (hEq.trans hCT.sym).tshift ht.ctxWf (hv.tyWf hSig)
            exact ((TmEq.fst_cong hpq).conv hEq).trans
              ((tmEq_bindAt hSig hv (.conv (.fst hq) hAC)).sym.conv hCT)
          · cases h
      · split at h <;> cases h
  · cases h
  · cases h
  · split at h <;> cases h

theorem partOfCall_snd {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {p t : Tm 0 n} {T : Ty 0 n}
    (ht : HasType S [] Γ (.snd p) T)
    (h : partOfCall fin fuel S Γ false (sndTy fin fuel S Γ p) p = .shared t) :
    TmEq S [] Γ (.snd p) t T := by
  obtain ⟨A0, B0, hp, hEq⟩ := ht.inv_snd hSig
  have hs := callHead_sound hSig (fin := fin) (fuel := fuel) (first := false) fuel hp
  unfold partOfCall at h
  split at h
  · next A q v hr =>
      rw [hr] at hs
      obtain ⟨hv, hq, hpq⟩ := hs
      split at h
      · next C hC =>
          split at h
          · cases h
            have hCT := sndTy_eq hSig ht hC
            have hq' := hasType_snd_shift hSig hp hC hq ht
            exact ((TmEq.snd_cong hpq).conv hEq).trans ((tmEq_bindAt hSig hv
              (.conv hq' (hCT.sym.tshift ht.ctxWf (hv.tyWf hSig)))).sym.conv hCT)
          · cases h
      · split at h <;> cases h
  · cases h
  · cases h
  · split at h <;> cases h

theorem tmEq_partAt {fin : Bool} {fuel n : Nat} {Γ : Ctx 0 n} {C? : Option (Ty 0 n)} {a : Tm 0 n} {T : Ty 0 n}
    (exp : Option (Ty 0 n)) (ha : HasType S [] Γ a T) (hC : ∀ C, C? = some C → TyEq S [] Γ C T) :
    TmEq S [] Γ a (partAt fin fuel S Γ C? a exp) T := by
  unfold partAt
  split
  · next C =>
      split
      · have h := hC C rfl
        have ha' := HasType.conv ha h.sym
        exact (TmEq.ann_beta (ha'.tyWf hSig) ha').sym.conv h
      · exact .refl ha
  · exact .refl ha

end Feijoa.Extract
