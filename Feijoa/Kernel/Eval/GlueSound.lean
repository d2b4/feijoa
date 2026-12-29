import Feijoa.Syntax.FastSubst
import Feijoa.Kernel.Eval.SideSound

/-!
# Soundness of comparing the annotations of `unglue` and `glueTm` (`Feijoa.Kernel.Eval.GlueSound`)

If the weak-head normalizers `wTy` and `wTm` give judgmentally equal types and terms, then
`normTyWith` gives an equal type, `sameEquivWith` finds only joinable equivalences, and an `unglue`
computes on a `glueTm` that `sameGlueWith` accepts (`sameGlueWith_beta`).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-- `wTy` gives judgmentally equal types. -/
def WhnfTySound (S : Sig)
    (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A A' : Ty d n}, TyWf S Φ Γ A →
    wTy Φ Γ A = .ok A' → TyEq S Φ Γ A A' ∧ TyWf S Φ Γ A'

/-- `wTm` gives judgmentally equal terms. -/
def WhnfTmSound (S : Sig)
    (wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)) : Prop :=
  ∀ {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t t' : Tm d n} {T : Ty d n}, HasType S Φ Γ t T →
    wTm Φ Γ t = .ok t' → TmEq S Φ Γ t t' T ∧ HasType S Φ Γ t' T

theorem normTyWith_sound {S : Sig}
    {wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : WhnfTySound S wTy) (hTm : WhnfTmSound S wTm) :
    ∀ (fuel : Nat) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {A N : Ty d n},
      TyWf S Φ Γ A → normTyWith wTy wTm fuel Φ Γ A = .ok N → TyEq S Φ Γ A N
  | 0, _, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, d, n, Φ, Γ, A, N, hA, h => by
      have ih := @normTyWith_sound S _ _ hTy hTm fuel
      simp only [normTyWith, Ctx.dshiftFast_eq, FaceCtx.dshiftFast_eq, Ty.tshiftFast_eq] at h
      obtain ⟨A', hA', h⟩ := CheckOutcome.bind_ok h
      obtain ⟨hEq, hwf⟩ := hTy hA hA'
      refine hEq.trans ?_
      split at h
      · next op A1 =>
          obtain ⟨A1', h1, h⟩ := CheckOutcome.bind_ok h
          cases h
          cases op with
          | list => exact .list (ih hwf.inv_list h1)
          | susp => exact .susp (ih hwf.inv_susp h1)
          | trunc => exact .trunc (ih hwf.inv_trunc h1)
      · obtain ⟨A1', h1, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨B1', h2, h⟩ := CheckOutcome.bind_ok h
        cases h
        exact .sum (ih hwf.inv_sum.1 h1) (ih hwf.inv_sum.2 h2)
      · next op A1 B1 =>
          obtain ⟨A1', h1, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨B1', h2, h⟩ := CheckOutcome.bind_ok h
          cases h
          cases op with
          | pi => exact .pi hwf.inv_pi.1 (ih hwf.inv_pi.1 h1) (ih hwf.inv_pi.2 h2)
          | sigma => exact .sigma hwf.inv_sigma.1 (ih hwf.inv_sigma.1 h1) (ih hwf.inv_sigma.2 h2)
      · obtain ⟨A1', h1, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨a0', h2, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨a1', h3, h⟩ := CheckOutcome.bind_ok h
        cases h
        obtain ⟨hA1, h0, h1'⟩ := hwf.inv_pathP
        exact .pathP (ih hA1 h1) (hTm h0 h2).1 (hTm h1' h3).1
      · obtain ⟨A1', h1, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨a0', h2, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨a1', h3, h⟩ := CheckOutcome.bind_ok h
        cases h
        obtain ⟨hA1, h0, h1'⟩ := hwf.inv_id
        exact .id (ih hA1 h1) (hTm h0 h2).1 (hTm h1' h3).1
      · next φ T e B =>
          obtain ⟨T', h1, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨e', h2, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨B', h3, h⟩ := CheckOutcome.bind_ok h
          cases h
          obtain ⟨hT, hB, he⟩ := hwf.inv_glue
          exact .glue_cong (CofEq.refl Φ φ) (ih hT h1) (ih hB h3) (hTm he h2).1
      · obtain ⟨A1', h1, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨R', h2, h⟩ := CheckOutcome.bind_ok h
        cases h
        exact .quot hwf.inv_quot.1 (ih hwf.inv_quot.1 h1) (ih hwf.inv_quot.2 h2)
      · obtain ⟨A1', h1, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨B1', h2, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨C1', h3, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨f', h4, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨g', h5, h⟩ := CheckOutcome.bind_ok h
        cases h
        obtain ⟨hA1, hB1, hC1, hf, hg⟩ := hwf.inv_pushout
        exact .pushout (ih hA1 h1) (ih hB1 h2) (ih hC1 h3) (hTm hf h4).1 (hTm hg h5).1
      · cases h; exact .refl hwf
      · cases h; exact .refl hwf

/-- Terms that are joinable on each disjunct are joinable on the disjunction, by a `split`. -/
theorem Joinable.cor {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {t u : Tm d n}
    (h1 : Joinable S (φ1 :: Φ) Γ t u) (h2 : Joinable S (φ2 :: Φ) Γ t u) :
    Joinable S (.cor φ1 φ2 :: Φ) Γ t u := by
  obtain ⟨w1, ht1, hu1⟩ := h1
  obtain ⟨w2, ht2, hu2⟩ := h2
  have key : ∀ {v : Tm d n} {T : Ty d n}, HasType S (.cor φ1 φ2 :: Φ) Γ v T →
      TmEq S (φ1 :: Φ) Γ v w1 T → TmEq S (φ2 :: Φ) Γ v w2 T →
      TmEq S (.cor φ1 φ2 :: Φ) Γ v (.split φ1 w1 φ2 w2) T := by
    intro v T hv e1 e2
    obtain ⟨hs, s1, s2⟩ := split_faces (hv.tyWf hSig) (e1.hasTypes hSig).2 (e2.hasTypes hSig).2
      ((e1.faceCut (FaceEntails.tail _ _).cons).sym.trans (e2.faceCons φ1))
    exact tmEq_of_faces hv hs (e1.trans s1) (e2.trans s2)
  exact ⟨.split φ1 w1 φ2 w2,
    fun _ h => key h (ht1 _ (h.faceCut (faceEntails_left Φ φ1 φ2)))
      (ht2 _ (h.faceCut (faceEntails_right Φ φ1 φ2))),
    fun _ h => key h (hu1 _ (h.faceCut (faceEntails_left Φ φ1 φ2)))
      (hu2 _ (h.faceCut (faceEntails_right Φ φ1 φ2)))⟩

theorem sameOnFace_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ {Ψ : FaceCtx d} {t t' : Tm d n} {T : Ty d n}, HasType S Ψ Γ t T → w Ψ t = .ok t' →
      TmEq S Ψ Γ t t' T ∧ HasType S Ψ Γ t' T) {e e' : Tm d n} :
    ∀ {φ : Cof d}, sameOnFace w Φ e e' φ = .ok true → Joinable S (φ :: Φ) Γ e e'
  | .cor φ1 φ2, h => by
      simp only [sameOnFace] at h
      obtain ⟨ok, h1, h⟩ := CheckOutcome.bind_ok h
      cases ok with
      | false => cases h
      | true => exact Joinable.cor hSig (sameOnFace_sound hSig hw h1) (sameOnFace_sound hSig hw h)
  | .ceq _ _, h | .cand _ _, h | .call _, h => by
      simp only [sameOnFace] at h
      split at h
      · next hb => exact .of_bot hSig (entailsDec_sound _ .cbot hb) _ _
      · obtain ⟨v, hv, h⟩ := CheckOutcome.bind_ok h
        obtain ⟨v', hv', h⟩ := CheckOutcome.bind_ok h
        injection h with h
        rw [Tm.beqFast_eq] at h
        cases of_decide_eq_true h
        exact ⟨v, fun _ ht => (hw ht hv).1, fun _ ht => (hw ht hv').1⟩

theorem sameEquivWith_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)}
    (hw : ∀ {Ψ : FaceCtx d} {t t' : Tm d n} {T : Ty d n}, HasType S Ψ Γ t T → w Ψ t = .ok t' →
      TmEq S Ψ Γ t t' T ∧ HasType S Ψ Γ t' T) {φ φ' : Cof d} {e e' : Tm d n}
    (h : sameEquivWith w Φ φ e φ' e' = .ok true) :
    CofEq Φ φ φ' ∧ Joinable S (φ :: Φ) Γ e e' := by
  unfold sameEquivWith at h
  split at h
  · next hφ =>
      refine ⟨cofEqDec_sound Φ φ φ' hφ, ?_⟩
      split at h
      · next he => subst he; exact .refl _
      · exact sameOnFace_sound hSig hw h
  · cases h

/-- An `unglue` computes on a `glueTm` whose annotations `sameGlueWith` accepts. -/
theorem sameGlueWith_beta {S : Sig} (hSig : SigWf S)
    {wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : WhnfTySound S wTy) (hTm : WhnfTmSound S wTm) {fuel : Nat}
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ φ' : Cof d} {e e' t a : Tm d n} {U B B' T : Ty d n}
    (h : sameGlueWith wTy wTm fuel Φ Γ φ e B φ' e' B' = .ok true)
    (ht : HasType S Φ Γ (.unglue φ e B (.glueTm φ' U e' B' t a)) T) :
    TmEq S Φ Γ (.unglue φ e B (.glueTm φ' U e' B' t a)) a T := by
  obtain ⟨_, _, hB, _, hg, _⟩ := ht.inv_unglue hSig
  have hB' := (hg.inv_glueTm hSig).2.1
  unfold sameGlueWith at h
  split at h
  · next hs =>
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact .unglue_beta_of_joinable hSig (CofEq.refl Φ φ) (.refl hB) (.refl e) ht
  · obtain ⟨ok, he, h⟩ := CheckOutcome.bind_ok h
    cases ok with
    | false => cases h
    | true =>
        obtain ⟨hφ, hj⟩ := sameEquivWith_sound hSig (Γ := Γ) (fun hm h => hTm hm h) he
        refine .unglue_beta_of_joinable hSig hφ ?_ hj ht
        simp only [↓reduceIte] at h
        split at h
        · next hs => subst hs; exact .refl hB
        · obtain ⟨N, hN, h⟩ := CheckOutcome.bind_ok h
          obtain ⟨N', hN', h⟩ := CheckOutcome.bind_ok h
          injection h with h
          rw [Ty.beqFast_eq] at h
          cases of_decide_eq_true h
          exact (normTyWith_sound hTy hTm fuel hB hN).trans (normTyWith_sound hTy hTm fuel hB' hN').sym

/-- If `ifSameGlue` takes the branch `yes`, then the `unglue` computes on the `glueTm`. -/
theorem ifSameGlue_beta [cmp : GlueCmp] {α : Type} {S : Sig} (hSig : SigWf S)
    {wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (hTy : WhnfTySound S wTy) (hTm : WhnfTmSound S wTm) {fuel : Nat}
    {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {φ φ' : Cof d} {e e' t a : Tm d n} {U B B' T : Ty d n}
    {yes no : Unit → CheckOutcome α} {r : α}
    (h : ifSameGlue wTy wTm fuel Φ Γ φ e B φ' e' B' yes no = .ok r)
    (ht : HasType S Φ Γ (.unglue φ e B (.glueTm φ' U e' B' t a)) T) :
    (TmEq S Φ Γ (.unglue φ e B (.glueTm φ' U e' B' t a)) a T ∧ yes () = .ok r) ∨ no () = .ok r := by
  unfold ifSameGlue at h
  split at h
  · split at h
    · next hs => exact .inl ⟨sameGlueWith_beta hSig hTy hTm (fuel := fuel) (ite_eq_left hs) ht, h⟩
    · exact .inr h
  · obtain ⟨ok, hs, h⟩ := CheckOutcome.bind_ok h
    cases ok with
    | true => exact .inl ⟨sameGlueWith_beta hSig hTy hTm hs ht, h⟩
    | false => exact .inr h

end Feijoa.Kernel
