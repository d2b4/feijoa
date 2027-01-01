import Feijoa.Rules
import Feijoa.Kernel.Cof
import Feijoa.Kernel.Eval.Base

/-!
# Soundness of normalizing a side face by face (`Feijoa.Kernel.Eval.SideSound`)

`whnfSideWith_sound`: if the normalizer `w` gives judgmentally equal terms, so does
`whnfSideWith w`. The step that joins the results of two faces is `joinData_sound`.
-/

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-- `natCanon` keeps a term's meaning (`natLit_zero`, `natLit_succ`). -/
theorem natCanon_sound {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {t : Tm d n}
    (ht : HasType S Φ Γ t .nat) :
    TmEq S Φ Γ t (natCanon t) .nat ∧ HasType S Φ Γ (natCanon t) .nat := by
  have hΓ := ht.ctxWf
  unfold natCanon
  split
  · exact ⟨.natLit_zero hΓ, .zero hΓ⟩
  · rename_i k; exact ⟨.natLit_succ k hΓ, .succ (.natLit k hΓ)⟩
  · exact ⟨.refl ht, ht⟩

/-- The types that a `DataKind` stands for. -/
def DataKind.Fits {d n : Nat} : DataKind → Ty d n → Prop
  | .bool, T => T = .bool
  | .nat, T => T = .nat
  | .sum, T => ∃ A B, T = .sum A B
  | .list, T => ∃ A, T = .list A

/-- Two terms agree on `φ1 ∨ φ2` when they agree on each disjunct. -/
theorem tmEq_of_faces {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {t u : Tm d n} {A : Ty d n}
    (ht : HasType S (.cor φ1 φ2 :: Φ) Γ t A) (hu : HasType S (.cor φ1 φ2 :: Φ) Γ u A)
    (h1 : TmEq S (φ1 :: Φ) Γ t u A) (h2 : TmEq S (φ2 :: Φ) Γ t u A) :
    TmEq S (.cor φ1 φ2 :: Φ) Γ t u A :=
  .split (.hyp (.head _)) ht hu (h1.faceCut (FaceEntails.tail _ _).cons)
    (h2.faceCut (FaceEntails.tail _ _).cons)

/-- A disjunct entails the disjunction. -/
theorem faceEntails_left {d : Nat} (Φ : FaceCtx d) (φ1 φ2 : Cof d) :
    FaceEntails (φ1 :: Φ) (.cor φ1 φ2 :: Φ)
  | _, .head _ => .or_l (.hyp (.head _))
  | _, .tail _ h => .hyp (.tail _ h)

theorem faceEntails_right {d : Nat} (Φ : FaceCtx d) (φ1 φ2 : Cof d) :
    FaceEntails (φ2 :: Φ) (.cor φ1 φ2 :: Φ)
  | _, .head _ => .or_r (.hyp (.head _))
  | _, .tail _ h => .hyp (.tail _ h)

/-- `split φ1 a φ2 b` is well typed on `φ1 ∨ φ2`, and is `a` on `φ1` and `b` on `φ2`. -/
theorem split_faces {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {φ1 φ2 : Cof d} {a b : Tm d n} {A : Ty d n} (hA : TyWf S (.cor φ1 φ2 :: Φ) Γ A)
    (ha : HasType S (φ1 :: Φ) Γ a A) (hb : HasType S (φ2 :: Φ) Γ b A)
    (hab : TmEq S (φ1 :: φ2 :: Φ) Γ a b A) :
    HasType S (.cor φ1 φ2 :: Φ) Γ (.split φ1 a φ2 b) A ∧
      TmEq S (φ1 :: Φ) Γ a (.split φ1 a φ2 b) A ∧
      TmEq S (φ2 :: Φ) Γ b (.split φ1 a φ2 b) A := by
  have w1 : ∀ ψ : Cof d, HasType S (φ1 :: ψ :: Φ) Γ a A := fun ψ =>
    ha.faceCut (FaceEntails.tail _ _).cons
  have w2 : ∀ ψ : Cof d, HasType S (φ2 :: ψ :: Φ) Γ b A := fun ψ =>
    hb.faceCut (FaceEntails.tail _ _).cons
  have w12 : ∀ ψ : Cof d, TmEq S (φ1 :: φ2 :: ψ :: Φ) Γ a b A := fun ψ =>
    hab.faceCut (FaceEntails.tail _ _).cons.cons
  exact ⟨.split (.hyp (.head _)) hA (w1 _) (w2 _) (w12 _),
    (TmEq.split_l (.hyp (.head _)) (hA.faceCut (faceEntails_left Φ φ1 φ2)) (w1 _) (w2 _) (w12 _)).sym,
    (TmEq.split_r (.hyp (.head _)) (hA.faceCut (faceEntails_right Φ φ1 φ2)) (w1 _) (w2 _) (w12 _)).sym⟩

private theorem sameNatLit_eq {d n : Nat} {t1 t2 : Tm d n} (h : sameNatLit t1 t2 = true) :
    ∃ k, t1 = .natLit k ∧ t2 = .natLit k := by
  unfold sameNatLit at h
  split at h
  · split at h
    · cases Nat.eq_of_beq_eq_true h; exact ⟨_, rfl, rfl⟩
    · cases h
  · cases h

/-- What `joinData` returns is the side it was computed from: a term that is `t1` on `φ1` and `t2`
    on `φ2` is `t` on `φ1 ∨ φ2`. -/
theorem joinData_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {k : DataKind} {φ1 φ2 : Cof d} {u t1 t2 t : Tm d n} {T : Ty d n} (hT : k.Fits T)
    (hu : HasType S (.cor φ1 φ2 :: Φ) Γ u T)
    (h1 : TmEq S (φ1 :: Φ) Γ u t1 T) (h2 : TmEq S (φ2 :: Φ) Γ u t2 T)
    (h : joinData φ1 t1 φ2 t2 k = some t) :
    TmEq S (.cor φ1 φ2 :: Φ) Γ u t T := by
  have hΓ := hu.ctxWf
  have hov : ∀ {v1 v2 : Tm d n}, TmEq S (φ1 :: Φ) Γ u v1 T → TmEq S (φ2 :: Φ) Γ u v2 T →
      TmEq S (φ1 :: φ2 :: Φ) Γ v1 v2 T := fun e1 e2 =>
    (e1.faceCut (FaceEntails.tail _ _).cons).sym.trans (e2.faceCons φ1)
  cases k with
  | bool =>
      cases hT
      simp only [joinData] at h
      split at h
      · split at h <;> cases h
        exact tmEq_of_faces hu (.true hΓ) h1 h2
      · split at h <;> cases h
        exact tmEq_of_faces hu (.false hΓ) h1 h2
      · cases h
  | nat =>
      cases hT
      simp only [joinData] at h
      split at h
      · next hlit =>
          cases h
          obtain ⟨j, rfl, rfl⟩ := sameNatLit_eq hlit
          exact tmEq_of_faces hu (.natLit j hΓ) h1 h2
      · have c1 := h1.trans (natCanon_sound (h1.hasTypes hSig).2).1
        have c2 := h2.trans (natCanon_sound (h2.hasTypes hSig).2).1
        split at h
        · next e1 =>
            rw [e1] at c1
            split at h
            · next e2 =>
                rw [e2] at c2; cases h
                exact tmEq_of_faces hu (.zero hΓ) c1 c2
            · cases h
        · next a e1 =>
            rw [e1] at c1
            split at h
            · next b e2 =>
                rw [e2] at c2; cases h
                obtain ⟨hs, e1', e2'⟩ := split_faces (.nat hΓ) ((c1.hasTypes hSig).2.inv_succ hSig).1
                  ((c2.hasTypes hSig).2.inv_succ hSig).1 (TmEq.succ_inj hSig (hov c1 c2))
                exact tmEq_of_faces hu (.succ hs) (c1.trans (.succ_cong e1')) (c2.trans (.succ_cong e2'))
            · cases h
        · cases h
  | sum =>
      obtain ⟨A, B, rfl⟩ := hT
      obtain ⟨hA, hB⟩ := (hu.tyWf hSig).inv_sum
      have hA1 := hA.faceCut (faceEntails_left Φ φ1 φ2)
      have hA2 := hA.faceCut (faceEntails_right Φ φ1 φ2)
      have hB1 := hB.faceCut (faceEntails_left Φ φ1 φ2)
      have hB2 := hB.faceCut (faceEntails_right Φ φ1 φ2)
      simp only [joinData] at h
      split at h
      · split at h <;> cases h
        obtain ⟨_, _, _, _, ha, ea⟩ := (h1.hasTypes hSig).2.inv_inl hSig
        obtain ⟨_, _, _, _, hb, eb⟩ := (h2.hasTypes hSig).2.inv_inl hSig
        obtain ⟨hs, e1, e2⟩ := split_faces hA (.conv ha (ea.sum_inj hSig).1)
          (.conv hb (eb.sum_inj hSig).1) (TmEq.inl_inj hSig (hov h1 h2))
        exact tmEq_of_faces hu (.inl hA hB hs) (h1.trans (.inl_cong hA1 hB1 e1))
          (h2.trans (.inl_cong hA2 hB2 e2))
      · split at h <;> cases h
        obtain ⟨_, _, _, _, ha, ea⟩ := (h1.hasTypes hSig).2.inv_inr hSig
        obtain ⟨_, _, _, _, hb, eb⟩ := (h2.hasTypes hSig).2.inv_inr hSig
        obtain ⟨hs, e1, e2⟩ := split_faces hB (.conv ha (ea.sum_inj hSig).2)
          (.conv hb (eb.sum_inj hSig).2) (TmEq.inr_inj hSig (hov h1 h2))
        exact tmEq_of_faces hu (.inr hA hB hs) (h1.trans (.inr_cong hA1 hB1 e1))
          (h2.trans (.inr_cong hA2 hB2 e2))
      · cases h
  | list =>
      obtain ⟨A, rfl⟩ := hT
      have hA := (hu.tyWf hSig).inv_list
      simp only [joinData] at h
      split at h
      · split at h <;> cases h
        exact tmEq_of_faces hu (.nil hA) h1 h2
      · split at h <;> cases h
        obtain ⟨_, _, hh1, hl1, e1⟩ := (h1.hasTypes hSig).2.inv_cons hSig
        obtain ⟨_, _, hh2, hl2, e2⟩ := (h2.hasTypes hSig).2.inv_cons hSig
        obtain ⟨hh, eh1, eh2⟩ := split_faces hA (.conv hh1 e1.list_inj) (.conv hh2 e2.list_inj)
          (TmEq.cons_inj_head hSig (hov h1 h2))
        obtain ⟨hl, el1, el2⟩ := split_faces (.list hA) (.conv hl1 e1) (.conv hl2 e2)
          (TmEq.cons_inj_tail hSig (hov h1 h2))
        exact tmEq_of_faces hu (.cons hh hl) (h1.trans (.cons_cong eh1 el1))
          (h2.trans (.cons_cong eh2 el2))
      · cases h

/-- A disjunction whose left side cannot hold entails its right side. -/
private theorem faceEntails_of_left_bot {d : Nat} {Φ : FaceCtx d} {φ1 φ2 : Cof d}
    (h : CofEntails (φ1 :: Φ) .cbot) : FaceEntails (.cor φ1 φ2 :: Φ) (φ2 :: Φ)
  | _, .head _ => .or_elim (.absurd (h.cut_all (FaceEntails.tail _ _).cons)) (.hyp (.head _))
      (.hyp (.head _))
  | _, .tail _ h => .hyp (.tail _ h)

private theorem faceEntails_of_right_bot {d : Nat} {Φ : FaceCtx d} {φ1 φ2 : Cof d}
    (h : CofEntails (φ2 :: Φ) .cbot) : FaceEntails (.cor φ1 φ2 :: Φ) (φ1 :: Φ)
  | _, .head _ => .or_elim (.hyp (.head _)) (.absurd (h.cut_all (FaceEntails.tail _ _).cons))
      (.hyp (.head _))
  | _, .tail _ h => .hyp (.tail _ h)

theorem whnfFacesWith_sound {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ₀ Φ : FaceCtx d} {Γ : Ctx d n}
    {w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)} {T : Ty d n}
    (hw : ∀ {Ψ : FaceCtx d} {t t' : Tm d n}, HasType S Ψ Γ t T → w Ψ t = .ok t' →
      TmEq S Ψ Γ t t' T ∧ HasType S Ψ Γ t' T)
    {all : Bool} {k : DataKind} (hT : k.Fits T) {u u' : Tm d n} :
    ∀ {φ : Cof d} {v : Tm d n}, HasType S (φ :: Φ) Γ u T →
      whnfFacesWith w all k Φ₀ Φ u u' φ = .ok (some v) → TmEq S (φ :: Φ) Γ u v T
  | .cor φ1 φ2, v, hu, h => by
      have ih1 := fun {v} => whnfFacesWith_sound hSig hw hT (all := all) (Φ₀ := Φ₀) (u' := u') (v := v)
        (hu.faceCut (faceEntails_left Φ φ1 φ2))
      have ih2 := fun {v} => whnfFacesWith_sound hSig hw hT (all := all) (Φ₀ := Φ₀) (u' := u') (v := v)
        (hu.faceCut (faceEntails_right Φ φ1 φ2))
      simp only [whnfFacesWith] at h
      split at h
      · next hb => exact (ih2 h).faceCut (faceEntails_of_left_bot (entailsDec_sound _ .cbot hb))
      · split at h
        · next hb => exact (ih1 h).faceCut (faceEntails_of_right_bot (entailsDec_sound _ .cbot hb))
        · obtain ⟨o1, h1, h⟩ := CheckOutcome.bind_ok h
          cases o1 with
          | none => cases h
          | some u1 =>
              obtain ⟨o2, h2, h⟩ := CheckOutcome.bind_ok h
              cases o2 with
              | none => cases h
              | some u2 =>
                  injection h with h
                  exact joinData_sound hSig hT hu (ih1 h1) (ih2 h2) h
  | .ceq _ _, v, hu, h | .cand _ _, v, hu, h | .call _, v, hu, h => by
      simp only [whnfFacesWith] at h
      split at h
      · obtain ⟨v', hv, h⟩ := CheckOutcome.bind_ok h
        injection h with h
        split at h <;> cases h
        exact (hw hu hv).1
      · cases h

theorem cofNf_mapCases_call {d : Nat} (φ : Cof (d + 1)) :
    cofNf (mapCases .call φ) = keepDown0 (cofNf φ) := by
  match φ with
  | .cor φ1 φ2 =>
      rw [mapCases, cofNf_cor, cofNf_cor, cofNf_mapCases_call φ1, cofNf_mapCases_call φ2]
      simp only [keepDown0_eq, List.filter_append, List.map_append]
  | .ceq _ _ | .cand _ _ | .call _ => rfl

/-- `cofCases φ` holds on the same faces as `φ`: the two have the same normal form. -/
theorem cofNf_cofCases {d : Nat} : ∀ φ : Cof d, cofNf (cofCases φ) = cofNf φ
  | .cor φ1 φ2 => by rw [cofCases, cofNf_cor, cofNf_cor, cofNf_cofCases φ1, cofNf_cofCases φ2]
  | .call φ => by rw [cofCases, cofNf_mapCases_call, cofNf_cofCases φ, cofNf_call, keepDown0_eq]
  | .ceq _ _ | .cand _ _ => rfl

theorem cofCases_entails {d : Nat} (φ : Cof d) (Φ : FaceCtx d) :
    FaceEntails (φ :: Φ) (cofCases φ :: Φ) ∧ FaceEntails (cofCases φ :: Φ) (φ :: Φ) := by
  constructor
  · intro ψ h
    cases h with
    | head => exact (cofNf_equiv _ _).2 (cofNf_cofCases φ ▸ (cofNf_equiv φ _).1 (.hyp (.head _)))
    | tail _ h => exact .hyp (.tail _ h)
  · intro ψ h
    cases h with
    | head =>
        exact (cofNf_equiv _ _).2 (cofNf_cofCases φ ▸ (cofNf_equiv (cofCases φ) _).1 (.hyp (.head _)))
    | tail _ h => exact .hyp (.tail _ h)

/-- Normalizing a side face by face gives a judgmentally equal side. -/
theorem whnfSideWith_sound [cmp : GlueCmp] {S : Sig} (hSig : SigWf S) {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n}
    {w : FaceCtx d → Tm d n → CheckOutcome (Tm d n)} {T : Ty d n}
    (hw : ∀ {Ψ : FaceCtx d} {t t' : Tm d n}, HasType S Ψ Γ t T → w Ψ t = .ok t' →
      TmEq S Ψ Γ t t' T ∧ HasType S Ψ Γ t' T)
    {k : DataKind} (hT : k.Fits T) {φ : Cof d} {u u' : Tm d n} (hu : HasType S (φ :: Φ) Γ u T)
    (h : whnfSideWith w k Φ u φ = .ok u') :
    TmEq S (φ :: Φ) Γ u u' T ∧ HasType S (φ :: Φ) Γ u' T := by
  unfold whnfSideWith at h
  obtain ⟨v, hv, h⟩ := CheckOutcome.bind_ok h
  have hv' := hw hu hv
  have hc : FaceEntails (φ :: Φ) ((if cmp.glue.triesAll then cofCases φ else φ) :: Φ) ∧
      FaceEntails ((if cmp.glue.triesAll then cofCases φ else φ) :: Φ) (φ :: Φ) := by
    split
    · exact cofCases_entails φ Φ
    · exact ⟨fun _ h => .hyp h, fun _ h => .hyp h⟩
  generalize (if cmp.glue.triesAll then cofCases φ else φ) = ψ at h hc
  split at h
  · split at h
    · cases h; exact hv'
    · obtain ⟨o, ho, h⟩ := CheckOutcome.bind_ok h
      cases h
      cases o with
      | none => exact hv'
      | some t =>
          have ht := (whnfFacesWith_sound hSig hw hT (hu.faceCut hc.2) ho).faceCut hc.1
          exact ⟨ht, (ht.hasTypes hSig).2⟩
  · cases h; exact hv'

end Feijoa.Kernel
