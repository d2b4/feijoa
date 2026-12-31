import Feijoa.Extract.Residualize.ExtRel

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! # Two shapes of one type

The type of a proof can be written as a recursion on a number, such as `leq n m`. Its shape is `erased`, and with
zero for `n` it evaluates to `Unit`, with the shape `unit`. In a part of a sum or a list, programs hold the unit value
in both cases. So a term has the same values at both shapes (`ExtRelSh.agrees`). -/

/-- The closed type `A` has the form that the shape says. -/
def HasShape (S : Sig) : Ty 0 0 → EShape → Prop
  | _, .erased | _, .bool | _, .nat => True
  | A, .unit => TyEq S [] .nil A .unit
  | A, .sum s1 s2 => ∃ A1 A2, TyEq S [] .nil A (.sum A1 A2) ∧ HasShape S A1 s1 ∧ HasShape S A2 s2
  | A, .list s => ∃ A1, TyEq S [] .nil A (.list A1) ∧ HasShape S A1 s
  | A, .sigL s1 => ∃ A1 A2, TyEq S [] .nil A (.sigma A1 A2) ∧ HasShape S A1 s1
  | A, .sigR s2 =>
      ∃ A1 A2, TyEq S [] .nil A (.sigma A1 A2) ∧ ∀ u, HasType S [] .nil u A1 → HasShape S (A2.tsubst1 u) s2
  | A, .sigB s1 s2 =>
      ∃ A1 A2, TyEq S [] .nil A (.sigma A1 A2) ∧ HasShape S A1 s1 ∧
        ∀ u, HasType S [] .nil u A1 → HasShape S (A2.tsubst1 u) s2
  | A, .piDrop s2 =>
      ∃ A1 A2, TyEq S [] .nil A (.pi A1 A2) ∧ ∀ u, HasType S [] .nil u A1 → HasShape S (A2.tsubst1 u) s2
  | A, .piKeep s1 s2 =>
      ∃ A1 A2, TyEq S [] .nil A (.pi A1 A2) ∧ HasShape S A1 s1 ∧
        ∀ u, HasType S [] .nil u A1 → HasShape S (A2.tsubst1 u) s2

theorem HasShape.conv {S : Sig} {A B : Ty 0 0} (hAB : TyEq S [] .nil A B) :
    ∀ {s : EShape}, HasShape S A s → HasShape S B s
  | .erased, _ | .bool, _ | .nat, _ => trivial
  | .unit, h => hAB.sym.trans h
  | .sum _ _, ⟨A1, A2, h, hr⟩ | .sigL _, ⟨A1, A2, h, hr⟩ | .sigR _, ⟨A1, A2, h, hr⟩ | .sigB _ _, ⟨A1, A2, h, hr⟩
  | .piDrop _, ⟨A1, A2, h, hr⟩ | .piKeep _ _, ⟨A1, A2, h, hr⟩ => ⟨A1, A2, hAB.sym.trans h, hr⟩
  | .list _, ⟨A1, h, hr⟩ => ⟨A1, hAB.sym.trans h, hr⟩

/-- A type has its own shape, whatever closed terms are put for its variables. -/
theorem hasShape_eraseShape {S : Sig} (hSig : SigWf S) {n : Nat} : ∀ (A : Ty 0 n) (γ : TSub 0 0 n),
    TyWf S [] .nil (A.tsubst γ) → HasShape S (A.tsubst γ) (eraseShape A)
  | .empty, _, _ | .pathP _ _ _, _, _ | .u _, _, _ | .el _, _, _ | .glue _ _ _ _, _, _ | .s1, _, _
  | .trunc _, _, _ | .id _ _ _, _, _ | .quot _ _, _, _ | .pushout _ _ _ _ _, _, _ | .bool, _, _ | .nat, _, _ => trivial
  | .unit, _, h => .refl h
  | .sum A B, γ, h => by
      obtain ⟨hA, hB⟩ := tyWf_inv_sum h
      exact ⟨_, _, .refl h, hasShape_eraseShape hSig A γ hA, hasShape_eraseShape hSig B γ hB⟩
  | .list A, γ, h => ⟨_, .refl h, hasShape_eraseShape hSig A γ h.inv_list⟩
  | .sigma A B, γ, h => by
      obtain ⟨hA, hB⟩ := tyWf_inv_sigma h
      have h1 := hasShape_eraseShape hSig A γ hA
      have h2 : ∀ u, HasType S [] .nil u (A.tsubst γ) →
          HasShape S ((B.tsubst (TSub.lift γ)).tsubst1 u) (eraseShape B) := fun u hu => by
        rw [← ty_tsubst_cons]
        exact hasShape_eraseShape hSig B (TSub.cons u γ) (by rw [ty_tsubst_cons]; exact hB.tsubst1 .nil hu)
      unfold eraseShape
      by_cases e1 : eraseShape A = .erased <;> by_cases e2 : eraseShape B = .erased
      · simp only [e1, e2, ↓reduceIte]; trivial
      · simp only [e1, e2, ↓reduceIte]; exact ⟨_, _, .refl h, h2⟩
      · simp only [e1, e2, ↓reduceIte]; exact ⟨_, _, .refl h, h1⟩
      · simp only [e1, e2, ↓reduceIte]; exact ⟨_, _, .refl h, h1, h2⟩
  | .pi A B, γ, h => by
      obtain ⟨hA, hB⟩ := tyWf_inv_pi h
      have h1 := hasShape_eraseShape hSig A γ hA
      have h2 : ∀ u, HasType S [] .nil u (A.tsubst γ) →
          HasShape S ((B.tsubst (TSub.lift γ)).tsubst1 u) (eraseShape B) := fun u hu => by
        rw [← ty_tsubst_cons]
        exact hasShape_eraseShape hSig B (TSub.cons u γ) (by rw [ty_tsubst_cons]; exact hB.tsubst1 .nil hu)
      unfold eraseShape
      by_cases e1 : eraseShape A = .erased <;> by_cases e2 : eraseShape B = .erased
      · simp only [e2, ↓reduceIte]; trivial
      · simp only [e1, e2, ↓reduceIte]; exact ⟨_, _, .refl h, h2⟩
      · simp only [e2, ↓reduceIte]; trivial
      · simp only [e1, e2, ↓reduceIte]; exact ⟨_, _, .refl h, h1, h2⟩

theorem EShape.agrees_toIR : ∀ {s s' : EShape} {b : Bool}, s.agrees b s' = true →
    s.toIR.getD .unit = s'.toIR.getD .unit ∧ (b = false → s.toIR = s'.toIR) := by
  intro s
  induction s with
  | erased | unit | bool | nat =>
      intro s' b h
      cases s' <;> first
        | exact ⟨rfl, fun _ => rfl⟩
        | (simp only [EShape.agrees] at h; subst h; exact ⟨rfl, fun h => nomatch h⟩)
        | (simp [EShape.agrees] at h)
  | sum s1 s2 ih1 ih2 =>
      intro s' b h
      cases s' <;> simp only [EShape.agrees, Bool.and_eq_true, reduceCtorEq] at h
      simp only [EShape.toIR, (ih1 h.1).1, (ih2 h.2).1]; exact ⟨trivial, fun _ => trivial⟩
  | list s ih =>
      intro s' b h
      cases s' <;> simp only [EShape.agrees, reduceCtorEq] at h
      simp only [EShape.toIR, (ih h).1]; exact ⟨trivial, fun _ => trivial⟩
  | sigL s ih | sigR s ih | piDrop s ih =>
      intro s' b h
      cases s' <;> simp only [EShape.agrees, reduceCtorEq] at h
      simp only [EShape.toIR, (ih h).2 rfl]; exact ⟨trivial, fun _ => trivial⟩
  | sigB s1 s2 ih1 ih2 | piKeep s1 s2 ih1 ih2 =>
      intro s' b h
      cases s' <;> simp only [EShape.agrees, Bool.and_eq_true, reduceCtorEq] at h
      simp only [EShape.toIR, (ih1 h.1).2 rfl, (ih2 h.2).2 rfl]; exact ⟨trivial, fun _ => trivial⟩

/-- What `ExtRelSh` says about a part of a sum, or an item of a list. -/
def PartRel (S : Sig) (A : Ty 0 0) (t : Tm 0 0) (s : EShape) (T : IRTy) (v : T.denote) : Prop :=
  match s.toIR with
  | none => T = .unit ∧ HasType S [] .nil t A
  | some T' => ∃ h : T' = T, ExtRelSh S A t s (some T') (h ▸ v)

theorem PartRel.conv {S : Sig} {A B : Ty 0 0} (hAB : TyEq S [] .nil A B) {t : Tm 0 0} {s : EShape} {T : IRTy}
    {v : T.denote} (h : PartRel S A t s T v) : PartRel S B t s T v := by
  unfold PartRel at h ⊢
  split at h
  · exact ⟨h.1, .conv h.2 hAB⟩
  · exact ⟨h.1, ExtRelSh.conv hAB h.2⟩

/-- `ExtRelSh` at a known sum type. -/
theorem extRelSh_sum_iff {S : Sig} (hSig : SigWf S) {A A1 A2 : Ty 0 0} (hA : TyEq S [] .nil A (.sum A1 A2))
    {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy} {v : (IRTy.sum T1 T2).denote} :
    ExtRelSh S A t (.sum s1 s2) (some (.sum T1 T2)) v ↔ HasType S [] .nil t A ∧
      match v with
      | .inl v1 => ∃ u, TmEq S [] .nil t (.inl u) (.sum A1 A2) ∧ PartRel S A1 u s1 T1 v1
      | .inr v2 => ∃ u, TmEq S [] .nil t (.inr u) (.sum A1 A2) ∧ PartRel S A2 u s2 T2 v2 := by
  constructor
  · intro h
    refine ⟨h.hasType, ?_⟩
    have h' := ExtRelSh.elim_sum hSig (ExtRelSh.conv hA h)
    cases v <;> exact h'
  · rintro ⟨ht, h⟩
    refine ⟨ht, A1, A2, hA, ?_⟩
    cases v <;> exact h

theorem ExtRelList.congr {S : Sig} {A0 : Ty 0 0} {T : IRTy} {P Q : Tm 0 0 → T.denote → Prop}
    (hPQ : ∀ h x, P h x ↔ Q h x) : ∀ {t : Tm 0 0} {xs : List T.denote},
      ExtRelList S A0 P t xs ↔ ExtRelList S A0 Q t xs
  | _, [] => Iff.rfl
  | _, _ :: _ => exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl (and_congr (hPQ _ _) (ExtRelList.congr hPQ))

theorem extRelSh_list_iff {S : Sig} {A A0 : Ty 0 0} (hA : TyEq S [] .nil A (.list A0))
    {t : Tm 0 0} {s : EShape} {T : IRTy} {xs : List T.denote} :
    ExtRelSh S A t (.list s) (some (.list T)) xs ↔
      HasType S [] .nil t A ∧ ExtRelList S A0 (fun h x => PartRel S A0 h s T x) t xs :=
  ⟨fun h => ⟨h.hasType, ExtRelSh.elim_list (ExtRelSh.conv hA h)⟩, fun h => ⟨h.1, A0, hA, h.2⟩⟩

theorem extRelSh_sigL_iff {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1}
    (hA : TyEq S [] .nil A (.sigma A1 A2)) {t : Tm 0 0} {s1 : EShape} {T : IRTy} {v : T.denote} :
    ExtRelSh S A t (.sigL s1) (some T) v ↔ HasType S [] .nil t A ∧ ExtRelSh S A1 (.fst t) s1 (some T) v :=
  ⟨fun h => ⟨h.hasType, ExtRelSh.elim_sigL hSig (ExtRelSh.conv hA h)⟩, fun h => ⟨h.1, A1, A2, hA, h.2⟩⟩

theorem extRelSh_sigR_iff {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1}
    (hA : TyEq S [] .nil A (.sigma A1 A2)) {t : Tm 0 0} {s2 : EShape} {T : IRTy} {v : T.denote} :
    ExtRelSh S A t (.sigR s2) (some T) v ↔
      HasType S [] .nil t A ∧ ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T) v :=
  ⟨fun h => ⟨h.hasType, ExtRelSh.elim_sigR hSig (ExtRelSh.conv hA h)⟩, fun h => ⟨h.1, A1, A2, hA, h.2⟩⟩

theorem extRelSh_sigB_iff {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1}
    (hA : TyEq S [] .nil A (.sigma A1 A2)) {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy}
    {v : (IRTy.pair T1 T2).denote} :
    ExtRelSh S A t (.sigB s1 s2) (some (.pair T1 T2)) v ↔ HasType S [] .nil t A ∧
      ∃ t1 t2, TmEq S [] .nil t (.pair t1 t2) (.sigma A1 A2) ∧
        ExtRelSh S A1 t1 s1 (some T1) v.1 ∧ ExtRelSh S (A2.tsubst1 t1) t2 s2 (some T2) v.2 :=
  ⟨fun h => ⟨h.hasType, ExtRelSh.elim_sigB hSig (ExtRelSh.conv hA h)⟩, fun h => ⟨h.1, A1, A2, hA, h.2⟩⟩

theorem extRelSh_piDrop_iff {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1}
    (hA : TyEq S [] .nil A (.pi A1 A2)) {t : Tm 0 0} {s2 : EShape} {T : IRTy} {v : T.denote} :
    ExtRelSh S A t (.piDrop s2) (some T) v ↔ HasType S [] .nil t A ∧
      ∀ u, HasType S [] .nil u A1 → ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T) v :=
  ⟨fun h => ⟨h.hasType, ExtRelSh.elim_piDrop hSig (ExtRelSh.conv hA h)⟩, fun h => ⟨h.1, A1, A2, hA, h.2⟩⟩

theorem extRelSh_piKeep_iff {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1}
    (hA : TyEq S [] .nil A (.pi A1 A2)) {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy}
    {v : (IRTy.arr T1 T2).denote} :
    ExtRelSh S A t (.piKeep s1 s2) (some (.arr T1 T2)) v ↔ HasType S [] .nil t A ∧
      ∀ u x, ExtRelSh S A1 u s1 (some T1) x → ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T2) (v x) :=
  ⟨fun h => ⟨h.hasType, ExtRelSh.elim_piKeep hSig (ExtRelSh.conv hA h)⟩, fun h => ⟨h.1, A1, A2, hA, h.2⟩⟩

private def Same (S : Sig) (s s' : EShape) : Prop :=
  ∀ {A : Ty 0 0}, HasShape S A s → HasShape S A s' →
    ∀ (t : Tm 0 0) (e : Option IRTy) (v : OptDenote e), ExtRelSh S A t s e v ↔ ExtRelSh S A t s' e v

private theorem partRel_agrees {S : Sig} {s s' : EShape} (hs : s.agrees true s' = true)
    (ih : ∀ {s'}, s.agrees false s' = true → Same S s s')
    {A : Ty 0 0} (h : HasShape S A s) (h' : HasShape S A s') (t : Tm 0 0) {T : IRTy} (v : T.denote) :
    PartRel S A t s T v ↔ PartRel S A t s' T v := by
  have hunit : TyEq S [] .nil A .unit → (PartRel S A t .erased T v ↔ PartRel S A t .unit T v) := by
    intro hA
    simp only [PartRel, EShape.toIR]
    constructor
    · rintro ⟨rfl, ht⟩
      exact ⟨rfl, ht, hA, .unit_eta (.conv ht hA) (.tt .nil)⟩
    · rintro ⟨rfl, hr⟩
      exact ⟨rfl, hr.1⟩
  by_cases hf : s.agrees false s' = true
  · have hir := (EShape.agrees_toIR hf).2 rfl
    unfold PartRel
    rw [← hir]
    split
    · exact Iff.rfl
    · exact exists_congr fun _ => ih hf h h' _ _ _
  · cases s <;> cases s' <;> first
      | exact hunit h'
      | exact (hunit h).symm
      | exact absurd hs hf

/-- A term has the same values at two shapes of its type that agree. -/
theorem ExtRelSh.agrees {S : Sig} (hSig : SigWf S) : ∀ {s s' : EShape}, s.agrees false s' = true →
    ∀ {A : Ty 0 0}, HasShape S A s → HasShape S A s' →
      ∀ (t : Tm 0 0) (e : Option IRTy) (v : OptDenote e), ExtRelSh S A t s e v ↔ ExtRelSh S A t s' e v := by
  intro s
  induction s with
  | erased | unit | bool | nat =>
      intro s' h
      cases s' <;> first | exact fun _ _ _ _ _ => Iff.rfl | (simp [EShape.agrees] at h)
  | sum s1 s2 ih1 ih2 =>
      intro s' h
      cases s' <;> simp only [EShape.agrees, Bool.and_eq_true, reduceCtorEq] at h
      rintro A ⟨A1, A2, hA, h1, h2⟩ ⟨B1, B2, hB, h1', h2'⟩ t e v
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).sum_inj hSig
      cases e with
      | none => exact Iff.rfl
      | some T =>
          cases T with
          | sum T1 T2 =>
              rw [extRelSh_sum_iff hSig hA, extRelSh_sum_iff hSig hA]
              cases v with
              | inl v => simp only [partRel_agrees h.1 ih1 h1 (h1'.conv e1)]
              | inr v => simp only [partRel_agrees h.2 ih2 h2 (h2'.conv e2)]
          | _ => exact Iff.rfl
  | list s ih =>
      intro s' h
      cases s' <;> simp only [EShape.agrees, reduceCtorEq] at h
      rintro A ⟨A1, hA, h1⟩ ⟨B1, hB, h1'⟩ t e v
      cases e with
      | none => exact Iff.rfl
      | some T =>
          cases T with
          | list T =>
              rw [extRelSh_list_iff hA, extRelSh_list_iff hA]
              exact and_congr Iff.rfl (ExtRelList.congr fun u x =>
                partRel_agrees h ih h1 (h1'.conv (hB.sym.trans hA).list_inj) u x)
          | _ => exact Iff.rfl
  | sigL s ih =>
      intro s' h
      cases s' <;> simp only [EShape.agrees, reduceCtorEq] at h
      rintro A ⟨A1, A2, hA, h1⟩ ⟨B1, B2, hB, h1'⟩ t e v
      obtain ⟨e1, _⟩ := (hB.sym.trans hA).sigma_inj hSig
      cases e with
      | none => exact Iff.rfl
      | some T =>
          rw [extRelSh_sigL_iff hSig hA, extRelSh_sigL_iff hSig hA]
          exact and_congr Iff.rfl (ih h h1 (h1'.conv e1) _ _ _)
  | sigR s ih =>
      intro s' h
      cases s' <;> simp only [EShape.agrees, reduceCtorEq] at h
      rintro A ⟨A1, A2, hA, h2⟩ ⟨B1, B2, hB, h2'⟩ t e v
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).sigma_inj hSig
      cases e with
      | none => exact Iff.rfl
      | some T =>
          rw [extRelSh_sigR_iff hSig hA, extRelSh_sigR_iff hSig hA]
          refine and_congr_right fun ht => ?_
          have hf : HasType S [] .nil (.fst t) A1 := .fst (.conv ht hA)
          have hf' := HasType.conv hf e1.sym
          exact ih h (h2 _ hf) ((h2' _ hf').conv (e2.tsubst1 .nil hf')) _ _ _
  | piDrop s ih =>
      intro s' h
      cases s' <;> simp only [EShape.agrees, reduceCtorEq] at h
      rintro A ⟨A1, A2, hA, h2⟩ ⟨B1, B2, hB, h2'⟩ t e v
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).pi_inj hSig
      cases e with
      | none => exact Iff.rfl
      | some T =>
          rw [extRelSh_piDrop_iff hSig hA, extRelSh_piDrop_iff hSig hA]
          refine and_congr_right fun ht => forall_congr' fun u => forall_congr' fun hu => ?_
          have hu' := HasType.conv hu e1.sym
          exact ih h (h2 _ hu) ((h2' _ hu').conv (e2.tsubst1 .nil hu')) _ _ _
  | sigB s1 s2 ih1 ih2 =>
      intro s' h
      cases s' <;> simp only [EShape.agrees, Bool.and_eq_true, reduceCtorEq] at h
      rintro A ⟨A1, A2, hA, h1, h2⟩ ⟨B1, B2, hB, h1', h2'⟩ t e v
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).sigma_inj hSig
      cases e with
      | none => exact Iff.rfl
      | some T =>
          cases T with
          | pair T1 T2 =>
              rw [extRelSh_sigB_iff hSig hA, extRelSh_sigB_iff hSig hA]
              refine and_congr_right fun _ => exists_congr fun u => exists_congr fun w => and_congr_right fun heq => ?_
              rw [ih1 h.1 h1 (h1'.conv e1)]
              refine and_congr_right fun hu => ?_
              have hu' := HasType.conv hu.hasType e1.sym
              exact ih2 h.2 (h2 _ hu.hasType) ((h2' _ hu').conv (e2.tsubst1 .nil hu')) _ _ _
          | _ => exact Iff.rfl
  | piKeep s1 s2 ih1 ih2 =>
      intro s' h
      cases s' <;> simp only [EShape.agrees, Bool.and_eq_true, reduceCtorEq] at h
      rintro A ⟨A1, A2, hA, h1, h2⟩ ⟨B1, B2, hB, h1', h2'⟩ t e v
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).pi_inj hSig
      cases e with
      | none => exact Iff.rfl
      | some T =>
          cases T with
          | arr T1 T2 =>
              rw [extRelSh_piKeep_iff hSig hA, extRelSh_piKeep_iff hSig hA]
              refine and_congr_right fun _ => forall_congr' fun u => forall_congr' fun x => ?_
              rw [ih1 h.1 h1 (h1'.conv e1)]
              refine forall_congr' fun hu => ?_
              have hu' := HasType.conv hu.hasType e1.sym
              exact ih2 h.2 (h2 _ hu.hasType) ((h2' _ hu').conv (e2.tsubst1 .nil hu')) _ _ _
          | _ => exact Iff.rfl

end Feijoa.Extract
