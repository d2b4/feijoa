import Feijoa.Extract.Residualize.ExtRel
import Feijoa.Extract.Residualize.Recast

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

/-! ## From one shape to another (`EShape.recast`) -/

/-- `extRelSh_sigB_iff` with the parts of `t` itself. -/
theorem extRelSh_sigB_iff' {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1}
    (hA : TyEq S [] .nil A (.sigma A1 A2)) {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy}
    {v : (IRTy.pair T1 T2).denote} :
    ExtRelSh S A t (.sigB s1 s2) (some (.pair T1 T2)) v ↔ HasType S [] .nil t A ∧
      ExtRelSh S A1 (.fst t) s1 (some T1) v.1 ∧ ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T2) v.2 := by
  rw [extRelSh_sigB_iff hSig hA]
  refine and_congr_right fun ht => ?_
  have ht' := HasType.conv ht hA
  constructor
  · rintro ⟨t1, t2, heq, h1, h2⟩
    obtain ⟨hA1, hA2⟩ := tyWf_inv_sigma (hA.tyWfs hSig).2
    have hf := (TmEq.fst_cong heq).trans (.sigma_fst_beta hA1 hA2 h1.hasType h2.hasType)
    have hf' := TmEq.sigma_fst_beta hA1 hA2 h1.hasType h2.hasType
    have hB := TyEq.tsubst1_cong .nil hA2 (.fst ht') hf
    refine ⟨.expand hSig (.fst ht') hf h1, .expand hSig (.snd ht') ?_ (h2.conv hB.sym)⟩
    exact (TmEq.snd_cong heq).trans (.conv (.sigma_snd_beta hA1 hA2 h1.hasType h2.hasType) hB.sym)
  · rintro ⟨h1, h2⟩
    obtain ⟨hA1, hA2⟩ := tyWf_inv_sigma (hA.tyWfs hSig).2
    have hp : HasType S [] .nil (.pair (.fst t) (.snd t)) (.sigma A1 A2) := .pair hA1 hA2 (.fst ht') (.snd ht')
    refine ⟨.fst t, .snd t, .sigma_eta ht' hp ?_ ?_, h1, h2⟩
    · exact (TmEq.sigma_fst_beta hA1 hA2 (.fst ht') (.snd ht')).sym
    · exact (TmEq.sigma_snd_beta hA1 hA2 (.fst ht') (.snd ht')).sym

theorem hasShape_sigParts {S : Sig} {A : Ty 0 0} {s s1 s2 : EShape} (hp : s.sigParts = some (s1, s2))
    (h : HasShape S A s) : ∃ A1 A2, TyEq S [] .nil A (.sigma A1 A2) ∧ HasShape S A1 s1 ∧
      ∀ u, HasType S [] .nil u A1 → HasShape S (A2.tsubst1 u) s2 := by
  cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · obtain ⟨rfl, rfl⟩ := hp; obtain ⟨A1, A2, hA, h1⟩ := h; exact ⟨A1, A2, hA, h1, fun _ _ => trivial⟩
  · obtain ⟨rfl, rfl⟩ := hp; obtain ⟨A1, A2, hA, h2⟩ := h; exact ⟨A1, A2, hA, trivial, h2⟩
  · obtain ⟨rfl, rfl⟩ := hp; exact h

/-- A term of a type of which programs keep only unit values has the value that `EShape.unitValue` gives. -/
theorem EShape.unitValue_sound {S : Sig} (hSig : SigWf S) : ∀ {s : EShape} {Γ : List IRTy} {T : IRTy} {e : IRExpr Γ T},
    s.unitValue Γ = some ⟨T, e⟩ → ∀ {A : Ty 0 0} {t : Tm 0 0}, HasShape S A s → HasType S [] .nil t A →
      ∀ ρ, ExtRelSh S A t s (some T) (e.eval ρ) := by
  intro s
  induction s with
  | unit =>
      intro Γ T e h A t hA ht ρ
      simp only [unitValue, Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h; cases h
      exact ⟨ht, hA, .unit_eta (.conv ht hA) (.tt .nil)⟩
  | erased | bool | nat | sum _ _ | list _ => intro _ _ _ h; simp [unitValue] at h
  | sigL s ih =>
      rintro Γ T e h A t ⟨A1, A2, hA, h1⟩ ht ρ
      rw [extRelSh_sigL_iff hSig hA]
      exact ⟨ht, ih h h1 (.fst (.conv ht hA)) ρ⟩
  | sigR s ih =>
      rintro Γ T e h A t ⟨A1, A2, hA, h2⟩ ht ρ
      rw [extRelSh_sigR_iff hSig hA]
      exact ⟨ht, ih h (h2 _ (.fst (.conv ht hA))) (.snd (.conv ht hA)) ρ⟩
  | sigB s1 s2 ih1 ih2 =>
      rintro Γ T e h A t ⟨A1, A2, hA, h1, h2⟩ ht ρ
      simp only [unitValue] at h
      split at h
      · next T1 e1 T2 e2 he1 he2 =>
          simp only [Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h; cases h
          rw [extRelSh_sigB_iff' hSig hA]
          exact ⟨ht, ih1 he1 h1 (.fst (.conv ht hA)) ρ, ih2 he2 (h2 _ (.fst (.conv ht hA))) (.snd (.conv ht hA)) ρ⟩
      · cases h
  | piDrop s ih =>
      rintro Γ T e h A t ⟨A1, A2, hA, h2⟩ ht ρ
      rw [extRelSh_piDrop_iff hSig hA]
      exact ⟨ht, fun u hu => ih h (h2 u hu) (.app (.conv ht hA) hu) ρ⟩
  | piKeep s1 s2 ih1 ih2 =>
      rintro Γ T e h A t ⟨A1, A2, hA, h1, h2⟩ ht ρ
      simp only [unitValue] at h
      split at h
      · cases h
      · next T1 hT1 =>
          split at h
          · next T2 e2 he2 =>
              simp only [Option.some.injEq, Sigma.mk.injEq] at h
              obtain ⟨rfl, h⟩ := h; cases h
              rw [extRelSh_piKeep_iff hSig hA]
              exact ⟨ht, fun u x hu => ih2 he2 (h2 u hu.hasType) (.app (.conv ht hA) hu.hasType) (x, ρ)⟩
          · cases h

theorem SomeExpr.at_eq {Γ : List IRTy} {T : IRTy} {s : SomeExpr Γ} {e : IRExpr Γ T} (h : s.at T = some e) :
    s = ⟨T, e⟩ := by
  obtain ⟨T', e'⟩ := s
  simp only [SomeExpr.at] at h
  split at h
  · next hT _ => cases hT; cases h; rfl
  · cases h

theorem fstOf_sound {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1} (hA : TyEq S [] .nil A (.sigma A1 A2))
    {s s1 s2 : EShape} (hp : s.sigParts = some (s1, s2)) {Γ : List IRTy} {T T1 : IRTy} {e : IRExpr Γ T}
    {e1 : IRExpr Γ T1} (h : s.fstOf ⟨T, e⟩ = some ⟨T1, e1⟩) (ρ : EnvIR Γ) {t : Tm 0 0}
    (hv : ExtRelSh S A t s (some T) (e.eval ρ)) : ExtRelSh S A1 (.fst t) s1 (some T1) (e1.eval ρ) := by
  cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · obtain ⟨rfl, rfl⟩ := hp; cases h; exact ((extRelSh_sigL_iff hSig hA).mp hv).2
  · cases h
  · obtain ⟨rfl, rfl⟩ := hp
    cases T <;> first
      | (cases h; exact ((extRelSh_sigB_iff' hSig hA).mp hv).2.1)
      | cases h

theorem sndOf_sound {S : Sig} (hSig : SigWf S) {A A1 : Ty 0 0} {A2 : Ty 0 1} (hA : TyEq S [] .nil A (.sigma A1 A2))
    {s s1 s2 : EShape} (hp : s.sigParts = some (s1, s2)) {Γ : List IRTy} {T T2 : IRTy} {e : IRExpr Γ T}
    {e2 : IRExpr Γ T2} (h : s.sndOf ⟨T, e⟩ = some ⟨T2, e2⟩) (ρ : EnvIR Γ) {t : Tm 0 0}
    (hv : ExtRelSh S A t s (some T) (e.eval ρ)) :
    ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T2) (e2.eval ρ) := by
  cases s <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
  · cases h
  · obtain ⟨rfl, rfl⟩ := hp; cases h; exact ((extRelSh_sigR_iff hSig hA).mp hv).2
  · obtain ⟨rfl, rfl⟩ := hp
    cases T <;> first
      | (cases h; exact ((extRelSh_sigB_iff' hSig hA).mp hv).2.2)
      | cases h

/-- The relation between the values of the two shapes, for a `Recast`. -/
def Recast.Sound (S : Sig) (r : Recast) : Prop :=
  ∀ {s s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy} {c : IRExpr (T :: Γ) T'}, r s s' T Γ = some ⟨T', c⟩ →
    ∀ {A : Ty 0 0} {t : Tm 0 0} {v : T.denote} (ρ : EnvIR Γ), HasShape S A s → HasShape S A s' →
      ExtRelSh S A t s (some T) v → ExtRelSh S A t s' (some T') (c.eval (v, ρ))

namespace Recast

variable {S : Sig} (hSig : SigWf S) {r : Recast} (hr : r.Sound S)

include hSig hr

theorem part_sound {s s' : EShape} {Γ : List IRTy} {e : Option (SomeExpr Γ)} {T' : IRTy} {c : IRExpr Γ T'}
    (h : r.part s s' e = some ⟨T', c⟩) {A : Ty 0 0} {t : Tm 0 0} (ρ : EnvIR Γ) (hs : HasShape S A s)
    (hs' : HasShape S A s') (ht : HasType S [] .nil t A)
    (he : ∀ T e0, e = some ⟨T, e0⟩ → ExtRelSh S A t s (some T) (e0.eval ρ)) :
    ExtRelSh S A t s' (some T') (c.eval ρ) := by
  unfold part at h
  split at h
  · exact EShape.unitValue_sound hSig h hs' ht ρ
  · cases h
  · next T e0 _ =>
      split at h
      · cases h
      · next hr' =>
          simp only [Option.some.injEq, Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h; cases h
          exact hr hr' ρ hs hs' (he _ _ rfl)

theorem item_sound {s s' : EShape} {T : IRTy} {Γ : List IRTy} {c : IRExpr (T :: Γ) (itemTy s')}
    (h : r.item s s' T Γ = some c) {A : Ty 0 0} {t : Tm 0 0} {v : T.denote} (ρ : EnvIR Γ) (hs : HasShape S A s)
    (hs' : HasShape S A s') (hv : PartRel S A t s T v) : PartRel S A t s' (itemTy s') (c.eval (v, ρ)) := by
  have ht : HasType S [] .nil t A := by
    unfold PartRel at hv
    split at hv
    · exact hv.2
    · obtain ⟨rfl, hv⟩ := hv; exact hv.hasType
  unfold item at h
  split at h
  · next h0 => simp only [PartRel, h0]; exact ⟨by simp only [itemTy, h0, Option.getD_none], ht⟩
  · next T0 h0 =>
      suffices hR : ExtRelSh S A t s' (some (itemTy s')) (c.eval (v, ρ)) by
        have hT : T0 = itemTy s' := by simp only [itemTy, h0, Option.getD_some]
        simp only [PartRel, h0]
        subst hT
        exact ⟨rfl, hR⟩
      split at h
      · split at h
        · cases h
        · next e he =>
            have := SomeExpr.at_eq h
            subst this
            exact EShape.unitValue_sound hSig he hs' ht (v, ρ)
      · next Ts hTs =>
          split at h
          · cases h
          · next e he =>
              have := SomeExpr.at_eq h
              subst this
              simp only [PartRel, hTs] at hv
              obtain ⟨rfl, hv⟩ := hv
              exact hr he ρ hs hs' hv

theorem sum_sound {s1 s2 s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy} {c : IRExpr (T :: Γ) T'}
    (h : r.sum s1 s2 s' T Γ = some ⟨T', c⟩) {A : Ty 0 0} {t : Tm 0 0} {v : T.denote} (ρ : EnvIR Γ)
    (hs : HasShape S A (.sum s1 s2)) (hs' : HasShape S A s') (hv : ExtRelSh S A t (.sum s1 s2) (some T) v) :
    ExtRelSh S A t s' (some T') (c.eval (v, ρ)) := by
  unfold sum at h
  split at h
  · split at h
    · next c1 c2 h1 h2 =>
        cases h
        obtain ⟨A1, A2, hA, hA1, hA2⟩ := hs
        obtain ⟨B1, B2, hB, hB1, hB2⟩ := hs'
        obtain ⟨e1, e2⟩ := (hB.sym.trans hA).sum_inj hSig
        rw [extRelSh_sum_iff hSig hA] at hv ⊢
        refine ⟨hv.1, ?_⟩
        obtain ⟨_, hv⟩ := hv
        cases v with
        | inl v =>
            obtain ⟨u, hu, hv⟩ := hv
            exact ⟨u, hu, item_sound hSig hr h1 (_, ρ) hA1 (hB1.conv e1) hv⟩
        | inr v =>
            obtain ⟨u, hu, hv⟩ := hv
            exact ⟨u, hu, item_sound hSig hr h2 (_, ρ) hA2 (hB2.conv e2) hv⟩
    · cases h
  · cases h

theorem list_sound {s1 s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy} {c : IRExpr (T :: Γ) T'}
    (h : r.list s1 s' T Γ = some ⟨T', c⟩) {A : Ty 0 0} {t : Tm 0 0} {v : T.denote} (ρ : EnvIR Γ)
    (hs : HasShape S A (.list s1)) (hs' : HasShape S A s') (hv : ExtRelSh S A t (.list s1) (some T) v) :
    ExtRelSh S A t s' (some T') (c.eval (v, ρ)) := by
  unfold list at h
  split at h
  · split at h
    · next c1 h1 =>
        cases h
        obtain ⟨A1, hA, hA1⟩ := hs
        obtain ⟨B1, hB, hB1⟩ := hs'
        have e1 := (hB.sym.trans hA).list_inj
        rw [extRelSh_list_iff hA] at hv ⊢
        refine ⟨hv.1, ?_⟩
        obtain ⟨_, hv⟩ := hv
        simp only [IRExpr.eval, EnvIR.get]
        generalize v = v0 at hv ⊢
        suffices hL : ∀ (xs : List _) (t : Tm 0 0),
            ExtRelList S A1 (fun h x => PartRel S A1 h s1 _ x) t xs → ExtRelList S A1 (fun h x => PartRel S A1 h _ _ x) t
              (listFoldHost [] (fun h tl ih => c1.eval (h, ih, tl, h, v0, ρ) :: ih) xs) from hL _ _ hv
        intro xs
        induction xs with
        | nil => intro t h; exact h
        | cons x xs ih =>
            rintro t ⟨h, tl, heq, hx, hxs⟩
            rw [listFoldHost_cons]
            exact ⟨h, tl, heq, item_sound hSig hr h1 (_, _, _, _, ρ) hA1 (hB1.conv e1) hx, ih tl hxs⟩
    · cases h
  · cases h

theorem sigma_sound {s s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy} {c : IRExpr (T :: Γ) T'}
    (h : r.sigma s s' T Γ = some ⟨T', c⟩) {A : Ty 0 0} {t : Tm 0 0} {v : T.denote} (ρ : EnvIR Γ)
    (hs : HasShape S A s) (hs' : HasShape S A s') (hv : ExtRelSh S A t s (some T) v) :
    ExtRelSh S A t s' (some T') (c.eval (v, ρ)) := by
  unfold sigma at h
  split at h
  · next s1 s2 s1' s2' hp hp' =>
      obtain ⟨A1, A2, hA, hA1, hA2⟩ := hasShape_sigParts hp hs
      obtain ⟨B1, B2, hB, hB1, hB2⟩ := hasShape_sigParts hp' hs'
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).sigma_inj hSig
      have ht := hv.hasType
      have ht1 : HasType S [] .nil (.fst t) A1 := .fst (.conv ht hA)
      have ht2 : HasType S [] .nil (.snd t) (A2.tsubst1 (.fst t)) := .snd (.conv ht hA)
      have h1 : ∀ T1 e1, r.part s1 s1' (s.fstOf ⟨T, .var .here⟩) = some ⟨T1, e1⟩ →
          ExtRelSh S A1 (.fst t) s1' (some T1) (e1.eval (v, ρ)) := fun T1 e he => by
        refine part_sound hSig hr he (v, ρ) hA1 (hB1.conv e1) ht1 fun T0 e0 h0 => ?_
        exact fstOf_sound hSig hA hp h0 (v, ρ) hv
      have h2 : ∀ T1 e1, r.part s2 s2' (s.sndOf ⟨T, .var .here⟩) = some ⟨T1, e1⟩ →
          ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2' (some T1) (e1.eval (v, ρ)) := fun T1 e he => by
        have hf' := HasType.conv ht1 e1.sym
        refine part_sound hSig hr he (v, ρ) (hA2 _ ht1) ((hB2 _ hf').conv (e2.tsubst1 .nil hf')) ht2 fun T0 e0 h0 => ?_
        exact sndOf_sound hSig hA hp h0 (v, ρ) hv
      generalize r.part s1 s1' (s.fstOf ⟨T, .var .here⟩) = o1 at h h1
      generalize r.part s2 s2' (s.sndOf ⟨T, .var .here⟩) = o2 at h h2
      cases s' <;> simp only [EShape.sigParts, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp'
      · obtain ⟨rfl, rfl⟩ := hp'
        rw [extRelSh_sigL_iff hSig hA]
        exact ⟨ht, h1 _ _ h⟩
      · obtain ⟨rfl, rfl⟩ := hp'
        rw [extRelSh_sigR_iff hSig hA]
        exact ⟨ht, h2 _ _ h⟩
      · obtain ⟨rfl, rfl⟩ := hp'
        cases o1 with
        | none => cases h
        | some o1 =>
            cases o2 with
            | none => cases h
            | some o2 =>
                cases h
                rw [extRelSh_sigB_iff' hSig hA]
                exact ⟨ht, h1 _ _ rfl, h2 _ _ rfl⟩
  · cases h

/-- What a function of the shape `s` says, with `arg` as in `Recast.pi`. -/
theorem pi_sound {arg : Option EShape} {s s2 s' : EShape} {T : IRTy} {Γ : List IRTy} {T' : IRTy}
    {c : IRExpr (T :: Γ) T'} (hs0 : s = match arg with | none => .piDrop s2 | some s1 => .piKeep s1 s2)
    (h : r.pi arg s2 s' T Γ = some ⟨T', c⟩) {A : Ty 0 0} {t : Tm 0 0} {v : T.denote} (ρ : EnvIR Γ)
    (hs : HasShape S A s) (hs' : HasShape S A s') (hv : ExtRelSh S A t s (some T) v) :
    ExtRelSh S A t s' (some T') (c.eval (v, ρ)) := by
  have ht := hv.hasType
  obtain ⟨A1, A2, hA, hA1, hA2⟩ : ∃ A1 A2, TyEq S [] .nil A (.pi A1 A2) ∧ (∀ s1, arg = some s1 → HasShape S A1 s1) ∧
      ∀ u, HasType S [] .nil u A1 → HasShape S (A2.tsubst1 u) s2 := by
    subst hs0
    cases arg with
    | none => obtain ⟨A1, A2, hA, h2⟩ := hs; exact ⟨A1, A2, hA, (fun _ h => nomatch h), h2⟩
    | some s1 => obtain ⟨A1, A2, hA, h1, h2⟩ := hs; exact ⟨A1, A2, hA, (fun _ h => by cases h; exact h1), h2⟩
  -- the function at an argument
  have hcall : ∀ {Δ : List IRTy} {f : IRExpr Δ T} {ρ' : EnvIR Δ} {g : EShape → Option (SomeExpr Δ)} {w : Tm 0 0},
      f.eval ρ' = v → HasType S [] .nil w A1 →
      (∀ s1, arg = some s1 → ∀ T1 e1, g s1 = some ⟨T1, e1⟩ → ExtRelSh S A1 w s1 (some T1) (e1.eval ρ')) →
      ∀ T2 e2, call arg ⟨T, f⟩ g = some ⟨T2, e2⟩ → ExtRelSh S (A2.tsubst1 w) (.app t w) s2 (some T2) (e2.eval ρ') := by
    intro Δ f ρ' g w hf hw hg T2 e2 he
    subst hs0
    cases arg with
    | none =>
        cases he
        rw [extRelSh_piDrop_iff hSig hA] at hv
        rw [hf]
        exact hv.2 w hw
    | some s1 =>
        simp only [call] at he
        split at he
        · cases he
        · next u hu =>
            cases T with
            | arr T1 T2' =>
                simp only [appOf] at he
                split at he
                · next u' hu' =>
                    cases he
                    have := SomeExpr.at_eq hu'
                    subst this
                    rw [extRelSh_piKeep_iff hSig hA] at hv
                    simp only [IRExpr.eval, hf]
                    exact hv.2 w _ (hg s1 rfl _ _ hu)
                · cases he
            | _ => cases he
  unfold pi at h
  split at h
  · next s2' _ =>
      obtain ⟨B1, B2, hB, hB2⟩ := hs'
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).pi_inj hSig
      rw [extRelSh_piDrop_iff hSig hA]
      refine ⟨ht, fun u hu => ?_⟩
      have hu' := HasType.conv hu e1.sym
      refine part_sound hSig hr h (v, ρ) (hA2 u hu) ((hB2 _ hu').conv (e2.tsubst1 .nil hu')) (.app (.conv ht hA) hu) ?_
      exact hcall rfl hu fun s1 hs1 _ _ he => EShape.unitValue_sound hSig he (hA1 s1 hs1) hu _
  · next s1' s2' _ =>
      obtain ⟨B1, B2, hB, hB1, hB2⟩ := hs'
      obtain ⟨e1, e2⟩ := (hB.sym.trans hA).pi_inj hSig
      split at h
      · cases h
      · split at h
        · next T2' c' hc =>
            cases h
            rw [extRelSh_piKeep_iff hSig hA]
            refine ⟨ht, fun u x hux => ?_⟩
            have hu := hux.hasType
            have hu' := HasType.conv hu e1.sym
            refine part_sound hSig hr hc (x, v, ρ) (hA2 u hu) ((hB2 _ hu').conv (e2.tsubst1 .nil hu'))
              (.app (.conv ht hA) hu) ?_
            exact hcall rfl hu fun s1 hs1 _ _ he => hr he (v, ρ) (hB1.conv e1) (hA1 s1 hs1) hux
        · cases h
  · cases h

end Recast

/-- `EShape.recast` keeps the meaning: a term that has the value before has the new value after. -/
theorem EShape.recast_sound {S : Sig} (hSig : SigWf S) : ∀ fuel, (EShape.recast fuel).Sound S
  | 0 => fun h => nomatch h
  | fuel + 1 => by
      have ih : (EShape.recast fuel).Sound S := EShape.recast_sound hSig fuel
      intro h A t v ρ hs hs' hv
      unfold EShape.recast at h
      split at h
      · next hag =>
          cases h
          exact (ExtRelSh.agrees hSig hag hs hs' _ _ _).mp hv
      · split at h
        · exact Recast.sum_sound hSig ih h ρ hs hs' hv
        · exact Recast.list_sound hSig ih h ρ hs hs' hv
        · exact Recast.pi_sound hSig ih rfl h ρ hs hs' hv
        · exact Recast.pi_sound hSig ih rfl h ρ hs hs' hv
        · exact Recast.sigma_sound hSig ih h ρ hs hs' hv

end Feijoa.Extract
