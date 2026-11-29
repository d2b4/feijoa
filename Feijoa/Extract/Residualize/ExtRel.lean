import Feijoa.Extract.Residualize.Base

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! ## 4. Shape-Indexed Extraction Logical Relation (`ExtRelSh`, `ExtRel`) -/

/-- Elementwise extraction relation on lists parameterized by an element predicate `ElemRel`. -/
def ExtRelList (S : Sig) (A0 : Ty 0 0) {T : IRTy}
    (ElemRel : Tm 0 0 → T.denote → Prop) : Tm 0 0 → List T.denote → Prop
  | t, [] =>
      CSteps S t .nil ∧ TmEq S [] .nil t .nil (.list A0)
  | t, x :: xs =>
      ∃ h r : Tm 0 0,
        CSteps S t (.cons h r) ∧ TmEq S [] .nil t (.cons h r) (.list A0) ∧
        ElemRel h x ∧ ExtRelList S A0 ElemRel r xs

theorem ExtRelList.expand {S : Sig} {A0 : Ty 0 0} {T : IRTy}
    {ElemRel : Tm 0 0 → T.denote → Prop} {t t' : Tm 0 0} {xs : List T.denote}
    (hsteps : CSteps S t t') (hteq : TmEq S [] .nil t t' (.list A0))
    (h : ExtRelList S A0 ElemRel t' xs) : ExtRelList S A0 ElemRel t xs := by
  cases xs with
  | nil => exact ⟨hsteps.trans h.1, hteq.trans h.2⟩
  | cons _ _ =>
      obtain ⟨hd, tl, hst, heq, hhd, htl⟩ := h
      exact ⟨hd, tl, hsteps.trans hst, hteq.trans heq, hhd, htl⟩

theorem ExtRelList.map {S : Sig} {A0 B0 : Ty 0 0} {T : IRTy}
    {P Q : Tm 0 0 → T.denote → Prop}
    (hTy : TyEq S [] .nil (.list A0) (.list B0))
    (hPQ : ∀ h x, P h x → Q h x) :
    ∀ {t : Tm 0 0} {xs : List T.denote},
      ExtRelList S A0 P t xs → ExtRelList S B0 Q t xs
  | _, [], ⟨hst, heq⟩ => ⟨hst, heq.conv hTy⟩
  | _, _ :: _, ⟨hd, tl, hst, heq, hhd, htl⟩ =>
      ⟨hd, tl, hst, heq.conv hTy, hPQ hd _ hhd, ExtRelList.map hTy hPQ htl⟩

/-- Shape-indexed extraction logical relation between a closed term `t : A` and its erased
    `CoreIR` host value `v : OptDenote e`. Terminates strictly structurally on `sh : EShape`
    and is invariant under arbitrary `F3` type conversions (`TyEq`). -/
def ExtRelSh (S : Sig) (A : Ty 0 0) (t : Tm 0 0) :
    (sh : EShape) → (e : Option IRTy) → OptDenote e → Prop
  | .erased, none, _ => HasType S [] .nil t A
  | .unit, some .unit, () =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .unit ∧
      CSteps S t .tt ∧ TmEq S [] .nil t .tt .unit
  | .bool, some .bool, b =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .bool ∧
      CSteps S t (DataTy.reify .bool b) ∧ TmEq S [] .nil t (DataTy.reify .bool b) .bool
  | .nat, some .nat, n =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .nat ∧
      BigEval S .nat t (reifyNat n) ∧ TmEq S [] .nil t (reifyNat n) .nat
  | .sum s1 s2, some (.sum T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 A2 : Ty 0 0, TyEq S [] .nil A (.sum A1 A2) ∧
        match v with
        | .inl v1 =>
            ∃ u, CSteps S t (.inl u) ∧ TmEq S [] .nil t (.inl u) (.sum A1 A2) ∧
              match s1.toIR with
              | none => T1 = .unit ∧ HasType S [] .nil u A1
              | some T1' => ∃ h : T1' = T1, ExtRelSh S A1 u s1 (some T1') (h ▸ v1)
        | .inr v2 =>
            ∃ u, CSteps S t (.inr u) ∧ TmEq S [] .nil t (.inr u) (.sum A1 A2) ∧
              match s2.toIR with
              | none => T2 = .unit ∧ HasType S [] .nil u A2
              | some T2' => ∃ h : T2' = T2, ExtRelSh S A2 u s2 (some T2') (h ▸ v2)
  | .list s, some (.list T), xs =>
      HasType S [] .nil t A ∧
      ∃ A0 : Ty 0 0, TyEq S [] .nil A (.list A0) ∧
        ExtRelList S A0 (fun h x =>
          match s.toIR with
          | none => T = .unit ∧ HasType S [] .nil h A0
          | some T' => ∃ heq : T' = T, ExtRelSh S A0 h s (some T') (heq ▸ x)) t xs
  | .sigL s1, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        ExtRelSh S A1 (.fst t) s1 (some T) v
  | .sigR s2, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T) v
  | .sigB s1 s2, some (.pair T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        ∃ t1 t2, CSteps S t (.pair t1 t2) ∧ TmEq S [] .nil t (.pair t1 t2) (.sigma A1 A2) ∧
          ExtRelSh S A1 t1 s1 (some T1) v.1 ∧
          ExtRelSh S (A2.tsubst1 t1) t2 s2 (some T2) v.2
  | .piDrop s2, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.pi A1 A2) ∧
        ∀ u, HasType S [] .nil u A1 →
          ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T) v
  | .piKeep s1 s2, some (.arr T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.pi A1 A2) ∧
        ∀ u x, ExtRelSh S A1 u s1 (some T1) x →
          ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T2) (v x)
  | _, _, _ => False

/-- Extraction logical relation between a closed core term `t : A` and its erased
    `CoreIR` host value `v : OptDenote e` (existential over `EShape`). -/
def ExtRel (S : Sig) (A : Ty 0 0) (t : Tm 0 0) (e : Option IRTy) (v : OptDenote e) : Prop :=
  ∃ sh : EShape, ExtRelSh S A t sh e v

theorem ExtRelSh.hasType {S : Sig} {A : Ty 0 0} {t : Tm 0 0} {sh : EShape}
    {e : Option IRTy} {v : OptDenote e} (h : ExtRelSh S A t sh e v) :
    HasType S [] .nil t A := by
  cases sh <;> cases e
  all_goals try exact h
  all_goals try exact False.elim h
  all_goals try exact h.1
  all_goals rename_i T; cases T <;> first | exact h.1 | exact False.elim h

theorem ExtRel.hasType {S : Sig} {A : Ty 0 0} {t : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (h : ExtRel S A t e v) : HasType S [] .nil t A :=
  let ⟨_, hsh⟩ := h; hsh.hasType

/-- Arbitrary `TyEq` conversion for `ExtRelSh` (non-recursive, works across all `F3` types). -/
theorem ExtRelSh.conv {S : Sig} {A B : Ty 0 0} (hAB : TyEq S [] .nil A B)
    {t : Tm 0 0} {sh : EShape} {e : Option IRTy} {v : OptDenote e}
    (hrel : ExtRelSh S A t sh e v) : ExtRelSh S B t sh e v := by
  cases sh with
  | erased =>
      cases e with
      | none => exact HasType.conv hrel hAB
      | some _ => exact False.elim hrel
  | unit =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | unit => exact ⟨.conv hrel.1 hAB, hAB.sym.trans hrel.2.1, hrel.2.2⟩
          | _ => exact False.elim hrel
  | bool =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | bool => exact ⟨.conv hrel.1 hAB, hAB.sym.trans hrel.2.1, hrel.2.2⟩
          | _ => exact False.elim hrel
  | nat =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | nat => exact ⟨.conv hrel.1 hAB, hAB.sym.trans hrel.2.1, hrel.2.2⟩
          | _ => exact False.elim hrel
  | sum s1 s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | sum T1 T2 =>
              obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
              exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
          | _ => exact False.elim hrel
  | list s =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | list T0 =>
              obtain ⟨ht, A0, hEq, hlist⟩ := hrel
              exact ⟨.conv ht hAB, A0, hAB.sym.trans hEq, hlist⟩
          | _ => exact False.elim hrel
  | sigL s1 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
          exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
  | sigR s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
          exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
  | sigB s1 s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | pair T1 T2 =>
              obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
              exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
          | _ => exact False.elim hrel
  | piDrop s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
          exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
  | piKeep s1 s2 =>
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | arr T1 T2 =>
              obtain ⟨ht, A1, A2, hEq, hrest⟩ := hrel
              exact ⟨.conv ht hAB, A1, A2, hAB.sym.trans hEq, hrest⟩
          | _ => exact False.elim hrel

/-- Backward expansion (`CSteps` + `TmEq`) for `ExtRelSh` (structural induction on `sh`). -/
theorem ExtRelSh.expand {S : Sig} (hSig : SigWf S) :
    ∀ {sh : EShape} {A : Ty 0 0} {t t' : Tm 0 0} {e : Option IRTy} {v : OptDenote e},
      HasType S [] .nil t A → CSteps S t t' → TmEq S [] .nil t t' A →
      ExtRelSh S A t' sh e v → ExtRelSh S A t sh e v
  | .erased, _, _, _, none, _, ht, _, _, _ => ht
  | .erased, _, _, _, some _, _, _, _, _, hrel => False.elim hrel
  | .unit, _, _, _, some .unit, (), ht, hsteps, hteq, hrel =>
      ⟨ht, hrel.2.1, hsteps.trans hrel.2.2.1, (TmEq.conv hteq hrel.2.1).trans hrel.2.2.2⟩
  | .unit, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .unit, _, _, _, some .bool, _, _, _, _, hrel
  | .unit, _, _, _, some .nat, _, _, _, _, hrel
  | .unit, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .unit, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .unit, _, _, _, some (.list _), _, _, _, _, hrel
  | .unit, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .bool, _, _, _, some .bool, _, ht, hsteps, hteq, hrel =>
      ⟨ht, hrel.2.1, hsteps.trans hrel.2.2.1, (TmEq.conv hteq hrel.2.1).trans hrel.2.2.2⟩
  | .bool, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .bool, _, _, _, some .unit, _, _, _, _, hrel
  | .bool, _, _, _, some .nat, _, _, _, _, hrel
  | .bool, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .bool, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .bool, _, _, _, some (.list _), _, _, _, _, hrel
  | .bool, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .nat, _, _, _, some .nat, _, ht, hsteps, hteq, hrel =>
      ⟨ht, hrel.2.1, hrel.2.2.1.expand hsteps, (TmEq.conv hteq hrel.2.1).trans hrel.2.2.2⟩
  | .nat, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .nat, _, _, _, some .unit, _, _, _, _, hrel
  | .nat, _, _, _, some .bool, _, _, _, _, hrel
  | .nat, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .nat, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .nat, _, _, _, some (.list _), _, _, _, _, hrel
  | .nat, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .sum s1 s2, _, _, _, some (.sum T1 T2), v, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hrest⟩ := hrel
      refine ⟨ht, A1, A2, hEq, ?_⟩
      cases v with
      | inl v1 =>
          obtain ⟨u, hst, heq, hu⟩ := hrest
          exact ⟨u, hsteps.trans hst, (TmEq.conv hteq hEq).trans heq, hu⟩
      | inr v2 =>
          obtain ⟨u, hst, heq, hu⟩ := hrest
          exact ⟨u, hsteps.trans hst, (TmEq.conv hteq hEq).trans heq, hu⟩
  | .sum _ _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sum _ _, _, _, _, some .unit, _, _, _, _, hrel
  | .sum _ _, _, _, _, some .bool, _, _, _, _, hrel
  | .sum _ _, _, _, _, some .nat, _, _, _, _, hrel
  | .sum _ _, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .sum _ _, _, _, _, some (.list _), _, _, _, _, hrel
  | .sum _ _, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .list s, _, _, _, some (.list T), xs, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A0, hEq, hlist⟩ := hrel
      exact ⟨ht, A0, hEq, ExtRelList.expand hsteps (TmEq.conv hteq hEq) hlist⟩
  | .list _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .list _, _, _, _, some .unit, _, _, _, _, hrel
  | .list _, _, _, _, some .bool, _, _, _, _, hrel
  | .list _, _, _, _, some .nat, _, _, _, _, hrel
  | .list _, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .list _, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .list _, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .sigL s1, _, _, _, some T, _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htS := HasType.conv ht hEq
      exact ⟨ht, A1, A2, hEq,
        ExtRelSh.expand hSig (.fst htS) hsteps.fst (.fst_cong (TmEq.conv hteq hEq)) hr⟩
  | .sigL _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sigR s2, _, _, _, some T, _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htS := HasType.conv ht hEq
      have hA2wf : TyWf S [] (.snoc .nil A1) A2 := (tyWf_inv_sigma (htS.tyWf hSig)).2
      have hTyConv : TyEq S [] .nil (A2.tsubst1 (.fst _)) (A2.tsubst1 (.fst _)) :=
        (TyEq.tsubst1_cong .nil hA2wf (.fst htS) (.fst_cong (TmEq.conv hteq hEq))).sym
      have hr' := ExtRelSh.conv hTyConv hr
      exact ⟨ht, A1, A2, hEq,
        ExtRelSh.expand hSig (.snd htS) hsteps.snd (.snd_cong (TmEq.conv hteq hEq)) hr'⟩
  | .sigR _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sigB s1 s2, _, _, _, some (.pair T1 T2), _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, t1, t2, hst, heq, h1r, h2r⟩ := hrel
      exact ⟨ht, A1, A2, hEq, t1, t2, hsteps.trans hst, (TmEq.conv hteq hEq).trans heq, h1r, h2r⟩
  | .sigB _ _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .sigB _ _, _, _, _, some .unit, _, _, _, _, hrel
  | .sigB _ _, _, _, _, some .bool, _, _, _, _, hrel
  | .sigB _ _, _, _, _, some .nat, _, _, _, _, hrel
  | .sigB _ _, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .sigB _ _, _, _, _, some (.list _), _, _, _, _, hrel
  | .sigB _ _, _, _, _, some (.arr _ _), _, _, _, _, hrel => False.elim hrel
  | .piDrop s2, _, _, _, some T, _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htP := HasType.conv ht hEq
      exact ⟨ht, A1, A2, hEq, fun u hu =>
        ExtRelSh.expand hSig (.app htP hu) hsteps.app (.app_cong (TmEq.conv hteq hEq) (.refl hu)) (hr u hu)⟩
  | .piDrop _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .piKeep s1 s2, _, _, _, some (.arr T1 T2), _, ht, hsteps, hteq, hrel => by
      obtain ⟨_, A1, A2, hEq, hr⟩ := hrel
      have htP := HasType.conv ht hEq
      exact ⟨ht, A1, A2, hEq, fun u x hux =>
        ExtRelSh.expand hSig (.app htP hux.hasType) hsteps.app
          (.app_cong (TmEq.conv hteq hEq) (.refl hux.hasType)) (hr u x hux)⟩
  | .piKeep _ _, _, _, _, none, _, _, _, _, hrel => False.elim hrel
  | .piKeep _ _, _, _, _, some .unit, _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some .bool, _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some .nat, _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some (.pair _ _), _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some (.sum _ _), _, _, _, _, hrel
  | .piKeep _ _, _, _, _, some (.list _), _, _, _, _, hrel => False.elim hrel

theorem ExtRel.expand {S : Sig} (hSig : SigWf S) {A : Ty 0 0} {t t' : Tm 0 0}
    {e : Option IRTy} {v : OptDenote e}
    (ht : HasType S [] .nil t A) (hsteps : CSteps S t t') (hteq : TmEq S [] .nil t t' A)
    (hrel : ExtRel S A t' e v) : ExtRel S A t e v :=
  let ⟨sh, hsh⟩ := hrel; ⟨sh, ExtRelSh.expand hSig ht hsteps hteq hsh⟩

theorem ExtRel.conv {S : Sig} {A B : Ty 0 0} (hAB : TyEq S [] .nil A B)
    {t : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hrel : ExtRel S A t e v) : ExtRel S B t e v :=
  let ⟨sh, hsh⟩ := hrel; ⟨sh, ExtRelSh.conv hAB hsh⟩

/-! ### Canonical Head Eliminators for `ExtRelSh` -/

theorem ExtRelSh.elim_sum {S : Sig} (hSig : SigWf S) {A1 A2 : Ty 0 0} {t : Tm 0 0}
    {s1 s2 : EShape} {T1 T2 : IRTy} {v : (IRTy.sum T1 T2).denote}
    (h : ExtRelSh S (.sum A1 A2) t (.sum s1 s2) (some (.sum T1 T2)) v) :
    match v with
    | .inl v1 =>
        ∃ u, CSteps S t (.inl u) ∧ TmEq S [] .nil t (.inl u) (.sum A1 A2) ∧
          match s1.toIR with
          | none => T1 = .unit ∧ HasType S [] .nil u A1
          | some T1' => ∃ h : T1' = T1, ExtRelSh S A1 u s1 (some T1') (h ▸ v1)
    | .inr v2 =>
        ∃ u, CSteps S t (.inr u) ∧ TmEq S [] .nil t (.inr u) (.sum A1 A2) ∧
          match s2.toIR with
          | none => T2 = .unit ∧ HasType S [] .nil u A2
          | some T2' => ∃ h : T2' = T2, ExtRelSh S A2 u s2 (some T2') (h ▸ v2) := by
  obtain ⟨_, B1, B2, hEq, hrest⟩ := h
  obtain ⟨h1, h2⟩ := hEq.sum_inj hSig
  cases v with
  | inl v1 =>
      obtain ⟨u, hst, heq, hu⟩ := hrest
      refine ⟨u, hst, TmEq.conv heq hEq.sym, ?_⟩
      cases hs1 : s1.toIR with
      | none => rw [hs1] at hu; exact ⟨hu.1, .conv hu.2 h1.sym⟩
      | some T1' =>
          rw [hs1] at hu
          obtain ⟨rfl, hru⟩ := hu
          exact ⟨rfl, ExtRelSh.conv h1.sym hru⟩
  | inr v2 =>
      obtain ⟨u, hst, heq, hu⟩ := hrest
      refine ⟨u, hst, TmEq.conv heq hEq.sym, ?_⟩
      cases hs2 : s2.toIR with
      | none => rw [hs2] at hu; exact ⟨hu.1, .conv hu.2 h2.sym⟩
      | some T2' =>
          rw [hs2] at hu
          obtain ⟨rfl, hru⟩ := hu
          exact ⟨rfl, ExtRelSh.conv h2.sym hru⟩

theorem ExtRelSh.elim_list {S : Sig} {A0 : Ty 0 0} {t : Tm 0 0}
    {s : EShape} {T : IRTy} {xs : List T.denote}
    (h : ExtRelSh S (.list A0) t (.list s) (some (.list T)) xs) :
    ExtRelList S A0 (fun h x =>
      match s.toIR with
      | none => T = .unit ∧ HasType S [] .nil h A0
      | some T' => ∃ heq : T' = T, ExtRelSh S A0 h s (some T') (heq ▸ x)) t xs := by
  obtain ⟨_, B0, hEq, hlist⟩ := h
  have hAB := hEq.list_inj
  refine ExtRelList.map hEq.sym (fun hd x hp => ?_) hlist
  cases hs : s.toIR with
  | none => rw [hs] at hp; exact ⟨hp.1, .conv hp.2 hAB.sym⟩
  | some T' =>
      rw [hs] at hp
      obtain ⟨rfl, hrel⟩ := hp
      exact ⟨rfl, ExtRelSh.conv hAB.sym hrel⟩

theorem ExtRelSh.elim_sigL {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s1 : EShape} {T : IRTy} {v : T.denote}
    (h : ExtRelSh S (.sigma A1 A2) t (.sigL s1) (some T) v) :
    ExtRelSh S A1 (.fst t) s1 (some T) v := by
  obtain ⟨_, B1, B2, hEq, hr⟩ := h
  obtain ⟨h1, _⟩ := hEq.sigma_inj hSig
  exact ExtRelSh.conv h1.sym hr

theorem ExtRelSh.elim_sigR {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s2 : EShape} {T : IRTy} {v : T.denote}
    (h : ExtRelSh S (.sigma A1 A2) t (.sigR s2) (some T) v) :
    ExtRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T) v := by
  obtain ⟨ht, B1, B2, hEq, hr⟩ := h
  obtain ⟨_, h2⟩ := hEq.sigma_inj hSig
  exact ExtRelSh.conv (h2.sym.tsubst1 .nil (.fst ht)) hr

theorem ExtRelSh.elim_sigB {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy} {v : (IRTy.pair T1 T2).denote}
    (h : ExtRelSh S (.sigma A1 A2) t (.sigB s1 s2) (some (.pair T1 T2)) v) :
    ∃ t1 t2, CSteps S t (.pair t1 t2) ∧ TmEq S [] .nil t (.pair t1 t2) (.sigma A1 A2) ∧
      ExtRelSh S A1 t1 s1 (some T1) v.1 ∧
      ExtRelSh S (A2.tsubst1 t1) t2 s2 (some T2) v.2 := by
  obtain ⟨_, B1, B2, hEq, t1, t2, hst, heq, h1r, h2r⟩ := h
  obtain ⟨h1, h2⟩ := hEq.sigma_inj hSig
  have h1r' := ExtRelSh.conv h1.sym h1r
  have h2r' := ExtRelSh.conv (h2.sym.tsubst1 .nil h1r'.hasType) h2r
  exact ⟨t1, t2, hst, TmEq.conv heq hEq.sym, h1r', h2r'⟩

theorem ExtRelSh.elim_piDrop {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s2 : EShape} {T : IRTy} {v : T.denote}
    (h : ExtRelSh S (.pi A1 A2) t (.piDrop s2) (some T) v) :
    ∀ u, HasType S [] .nil u A1 → ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T) v := by
  obtain ⟨_, B1, B2, hEq, hr⟩ := h
  obtain ⟨h1, h2⟩ := hEq.pi_inj hSig
  intro u hu
  exact ExtRelSh.conv (h2.sym.tsubst1 .nil hu) (hr u (.conv hu h1))

theorem ExtRelSh.elim_piKeep {S : Sig} (hSig : SigWf S) {A1 : Ty 0 0} {A2 : Ty 0 1}
    {t : Tm 0 0} {s1 s2 : EShape} {T1 T2 : IRTy} {v : (IRTy.arr T1 T2).denote}
    (h : ExtRelSh S (.pi A1 A2) t (.piKeep s1 s2) (some (.arr T1 T2)) v) :
    ∀ u x, ExtRelSh S A1 u s1 (some T1) x →
      ExtRelSh S (A2.tsubst1 u) (.app t u) s2 (some T2) (v x) := by
  obtain ⟨_, B1, B2, hEq, hr⟩ := h
  obtain ⟨h1, h2⟩ := hEq.pi_inj hSig
  intro u x hux
  exact ExtRelSh.conv (h2.sym.tsubst1 .nil hux.hasType) (hr u x (ExtRelSh.conv h1 hux))

/-- Every canonical `Rep D t h` value belongs to `ExtRelSh S D.toTy t D.toEShape (some D.toIR) h`. -/
theorem Rep.extRelSh {S : Sig} :
    ∀ {D : DataTy} {t : Tm 0 0} {h : HostTy D},
      Rep D t h → ExtRelSh S D.toTy t D.toEShape (some D.toIR) h
  | .unit, _, _, .unit =>
      ⟨.tt .nil, .refl (.unit .nil), .refl, .refl (.tt .nil)⟩
  | .bool, _, _, .bTrue =>
      ⟨.true .nil, .refl (.bool .nil), .refl, .refl (.true .nil)⟩
  | .bool, _, _, .bFalse =>
      ⟨.false .nil, .refl (.bool .nil), .refl, .refl (.false .nil)⟩
  | .nat, _, _, .zero =>
      ⟨.zero .nil, .refl (.nat .nil), .zero .refl, .refl (.zero .nil)⟩
  | .nat, _, _, .succ hr => by
      have ih := hr.extRelSh (S := S)
      exact ⟨.succ ih.1, .refl (.nat .nil), .succ .refl ih.2.2.1, .succ_cong ih.2.2.2⟩
  | .pair A B, _, _, .pair ha hb => by
      have iha := ha.extRelSh (S := S)
      have ihb := hb.extRelSh (S := S)
      have hpair := (Rep.pair ha hb).hasType (S := S)
      refine ⟨hpair, A.toTy, B.toTy, .refl (DataTy.toTy_wf (.pair A B) .nil), _, _, .refl, .refl hpair, iha, ?_⟩
      rw [Ty.tsubst1, DataTy.toTy_tsubst]; exact ihb
  | .sum A B, _, _, .inl ha => by
      have iha := ha.extRelSh (S := S)
      have hinl := (Rep.inl (B := B) ha).hasType (S := S)
      refine ⟨hinl, A.toTy, B.toTy, .refl (DataTy.toTy_wf (.sum A B) .nil), _, .refl, .refl hinl, ?_⟩
      simp only [DataTy.toEShape_toIR]
      exact ⟨trivial, iha⟩
  | .sum A B, _, _, .inr hb => by
      have ihb := hb.extRelSh (S := S)
      have hinr := (Rep.inr (A := A) hb).hasType (S := S)
      refine ⟨hinr, A.toTy, B.toTy, .refl (DataTy.toTy_wf (.sum A B) .nil), _, .refl, .refl hinr, ?_⟩
      simp only [DataTy.toEShape_toIR]
      exact ⟨trivial, ihb⟩
  | .list A, _, _, .nil =>
      ⟨.nil (A.toTy_wf .nil), A.toTy, .refl (.list (A.toTy_wf .nil)), .refl, .refl (.nil (A.toTy_wf .nil))⟩
  | .list A, _, _, .cons ha hxs => by
      have iha := ha.extRelSh (S := S)
      have ihxs := hxs.extRelSh (S := S)
      have hcons := (Rep.cons ha hxs).hasType (S := S)
      refine ⟨hcons, A.toTy, .refl (.list (A.toTy_wf .nil)), _, _, .refl, .refl hcons, ?_,
        ExtRelSh.elim_list ihxs⟩
      simp only [DataTy.toEShape_toIR]
      exact ⟨trivial, iha⟩

/-- Extract canonical `BigEval` + `TmEq` + `Rep` from `ExtRelSh` at any observable `DataTy`. -/
theorem ExtRelSh.toData {S : Sig} (hSig : SigWf S) :
    ∀ (D : DataTy) {t : Tm 0 0} {h : HostTy D},
      ExtRelSh S D.toTy t D.toEShape (some D.toIR) h →
      BigEval S D t (D.reify h) ∧ TmEq S [] .nil t (D.reify h) D.toTy ∧ Rep D (D.reify h) h
  | .unit, t, (), hr => ⟨.unit hr.2.2.1, hr.2.2.2, .unit⟩
  | .bool, t, true, hr => ⟨.bTrue hr.2.2.1, hr.2.2.2, .bTrue⟩
  | .bool, t, false, hr => ⟨.bFalse hr.2.2.1, hr.2.2.2, .bFalse⟩
  | .nat, t, n, hr => ⟨hr.2.2.1, hr.2.2.2, Rep.reifyNat n⟩
  | .pair A B, t, (a, b), hr => by
      obtain ⟨t1, t2, hst, heq, hr1, hr2⟩ := ExtRelSh.elim_sigB hSig hr
      rw [Ty.tsubst1, DataTy.toTy_tsubst] at hr2
      obtain ⟨hb1, heq1, hrep1⟩ := ExtRelSh.toData hSig A hr1
      obtain ⟨hb2, heq2, hrep2⟩ := ExtRelSh.toData hSig B hr2
      have hA := A.toTy_wf (S := S) (d := 0) (n := 0) (Φ := []) .nil
      have hB := B.toTy_wf (S := S) (d := 0) (n := 1) (Φ := []) (.snoc .nil hA)
      have heq2' : TmEq S [] .nil t2 (B.reify b) (B.toTy.tsubst1 t1) := by
        rw [Ty.tsubst1, DataTy.toTy_tsubst]; exact heq2
      exact ⟨.pair hst hb1 hb2, heq.trans (.pair_cong hA hB heq1 heq2'), .pair hrep1 hrep2⟩
  | .sum A B, t, .inl a, hr => by
      obtain ⟨u, hst, heq, hu⟩ := ExtRelSh.elim_sum hSig hr
      simp only [DataTy.toEShape_toIR] at hu
      obtain ⟨_, hru⟩ := hu
      obtain ⟨hbu, hequ, hrepu⟩ := ExtRelSh.toData hSig A hru
      exact ⟨.inl hst hbu, heq.trans (.inl_cong (A.toTy_wf .nil) (B.toTy_wf .nil) hequ), .inl hrepu⟩
  | .sum A B, t, .inr b, hr => by
      obtain ⟨u, hst, heq, hu⟩ := ExtRelSh.elim_sum hSig hr
      simp only [DataTy.toEShape_toIR] at hu
      obtain ⟨_, hru⟩ := hu
      obtain ⟨hbu, hequ, hrepu⟩ := ExtRelSh.toData hSig B hru
      exact ⟨.inr hst hbu, heq.trans (.inr_cong (A.toTy_wf .nil) (B.toTy_wf .nil) hequ), .inr hrepu⟩
  | .list A, t, xs, hr => by
      have hlist := ExtRelSh.elim_list hr
      have aux : ∀ (ys : List (HostTy A)) (w : Tm 0 0),
          ExtRelList S A.toTy (fun h x =>
            match A.toEShape.toIR with
            | none => A.toIR = .unit ∧ HasType S [] .nil h A.toTy
            | some T' => ∃ heq : T' = A.toIR, ExtRelSh S A.toTy h A.toEShape (some T') (heq ▸ x)) w ys →
          BigEval S (.list A) w (reifyList A.reify ys) ∧
          TmEq S [] .nil w (reifyList A.reify ys) (.list A.toTy) ∧
          Rep (.list A) (reifyList A.reify ys) ys := by
        intro ys
        induction ys with
        | nil =>
            intro w ⟨hst, heq⟩
            exact ⟨.nil hst, heq, .nil⟩
        | cons y yr ih =>
            intro w ⟨hd, tl, hst, heq, hhd, htl⟩
            simp only [DataTy.toEShape_toIR] at hhd
            obtain ⟨_, hrhd⟩ := hhd
            obtain ⟨hbhd, heqhd, hrephd⟩ := ExtRelSh.toData hSig A hrhd
            obtain ⟨hbtl, heqtl, hreptl⟩ := ih tl htl
            exact ⟨.cons hst hbhd hbtl, heq.trans (.cons_cong heqhd heqtl), .cons hrephd hreptl⟩
      exact aux xs t hlist

/-! ### Stage 1 `com`/`fhcom` Refutable-Tube (`coe`) Elimination Theorems -/

theorem dsub_lift_single_comp_wk1 (r : Dim 0) :
    DSub.comp (DSub.lift (DSub.single r)) (DSub.wk1 (d := 0)) = DSub.id := by
  funext i
  refine Fin.cases rfl (fun j => Fin.elim0 j) i

theorem fhcom_nat_extRelSh {S : Sig} (hSig : SigWf S) {r r' : Dim 0} {φ : Cof 0}
    (href : isRefutable0 φ = true) :
    ∀ {k : Nat} {t : Tm 1 0} {b : Tm 0 0},
      HasType S [φ.dshift] .nil t .nat →
      ExtRelSh S .nat b .nat (some .nat) k →
      ExtRelSh S .nat (.fhcom .nat r r' φ t b) .nat (some .nat) k
  | 0, t, b, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      obtain ⟨hb, _, hbig, hbeq⟩ := hrel
      cases hbig with
      | zero hst =>
          have hcap : TmEq S [φ] .nil (t.dsubst1 r) b .nat :=
            .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
          have hfhTy : HasType S [] .nil (.fhcom .nat r r' φ t b) .nat :=
            .fhcom rfl (.nat .nil) ht hb hcap
          have hfhSt : CSteps S (.fhcom .nat r r' φ t b) .zero :=
            (CSteps.fhcom_cap hst).trans (.single (.fhcom_zero href))
          have hfhEq : TmEq S [] .nil (.fhcom .nat r r' φ t b) .zero .nat :=
            TmEq.fhcom_zero ht hb (.absurd hbotD ht (.zero .nil)) hbeq
          exact ⟨hfhTy, .refl (.nat .nil), .zero hfhSt, hfhEq⟩
  | k + 1, t, b, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      obtain ⟨hb, _, hbig, hbeq⟩ := hrel
      cases hbig with
      | @succ _ u _ hst hbu =>
          obtain ⟨hbst, htsucc⟩ := hst.preserves hSig hb
          obtain ⟨hu, _⟩ := htsucc.inv_succ hSig
          have hueq := hbu.tmEq_nat hSig hu
          have hcap : TmEq S [φ] .nil (t.dsubst1 r) b .nat :=
            .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
          have hfhTy : HasType S [] .nil (.fhcom .nat r r' φ t b) .nat :=
            .fhcom rfl (.nat .nil) ht hb hcap
          have hAbortTy : HasType S [φ.dshift] .nil .abort .nat := .abort hbotD (.nat .nil)
          have hSubRel := fhcom_nat_extRelSh hSig (r := r) (r' := r') href (k := k) hAbortTy
            ⟨hu, .refl (.nat .nil), hbu, hueq⟩
          have hfhSt : CSteps S (.fhcom .nat r r' φ t b) (.succ (.fhcom .nat r r' φ .abort u)) :=
            (CSteps.fhcom_cap hst).trans (.single (.fhcom_succ href))
          have htEq : TmEq S [φ.dshift] .nil t (.succ .abort) .nat :=
            .absurd hbotD ht (.succ hAbortTy)
          have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u .nat :=
            .absurd hbot (.abort hbot (.nat .nil)) (hu.faceCons _)
          have hfhEq1 : TmEq S [] .nil (.fhcom .nat r r' φ t b)
              (.succ (.fhcom .nat r r' φ .abort u)) .nat :=
            TmEq.fhcom_succ ht hAbortTy htEq hb hu hbst hcap hcap0
          exact ⟨hfhTy, .refl (.nat .nil), .succ hfhSt hSubRel.2.2.1, hfhEq1.trans (.succ_cong hSubRel.2.2.2)⟩

def shSize : EShape → Nat
  | .erased => 0
  | .unit | .bool | .nat => 1
  | .sum s1 s2 => shSize s1 + shSize s2 + 1
  | .list s => shSize s + 1
  | .sigL s1 => shSize s1 + 1
  | .sigR s2 => shSize s2 + 1
  | .sigB s1 s2 => shSize s1 + shSize s2 + 1
  | .piDrop s2 => shSize s2 + 1
  | .piKeep s1 s2 => shSize s1 + shSize s2 + 1

theorem shSize_eq_zero {sh : EShape} (h : shSize sh = 0) : sh = .erased := by
  cases sh <;> first | rfl | (simp [shSize] at h)

theorem com_refutable_extRelSh_aux {S : Sig} (hSig : SigWf S) :
    ∀ (k : Nat) {A : Ty 1 0}, shSize (eraseShape A) ≤ k → A.isF2Skeleton = true →
      ∀ {r r' : Dim 0} {φ : Cof 0}, isRefutable0 φ = true →
      ∀ {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e},
        TyWf S [] .nil A →
        HasType S [φ.dshift] .nil t A →
        ExtRelSh S (A.dsubst1 r) b (eraseShape A) e v →
        ExtRelSh S (A.dsubst1 r') (.com A r r' φ t b) (eraseShape A) e v
  | 0, A, hle, _, r, r', φ, href, t, b, e, v, hA, ht, hrel => by
      have hsh : eraseShape A = .erased := shSize_eq_zero (Nat.eq_zero_of_le_zero hle)
      rw [hsh] at hrel ⊢
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hb : HasType S [] .nil b (A.dsubst1 r) := hrel.hasType
      have hcap : TmEq S [φ] .nil (t.dsubst1 r) b (A.dsubst1 r) :=
        .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
      cases e with
      | none => exact .com hA ht hb hcap
      | some _ => exact False.elim hrel
  | k + 1, A, hle, hf2, r, r', φ, href, t, b, e, v, hA, ht, hrel => by
      have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
      have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
      have hb : HasType S [] .nil b (A.dsubst1 r) := hrel.hasType
      have hcap : TmEq S [φ] .nil (t.dsubst1 r) b (A.dsubst1 r) :=
        .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r) (hb.faceCons _)
      have hcomTy : HasType S [] .nil (.com A r r' φ t b) (A.dsubst1 r') :=
        .com hA ht hb hcap
      cases A with
      | el _ | glue _ _ _ _ | quot _ _ | pushout _ _ _ _ _ => simp [Ty.isF2Skeleton] at hf2
      | pathP _ _ _ | id _ _ _ =>
          cases e with
          | none => exact hcomTy
          | some _ => exact False.elim hrel
      | unOp op A1 =>
          cases op with
          | susp | trunc => simp [Ty.isF2Skeleton] at hf2
          | list =>
              have hA1 := hA.inv_list
              have hle1 : shSize (eraseShape A1) ≤ k := by simp [eraseShape, shSize] at hle; omega
              cases e with
              | none => exact False.elim hrel
              | some T =>
                  cases T with
                  | list T0 =>
                      have hlist := ExtRelSh.elim_list (A0 := A1.dsubst1 r) hrel
                      refine ⟨hcomTy, A1.dsubst1 r', .refl (.list (hA1.dsubst1 r')), ?_⟩
                      have aux : ∀ (ys : List T0.denote) (t0 : Tm 1 0) (b0 : Tm 0 0),
                          HasType S [φ.dshift] .nil t0 (.list A1) →
                          HasType S [] .nil b0 (.list (A1.dsubst1 r)) →
                          ExtRelList S (A1.dsubst1 r) (fun h x =>
                            match (eraseShape A1).toIR with
                            | none => T0 = .unit ∧ HasType S [] .nil h (A1.dsubst1 r)
                            | some T' => ∃ heq : T' = T0, ExtRelSh S (A1.dsubst1 r) h (eraseShape A1) (some T') (heq ▸ x)) b0 ys →
                          ExtRelList S (A1.dsubst1 r') (fun h x =>
                            match (eraseShape A1).toIR with
                            | none => T0 = .unit ∧ HasType S [] .nil h (A1.dsubst1 r')
                            | some T' => ∃ heq : T' = T0, ExtRelSh S (A1.dsubst1 r') h (eraseShape A1) (some T') (heq ▸ x))
                            (.com (.list A1) r r' φ t0 b0) ys := by
                        intro ys
                        induction ys with
                        | nil =>
                            intro t0 b0 ht0 hb0 ⟨hst, heq⟩
                            have htEq : TmEq S [φ.dshift] .nil t0 .nil (.list A1) :=
                              .absurd hbotD ht0 (.nil (hA1.faceCons _))
                            exact ⟨(CSteps.com_cap hst).trans (.single (.com_list_nil href)),
                              TmEq.com_list_nil hA1 ht0 htEq hb0 heq⟩
                        | cons y yr ih =>
                            intro t0 b0 ht0 hb0 ⟨bh, bt, hst, heq, hhd, htl⟩
                            have hcap0 : TmEq S [φ] .nil (t0.dsubst1 r) b0 (.list (A1.dsubst1 r)) :=
                              .absurd hbot (HasType.dsubst1_face (Φ := []) (Γ := .nil) ht0 r) (hb0.faceCons _)
                            have hConsTy := (heq.hasTypes hSig).2
                            obtain ⟨_, _, hbh0, hbt0, hLEq⟩ := hConsTy.inv_cons hSig
                            have hbh : HasType S [] .nil bh (A1.dsubst1 r) := .conv hbh0 hLEq.list_inj
                            have hbt : HasType S [] .nil bt (.list (A1.dsubst1 r)) := .conv hbt0 hLEq
                            have hAbortH : HasType S [φ.dshift] .nil .abort A1 := .abort hbotD (hA1.faceCons _)
                            have hAbortT : HasType S [φ.dshift] .nil .abort (.list A1) :=
                              .abort hbotD (.list (hA1.faceCons _))
                            have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (.list A1) :=
                              .absurd hbotD ht0 (.cons hAbortH hAbortT)
                            have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh (A1.dsubst1 r) :=
                              .absurd hbot (.abort hbot ((hA1.dsubst1 r).faceCons _)) (hbh.faceCons _)
                            have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list (A1.dsubst1 r)) :=
                              .absurd hbot (.abort hbot (.list ((hA1.dsubst1 r).faceCons _))) (hbt.faceCons _)
                            refine ⟨.com A1 r r' φ .abort bh, .com (.list A1) r r' φ .abort bt,
                              (CSteps.com_cap hst).trans (.single (.com_list_cons href)),
                              TmEq.com_list_cons hA1 ht0 hAbortH hAbortT htEq hb0 hbh hbt heq hcap0 hcapH hcapT,
                              ?_, ih .abort bt hAbortT hbt htl⟩
                            cases he1 : (eraseShape A1).toIR with
                            | none =>
                                rw [he1] at hhd
                                exact ⟨hhd.1, .com hA1 hAbortH hhd.2 hcapH⟩
                            | some T' =>
                                rw [he1] at hhd
                                obtain ⟨rfl, hru⟩ := hhd
                                exact ⟨rfl, com_refutable_extRelSh_aux hSig k hle1 hf2 href hA1 hAbortH hru⟩
                      exact aux v t b ht hb hlist
                  | _ => exact False.elim hrel
      | leaf lk =>
          cases lk with
          | u _ | s1 => simp [Ty.isF2Skeleton] at hf2
          | empty =>
              cases e with
              | none => exact hcomTy
              | some _ => exact False.elim hrel
          | unit =>
              cases e with
              | none => exact False.elim hrel
              | some T =>
                  cases T with
                  | unit =>
                      cases v
                      exact ⟨hcomTy, .refl (.unit .nil), .single .com_unit, TmEq.com_unit ht hb hcap⟩
                  | _ => exact False.elim hrel
          | bool =>
              cases e with
              | none => exact False.elim hrel
              | some T =>
                  cases T with
                  | bool =>
                      obtain ⟨_, _, hst, heq⟩ := hrel
                      have hcomFh : CStep S (.com .bool r r' φ t b) (.fhcom .bool r r' φ t b) :=
                        .com_fhcom (A := .bool) rfl
                      have hcomFhEq : TmEq S [] .nil (.com .bool r r' φ t b) (.fhcom .bool r r' φ t b) .bool :=
                        TmEq.com_fhcom (A := .bool) rfl (.bool .nil) ht hb hcap
                      cases v with
                      | true =>
                          have hfhSt : CSteps S (.com .bool r r' φ t b) .true :=
                            .step hcomFh ((CSteps.fhcom_cap hst).trans (.single (.fhcom_true href)))
                          have hfhEq : TmEq S [] .nil (.fhcom .bool r r' φ t b) .true .bool :=
                            TmEq.fhcom_true ht hb (.absurd hbotD ht (.true .nil)) heq
                          exact ⟨hcomTy, .refl (.bool .nil), hfhSt, hcomFhEq.trans hfhEq⟩
                      | false =>
                          have hfhSt : CSteps S (.com .bool r r' φ t b) .false :=
                            .step hcomFh ((CSteps.fhcom_cap hst).trans (.single (.fhcom_false href)))
                          have hfhEq : TmEq S [] .nil (.fhcom .bool r r' φ t b) .false .bool :=
                            TmEq.fhcom_false ht hb (.absurd hbotD ht (.false .nil)) heq
                          exact ⟨hcomTy, .refl (.bool .nil), hfhSt, hcomFhEq.trans hfhEq⟩
                  | _ => exact False.elim hrel
          | nat =>
              cases e with
              | none => exact False.elim hrel
              | some T =>
                  cases T with
                  | nat =>
                      have hfhRel := fhcom_nat_extRelSh hSig href (r := r) (r' := r') ht hrel
                      have hcomFh : CStep S (.com .nat r r' φ t b) (.fhcom .nat r r' φ t b) :=
                        .com_fhcom (A := .nat) rfl
                      have hcomFhEq : TmEq S [] .nil (.com .nat r r' φ t b) (.fhcom .nat r r' φ t b) .nat :=
                        TmEq.com_fhcom (A := .nat) rfl (.nat .nil) ht hb hcap
                      exact ExtRelSh.expand hSig hcomTy (.single hcomFh) hcomFhEq hfhRel
                  | _ => exact False.elim hrel
      | sum A1 A2 =>
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
          obtain ⟨hf2_1, hf2_2⟩ := hf2
          obtain ⟨hA1, hA2⟩ := tyWf_inv_sum hA
          have hle1 : shSize (eraseShape A1) ≤ k := by simp [eraseShape, shSize] at hle; omega
          have hle2 : shSize (eraseShape A2) ≤ k := by simp [eraseShape, shSize] at hle; omega
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | sum T1 T2 =>
                  have hsum := ExtRelSh.elim_sum hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                  refine ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r',
                    .refl (.sum (hA1.dsubst1 r') (hA2.dsubst1 r')), ?_⟩
                  cases v with
                  | inl v1 =>
                      obtain ⟨u, hst, heq, hu⟩ := hsum
                      have hAbort1 : HasType S [φ.dshift] .nil .abort A1 := .abort hbotD (hA1.faceCons _)
                      have htEq : TmEq S [φ.dshift] .nil t (.inl .abort) (.sum A1 A2) :=
                        .absurd hbotD ht (.inl (hA1.faceCons _) (hA2.faceCons _) hAbort1)
                      have hStepAll : CSteps S (.com (.sum A1 A2) r r' φ t b) (.inl (.com A1 r r' φ .abort u)) :=
                        (CSteps.com_cap hst).trans (.single (.com_sum_inl href))
                      have huTy : HasType S [] .nil u (A1.dsubst1 r) := by
                        have hInlTy := (heq.hasTypes hSig).2
                        obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInlTy.inv_inl hSig
                        exact .conv hu0 (hSumEq.sum_inj hSig).1
                      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A1.dsubst1 r) :=
                        .absurd hbot (.abort hbot ((hA1.dsubst1 r).faceCons _)) (huTy.faceCons _)
                      have hEqAll : TmEq S [] .nil (.com (.sum A1 A2) r r' φ t b)
                          (.inl (.com A1 r r' φ .abort u)) (.sum (A1.dsubst1 r') (A2.dsubst1 r')) :=
                        TmEq.com_sum_inl hA1 hA2 ht hAbort1 htEq hb huTy heq hcap hcap0
                      refine ⟨.com A1 r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                      cases he1 : (eraseShape A1).toIR with
                      | none =>
                          rw [he1] at hu
                          exact ⟨hu.1, .com hA1 hAbort1 hu.2 hcap0⟩
                      | some T1' =>
                          rw [he1] at hu
                          obtain ⟨rfl, hru⟩ := hu
                          exact ⟨rfl, com_refutable_extRelSh_aux hSig k hle1 hf2_1 href hA1 hAbort1 hru⟩
                  | inr v2 =>
                      obtain ⟨u, hst, heq, hu⟩ := hsum
                      have hAbort2 : HasType S [φ.dshift] .nil .abort A2 := .abort hbotD (hA2.faceCons _)
                      have htEq : TmEq S [φ.dshift] .nil t (.inr .abort) (.sum A1 A2) :=
                        .absurd hbotD ht (.inr (hA1.faceCons _) (hA2.faceCons _) hAbort2)
                      have hStepAll : CSteps S (.com (.sum A1 A2) r r' φ t b) (.inr (.com A2 r r' φ .abort u)) :=
                        (CSteps.com_cap hst).trans (.single (.com_sum_inr href))
                      have huTy : HasType S [] .nil u (A2.dsubst1 r) := by
                        have hInrTy := (heq.hasTypes hSig).2
                        obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInrTy.inv_inr hSig
                        exact .conv hu0 (hSumEq.sum_inj hSig).2
                      have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u (A2.dsubst1 r) :=
                        .absurd hbot (.abort hbot ((hA2.dsubst1 r).faceCons _)) (huTy.faceCons _)
                      have hEqAll : TmEq S [] .nil (.com (.sum A1 A2) r r' φ t b)
                          (.inr (.com A2 r r' φ .abort u)) (.sum (A1.dsubst1 r') (A2.dsubst1 r')) :=
                        TmEq.com_sum_inr hA1 hA2 ht hAbort2 htEq hb huTy heq hcap hcap0
                      refine ⟨.com A2 r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                      cases he2 : (eraseShape A2).toIR with
                      | none =>
                          rw [he2] at hu
                          exact ⟨hu.1, .com hA2 hAbort2 hu.2 hcap0⟩
                      | some T2' =>
                          rw [he2] at hu
                          obtain ⟨rfl, hru⟩ := hu
                          exact ⟨rfl, com_refutable_extRelSh_aux hSig k hle2 hf2_2 href hA2 hAbort2 hru⟩
              | _ => exact False.elim hrel
      | binder bk A1 A2 =>
        cases bk with
        | sigma =>
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
          obtain ⟨hf2_1, hf2_2⟩ := hf2
          obtain ⟨hA1, hA2⟩ := tyWf_inv_sigma hA
          have hEqSig : TmEq S [] .nil (.com (.sigma A1 A2) r r' φ t b)
              (comSigmaReduct A1 A2 r r' φ t b) (.sigma (A1.dsubst1 r') (A2.dsubst1 r')) :=
            TmEq.com_sigma hA1 hA2 ht hb hcap
          have hRedTy := (hEqSig.hasTypes hSig).2
          unfold comSigmaReduct at hEqSig hRedTy
          dsimp only at hEqSig hRedTy
          let fstFill : Tm 1 0 :=
            .com (A1.dsubst DSub.wk1) r.dshift (.var 0) φ.dshift (.fst (t.dsubst DSub.wk1)) (.fst b.dshift)
          let p1 : Tm 0 0 := .com A1 r r' φ (.fst t) (.fst b)
          let p2 : Tm 0 0 := .com (A2.tsubst1 fstFill) r r' φ (.snd t) (.snd b)
          obtain ⟨_, _, _, _, hp1_0, hp2_0, hPairEq⟩ := hRedTy.inv_pair hSig
          obtain ⟨hP1Ty, hP2Ty⟩ := hPairEq.sigma_inj hSig
          have hp1 : HasType S [] .nil p1 (A1.dsubst1 r') := .conv hp1_0 hP1Ty
          have hp2 : HasType S [] .nil p2 ((A2.dsubst1 r').tsubst1 p1) :=
            .conv hp2_0 (hP2Ty.tsubst1 .nil hp1_0)
          obtain ⟨hA2Fill, hSndT, _, _, hA2Fill_r'⟩ := hp2.inv_com hSig
          have hFstFill_r : fstFill.dsubst1 r = .com A1 r r φ (.fst t) (.fst b) := by
            simp only [fstFill, Tm.dsubst1, Tm.dsubst, Ty.dsubst_comp, Tm.dsubst_comp,
              dsub_lift_single_comp_wk1, Ty.dsubst_id, Tm.dsubst_id,
              Dim.dshift, DSub.single_shift, Cof.dsubst1_dshift, Dim.subst, DSub.single, Fin.cases_zero]
            cases r with
            | zero | one => rfl
            | var i => exact Fin.elim0 i
          have hFstFillEq_r : TmEq S [] .nil (fstFill.dsubst1 r) (.fst b) (A1.dsubst1 r) := by
            rw [hFstFill_r]
            exact TmEq.com_refl (.refl r) hA1 (.fst ht) (.fst hb) (.fst_cong hcap)
          have hA2r : TyWf S [] (.snoc .nil (A1.dsubst1 r)) (A2.dsubst1 r) :=
            hA2.dsubst (DSub.single r)
          have hA2Fill_r_eq : TyEq S [] .nil ((A2.dsubst1 r).tsubst1 (.fst b))
              ((A2.tsubst1 fstFill).dsubst1 r) := by
            simp only [Ty.dsubst1]
            rw [Ty.tsubst1_dsubst]
            exact TyEq.tsubst1_cong .nil hA2r (.fst hb) hFstFillEq_r.sym
          have hf2_fill : (A2.tsubst1 fstFill).isF2Skeleton = true := by
            rw [Ty.tsubst1, isF2Skeleton_tsubst]; exact hf2_2
          have hA1r' : TyWf S [] .nil (A1.dsubst1 r') := hA1.dsubst (DSub.single r')
          have hA2r' : TyWf S [] (.snoc .nil (A1.dsubst1 r')) (A2.dsubst1 r') :=
            hA2.dsubst (DSub.single r')
          have hshFill : eraseShape (A2.tsubst1 fstFill) = eraseShape A2 := eraseShape_tsubst1 A2 fstFill
          have hSigWf' : TyWf S [] .nil (.sigma (A1.dsubst1 r') (A2.dsubst1 r')) := .sigma hA1r' hA2r'
          cases he1 : eraseTyOpt A1 with
          | none =>
              cases he2 : eraseTyOpt A2 with
              | none =>
                  have hSh := eraseShape_sigma_nn he1 he2
                  rw [hSh] at hrel ⊢
                  cases e with
                  | none => exact hcomTy
                  | some _ => exact False.elim hrel
              | some T2' =>
                  have hSh := eraseShape_sigma_ns he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      have hle2 : shSize (eraseShape (A2.tsubst1 fstFill)) ≤ k := by
                        rw [hshFill]; simp [shSize] at hle; omega
                      have hr2 := ExtRelSh.elim_sigR hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                      have hp2Rel0 := com_refutable_extRelSh_aux hSig k hle2 hf2_fill (r' := r') href hA2Fill hSndT
                        (by rw [hshFill]; exact ExtRelSh.conv hA2Fill_r_eq hr2)
                      rw [hshFill] at hp2Rel0
                      have hp2Rel := ExtRelSh.conv hA2Fill_r' hp2Rel0
                      have hFstComEq : TmEq S [] .nil (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 (A1.dsubst1 r') :=
                        (TmEq.fst_cong hEqSig).trans (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)
                      have hSndTyEq : TyEq S [] .nil ((A2.dsubst1 r').tsubst1 p1)
                          ((A2.dsubst1 r').tsubst1 (.fst (.com (.sigma A1 A2) r r' φ t b))) :=
                        (TyEq.tsubst1_cong .nil hA2r' (.fst hcomTy) hFstComEq).sym
                      have hSndSt : CSteps S (.snd (.com (.sigma A1 A2) r r' φ t b)) p2 :=
                        (CSteps.snd (.single .com_sigma)).trans (.single .sigma_snd)
                      have hSndEq : TmEq S [] .nil (.snd (.com (.sigma A1 A2) r r' φ t b)) p2
                          ((A2.dsubst1 r').tsubst1 (.fst (.com (.sigma A1 A2) r r' φ t b))) :=
                        (TmEq.snd_cong hEqSig).trans
                          ((TmEq.sigma_snd_beta hA1r' hA2r' hp1 hp2).conv
                            ((TyEq.tsubst1_cong .nil hA2r' (.fst (.pair hA1r' hA2r' hp1 hp2))
                              (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)).sym.trans
                                (TyEq.tsubst1_cong .nil hA2r' (.fst hcomTy) (.fst_cong hEqSig)).sym))
                      exact ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hSigWf',
                        ExtRelSh.expand hSig (.snd hcomTy) hSndSt hSndEq (ExtRelSh.conv hSndTyEq hp2Rel)⟩
          | some T1' =>
              cases he2 : eraseTyOpt A2 with
              | none =>
                  have hSh := eraseShape_sigma_sn he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      have hle1 : shSize (eraseShape A1) ≤ k := by simp [shSize] at hle; omega
                      have hr1 := ExtRelSh.elim_sigL hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                      have hp1Rel := com_refutable_extRelSh_aux hSig k hle1 hf2_1 (r' := r') href hA1 (.fst ht) hr1
                      have hFstSt : CSteps S (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 :=
                        (CSteps.fst (.single .com_sigma)).trans (.single .sigma_fst)
                      have hFstEq : TmEq S [] .nil (.fst (.com (.sigma A1 A2) r r' φ t b)) p1 (A1.dsubst1 r') :=
                        (TmEq.fst_cong hEqSig).trans (TmEq.sigma_fst_beta hA1r' hA2r' hp1 hp2)
                      exact ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hSigWf',
                        ExtRelSh.expand hSig (.fst hcomTy) hFstSt hFstEq hp1Rel⟩
              | some T2' =>
                  have hSh := eraseShape_sigma_ss he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      cases T with
                      | pair T1 T2 =>
                          have hle1 : shSize (eraseShape A1) ≤ k := by simp [shSize] at hle; omega
                          have hle2 : shSize (eraseShape (A2.tsubst1 fstFill)) ≤ k := by
                            rw [hshFill]; simp [shSize] at hle; omega
                          obtain ⟨t1, t2, hst, heq, hr1, hr2⟩ :=
                            ExtRelSh.elim_sigB hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                          have hA1r : TyWf S [] .nil (A1.dsubst1 r) := hA1.dsubst (DSub.single r)
                          have hFstSt_b : CSteps S (.fst b) t1 := (CSteps.fst hst).trans (.single .sigma_fst)
                          have hFstEq_b : TmEq S [] .nil (.fst b) t1 (A1.dsubst1 r) :=
                            (TmEq.fst_cong heq).trans (TmEq.sigma_fst_beta hA1r hA2r hr1.hasType hr2.hasType)
                          have hFstRel_b := ExtRelSh.expand hSig (.fst hb) hFstSt_b hFstEq_b hr1
                          have hSndSt_b : CSteps S (.snd b) t2 := (CSteps.snd hst).trans (.single .sigma_snd)
                          have hTyConv_b1 :=
                            (TyEq.tsubst1_cong .nil hA2r (.fst (.pair hA1r hA2r hr1.hasType hr2.hasType))
                              (TmEq.sigma_fst_beta hA1r hA2r hr1.hasType hr2.hasType)).sym
                          have hTyConv_b2 := (TyEq.tsubst1_cong .nil hA2r (.fst hb) (.fst_cong heq)).sym
                          have hSndEq_b : TmEq S [] .nil (.snd b) t2 ((A2.dsubst1 r).tsubst1 (.fst b)) :=
                            (TmEq.snd_cong heq).trans
                              (((TmEq.sigma_snd_beta hA1r hA2r hr1.hasType hr2.hasType).conv hTyConv_b1).conv hTyConv_b2)
                          have hSndRel_b := ExtRelSh.expand hSig (.snd hb) hSndSt_b hSndEq_b
                            (ExtRelSh.conv (hTyConv_b1.trans hTyConv_b2) hr2)
                          have hp1Rel := com_refutable_extRelSh_aux hSig k hle1 hf2_1 (r' := r') href hA1 (.fst ht) hFstRel_b
                          have hp2Rel0 := com_refutable_extRelSh_aux hSig k hle2 hf2_fill (r' := r') href hA2Fill hSndT
                            (by rw [hshFill]; exact ExtRelSh.conv hA2Fill_r_eq hSndRel_b)
                          rw [hshFill] at hp2Rel0
                          have hp2Rel := ExtRelSh.conv hA2Fill_r' hp2Rel0
                          exact ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hSigWf',
                            p1, p2, .single .com_sigma, hEqSig, hp1Rel, hp2Rel⟩
                      | _ => exact False.elim hrel
        | pi =>
          simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
          obtain ⟨hf2_1, hf2_2⟩ := hf2
          obtain ⟨hA1, hA2⟩ := tyWf_inv_pi hA
          have hEqPi : TmEq S [] .nil (.com (.pi A1 A2) r r' φ t b)
              (comPiReduct A1 A2 r r' φ t b) (.pi (A1.dsubst1 r') (A2.dsubst1 r')) :=
            TmEq.com_pi hA1 hA2 ht hb hcap
          have hRedTy := (hEqPi.hasTypes hSig).2
          unfold comPiReduct at hEqPi hRedTy
          dsimp only at hEqPi hRedTy
          let back : Tm 1 1 := Tm.coe (A1.tshift.dsubst DSub.wk1) r'.dshift (.var 0) (.var 0)
          let backAtR : Tm 0 1 := Tm.coe A1.tshift r' r (.var 0)
          let B' : Ty 1 1 := A2.tsubst (TSub.replace0 back)
          let tube : Tm 1 1 := .app t.tshift back
          let cap : Tm 0 1 := .app b.tshift backAtR
          obtain ⟨B0, _, hBody0, hPiEq⟩ := hRedTy.inv_lam hSig
          obtain ⟨_, hB0Eq⟩ := hPiEq.pi_inj hSig
          have hBody : HasType S [] (.snoc .nil (A1.dsubst1 r'))
              (.com B' r r' φ tube cap) (A2.dsubst1 r') := .conv hBody0 hB0Eq
          have hPiWf' : TyWf S [] .nil (.pi (A1.dsubst1 r') (A2.dsubst1 r')) :=
            .pi (hA1.dsubst (DSub.single r')) (hA2.dsubst (DSub.single r'))
          have hStepApp : ∀ {u : Tm 0 0} {T2 : IRTy} {v2 : T2.denote},
              shSize (eraseShape A2) ≤ k →
              ∀ (hu : HasType S [] .nil u (A1.dsubst1 r')),
              ExtRelSh S ((A2.dsubst1 r).tsubst1 (Tm.coe A1 r' r u))
                (.app b (Tm.coe A1 r' r u)) (eraseShape A2) (some T2) v2 →
              ExtRelSh S ((A2.dsubst1 r').tsubst1 u)
                (.app (.com (.pi A1 A2) r r' φ t b) u) (eraseShape A2) (some T2) v2 := by
            intro u T2 v2 hle2 hu hAppBRel
            have hSubBody : HasType S [] .nil ((Tm.com B' r r' φ tube cap).tsubst1 u)
                ((A2.dsubst1 r').tsubst1 u) := hBody.tsubst1 .nil hu
            simp only [Tm.tsubst1, Tm.tsubst] at hSubBody
            obtain ⟨hBuWf, hTubeU, _, _, hBuR'⟩ := hSubBody.inv_com hSig
            have hCapU_eq : cap.tsubst (TSub.single u) = .app b (Tm.coe A1 r' r u) := by
              simp only [cap, backAtR, Tm.coe, Tm.tsubst, Tm.tshift, Tm.tsubst_tren,
                Ty.tshift, Ty.tsubst_tren, TSub.single, Fin.cases_zero]
              have h1 : (fun x : Fin 0 => Fin.cases u Tm.var (TRen.shift x)) = TSub.id :=
                funext (fun i => Fin.elim0 i)
              have h2 : (fun x : Fin 0 => (TSub.single u).dshift (TRen.shift x)) = TSub.id :=
                funext (fun i => Fin.elim0 i)
              rw [h1, h2, Tm.tsubst_id, Ty.tsubst_id]
            have hBu_r_eq : (B'.tsubst (TSub.dshift (TSub.single u))).dsubst1 r =
                (A2.dsubst1 r).tsubst1 (Tm.coe A1 r' r u) := by
              simp only [B', Ty.tsubst_comp, Ty.dsubst1, Ty.tsubst_dsubst_comm, Ty.tsubst1]
              congr 1; funext x
              refine Fin.cases ?_ (fun j => Fin.elim0 j) x
              simp only [TSub.dsubst, TSub.comp, TSub.replace0, TSub.dshift, TSub.single,
                Fin.cases_zero, back, Tm.coe, Tm.tsubst, Tm.dsubst, Tm.dsubst_comp,
                Ty.tshift, Dim.dshift, DSub.single_shift,
                Dim.subst, DSub.single, Cof.dsubst, Tm.dsubst_id]
              have hA1sub : (Ty.dsubst (DSub.single r).lift
                  (Ty.tsubst (TSub.dsubst DSub.shift (TSub.dsubst DSub.shift (TSub.single u)))
                    (Ty.dsubst DSub.wk1 (Ty.tren TRen.shift A1)))) = A1 := by
                rw [Ty.dsubst_tren_comm, Ty.tsubst_tren]
                have h0 : (fun y : Fin 0 =>
                    TSub.dsubst DSub.shift (TSub.dsubst DSub.shift (TSub.single u)) (TRen.shift y)) = TSub.id :=
                  funext (fun i => Fin.elim0 i)
                rw [h0, Ty.tsubst_id, Ty.dsubst_comp, dsub_lift_single_comp_wk1, Ty.dsubst_id]
              rw [hA1sub]
              cases r' with
              | zero | one => rfl
              | var i => exact Fin.elim0 i
            have hshBu : eraseShape (B'.tsubst (TSub.dshift (TSub.single u))) = eraseShape A2 := by
              simp [B', eraseShape_tsubst]
            have hleBu : shSize (eraseShape (B'.tsubst (TSub.dshift (TSub.single u)))) ≤ k := by
              rw [hshBu]; exact hle2
            have hf2_bu : (B'.tsubst (TSub.dshift (TSub.single u))).isF2Skeleton = true := by
              simp [B', hf2_2]
            have hCapU_rel : ExtRelSh S ((B'.tsubst (TSub.dshift (TSub.single u))).dsubst1 r)
                (cap.tsubst (TSub.single u)) (eraseShape (B'.tsubst (TSub.dshift (TSub.single u))))
                (some T2) v2 := by
              rw [hCapU_eq, hBu_r_eq, hshBu]; exact hAppBRel
            have hComU_rel :=
              com_refutable_extRelSh_aux hSig k hleBu hf2_bu (r' := r') href hBuWf hTubeU hCapU_rel
            rw [hshBu] at hComU_rel
            have hComU_rel' := ExtRelSh.conv hBuR' hComU_rel
            have hAppSt : CSteps S (.app (.com (.pi A1 A2) r r' φ t b) u)
                ((Tm.com B' r r' φ tube cap).tsubst1 u) :=
              (CSteps.app (.single .com_pi)).trans (.single .pi_beta)
            have hAppEq : TmEq S [] .nil (.app (.com (.pi A1 A2) r r' φ t b) u)
                ((Tm.com B' r r' φ tube cap).tsubst1 u) ((A2.dsubst1 r').tsubst1 u) :=
              (TmEq.app_cong hEqPi (.refl hu)).trans (TmEq.pi_beta (hA1.dsubst (DSub.single r')) hBody hu)
            exact ExtRelSh.expand hSig (.app hcomTy hu) hAppSt hAppEq hComU_rel'
          cases he2 : eraseTyOpt A2 with
          | none =>
              have hSh := eraseShape_pi_n (A := A1) he2
              rw [hSh] at hrel ⊢
              cases e with
              | none => exact hcomTy
              | some _ => exact False.elim hrel
          | some T2' =>
              cases he1 : eraseTyOpt A1 with
              | none =>
                  have hSh := eraseShape_pi_ns he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      have hle2 : shSize (eraseShape A2) ≤ k := by simp [shSize] at hle; omega
                      have hr := ExtRelSh.elim_piDrop hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                      refine ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hPiWf', fun u hu => ?_⟩
                      have hAbortA1 : HasType S [Cof.cbot.dshift] .nil .abort A1 :=
                        .abort (CofEntails.head [] .cbot).dshift (hA1.faceCons _)
                      have hCoeU : HasType S [] .nil (Tm.coe A1 r' r u) (A1.dsubst1 r) :=
                        .com hA1 hAbortA1 hu (.absurd (CofEntails.head [] .cbot)
                          (.abort (CofEntails.head [] .cbot) ((hA1.dsubst (DSub.single r')).faceCons _)) (hu.faceCons _))
                      exact hStepApp hle2 hu (hr (Tm.coe A1 r' r u) hCoeU)
              | some T1' =>
                  have hSh := eraseShape_pi_ss he1 he2
                  rw [hSh] at hle hrel ⊢
                  cases e with
                  | none => exact False.elim hrel
                  | some T =>
                      cases T with
                      | arr T1 T2 =>
                          have hle1 : shSize (eraseShape A1) ≤ k := by simp [shSize] at hle; omega
                          have hle2 : shSize (eraseShape A2) ≤ k := by simp [shSize] at hle; omega
                          have hr := ExtRelSh.elim_piKeep hSig (A1 := A1.dsubst1 r) (A2 := A2.dsubst1 r) hrel
                          refine ⟨hcomTy, A1.dsubst1 r', A2.dsubst1 r', .refl hPiWf', fun u x hux => ?_⟩
                          have hAbortA1 : HasType S [Cof.cbot.dshift] .nil .abort A1 :=
                            .abort (CofEntails.head [] .cbot).dshift (hA1.faceCons _)
                          have hCoeRel := com_refutable_extRelSh_aux hSig k hle1 hf2_1
                            (r := r') (r' := r) (φ := .cbot) rfl hA1 hAbortA1 hux
                          exact hStepApp hle2 hux.hasType (hr (Tm.coe A1 r' r u) x hCoeRel)
                      | _ => exact False.elim hrel

theorem com_refutable_extRelSh {S : Sig} (hSig : SigWf S) {A : Ty 1 0}
    (hf2 : A.isF2Skeleton = true)
    {r r' : Dim 0} {φ : Cof 0} (href : isRefutable0 φ = true)
    {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hA : TyWf S [] .nil A) (ht : HasType S [φ.dshift] .nil t A)
    (hrel : ExtRelSh S (A.dsubst1 r) b (eraseShape A) e v) :
    ExtRelSh S (A.dsubst1 r') (.com A r r' φ t b) (eraseShape A) e v :=
  com_refutable_extRelSh_aux hSig (shSize (eraseShape A)) (Nat.le_refl _) hf2 href hA ht hrel

theorem fhcom_refutable_extRelSh {S : Sig} (hSig : SigWf S) {A : Ty 0 0}
    (hd : A.hasFhcom = true) (hf2 : A.isF2Skeleton = true)
    {r r' : Dim 0} {φ : Cof 0} (href : isRefutable0 φ = true)
    {t : Tm 1 0} {b : Tm 0 0} {e : Option IRTy} {v : OptDenote e}
    (hA : TyWf S [] .nil A) (ht : HasType S [φ.dshift] .nil t A.dshift)
    (hrel : ExtRelSh S A b (eraseShape A) e v) :
    ExtRelSh S A (.fhcom A r r' φ t b) (eraseShape A) e v := by
  have hbot : CofEntails (d := 0) [φ] .cbot := isRefutable0_sound href
  have hbotD : CofEntails (d := 1) [φ.dshift] .cbot := hbot.dshift
  have hb := hrel.hasType
  have hcap : TmEq S [φ] .nil (t.dsubst1 r) b A := by
    have ht' := HasType.dsubst1_face (Φ := []) (Γ := .nil) ht r
    simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at ht'
    exact .absurd hbot ht' (hb.faceCons _)
  have hfhTy : HasType S [] .nil (.fhcom A r r' φ t b) A := .fhcom hd hA ht hb hcap
  cases A with
  | id _ _ _ | quot _ _ | pushout _ _ _ _ _ =>
      cases e with
      | none => exact hfhTy
      | some _ => exact False.elim hrel
  | leaf lk =>
      cases lk with
      | empty | s1 =>
          cases e with
          | none => exact hfhTy
          | some _ => exact False.elim hrel
      | unit | u _ =>
          simp [Ty.hasFhcom] at hd
      | bool =>
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | bool =>
                  obtain ⟨_, _, hst, heq⟩ := hrel
                  cases v with
                  | true =>
                      exact ⟨hfhTy, .refl (.bool .nil),
                        (CSteps.fhcom_cap hst).trans (.single (.fhcom_true href)),
                        TmEq.fhcom_true ht hb (.absurd hbotD ht (.true .nil)) heq⟩
                  | false =>
                      exact ⟨hfhTy, .refl (.bool .nil),
                        (CSteps.fhcom_cap hst).trans (.single (.fhcom_false href)),
                        TmEq.fhcom_false ht hb (.absurd hbotD ht (.false .nil)) heq⟩
              | _ => exact False.elim hrel
      | nat =>
          cases e with
          | none => exact False.elim hrel
          | some T =>
              cases T with
              | nat => exact fhcom_nat_extRelSh hSig href ht hrel
              | _ => exact False.elim hrel
  | sum A1 A2 =>
      simp only [Ty.isF2Skeleton, Bool.and_eq_true] at hf2
      obtain ⟨hf2_1, hf2_2⟩ := hf2
      obtain ⟨hA1, hA2⟩ := tyWf_inv_sum hA
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | sum T1 T2 =>
              have hsum := ExtRelSh.elim_sum hSig hrel
              refine ⟨hfhTy, A1, A2, .refl (.sum hA1 hA2), ?_⟩
              cases v with
              | inl v1 =>
                  obtain ⟨u, hst, heq, hu⟩ := hsum
                  have hAbort1 : HasType S [φ.dshift] .nil .abort A1.dshift :=
                    .abort hbotD (hA1.dshift.faceCons _)
                  have htEq : TmEq S [φ.dshift] .nil t (.inl .abort) (Ty.sum A1 A2).dshift :=
                    .absurd hbotD ht (.inl (hA1.dshift.faceCons _) (hA2.dshift.faceCons _) hAbort1)
                  have huTy : HasType S [] .nil u A1 := by
                    have hInlTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInlTy.inv_inl hSig
                    exact .conv hu0 (hSumEq.sum_inj hSig).1
                  have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A1 :=
                    .absurd hbot (.abort hbot (hA1.faceCons _)) (huTy.faceCons _)
                  have hStepAll : CSteps S (.fhcom (.sum A1 A2) r r' φ t b) (.inl (.com A1.dshift r r' φ .abort u)) :=
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_inl href))
                  have hEqAll : TmEq S [] .nil (.fhcom (.sum A1 A2) r r' φ t b)
                      (.inl (.com A1.dshift r r' φ .abort u)) (.sum A1 A2) :=
                    TmEq.fhcom_inl hA1 hA2 ht hAbort1 htEq hb huTy heq hcap hcap0
                  refine ⟨.com A1.dshift r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                  cases he1 : (eraseShape A1).toIR with
                  | none =>
                      rw [he1] at hu
                      have hcom1 : HasType S [] .nil (.com A1.dshift r r' φ .abort u) A1 := by
                        have h0 := HasType.com (r' := r') hA1.dshift hAbort1 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hu.2) (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcap0)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                        exact h0
                      exact ⟨hu.1, hcom1⟩
                  | some T1' =>
                      rw [he1] at hu
                      obtain ⟨rfl, hru⟩ := hu
                      have hf2_1d : A1.dshift.isF2Skeleton = true := by
                        rw [Ty.dshift, isF2Skeleton_dsubst]; exact hf2_1
                      have hcom1 := com_refutable_extRelSh hSig hf2_1d (A := A1.dshift) (r := r) (r' := r') href
                        hA1.dshift hAbort1 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                            eraseShape_dsubst]; exact hru)
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                        eraseShape_dsubst] at hcom1
                      exact ⟨rfl, hcom1⟩
              | inr v2 =>
                  obtain ⟨u, hst, heq, hu⟩ := hsum
                  have hAbort2 : HasType S [φ.dshift] .nil .abort A2.dshift :=
                    .abort hbotD (hA2.dshift.faceCons _)
                  have htEq : TmEq S [φ.dshift] .nil t (.inr .abort) (Ty.sum A1 A2).dshift :=
                    .absurd hbotD ht (.inr (hA1.dshift.faceCons _) (hA2.dshift.faceCons _) hAbort2)
                  have huTy : HasType S [] .nil u A2 := by
                    have hInrTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, _, _, hu0, hSumEq⟩ := hInrTy.inv_inr hSig
                    exact .conv hu0 (hSumEq.sum_inj hSig).2
                  have hcap0 : TmEq S [φ] .nil (Tm.abort.dsubst1 r) u A2 :=
                    .absurd hbot (.abort hbot (hA2.faceCons _)) (huTy.faceCons _)
                  have hStepAll : CSteps S (.fhcom (.sum A1 A2) r r' φ t b) (.inr (.com A2.dshift r r' φ .abort u)) :=
                    (CSteps.fhcom_cap hst).trans (.single (.fhcom_inr href))
                  have hEqAll : TmEq S [] .nil (.fhcom (.sum A1 A2) r r' φ t b)
                      (.inr (.com A2.dshift r r' φ .abort u)) (.sum A1 A2) :=
                    TmEq.fhcom_inr hA1 hA2 ht hAbort2 htEq hb huTy heq hcap hcap0
                  refine ⟨.com A2.dshift r r' φ .abort u, hStepAll, hEqAll, ?_⟩
                  cases he2 : (eraseShape A2).toIR with
                  | none =>
                      rw [he2] at hu
                      have hcom2 : HasType S [] .nil (.com A2.dshift r r' φ .abort u) A2 := by
                        have h0 := HasType.com (r' := r') hA2.dshift hAbort2 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hu.2) (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcap0)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                        exact h0
                      exact ⟨hu.1, hcom2⟩
                  | some T2' =>
                      rw [he2] at hu
                      obtain ⟨rfl, hru⟩ := hu
                      have hf2_2d : A2.dshift.isF2Skeleton = true := by
                        rw [Ty.dshift, isF2Skeleton_dsubst]; exact hf2_2
                      have hcom2 := com_refutable_extRelSh hSig hf2_2d (A := A2.dshift) (r := r) (r' := r') href
                        hA2.dshift hAbort2 (by
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                            eraseShape_dsubst]; exact hru)
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                        eraseShape_dsubst] at hcom2
                      exact ⟨rfl, hcom2⟩
          | _ => exact False.elim hrel
  | unOp op A1 =>
    cases op with
    | susp | trunc =>
      cases e with
      | none => exact hfhTy
      | some _ => exact False.elim hrel
    | list =>
      have hA1 := hA.inv_list
      have hf2_1d : A1.dshift.isF2Skeleton = true := by
        rw [Ty.dshift, isF2Skeleton_dsubst]; exact hf2
      cases e with
      | none => exact False.elim hrel
      | some T =>
          cases T with
          | list T0 =>
              have hlist := ExtRelSh.elim_list (A0 := A1) hrel
              refine ⟨hfhTy, A1, .refl (.list hA1), ?_⟩
              have aux : ∀ (ys : List T0.denote) (t0 : Tm 1 0) (b0 : Tm 0 0),
                  HasType S [φ.dshift] .nil t0 (Ty.list A1).dshift →
                  HasType S [] .nil b0 (.list A1) →
                  ExtRelList S A1 (fun h x =>
                    match (eraseShape A1).toIR with
                    | none => T0 = .unit ∧ HasType S [] .nil h A1
                    | some T' => ∃ heq : T' = T0, ExtRelSh S A1 h (eraseShape A1) (some T') (heq ▸ x)) b0 ys →
                  ExtRelList S A1 (fun h x =>
                    match (eraseShape A1).toIR with
                    | none => T0 = .unit ∧ HasType S [] .nil h A1
                    | some T' => ∃ heq : T' = T0, ExtRelSh S A1 h (eraseShape A1) (some T') (heq ▸ x))
                    (.fhcom (.list A1) r r' φ t0 b0) ys := by
                intro ys
                induction ys with
                | nil =>
                    intro t0 b0 ht0 hb0 ⟨hst, heq⟩
                    have htEq : TmEq S [φ.dshift] .nil t0 .nil (Ty.list A1).dshift :=
                      .absurd hbotD ht0 (.nil (hA1.dshift.faceCons _))
                    exact ⟨(CSteps.fhcom_cap hst).trans (.single (.fhcom_nil href)),
                      TmEq.fhcom_nil hA1 ht0 htEq hb0 heq⟩
                | cons y yr ih =>
                    intro t0 b0 ht0 hb0 ⟨bh, bt, hst, heq, hhd, htl⟩
                    have hcap0 : TmEq S [φ] .nil (t0.dsubst1 r) b0 (.list A1) := by
                      have ht' := HasType.dsubst1_face (Φ := []) (Γ := .nil) ht0 r
                      simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at ht'
                      exact .absurd hbot ht' (hb0.faceCons _)
                    have hConsTy := (heq.hasTypes hSig).2
                    obtain ⟨_, _, hbh0, hbt0, hLEq⟩ := hConsTy.inv_cons hSig
                    have hbh : HasType S [] .nil bh A1 := .conv hbh0 hLEq.list_inj
                    have hbt : HasType S [] .nil bt (.list A1) := .conv hbt0 hLEq
                    have hAbortH : HasType S [φ.dshift] .nil .abort A1.dshift :=
                      .abort hbotD (hA1.dshift.faceCons _)
                    have hAbortT : HasType S [φ.dshift] .nil .abort (Ty.list A1).dshift :=
                      .abort hbotD (.list (hA1.dshift.faceCons _))
                    have htEq : TmEq S [φ.dshift] .nil t0 (.cons .abort .abort) (Ty.list A1).dshift :=
                      .absurd hbotD ht0 (.cons hAbortH hAbortT)
                    have hcapH : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bh A1 :=
                      .absurd hbot (.abort hbot (hA1.faceCons _)) (hbh.faceCons _)
                    have hcapT : TmEq S [φ] .nil (Tm.abort.dsubst1 r) bt (.list A1) :=
                      .absurd hbot (.abort hbot (.list (hA1.faceCons _))) (hbt.faceCons _)
                    refine ⟨.com A1.dshift r r' φ .abort bh, .fhcom (.list A1) r r' φ .abort bt,
                      (CSteps.fhcom_cap hst).trans (.single (.fhcom_cons href)),
                      TmEq.fhcom_cons hA1 ht0 hAbortH hAbortT htEq hb0 hbh hbt heq hcap0 hcapH hcapT,
                      ?_, ih .abort bt hAbortT hbt htl⟩
                    cases he1 : (eraseShape A1).toIR with
                    | none =>
                        rw [he1] at hhd
                        have hcom1 : HasType S [] .nil (.com A1.dshift r r' φ .abort bh) A1 := by
                          have h0 := HasType.com (r' := r') hA1.dshift hAbortH (by
                            simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hhd.2) (by
                            simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id]; exact hcapH)
                          simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id] at h0
                          exact h0
                        exact ⟨hhd.1, hcom1⟩
                    | some T' =>
                        rw [he1] at hhd
                        obtain ⟨rfl, hru⟩ := hhd
                        have hcom1 := com_refutable_extRelSh hSig hf2_1d (A := A1.dshift) (r := r) (r' := r') href
                          hA1.dshift hAbortH (by
                            simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                              eraseShape_dsubst]; exact hru)
                        simp only [Ty.dsubst1, Ty.dshift, Ty.dsubst_comp, DSub.single_shift, Ty.dsubst_id,
                          eraseShape_dsubst] at hcom1
                        exact ⟨rfl, hcom1⟩
              exact aux v t b ht hb hlist
          | _ => exact False.elim hrel
  | binder _ _ _ | pathP _ _ _ | el _ | glue _ _ _ _ =>
      simp [Ty.hasFhcom] at hd

/-! ## 5. Closing Substitution Relation (`SubExtRel`) -/

/-- Drop the innermost binder `0` from a closing term substitution. -/
def TSub.tail {d m n : Nat} (γ : TSub d m (n + 1)) : TSub d m n :=
  fun j => γ j.succ

/-- Prepend term `u` at index `0` onto a substitution `γ`. -/
def TSub.cons {d m n : Nat} (u : Tm d m) (γ : TSub d m n) : TSub d m (n + 1) :=
  Fin.cases u γ

theorem tsub_cons_tail {d m n : Nat} (u : Tm d m) (γ : TSub d m n) :
    TSub.tail (TSub.cons u γ) = γ :=
  funext (fun _ => rfl)

theorem ty_tshift_tsubst_tail {d m n : Nat} (A : Ty d n) (γ : TSub d m (n + 1)) :
    A.tshift.tsubst γ = A.tsubst (TSub.tail γ) := by
  rw [Ty.tshift, Ty.tsubst_tren]
  rfl

theorem ty_tsubst_cons {d m n : Nat} (B : Ty d (n + 1)) (u : Tm d m) (γ : TSub d m n) :
    B.tsubst (TSub.cons u γ) = (B.tsubst (TSub.lift γ)).tsubst1 u := by
  rw [Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem tm_tsubst_cons {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d m) (γ : TSub d m n) :
    t.tsubst (TSub.cons u γ) = (t.tsubst (TSub.lift γ)).tsubst1 u := by
  rw [Tm.tsubst1, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem tm_tsubst_cons2 {d m n : Nat} (s : Tm d (n + 2)) (u1 u0 : Tm d m) (γ : TSub d m n) :
    s.tsubst (TSub.cons u0 (TSub.cons u1 γ)) = (s.tsubst (TSub.lift2 γ)).tsubst2 u1 u0 := by
  rw [Tm.tsubst2, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun j => ?_) y
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift2, TSub.lift, Tm.tsubst_tren,
    Tm.tren_comp]
  exact (Tm.tsubst_id (γ j)).symm

theorem tm_tsubst_cons3 {d m n : Nat} (c : Tm d (n + 3)) (u2 u1 u0 : Tm d m) (γ : TSub d m n) :
    c.tsubst (TSub.cons u0 (TSub.cons u1 (TSub.cons u2 γ))) =
      (c.tsubst (TSub.lift3 γ)).tsubst3 u2 u1 u0 := by
  rw [Tm.tsubst3, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun y => ?_) x
  refine Fin.cases rfl (fun z => ?_) y
  refine Fin.cases rfl (fun j => ?_) z
  simp only [TSub.cons, Fin.cases_succ, TSub.comp, TSub.lift3, TSub.lift2, TSub.lift, Tm.tsubst_tren,
    Tm.tren_comp]
  exact (Tm.tsubst_id (γ j)).symm

theorem ty_tren_listMotive_cons2 {d m n : Nat} (C : Ty d (n + 1))
    (u2 u1 : Tm d m) (γ : TSub d m n) :
    (C.tren TRen.listMotive).tsubst (TSub.cons u1 (TSub.cons u2 γ)) =
      (C.tsubst (TSub.lift γ)).tsubst1 u1 := by
  rw [Ty.tsubst_tren, Ty.tsubst1, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.lift, TSub.cons, TSub.single, TRen.listMotive, Fin.cases_succ,
    Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem ty_tsubst_listStep_cons3 {d m n : Nat} (C : Ty d (n + 1))
    (u2 u1 u0 : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.listStep).tsubst (TSub.cons u0 (TSub.cons u1 (TSub.cons u2 γ))) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.cons u2 u1) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.listStep, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem ty_tsubst_natStep_cons2 {d m n : Nat} (C : Ty d (n + 1))
    (u1 u0 : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.natStep).tsubst (TSub.cons u0 (TSub.cons u1 γ)) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.succ u1) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.natStep, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem ty_tsubst_inlSub_cons {d m n : Nat} (C : Ty d (n + 1))
    (a : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.inlSub).tsubst (TSub.cons a γ) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.inl a) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.inlSub, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem ty_tsubst_inrSub_cons {d m n : Nat} (C : Ty d (n + 1))
    (b : Tm d m) (γ : TSub d m n) :
    (C.tsubst TSub.inrSub).tsubst (TSub.cons b γ) =
      (C.tsubst (TSub.lift γ)).tsubst1 (.inr b) := by
  rw [Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.inrSub, TSub.lift, TSub.cons, TSub.single, Fin.cases_succ,
    Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem tm_tsubst_tsubst1 {d m n : Nat} (t : Tm d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (t.tsubst1 u).tsubst γ = (t.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  rw [Tm.tsubst1, Tm.tsubst1, Tm.tsubst_comp, Tm.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem ty_tsubst_tsubst1 {d m n : Nat} (A : Ty d (n + 1)) (u : Tm d n) (γ : TSub d m n) :
    (A.tsubst1 u).tsubst γ = (A.tsubst (TSub.lift γ)).tsubst1 (u.tsubst γ) := by
  rw [Ty.tsubst1, Ty.tsubst1, Ty.tsubst_comp, Ty.tsubst_comp]
  congr 1
  funext x
  refine Fin.cases rfl (fun j => ?_) x
  simp only [TSub.comp, TSub.single, TSub.lift, Fin.cases_succ, Tm.tsubst, Tm.tsubst_tren]
  exact (Tm.tsubst_id (γ j)).symm

theorem tm_tsubst_dsubst1 {d m n : Nat} (t : Tm (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (t.dsubst1 r).tsubst γ = (t.tsubst (TSub.dshift γ)).dsubst1 r := by
  rw [Tm.dsubst1, Tm.dsubst1, Tm.tsubst_dsubst_comm]
  congr 1
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

theorem ty_tsubst_dsubst1 {d m n : Nat} (A : Ty (d + 1) n) (r : Dim d) (γ : TSub d m n) :
    (A.dsubst1 r).tsubst γ = (A.tsubst (TSub.dshift γ)).dsubst1 r := by
  rw [Ty.dsubst1, Ty.dsubst1, Ty.tsubst_dsubst_comm]
  congr 1
  funext x
  simp only [TSub.dsubst, TSub.dshift, Tm.dsubst_comp, DSub.single_shift, Tm.dsubst_id]

/-- Pointwise extraction relation between closing core substitution `γ` and `CoreIR` env `ρ`. -/
def SubExtRel (S : Sig) : ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy},
    ECtx n Γ irΓ → TSub 0 0 n → EnvIR irΓ → Prop
  | _, _, _, .nil, _, () => True
  | _, _, _, .keep (A := A) (T := T) _ ec', γ, (v, ρ) =>
      ExtRelSh S (A.tsubst (TSub.tail γ)) (γ 0) (eraseShape A) (some T) v ∧ SubExtRel S ec' (TSub.tail γ) ρ
  | _, _, _, .drop (A := A) _ ec', γ, ρ =>
      HasType S [] .nil (γ 0) (A.tsubst (TSub.tail γ)) ∧ SubExtRel S ec' (TSub.tail γ) ρ

theorem SubExtRel.subValid {S : Sig} :
    ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} {ec : ECtx n Γ irΓ}
      {γ : TSub 0 0 n} {ρ : EnvIR irΓ},
      SubExtRel S ec γ ρ → SubValid S [] .nil Γ γ
  | 0, .nil, [], .nil, _, (), _ => fun x => Fin.elim0 x
  | _ + 1, .snoc _ A, _, .keep _ ec', γ, (_, _), h => by
      let ⟨h0, hrest⟩ := h
      intro x
      exact Fin.cases
        (by rw [Ctx.lookup_zero, ty_tshift_tsubst_tail]; exact h0.hasType)
        (fun j => by rw [Ctx.lookup_succ, ty_tshift_tsubst_tail]; exact hrest.subValid j)
        x
  | _ + 1, .snoc _ A, _, .drop _ ec', γ, _, h => by
      let ⟨h0, hrest⟩ := h
      intro x
      exact Fin.cases
        (by rw [Ctx.lookup_zero, ty_tshift_tsubst_tail]; exact h0)
        (fun j => by rw [Ctx.lookup_succ, ty_tshift_tsubst_tail]; exact hrest.subValid j)
        x

theorem SubExtRel.lookup_sound {S : Sig} :
    ∀ {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ)
      {γ : TSub 0 0 n} {ρ : EnvIR irΓ}, SubExtRel S ec γ ρ → ∀ (x : Fin n),
      match ec.lookup x with
      | .erased _ => HasType S [] .nil (γ x) ((Γ.lookup x).tsubst γ)
      | .kept T _ m => ExtRelSh S ((Γ.lookup x).tsubst γ) (γ x) (eraseShape (Γ.lookup x)) (some T) (EnvIR.get m ρ)
  | _ + 1, .snoc _ _, _, .keep _ _, γ, (v, _), h, ⟨0, _⟩ => by
      let ⟨h0, _⟩ := h
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail, eraseShape_tshift, EnvIR.get]
      exact h0
  | _ + 1, .snoc _ _, _, .drop _ _, γ, _, h, ⟨0, _⟩ => by
      let ⟨h0, _⟩ := h
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail]
      exact h0
  | _ + 1, .snoc _ _, _, .keep _ ec', γ, (_, ρ), h, ⟨k + 1, hk⟩ => by
      let ⟨_, hrest⟩ := h
      have ih := hrest.lookup_sound ec' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail, eraseShape_tshift]
      cases hL : ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | erased hE => rw [hL] at ih; exact ih
      | kept T hE m => rw [hL] at ih; exact ih
  | _ + 1, .snoc _ _, _, .drop _ ec', γ, ρ, h, ⟨k + 1, hk⟩ => by
      let ⟨_, hrest⟩ := h
      have ih := hrest.lookup_sound ec' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      simp only [ECtx.lookup, Ctx.lookup, ty_tshift_tsubst_tail, eraseShape_tshift]
      cases hL : ec'.lookup ⟨k, Nat.lt_of_succ_lt_succ hk⟩ with
      | erased hE => rw [hL] at ih; exact ih
      | kept T hE m => rw [hL] at ih; exact ih


end Feijoa.Extract
