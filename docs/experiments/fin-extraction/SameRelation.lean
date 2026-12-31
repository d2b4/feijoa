import Lean.Elab.Term
import Feijoa.Extract.Residualize.Entry

/-! `ExtRel` and `ExtRelSh` hold for the same terms and values as before proofs got a shape of their own (#696).
    `OldShape`, `OldRelSh` and `OldRel` are the definitions of commit aa4f3c3 under other names. -/

namespace SameRelation

open Feijoa.Syntax Feijoa.Rules Feijoa.Extract

inductive OldShape where
  | erased
  | unit
  | bool
  | nat
  | sum (s1 s2 : OldShape)
  | list (s : OldShape)
  | sigL (s1 : OldShape)
  | sigR (s2 : OldShape)
  | sigB (s1 s2 : OldShape)
  | piDrop (s2 : OldShape)
  | piKeep (s1 s2 : OldShape)

def OldShape.toIR : OldShape → Option IRTy
  | .erased => none
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .sum s1 s2 => some (.sum (s1.toIR.getD .unit) (s2.toIR.getD .unit))
  | .list s => some (.list (s.toIR.getD .unit))
  | .sigL s1 => s1.toIR
  | .sigR s2 => s2.toIR
  | .sigB s1 s2 =>
      match s1.toIR, s2.toIR with
      | some T1, some T2 => some (.pair T1 T2)
      | _, _ => none
  | .piDrop s2 => s2.toIR
  | .piKeep s1 s2 =>
      match s1.toIR, s2.toIR with
      | some T1, some T2 => some (.arr T1 T2)
      | _, _ => none

def OldShape.hasErased : OldShape → Bool
  | .erased | .sigL _ | .sigR _ | .piDrop _ => true
  | .unit | .bool | .nat => false
  | .sum s1 s2 | .sigB s1 s2 | .piKeep s1 s2 => s1.hasErased || s2.hasErased
  | .list s => s.hasErased

def OldShape.hasErasedInput : OldShape → Bool
  | .piDrop _ => true
  | .piKeep s1 s2 => s1.hasErased || s2.hasErasedInput
  | .sigL s1 => s1.hasErasedInput
  | .sigR s2 => s2.hasErasedInput
  | .sigB s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .sum s1 s2 => s1.hasErasedInput || s2.hasErasedInput
  | .list s => s.hasErasedInput
  | .erased | .unit | .bool | .nat => false

def OldRelSh (S : Sig) (A : Ty 0 0) (t : Tm 0 0) :
    (sh : OldShape) → (e : Option IRTy) → OptDenote e → Prop
  | .erased, none, _ => HasType S [] .nil t A
  | .unit, some .unit, () =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .unit ∧
      TmEq S [] .nil t .tt .unit
  | .bool, some .bool, b =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .bool ∧
      TmEq S [] .nil t (DataTy.reify .bool b) .bool
  | .nat, some .nat, n =>
      HasType S [] .nil t A ∧ TyEq S [] .nil A .nat ∧
      TmEq S [] .nil t (reifyNat n) .nat
  | .sum s1 s2, some (.sum T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 A2 : Ty 0 0, TyEq S [] .nil A (.sum A1 A2) ∧
        match v with
        | .inl v1 =>
            ∃ u, TmEq S [] .nil t (.inl u) (.sum A1 A2) ∧
              match s1.toIR with
              | none => T1 = .unit ∧ HasType S [] .nil u A1
              | some T1' => ∃ h : T1' = T1, OldRelSh S A1 u s1 (some T1') (h ▸ v1)
        | .inr v2 =>
            ∃ u, TmEq S [] .nil t (.inr u) (.sum A1 A2) ∧
              match s2.toIR with
              | none => T2 = .unit ∧ HasType S [] .nil u A2
              | some T2' => ∃ h : T2' = T2, OldRelSh S A2 u s2 (some T2') (h ▸ v2)
  | .list s, some (.list T), xs =>
      HasType S [] .nil t A ∧
      ∃ A0 : Ty 0 0, TyEq S [] .nil A (.list A0) ∧
        ExtRelList S A0 (fun h x =>
          match s.toIR with
          | none => T = .unit ∧ HasType S [] .nil h A0
          | some T' => ∃ heq : T' = T, OldRelSh S A0 h s (some T') (heq ▸ x)) t xs
  | .sigL s1, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        OldRelSh S A1 (.fst t) s1 (some T) v
  | .sigR s2, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        OldRelSh S (A2.tsubst1 (.fst t)) (.snd t) s2 (some T) v
  | .sigB s1 s2, some (.pair T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.sigma A1 A2) ∧
        ∃ t1 t2, TmEq S [] .nil t (.pair t1 t2) (.sigma A1 A2) ∧
          OldRelSh S A1 t1 s1 (some T1) v.1 ∧
          OldRelSh S (A2.tsubst1 t1) t2 s2 (some T2) v.2
  | .piDrop s2, some T, v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.pi A1 A2) ∧
        ∀ u, HasType S [] .nil u A1 →
          OldRelSh S (A2.tsubst1 u) (.app t u) s2 (some T) v
  | .piKeep s1 s2, some (.arr T1 T2), v =>
      HasType S [] .nil t A ∧
      ∃ A1 : Ty 0 0, ∃ A2 : Ty 0 1, TyEq S [] .nil A (.pi A1 A2) ∧
        ∀ u x, OldRelSh S A1 u s1 (some T1) x →
          OldRelSh S (A2.tsubst1 u) (.app t u) s2 (some T2) (v x)
  | _, _, _ => False

def OldRel (S : Sig) (A : Ty 0 0) (t : Tm 0 0) (e : Option IRTy) (v : OptDenote e) : Prop :=
  ∃ sh : OldShape, OldRelSh S A t sh e v

/-- The same shape among the new ones. -/
def OldShape.now : OldShape → EShape
  | .erased => .erased
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .sum s1 s2 => .sum s1.now s2.now
  | .list s => .list s.now
  | .sigL s => .sigL s.now
  | .sigR s => .sigR s.now
  | .sigB s1 s2 => .sigB s1.now s2.now
  | .piDrop s => .piDrop s.now
  | .piKeep s1 s2 => .piKeep s1.now s2.now

/-- The new shapes without the part `proof` are the old ones. -/
theorem hasProof_iff : ∀ s : EShape, s.hasProof = false ↔ ∃ o : OldShape, o.now = s := by
  intro s
  constructor
  · induction s with
    | erased => exact fun _ => ⟨.erased, rfl⟩
    | unit => exact fun _ => ⟨.unit, rfl⟩
    | bool => exact fun _ => ⟨.bool, rfl⟩
    | nat => exact fun _ => ⟨.nat, rfl⟩
    | proof => exact fun h => nomatch h
    | list s ih => exact fun h => let ⟨o, ho⟩ := ih h; ⟨.list o, congrArg EShape.list ho⟩
    | sigL s ih => exact fun h => let ⟨o, ho⟩ := ih h; ⟨.sigL o, congrArg EShape.sigL ho⟩
    | sigR s ih => exact fun h => let ⟨o, ho⟩ := ih h; ⟨.sigR o, congrArg EShape.sigR ho⟩
    | piDrop s ih => exact fun h => let ⟨o, ho⟩ := ih h; ⟨.piDrop o, congrArg EShape.piDrop ho⟩
    | sum s1 s2 ih1 ih2 =>
        intro h
        simp only [EShape.hasProof, Bool.or_eq_false_iff] at h
        obtain ⟨o1, h1⟩ := ih1 h.1; obtain ⟨o2, h2⟩ := ih2 h.2
        exact ⟨.sum o1 o2, by rw [OldShape.now, h1, h2]⟩
    | sigB s1 s2 ih1 ih2 =>
        intro h
        simp only [EShape.hasProof, Bool.or_eq_false_iff] at h
        obtain ⟨o1, h1⟩ := ih1 h.1; obtain ⟨o2, h2⟩ := ih2 h.2
        exact ⟨.sigB o1 o2, by rw [OldShape.now, h1, h2]⟩
    | piKeep s1 s2 ih1 ih2 =>
        intro h
        simp only [EShape.hasProof, Bool.or_eq_false_iff] at h
        obtain ⟨o1, h1⟩ := ih1 h.1; obtain ⟨o2, h2⟩ := ih2 h.2
        exact ⟨.piKeep o1 o2, by rw [OldShape.now, h1, h2]⟩
  · rintro ⟨o, rfl⟩
    induction o with
    | erased | unit | bool | nat => rfl
    | list _ ih | sigL _ ih | sigR _ ih | piDrop _ ih => exact ih
    | sum _ _ ih1 ih2 | sigB _ _ ih1 ih2 | piKeep _ _ ih1 ih2 => simp only [OldShape.now, EShape.hasProof, ih1, ih2, Bool.or_self]

theorem toIR_now : ∀ o : OldShape, o.now.toIR = o.toIR := by
  intro o
  induction o with
  | erased | unit | bool | nat => rfl
  | list _ ih => simp only [OldShape.now, EShape.toIR, OldShape.toIR, ih]
  | sigL _ ih | sigR _ ih | piDrop _ ih => exact ih
  | sum _ _ ih1 ih2 | sigB _ _ ih1 ih2 | piKeep _ _ ih1 ih2 =>
      simp only [OldShape.now, EShape.toIR, OldShape.toIR, ih1, ih2] <;> rfl

theorem hasErased_now : ∀ o : OldShape, o.now.hasErased = o.hasErased := by
  intro o
  induction o with
  | erased | unit | bool | nat | sigL _ _ | sigR _ _ | piDrop _ _ => rfl
  | list _ ih => exact ih
  | sum _ _ ih1 ih2 | sigB _ _ ih1 ih2 | piKeep _ _ ih1 ih2 =>
      simp only [OldShape.now, EShape.hasErased, OldShape.hasErased, ih1, ih2]

theorem hasErasedInput_now : ∀ o : OldShape, o.now.hasErasedInput = o.hasErasedInput := by
  intro o
  induction o with
  | erased | unit | bool | nat | piDrop _ _ => rfl
  | list _ ih | sigL _ ih | sigR _ ih => exact ih
  | sum _ _ ih1 ih2 | sigB _ _ ih1 ih2 | piKeep _ _ _ ih2 =>
      simp only [OldShape.now, EShape.hasErasedInput, OldShape.hasErasedInput, hasErased_now, *]

/-- `ExtRelSh` says the same at every old shape. -/
theorem relSh_now (S : Sig) : ∀ (o : OldShape) (A : Ty 0 0) (t : Tm 0 0) (e : Option IRTy) (v : OptDenote e),
    ExtRelSh S A t o.now e v = OldRelSh S A t o e v := by
  intro o
  induction o with
  | erased | unit | bool | nat => intro A t e v; cases e with
    | none => rfl
    | some T => cases T <;> rfl
  | sum s1 s2 ih1 ih2 => intro A t e v; cases e with
    | none => rfl
    | some T => cases T <;> first | rfl | (simp only [OldShape.now, ExtRelSh, OldRelSh, toIR_now, ih1, ih2]; rfl)
  | list s ih => intro A t e v; cases e with
    | none => rfl
    | some T => cases T <;> first | rfl | (simp only [OldShape.now, ExtRelSh, OldRelSh, toIR_now, ih]; rfl)
  | sigL s ih | sigR s ih | piDrop s ih => intro A t e v; cases e with
    | none => rfl
    | some T => simp only [OldShape.now, ExtRelSh, OldRelSh, ih]
  | sigB s1 s2 ih1 ih2 | piKeep s1 s2 ih1 ih2 => intro A t e v; cases e with
    | none => rfl
    | some T => cases T <;> first | rfl | (simp only [OldShape.now, ExtRelSh, OldRelSh, ih1, ih2])

/-- The relation in `extractToIRWith_sound_erased`, `extractToIR_sound_erased` and the two theorems about
    `extractSurfaceFromFiles` holds for the same terms and values. -/
theorem rel_iff (S : Sig) (A : Ty 0 0) (t : Tm 0 0) (e : Option IRTy) (v : OptDenote e) :
    ExtRel S A t e v ↔ OldRel S A t e v := by
  constructor
  · rintro ⟨sh, hp, h⟩
    obtain ⟨o, rfl⟩ := (hasProof_iff sh).1 hp
    exact ⟨o, by rw [← relSh_now]; exact h⟩
  · rintro ⟨o, h⟩
    exact ⟨o.now, (hasProof_iff _).2 ⟨o, rfl⟩, by rw [relSh_now]; exact h⟩

theorem hasProof_of_hasErasedInput : ∀ s : EShape, s.hasErasedInput = false → s.hasProof = false := by
  have hE : ∀ s : EShape, s.hasErased = false → s.hasProof = false := by
    intro s
    induction s with
    | erased | proof | sigL _ _ | sigR _ _ | piDrop _ _ => exact fun h => nomatch h
    | unit | bool | nat => exact fun _ => rfl
    | list _ ih => exact ih
    | sum _ _ ih1 ih2 | sigB _ _ ih1 ih2 | piKeep _ _ ih1 ih2 =>
        intro h
        simp only [EShape.hasErased, Bool.or_eq_false_iff] at h
        simp only [EShape.hasProof, ih1 h.1, ih2 h.2, Bool.or_self]
  intro s
  induction s with
  | proof | piDrop _ _ => exact fun h => nomatch h
  | erased | unit | bool | nat => exact fun _ => rfl
  | list _ ih | sigL _ ih | sigR _ ih => exact ih
  | sum _ _ ih1 ih2 | sigB _ _ ih1 ih2 =>
      intro h
      simp only [EShape.hasErasedInput, Bool.or_eq_false_iff] at h
      simp only [EShape.hasProof, ih1 h.1, ih2 h.2, Bool.or_self]
  | piKeep _ _ _ ih2 =>
      intro h
      simp only [EShape.hasErasedInput, Bool.or_eq_false_iff] at h
      simp only [EShape.hasProof, hE _ h.1, ih2 h.2, Bool.or_self]

/-- What `extractToIRWith_noPreconds_sound` and `extractSurfaceFromFiles_sound` say about the result: a shape with
    `hasErasedInput = false` and its relation. -/
theorem noPreconds_iff (S : Sig) (B : Ty 0 0) (t : Tm 0 0) (T : IRTy) (v : T.denote) :
    (∃ sh : EShape, sh.hasErasedInput = false ∧ sh.toIR = some T ∧ ExtRelSh S B t sh (some T) v) ↔
      ∃ o : OldShape, o.hasErasedInput = false ∧ o.toIR = some T ∧ OldRelSh S B t o (some T) v := by
  constructor
  · rintro ⟨sh, hE, hT, h⟩
    obtain ⟨o, rfl⟩ := (hasProof_iff sh).1 (hasProof_of_hasErasedInput sh hE)
    exact ⟨o, by rw [← hasErasedInput_now]; exact hE, by rw [← toIR_now]; exact hT, by rw [← relSh_now]; exact h⟩
  · rintro ⟨o, hE, hT, h⟩
    exact ⟨o.now, by rw [hasErasedInput_now]; exact hE, by rw [toIR_now]; exact hT, by rw [relSh_now]; exact h⟩

/-- A theorem of the extractor that its file keeps to itself. -/
elab "extractToIRWith_sound_sh%" : term =>
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore `Feijoa.Extract.Residualize.Entry `Feijoa.Extract.extractToIRWith_sound_sh)

/-- An extracted program's own shape is an old one, so its `hasErasedInputPreconds` means the same too. -/
theorem shape_old {S : Sig} (hSig : SigWf S) {fuel : Nat} {entry : DeclId} {liftBool : Bool} {A : Ty 0 0} {body : Tm 0 0}
    {prog : ExtractedProg} (hEntry : S.lookup entry = some ⟨A, .defDecl body, 0⟩)
    (hExt : extractToIRWith fuel S entry liftBool = .ok prog) :
    ∃ o : OldShape, o.now = prog.shape ∧ o.hasErasedInput = prog.hasErasedInputPreconds := by
  obtain ⟨A', _, hF2, hSh, _⟩ := extractToIRWith_sound_sh% hSig hEntry hExt
  obtain ⟨o, ho⟩ := (hasProof_iff prog.shape).1 (by rw [hSh]; exact eraseShape_hasProof_f2 hF2)
  exact ⟨o, ho, by rw [← hasErasedInput_now, ho]; rfl⟩

#print axioms rel_iff
#print axioms noPreconds_iff
#print axioms shape_old

end SameRelation
