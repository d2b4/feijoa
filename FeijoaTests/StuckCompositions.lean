import Feijoa.Kernel.Eval.HeadSound

/-! # A stuck composition is not evaluated a second time (#700)

A composition at a `Sum` or `List` type that doesn't mention the dimension evaluates its cap, and its side
if the cap is a constructor. If it is stuck, it is returned as `fhcom`. Before #700 that `fhcom` was
evaluated first, which computes the cap and the side again and returns the `fhcom` unchanged.

`oldTm` is the evaluator with that second evaluation. `oldTm_le`: whatever it answers, `whnfTm` answers
too, with the same fuel, and so does `headTm`, which runs the evaluator that the program uses
(`oldTm_le_headTm`). So the repair of #700 loses no answer. -/

namespace FeijoaTests.StuckCompositions

open Feijoa.Syntax Feijoa.Kernel

variable [cmp : GlueCmp]

/-- One step before #700. It differs from `stepTm` in the two calls of `wTm` on a term `.fhcom C r r' φ t b`. -/
def oldStep (fuel : Nat) (wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n))
    (wTm : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)) (u : Bool) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) : Tm d n → CheckOutcome (Tm d n)
  | .com A r r' φ t b =>
      if entailsDec d Φ (.ceq r r') then wTm u Φ Γ b
      else if entailsDec d Φ φ then wTm u Φ Γ (t.dsubst1Fast r')
      else (wTy Φ.dshiftFast Γ.dshiftFast A).bind fun A' =>
        match A' with
        | .sum A0 B0 =>
            let fallback : Unit → CheckOutcome (Tm d _) := fun _ =>
              match tyDown0 (.sum A0 B0) with
              | some (.sum A1 B1) => wTm u Φ Γ (.fhcom (.sum A1 B1) r r' φ t b)
              | _ => .ok (.com (.sum A0 B0) r r' φ t b)
            (wTm true Φ Γ b).bind fun b' =>
              match b' with
              | .inl b0 =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    wTm u Φ Γ (.inl (.com A0 r r' φ .abort b0))
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast t φ.dshiftFast).bind fun t' =>
                      match t' with
                      | .inl t0 => wTm u Φ Γ (.inl (.com A0 r r' φ t0 b0))
                      | _ => fallback ()
              | .inr b0 =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    wTm u Φ Γ (.inr (.com B0 r r' φ .abort b0))
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .sum Φ.dshiftFast t φ.dshiftFast).bind fun t' =>
                      match t' with
                      | .inr t0 => wTm u Φ Γ (.inr (.com B0 r r' φ t0 b0))
                      | _ => fallback ()
              | _ => fallback ()
        | .list A0 =>
            let fallback : Unit → CheckOutcome (Tm d _) := fun _ =>
              match tyDown0 (.list A0) with
              | some (.list A1) => wTm u Φ Γ (.fhcom (.list A1) r r' φ t b)
              | _ => .ok (.com (.list A0) r r' φ t b)
            (wTm true Φ Γ b).bind fun b' =>
              match b' with
              | .nil =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then .ok .nil
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast t φ.dshiftFast).bind fun t' =>
                      match t' with
                      | .nil => .ok .nil
                      | _ => fallback ()
              | .cons bh bt =>
                  if entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot then
                    wTm u Φ Γ (.cons (.com A0 r r' φ .abort bh) (.com (.list A0) r r' φ .abort bt))
                  else
                    (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) .list Φ.dshiftFast t φ.dshiftFast).bind fun t' =>
                      match t' with
                      | .cons th tt => wTm u Φ Γ (.cons (.com A0 r r' φ th bh) (.com (.list A0) r r' φ tt bt))
                      | _ => fallback ()
              | _ => fallback ()
        | _ => stepTm fuel wTy wTm u S Φ Γ (.com A r r' φ t b)
  | t => stepTm fuel wTy wTm u S Φ Γ t

mutual
  /-- `whnfTy` before #700. -/
  def oldTy : Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)
    | 0, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, S, _, _, Φ, Γ, A => stepTy (fun Φ Γ A => oldTy fuel S Φ Γ A) (fun u {_ _} Φ Γ t => oldTm fuel u S Φ Γ t) Φ Γ A

  /-- `whnfTm` before #700. -/
  def oldTm : Nat → Bool → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)
    | 0, _, _, _, _, _, _, _ => .outOfFuel .whnf
    | fuel + 1, u, S, _, _, Φ, Γ, t => oldStep fuel (fun Φ Γ A => oldTy fuel S Φ Γ A) (fun u {_ _} Φ Γ t => oldTm fuel u S Φ Γ t) u S Φ Γ t
end

omit cmp in
private theorem bind_le {α β : Type} {o₁ o₂ : CheckOutcome α} {f₁ f₂ : α → CheckOutcome β} (h : OutcomeLe o₁ o₂)
    (hf : ∀ a, o₂ = .ok a → OutcomeLe (f₁ a) (f₂ a)) : OutcomeLe (o₁.bind f₁) (o₂.bind f₂) := by
  cases o₁ with
  | ok a => have e : o₂ = .ok a := h; rw [e]; exact hf a e
  | error e => have e' : o₂ = .error e := h; rw [e']; rfl
  | outOfFuel _ => trivial

omit cmp in
private theorem ite_le {α : Type} {c : Bool} {a₁ a₂ b₁ b₂ : CheckOutcome α} (ha : OutcomeLe a₁ a₂) (hb : c = false → OutcomeLe b₁ b₂) :
    OutcomeLe (if c then a₁ else b₁) (if c then a₂ else b₂) := by
  cases c with
  | true => exact ha
  | false => exact hb rfl

omit cmp in
private theorem same {α : Type} {o₁ o₂ : CheckOutcome α} (h : o₁ = o₂) : OutcomeLe o₁ o₂ := h ▸ .refl _

omit cmp in
/-- What is known with more fuel is what comes out with less, if anything does. -/
private theorem known_bind {α β : Type} {o₁ o₂ : CheckOutcome α} {f : α → CheckOutcome β} {r : CheckOutcome β} {a : α}
    (h : OutcomeLe o₁ o₂) (e : o₂ = .ok a) (hf : OutcomeLe (f a) r) : OutcomeLe (o₁.bind f) r := by
  subst e
  cases o₁ with
  | ok b => cases (h : CheckOutcome.ok a = .ok b); exact hf
  | error _ => cases (h : CheckOutcome.ok a = .error _)
  | outOfFuel _ => trivial

section
variable {fuel : Nat} {u : Bool} {S : Sig} {d n : Nat} {Φ : FaceCtx d} {Γ : Ctx d n} {r r' : Dim d} {φ : Cof d} {t : Tm (d + 1) n}
  {b b' : Tm d n}

/-- The side of a composition, evaluated with `whnfTm`. -/
private abbrev side (fuel : Nat) (S : Sig) (k : DataKind) (Φ : FaceCtx d) (Γ : Ctx d n) (φ : Cof d) (t : Tm (d + 1) n) :
    CheckOutcome (Tm (d + 1) n) :=
  whnfSideWith (fun Φ' t => whnfTm fuel true S Φ' Γ.dshiftFast t) k Φ.dshiftFast t φ.dshiftFast

private theorem side_le (k : DataKind) :
    OutcomeLe (side fuel S k Φ Γ φ t) (side (fuel + 1) S k Φ Γ φ t) :=
  (whnfSideWith_ev (fun Φ t => (whnfTm_mono (Nat.le_succ fuel) true S Φ _ t).ev) k _ t _).le

/-- Why a composition with the cap `b'` at a sum type is stuck. -/
private inductive SumStuck (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (φ : Cof d) (t : Tm (d + 1) n) (b' : Tm d n) : Prop
  | cap (hl : ∀ x, b' = .inl x → False) (hr : ∀ x, b' = .inr x → False)
  | side (t' : Tm (d + 1) n) (hbot : entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot = false)
      (h : side fuel S .sum Φ Γ φ t = .ok t') (hl : ∀ x y, b' = .inl x → t' = .inl y → False)
      (hr : ∀ x y, b' = .inr x → t' = .inr y → False)

/-- Why a composition with the cap `b'` at a list type is stuck. -/
private inductive ListStuck (fuel : Nat) (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (φ : Cof d) (t : Tm (d + 1) n) (b' : Tm d n) : Prop
  | cap (hn : b' = .nil → False) (hc : ∀ x y, b' = .cons x y → False)
  | side (t' : Tm (d + 1) n) (hbot : entailsDec (d + 1) (φ.dshiftFast :: Φ.dshiftFast) .cbot = false)
      (h : side fuel S .list Φ Γ φ t = .ok t') (hn : b' = .nil → t' = .nil → False)
      (hc : ∀ x y z w, b' = .cons x y → t' = .cons z w → False)

/-- The second evaluation finds the same cap and the same side, so it returns the composition unchanged. -/
private theorem again_sum {A B : Ty d n} (hr : entailsDec d Φ (.ceq r r') = false) (hφ : entailsDec d Φ φ = false)
    (hb : whnfTm fuel true S Φ Γ b = .ok b') (h : SumStuck fuel S Φ Γ φ t b') :
    OutcomeLe (whnfTm fuel u S Φ Γ (.fhcom (.sum A B) r r' φ t b)) (.ok (.fhcom (.sum A B) r r' φ t b)) := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
      simp only [whnfTm, stepTm, hr, hφ, Bool.false_eq_true, ite_false]
      refine known_bind (whnfTm_mono (Nat.le_succ fuel) true S Φ Γ b) hb ?_
      split
      · next b0 => cases h with
        | cap hl _ => exact (hl b0 rfl).elim
        | side t' hbot h hl _ =>
            simp only [hbot, Bool.false_eq_true, ite_false]
            refine known_bind (side_le .sum) h ?_
            split
            · exact (hl _ _ rfl rfl).elim
            · rfl
      · next b0 => cases h with
        | cap _ hr => exact (hr b0 rfl).elim
        | side t' hbot h _ hr =>
            simp only [hbot, Bool.false_eq_true, ite_false]
            refine known_bind (side_le .sum) h ?_
            split
            · exact (hr _ _ rfl rfl).elim
            · rfl
      · rfl

private theorem again_list {A : Ty d n} (hr : entailsDec d Φ (.ceq r r') = false) (hφ : entailsDec d Φ φ = false)
    (hb : whnfTm fuel true S Φ Γ b = .ok b') (h : ListStuck fuel S Φ Γ φ t b') :
    OutcomeLe (whnfTm fuel u S Φ Γ (.fhcom (.list A) r r' φ t b)) (.ok (.fhcom (.list A) r r' φ t b)) := by
  cases fuel with
  | zero => trivial
  | succ fuel =>
      simp only [whnfTm, stepTm, hr, hφ, Bool.false_eq_true, ite_false]
      refine known_bind (whnfTm_mono (Nat.le_succ fuel) true S Φ Γ b) hb ?_
      split
      · cases h with
        | cap hn _ => exact (hn rfl).elim
        | side t' hbot h hn _ =>
            simp only [hbot, Bool.false_eq_true, ite_false]
            refine known_bind (side_le .list) h ?_
            split
            · exact (hn rfl rfl).elim
            · rfl
      · next bh bt => cases h with
        | cap _ hc => exact (hc _ _ rfl).elim
        | side t' hbot h _ hc =>
            simp only [hbot, Bool.false_eq_true, ite_false]
            refine known_bind (side_le .list) h ?_
            split
            · exact (hc _ _ _ _ rfl rfl).elim
            · rfl
      · rfl

end

private theorem oldStep_le {fuel : Nat} {S : Sig} {wTy : {d n : Nat} → FaceCtx d → Ctx d n → Ty d n → CheckOutcome (Ty d n)}
    {wTm : Bool → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → CheckOutcome (Tm d n)}
    (ihTy : ∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n), OutcomeLe (wTy Φ Γ A) (whnfTy fuel S Φ Γ A))
    (ihTm : ∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n), OutcomeLe (wTm u Φ Γ t) (whnfTm fuel u S Φ Γ t))
    (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (oldStep fuel wTy wTm u S Φ Γ t) (whnfTm (fuel + 1) u S Φ Γ t) := by
  have rest : ∀ t : Tm d n, OutcomeLe (stepTm fuel wTy wTm u S Φ Γ t) (whnfTm (fuel + 1) u S Φ Γ t) := fun t => by
    simp only [whnfTm]
    exact (stepTm_ev ⟨0, fun _ _ => Nat.le_refl _⟩ (fun Φ Γ A => (ihTy Φ Γ A).ev) (fun u {_ _} Φ Γ t => (ihTm u Φ Γ t).ev) u S Φ Γ t).le
  have sides : ∀ (k : DataKind) (φ : Cof d) (t : Tm (d + 1) n),
      OutcomeLe (whnfSideWith (fun Φ' t => wTm true Φ' Γ.dshiftFast t) k Φ.dshiftFast t φ.dshiftFast) (side fuel S k Φ Γ φ t) :=
    fun k φ t => (whnfSideWith_ev (fun Φ t => (ihTm true Φ _ t).ev) k _ t _).le
  unfold oldStep
  split
  · next A r r' φ t b =>
      have rest0 := rest (.com A r r' φ t b)
      simp only [whnfTm, stepTm]
      refine ite_le (ihTm _ _ _ _) fun hr => ite_le (ihTm _ _ _ _) fun hφ => ?_
      refine bind_le (ihTy _ _ _) fun A' hA => ?_
      split
      · next A0 B0 =>
          have stuck : ∀ {b'}, whnfTm fuel true S Φ Γ b = .ok b' → SumStuck fuel S Φ Γ φ t b' →
              OutcomeLe (match tyDown0 (.sum A0 B0) with
                | some (.sum A1 B1) => wTm u Φ Γ (.fhcom (.sum A1 B1) r r' φ t b)
                | _ => .ok (.com (.sum A0 B0) r r' φ t b))
              (match tyDown0 (.sum A0 B0) with
                | some (.sum A1 B1) => .ok (.fhcom (.sum A1 B1) r r' φ t b)
                | _ => .ok (.com (.sum A0 B0) r r' φ t b)) := by
            intro b' hb h
            split
            · exact (ihTm u Φ Γ _).trans (again_sum hr hφ hb h)
            · rfl
          refine bind_le (ihTm _ _ _ _) fun b' hb => ?_
          split
          · next b0 =>
              refine ite_le (ihTm _ _ _ _) fun hbot => bind_le (sides _ _ _) fun t' ht => ?_
              split
              · exact ihTm _ _ _ _
              · next hl =>
                  refine (stuck hb (.side t' hbot ht (fun _ y _ e => hl y e) (fun _ _ e => nomatch e))).trans (same (Eq.symm ?_))
                  split
                  · next y => exact (hl y rfl).elim
                  · rfl
          · next b0 =>
              refine ite_le (ihTm _ _ _ _) fun hbot => bind_le (sides _ _ _) fun t' ht => ?_
              split
              · exact ihTm _ _ _ _
              · next hl =>
                  refine (stuck hb (.side t' hbot ht (fun _ _ e => nomatch e) (fun _ y _ e => hl y e))).trans (same (Eq.symm ?_))
                  split
                  · next y => exact (hl y rfl).elim
                  · rfl
          · next hl hr =>
              refine (stuck hb (.cap hl hr)).trans (same (Eq.symm ?_))
              split
              · next x => exact (hl x rfl).elim
              · next x => exact (hr x rfl).elim
              · rfl
      · next A0 =>
          have stuck : ∀ {b'}, whnfTm fuel true S Φ Γ b = .ok b' → ListStuck fuel S Φ Γ φ t b' →
              OutcomeLe (match tyDown0 (.list A0) with
                | some (.list A1) => wTm u Φ Γ (.fhcom (.list A1) r r' φ t b)
                | _ => .ok (.com (.list A0) r r' φ t b))
              (match tyDown0 (.list A0) with
                | some (.list A1) => .ok (.fhcom (.list A1) r r' φ t b)
                | _ => .ok (.com (.list A0) r r' φ t b)) := by
            intro b' hb h
            split
            · exact (ihTm u Φ Γ _).trans (again_list hr hφ hb h)
            · rfl
          refine bind_le (ihTm _ _ _ _) fun b' hb => ?_
          split
          · refine ite_le (.refl _) fun hbot => bind_le (sides _ _ _) fun t' ht => ?_
            split
            · exact .refl _
            · next hl =>
                refine (stuck hb (.side t' hbot ht (fun _ e => hl e) (fun _ _ _ _ e => nomatch e))).trans (same (Eq.symm ?_))
                split
                · exact (hl rfl).elim
                · rfl
          · refine ite_le (ihTm _ _ _ _) fun hbot => bind_le (sides _ _ _) fun t' ht => ?_
            split
            · exact ihTm _ _ _ _
            · next hl =>
                refine (stuck hb (.side t' hbot ht (fun e => nomatch e) (fun _ _ z w _ e => hl z w e))).trans (same (Eq.symm ?_))
                split
                · next z w => exact (hl z w rfl).elim
                · rfl
          · next hn hc =>
              refine (stuck hb (.cap hn hc)).trans (same (Eq.symm ?_))
              split
              · exact (hn rfl).elim
              · next x y => exact (hc x y rfl).elim
              · rfl
      · refine Eq.mp (congrArg (OutcomeLe _) ?_) rest0
        simp only [whnfTm, stepTm, hr, hφ, hA, Bool.false_eq_true, ite_false, CheckOutcome.bind]
  · exact rest t

private theorem old_le (S : Sig) : ∀ fuel : Nat,
    (∀ {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n), OutcomeLe (oldTy fuel S Φ Γ A) (whnfTy fuel S Φ Γ A)) ∧
    ∀ (u : Bool) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n), OutcomeLe (oldTm fuel u S Φ Γ t) (whnfTm fuel u S Φ Γ t)
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  | fuel + 1 => by
      have ih := old_le S fuel
      refine ⟨fun Φ Γ A => ?_, fun u _ _ Φ Γ t => ?_⟩
      · simp only [whnfTy, oldTy]
        exact (stepTy_ev (fun Φ Γ A => (ih.1 Φ Γ A).ev) (fun u {_ _} Φ Γ t => (ih.2 u Φ Γ t).ev) Φ Γ A).le
      · rw [oldTm]
        exact oldStep_le ih.1 ih.2 u Φ Γ t

/-- What the evaluator answered before #700, it answers now, with the same fuel. -/
theorem oldTm_le (fuel : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (oldTm fuel u S Φ Γ t) (whnfTm fuel u S Φ Γ t) := (old_le S fuel).2 u Φ Γ t

theorem oldTy_le (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (oldTy fuel S Φ Γ A) (whnfTy fuel S Φ Γ A) := (old_le S fuel).1 Φ Γ A

theorem oldTm_le_headTm (fuel : Nat) (u : Bool) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) :
    OutcomeLe (oldTm fuel u S Φ Γ t) (headTm fuel u S Φ Γ t) := (oldTm_le fuel u S Φ Γ t).trans (whnfTm_le_headTm t)

theorem oldTy_le_headTy (fuel : Nat) (S : Sig) {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (A : Ty d n) :
    OutcomeLe (oldTy fuel S Φ Γ A) (headTy fuel S Φ Γ A) := (oldTy_le fuel S Φ Γ A).trans (whnfTy_le_headTy A)

end FeijoaTests.StuckCompositions
