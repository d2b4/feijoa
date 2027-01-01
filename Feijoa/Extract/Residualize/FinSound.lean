import Feijoa.Extract.Residualize.Lower

namespace Feijoa.Extract

open Feijoa.Syntax
open Feijoa.Rules

/-! # What the operations on `Fin n` do to the number

Each theorem is about closed terms: `F` is the type `Fin (succ n)`, and `F'` is `Fin n`. -/

variable {S : Sig}

theorem fin_inl {F F' : Ty 0 0} {u : Tm 0 0} {v : Nat} (hSig : SigWf S)
    (hF : TyEq S [] .nil F (.sum F' .unit)) (hu : ExtRelSh S F' u .fin (some .nat) v) :
    ExtRelSh S F (.inl u) .fin (some .nat) v := by
  obtain ⟨hu, n, hF', hv, hEq⟩ := hu
  have hwf := (hF'.tyWfs hSig).1
  have hSum : TyEq S [] .nil F (finCl (n + 1)) := hF.trans (.sum hF' (.refl (.unit .nil)))
  refine ⟨.conv (.inl hwf (.unit .nil) hu) hF.sym, n + 1, hSum, Nat.lt_succ_of_lt hv, ?_⟩
  rw [finVal_inl hv]
  exact .inl_cong (finCl_wf n) (.unit .nil) hEq

theorem fin_inr {F F' : Ty 0 0} {w : Tm 0 0} {n : Nat} (hSig : SigWf S)
    (hF : TyEq S [] .nil F (.sum F' .unit)) (hF' : TyEq S [] .nil F' (finCl n)) (hw : HasType S [] .nil w .unit) :
    ExtRelSh S F (.inr w) .fin (some .nat) n := by
  have hwf := (hF'.tyWfs hSig).1
  have hSum : TyEq S [] .nil F (finCl (n + 1)) := hF.trans (.sum hF' (.refl (.unit .nil)))
  refine ⟨.conv (.inr hwf (.unit .nil) hw) hF.sym, n + 1, hSum, Nat.lt_succ_self n, ?_⟩
  rw [finVal_last]
  exact .inr_cong (finCl_wf n) (.unit .nil) (.unit_eta hw (.tt .nil))

/-- An element of `Fin (succ n)` is `inl` of an element of `Fin n` with the same number, or else its number is `n`. -/
theorem fin_cases {F F' : Ty 0 0} {t : Tm 0 0} {n v : Nat} (hSig : SigWf S)
    (hE : ∀ t : Tm 0 0, ¬ HasType S [] .nil t .empty)
    (hF : TyEq S [] .nil F (.sum F' .unit)) (hF' : TyEq S [] .nil F' (finCl n))
    (ht : ExtRelSh S F t .fin (some .nat) v) :
    (v < n ∧ ∃ a, TmEq S [] .nil t (.inl a) (.sum F' .unit) ∧ ExtRelSh S F' a .fin (some .nat) v) ∨
      (v = n ∧ TmEq S [] .nil t (.inr .tt) (.sum F' .unit)) := by
  obtain ⟨_, m, hFm, hv, hEq⟩ := ht
  have hSum : TyEq S [] .nil (.sum F' .unit) (finCl (n + 1)) := .sum hF' (.refl (.unit .nil))
  obtain rfl := finCl_inj hSig hE (hFm.sym.trans (hF.trans hSum))
  rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | rfl
  · rw [finVal_inl h] at hEq
    exact .inl ⟨h, _, hEq.conv hSum.sym, .conv (finVal_hasType h) hF'.sym, n, hF', h, .refl (finVal_hasType h)⟩
  · rw [finVal_last] at hEq
    exact .inr ⟨rfl, hEq.conv hSum.sym⟩

/-- If a number has the value `n`, its `Fin` evaluates to `finCl n`. -/
theorem finTy_finCl {L : Lvl × Lvl × Lvl} {i : Tm 0 0} {n : Nat} (hSig : SigWf S)
    (h : TyWf S [] (.nil : Ctx 0 0) (finTy L i)) (hi : ExtRelSh S .nat i .nat (some .nat) n) :
    TyEq S [] .nil (finTy L i) (finCl n) := by
  have h1 := finTy_congr hSig h hi.2.2
  exact h1.trans (finTy_reifyNat hSig (h1.tyWfs hSig).2)

/-- What the extractor finds when it reads a type as `Fin i` with `i` a successor. -/
theorem finTy_pred {L : Lvl × Lvl × Lvl} {fuel m : Nat} {Γ : Ctx 0 m} {F : Ty 0 m} {i j : Tm 0 m} (hSig : SigWf S)
    (hF : TyWf S [] Γ F) (hL : finIndex? F = some (L, i)) (hj : predIndex? fuel S Γ i = some j) :
    eraseShape F = .fin ∧ HasType S [] Γ j .nat ∧ TyWf S [] Γ (finTy L j) ∧
      TyEq S [] Γ F (.sum (finTy L j) .unit) := by
  obtain rfl := finIndex?_eq hL
  have hij := predIndex?_sound hSig hj (finTy_index hSig hF)
  have h1 := finTy_congr hSig hF hij
  obtain ⟨h2, h3⟩ := finTy_succ hSig (h1.tyWfs hSig).2
  exact ⟨rfl, ((hij.hasTypes hSig).2.inv_succ hSig).1, h2, h1.trans h3⟩

theorem evalIndex_sound {S : Sig} (hSig : SigWf S) {normFuel d n : Nat} {Γ : Ctx d n} : ∀ (fuel : Nat) {i : Tm d n},
    HasType S [] Γ i .nat → TmEq S [] Γ i (evalIndex normFuel S Γ fuel i) .nat
  | 0, _, h => .refl h
  | fuel + 1, _, h => by
      unfold evalIndex; split
      · next j hw =>
          obtain ⟨h1, h2⟩ := extWhnfTm_sound hSig h hw
          exact h1.trans (.succ_cong (evalIndex_sound hSig fuel (h2.inv_succ hSig).1))
      · next hw => exact (extWhnfTm_sound hSig h hw).1
      · exact .refl h

theorem evalFins_sound {S : Sig} (hSig : SigWf S) {normFuel d : Nat} : ∀ {n : Nat} {Γ : Ctx d n} (A : Ty d n),
    TyWf S [] Γ A → TyEq S [] Γ A (evalFins normFuel S Γ A)
  | _, _, .sum A B, h => by
      cases h with | sum h1 h2 => exact .sum (evalFins_sound hSig A h1) (evalFins_sound hSig B h2)
  | _, _, .pi A B, h => by
      cases h with | pi h1 h2 => exact .pi h1 (evalFins_sound hSig A h1) (evalFins_sound hSig B h2)
  | _, _, .sigma A B, h => by
      cases h with | sigma h1 h2 => exact .sigma h1 (evalFins_sound hSig A h1) (evalFins_sound hSig B h2)
  | _, _, .list A, h => .list (evalFins_sound hSig A h.inv_list)
  | _, _, .el c, h => by
      unfold evalFins; split
      · next hF =>
          have hc := finIndex?_eq hF
          rw [hc] at h ⊢
          exact finTy_congr hSig h (evalIndex_sound hSig _ (finTy_index hSig h))
      · exact .refl h
  | _, _, .empty, h | _, _, .unit, h | _, _, .bool, h | _, _, .nat, h | _, _, .pathP _ _ _, h | _, _, .u _, h
  | _, _, .glue _ _ _ _, h | _, _, .s1, h | _, _, .trunc _, h | _, _, .id _ _ _, h | _, _, .quot _ _, h
  | _, _, .pushout _ _ _ _ _, h => .refl h

theorem extNormLine_sound {S : Sig} (hSig : SigWf S) {fin : Bool} {fuel d n : Nat} {Γ : Ctx d n}
    {A A' : Ty d n} (h : extNormLine fin fuel S Γ A = some A') (hA : TyWf S [] Γ A) : TyEq S [] Γ A A' := by
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := extNormTy_sound hSig hB hA
  split
  · exact h1
  · exact h1.trans (evalFins_sound hSig B h2)

theorem eval_finCase {Γ : List IRTy} {T : IRTy} (below : IRExpr (.nat :: Γ) T) (last : IRExpr (.unit :: Γ) T)
    (n j : IRExpr Γ .nat) (ρ : EnvIR Γ) :
    (finCase below last n j).eval ρ =
      if n.eval ρ < j.eval ρ then below.eval (n.eval ρ, ρ) else last.eval ((), ρ) := by
  have hb : ∀ k : Nat, (below.rename (overPred (Y := .nat))).eval (k, n.eval ρ, ρ) = below.eval (n.eval ρ, ρ) := fun k =>
    IRExpr.eval_rename _ below (fun m => by cases m <;> rfl)
  have hl : (last.rename (IRRen.lift fun m => .there m)).eval ((), n.eval ρ, ρ) = last.eval ((), ρ) :=
    IRExpr.eval_rename _ last (fun m => by cases m <;> rfl)
  have hj : (NatOp.sub).eval ((j.weaken1 (B := .nat)).eval (n.eval ρ, ρ)) (n.eval ρ) =
      (j.eval ρ : Nat) - (n.eval ρ : Nat) :=
    congrArg (fun x : Nat => x - (n.eval ρ : Nat)) (IRExpr.eval_weaken1 j (n.eval ρ) ρ)
  simp only [finCase, IRExpr.eval, hl, EnvIR.get, hj]
  split
  · next hlt =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      rw [hk]; exact hb k
  · next hge =>
      rw [show j.eval ρ - n.eval ρ = 0 from Nat.sub_eq_zero_of_le (Nat.not_lt.mp hge)]; rfl

theorem isFixed_sound {k n : Nat} {t : Tm 1 n} (h : isFixed k t = true) {m : Nat} (τ : TSub 0 0 n) (σ : TSub 1 m n)
    (hσ : ∀ x : Fin n, ¬ x.val < k → σ x = (τ x).dshift.tren fun y => y.elim0) :
    ∃ u : Tm 0 0, t.tsubst σ = u.dshift.tren fun y => y.elim0 := by
  replace h : (t.dsubst fun _ => .zero).tsubst (fun x => if x.val < k then .true else .var x) = t := by
    simpa only [isFixed, decide_eq_true_eq] using h
  have hd : t.dsubst (fun _ => .zero) = (t.dsubst fun _ : Fin 1 => (.zero : Dim 0)).dshift := by
    rw [Tm.dshift, Tm.dsubst_comp]; rfl
  refine ⟨(t.dsubst fun _ => .zero).tsubst fun x => if x.val < k then .true else τ x, ?_⟩
  rw [Tm.dshift_tsubst, Tm.tren_tsubst, ← hd, ← h, Tm.tsubst_comp, h]
  congr 1
  funext x
  simp only [TSub.comp, TSub.dshift, TSub.dsubst]
  split
  · rfl
  · next hx => exact hσ x hx

theorem lineShape_eraseShape {n : Nat} : ∀ (A : Ty 1 n) {k : Nat}, sameFin k A = true →
    ∀ {m : Nat} (τ : TSub 0 0 n) (σ : TSub 1 m n),
      (∀ x : Fin n, ¬ x.val < k → σ x = (τ x).dshift.tren fun y => y.elim0) → LineShape (A.tsubst σ) (eraseShape A)
  | .empty, _, _, _, _, _, _ | .pathP _ _ _, _, _, _, _, _, _ | .u _, _, _, _, _, _, _ | .glue _ _ _ _, _, _, _, _, _, _
  | .s1, _, _, _, _, _, _ | .trunc _, _, _, _, _, _, _ | .id _ _ _, _, _, _, _, _, _ | .quot _ _, _, _, _, _, _, _
  | .pushout _ _ _ _ _, _, _, _, _, _, _ => .erased
  | .unit, _, _, _, _, _, _ => .unit
  | .bool, _, _, _, _, _, _ => .bool
  | .nat, _, _, _, _, _, _ => .nat
  | .el c, k, h, m, τ, σ, hσ => by
      simp only [sameFin] at h
      simp only [eraseShape]
      cases hF : finIndex? (.el c) with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
          split
          · exact .proof
          · exact .erased
      | some p =>
          obtain ⟨L, i⟩ := p
          rw [hF] at h
          obtain ⟨u, hu⟩ := isFixed_sound h τ σ hσ
          rw [finIndex?_eq hF]
          exact .fin L u (congrArg (finTy L) hu)
  | .sum A B, k, h, m, τ, σ, hσ => by
      simp only [sameFin, Bool.and_eq_true] at h
      exact .sum (lineShape_eraseShape A h.1 τ σ hσ) (lineShape_eraseShape B h.2 τ σ hσ)
  | .list A, k, h, m, τ, σ, hσ => .list (lineShape_eraseShape A (by simpa only [sameFin] using h) τ σ hσ)
  | .sigma A B, k, h, m, τ, σ, hσ => by
      simp only [sameFin, Bool.and_eq_true] at h
      have hA := lineShape_eraseShape A h.1 τ σ hσ
      have hB := lineShape_eraseShape B h.2 (Fin.cases .true τ) (TSub.lift σ) (lift_fixed hσ)
      simp only [eraseShape]
      split
      · split
        · exact .erased
        · exact .sigR hB
      · split
        · exact .sigL hA
        · exact .sigB hA hB
  | .pi A B, k, h, m, τ, σ, hσ => by
      simp only [sameFin, Bool.and_eq_true] at h
      have hA := lineShape_eraseShape A h.1 τ σ hσ
      have hB := lineShape_eraseShape B h.2 (Fin.cases .true τ) (TSub.lift σ) (lift_fixed hσ)
      simp only [eraseShape]
      split
      · exact .erased
      · split
        · exact .piDrop hB
        · exact .piKeep hA hB
where
  lift_fixed {n k m : Nat} {τ : TSub 0 0 n} {σ : TSub 1 m n}
      (hσ : ∀ x : Fin n, ¬ x.val < k → σ x = (τ x).dshift.tren fun y => y.elim0) :
      ∀ x : Fin (n + 1), ¬ x.val < k + 1 →
        TSub.lift σ x = ((Fin.cases .true τ : TSub 0 0 (n + 1)) x).dshift.tren fun y => y.elim0 := fun x => by
    refine Fin.cases (fun h => absurd (Nat.succ_pos k) h) (fun y hy => ?_) x
    have h := hσ y (fun h => hy (Nat.succ_lt_succ h))
    show (σ y).tshift = _
    rw [h, Tm.tshift, Tm.tren_comp]
    congr 1
    funext z; exact z.elim0

/-- The shape of a type line in which each `Fin i` stays the same, for closed values of the variables around it. -/
theorem lineShape_closed {n : Nat} {A : Ty 1 n} (h : sameFin 0 A = true) (γ : TSub 0 0 n) :
    LineShape (A.tsubst (TSub.dshift γ)) (eraseShape A) :=
  lineShape_eraseShape A h γ _ fun x _ => by
    have hid : (fun y : Fin 0 => (y.elim0 : Fin 0)) = TRen.id := funext fun y => y.elim0
    rw [hid, Tm.tren_id]; rfl

end Feijoa.Extract
