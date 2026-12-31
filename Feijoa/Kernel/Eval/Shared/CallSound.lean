import Feijoa.Kernel.Eval.Shared.ForceSound

/-!
# Calls give the right values

The proofs for the parts of the evaluator (ADR-36) that apply functions: `bindArgs`, `apply` and
`spine`. `whnfTm_split` and `whnfTm_join` say what a call does in `whnfTm`.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

variable [cmp : GlueCmp] {d n : Nat}

/-! ## What the parts of a term read -/

section
omit cmp

theorem Env.refs_mono {k : Nat} {ρ : Env d n k} {need need' a : Nat}
    (hb : ∀ i, need.testBit i = true → need'.testBit i = true) (h : ρ.Refs need a) : ρ.Refs need' a := by
  obtain ⟨i, hi, h1, h2⟩ := ρ.get_refs need h
  exact ρ.refs_get need' i hi (hb i h1) (by rw [h2]; rfl)

/-- A term under a binder reads the new entry and what the binder reads. -/
theorem Env.refs_cons {k l : Nat} {ρ : Env d n k} {x : Arg d n} {t : Tm d (n + (k + 1))} {a : Nat}
    (h : (ρ.cons x).Refs (t.used l (k + 1)) a) : x.Refs a ∨ ρ.Refs (t.used (l + 1) k) a := by
  rcases h with ⟨_, h⟩ | h
  · exact .inl h
  · exact .inr (by rwa [Tm.used_half] at h)

theorem mkApps_tsubst {m : Nat} (γ : TSub d m n) : ∀ (t : Tm d n) (us : List (Tm d n)),
    (mkApps t us).tsubst γ = mkApps (t.tsubst γ) (us.map (·.tsubst γ))
  | _, [] => rfl
  | t, u :: us => mkApps_tsubst γ (.app t u) us

theorem used_mkApps {l k i : Nat} : ∀ (t : Tm d n) (us : List (Tm d n)),
    ((mkApps t us).used l k).testBit i = true ↔
      (t.used l k).testBit i = true ∨ ∃ u ∈ us, (u.used l k).testBit i = true
  | t, [] => ⟨.inl, fun h => h.resolve_right fun ⟨_, h, _⟩ => nomatch h⟩
  | t, u :: us => by
      rw [mkApps, used_mkApps (.app t u) us]
      simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]

theorem scrut_atom {k : Nat} {t : Tm d (n + k)} {ρ : Env d n k} {x : Fin (n + k)} (h : t = .var x)
    (hx : x.val < k) {a : Nat} (ha : ρ.get x.val hx = .ref a) : (Clo.of t ρ).Refs a := by
  subst h
  refine ρ.refs_get _ x.val hx ?_ (by rw [ha]; rfl)
  simp only [Clo.of, Tm.used, Nat.zero_le, Nat.zero_add, hx, and_self, ↓reduceIte, Nat.sub_zero,
    Nat.one_shiftLeft, Nat.testBit_two_pow_self]
end

variable {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {full : Bool}

/-! ## Binding arguments -/

/-- A cell for a `λ` has it as its value. -/
theorem CellOk.lam {L : Nat → Prop} {τ : Nat → Tm d n} {t : Tm d n} {src : Src d n}
    {val : Option (Val d n)} {tm : Option (Tm d n)} (h : CellOk S Φ Γ full L τ t src val tm)
    (ht : isLam t = true) : src = .same ∧ ∃ c, val = some (.clo c) ∧ isLam c.t = true := by
  cases src with
  | code s =>
      have ⟨h1, h2, _⟩ := h.code s rfl
      rw [← h2, h1.not_lam] at ht; cases ht
  | gone => rw [(h.gone rfl).2] at ht; cases ht
  | same =>
      obtain ⟨v, hv, h1, _⟩ := h.same rfl
      obtain ⟨c, rfl, hc⟩ := (h.val v hv).1.isLam (τ := τ) (by rw [h1]; exact ht)
      exact ⟨rfl, c, hv, hc⟩

theorem lamOf_some {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {k k' : Nat}
    {t : Tm d (n + k)} {ρ : Env d n k} {b : Tm d (n + k' + 1)} {ρ' : Env d n k'}
    (e : lamOf h t ρ = some ⟨k', b, ρ'⟩) (hl : ∀ a, (Clo.of t ρ).Refs a → h.Live a) :
    (∃ A, t.tsubst (ρ.sub τ) = .lam A (b.tsubst (TSub.lift (ρ'.sub τ)))) ∧
      ∀ a, ρ'.Refs (b.used 1 k') a → h.Live a := by
  unfold lamOf at e
  split at e
  · rename_i A b
    cases e
    refine ⟨⟨_, rfl⟩, fun a ha => hl a (Env.refs_mono (fun i hi => ?_) ha)⟩
    simp only [Clo.of, Tm.used, Nat.testBit_or, Bool.or_eq_true]
    exact .inr hi
  · rename_i x
    split at e
    · rename_i hx
      split at e
      · rename_i a ha
        split at e
        · rename_i k'' A b' ρ'' need hn tm id hc
          cases e
          have ok := ok.cells a _ _ _ _ hc
          obtain ⟨_, hv, hd, _⟩ := ok.same rfl
          cases hv
          have ⟨_, _, l⟩ := ok.val _ rfl
          refine ⟨⟨A.tsubst (ρ'.sub τ), ?_⟩, fun a ha => l a (Env.refs_mono (fun i hi => ?_) ha)⟩
          · rw [Tm.tsubst, show ρ.sub τ x = (ρ.get x.val hx).den τ from ρ.sub_lt τ x.val hx x.isLt, ha]
            exact hd.symm
          · simp only [Tm.used, Nat.testBit_or, Bool.or_eq_true]
            exact .inr hi
        · cases e
      · cases e
    · cases e
  · cases e

theorem lamOf_none {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {k : Nat}
    {t : Tm d (n + k)} {ρ : Env d n k} (e : lamOf h t ρ = none)
    (hl : ∀ a, (Clo.of t ρ).Refs a → h.Live a) : isLam (t.tsubst (ρ.sub τ)) = false := by
  cases ht : t.isVar with
  | false =>
      rw [isLam_tsubst ht]
      cases t <;> first | rfl | cases e
  | true =>
      cases t with
      | var x =>
          rw [Tm.tsubst]
          by_cases hx : x.val < k
          · rw [show ρ.sub τ x = (ρ.get x.val hx).den τ from ρ.sub_lt τ x.val hx x.isLt]
            cases hg : ρ.get x.val hx with
            | atom t ht => cases t <;> first | rfl | cases ht
            | ref a =>
                obtain ⟨src, val, tm, id, hc⟩ := hl a (scrut_atom rfl hx hg)
                cases hl : isLam ((Arg.ref a).den τ) with
                | false => rfl
                | true =>
                    obtain ⟨rfl, c, rfl, hc'⟩ := (ok.cells a _ _ _ _ hc).lam hl
                    obtain ⟨t, ρ', need, hn⟩ := c
                    cases t <;> first
                      | cases hc'; done
                      | (simp only [lamOf, hx, ↓reduceDIte, hg, hc] at e; cases e)
          · rw [show ρ.sub τ x = .var ⟨x.val - k, by omega⟩ from ρ.sub_ge τ x.val hx x.isLt (by omega)]
            rfl
      | _ => cases ht

theorem bindArgs_post {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) :
    ∀ (xs : List (Arg d n)) {k : Nat} (t : Tm d (n + k)) (ρ : Env d n k),
    (∀ a, (Clo.of t ρ).Refs a → h.Live a) → (∀ x ∈ xs, ∀ a, x.Refs a → h.Live a) →
    ∃ k' t' ρ' ys, bindArgs h t ρ xs = (⟨k', t', ρ'⟩, ys) ∧
      betaApps (t.tsubst (ρ.sub τ)) (xs.map (·.den τ)) =
        mkApps (t'.tsubst (ρ'.sub τ)) (ys.map (·.den τ)) ∧
      (∀ a, (Clo.of t' ρ').Refs a → h.Live a) ∧ ∀ x ∈ ys, ∀ a, x.Refs a → h.Live a
  | [], k, t, ρ, ht, hx => ⟨k, t, ρ, [], rfl, betaApps_nil _, ht, hx⟩
  | x :: xs, k, t, ρ, ht, hx => by
      cases e : lamOf h t ρ with
      | none =>
          refine ⟨k, t, ρ, x :: xs, ?_, betaApps_not_lam (lamOf_none ok e ht) _, ht, hx⟩
          simp only [bindArgs, e]
      | some r =>
          obtain ⟨k', b, ρ'⟩ := r
          obtain ⟨⟨A, hA⟩, hl⟩ := lamOf_some ok e ht
          have hb : ∀ a, (Clo.of (k := k' + 1) b (ρ'.cons x)).Refs a → h.Live a := fun a ha => by
            rcases Env.refs_cons (l := 0) ha with ha | ha
            · exact hx x (List.mem_cons_self ..) a ha
            · exact hl a ha
          obtain ⟨k'', t', ρ'', ys, h1, h2, h3, h4⟩ := bindArgs_post ok xs (k := k' + 1) b (ρ'.cons x) hb
            fun y hy => hx y (List.mem_cons_of_mem x hy)
          refine ⟨k'', t', ρ'', ys, ?_, ?_, h3, h4⟩
          · simp only [bindArgs, e]; exact h1
          · rw [← h2, hA, List.map_cons, betaApps, Tm.tsubst1, Tm.tsubst_comp, ← consSub_eq]
            rfl

/-! ## Applying a value -/

section
variable {f : Nat} {ev : Ev d n} (hev : EvOk S Φ Γ full f ev)
include hev

theorem apply_post (u : Bool) {v : Val d n} {xs : List (Arg d n)} {rs : List (Root d n)} {h : Table d n}
    {τ : Nat → Tm d n} (g : Good S Φ Γ full h τ) (hv : v.Ok) (hvl : ∀ a, v.Refs a → h.Live a)
    (hx : ∀ x ∈ xs, ∀ a, x.Refs a → h.Live a) (hl : ∀ a, RootRefs rs a → h.Live a) :
    Post S Φ Γ full (RootRefs rs) h τ
      (fun r => ∃ F, applyAll F u S Φ Γ (v.den τ) (xs.map (·.den τ)) = .ok r)
      (∀ r, applyAll f u S Φ Γ (v.den τ) (xs.map (·.den τ)) ≠ .ok r) (apply ev S u v xs rs h) := by
  unfold apply
  dsimp only
  split
  · rename_i k A b ρ need hn
    obtain ⟨k', t, ρ', ys, h1, h2, h3, h4⟩ := bindArgs_post g.ok xs (.lam A b) ρ
      (fun a ha => hvl a (by exact ha)) hx
    have e : ∀ F, applyAll F u S Φ Γ ((Val.clo ⟨.lam A b, ρ, need, hn⟩).den τ) (xs.map (·.den τ)) =
        Kernel.whnfTm F u S Φ Γ (mkApps (t.tsubst (ρ'.sub τ)) (ys.map (·.den τ))) := fun F => by
      rw [← h2]; rfl
    simp only [e, h1]
    cases ys with
    | nil => exact run_post hev u t ρ' g h3 hl
    | cons y ys =>
        exact hev u (.app (.of t ρ') (y :: ys)) rs h τ g (List.cons_ne_nil _ _)
          (fun a ha => ha.elim (h3 a) fun ⟨x, hx, ha⟩ => h4 x hx a ha) hl
  · rename_i hc
    have hlam : isLam (v.den τ) = false := by
      cases e : isLam (v.den τ) with
      | false => rfl
      | true =>
          obtain ⟨c, rfl, hl⟩ := hv.isLam e
          obtain ⟨t, ρ, need, hn⟩ := c
          cases t <;> first | (cases hl; done) | exact (hc _ _ _ _ _ _ rfl).elim
    have e : ∀ F, applyAll F u S Φ Γ (v.den τ) (xs.map (·.den τ)) =
        .ok (mkApps (v.den τ) (xs.map (·.den τ))) := fun F => by
      simp only [applyAll, hlam, Bool.false_eq_true, ↓reduceIte]
    simp only [e]
    have r₁ := g.ok.val hvl
    have r₂ := r₁.ok.args fun x hx' a ha => (r₁.same.live a).2 (hx x hx' a ha)
    refine Post.before (r₁.same.trans r₂.same).ext.keep (rule_post r₂.ok ?_ fun hm => ?_)
    · intro hm
      cases full with
      | false => rfl
      | true => exact absurd (r₂.full rfl (r₁.full rfl g.none)) hm
    · have ⟨m₁, q₂⟩ := r₂.right hm
      have ⟨_, q₁⟩ := r₁.right m₁
      refine ⟨fun t e => ⟨0, ?_⟩, fun hn => absurd rfl (hn _)⟩
      rw [← e]
      exact congrArg CheckOutcome.ok (congr (congrArg mkApps q₁.symm) q₂.symm)

/-! ## Calls -/

omit hev cmp in
theorem headCell_some {h : Table d n} {k : Nat} {t : Tm d (n + k)} {ρ : Env d n k} {a : Nat}
    {c : Clo d n} (e : headCell h t ρ = some (a, c)) :
    ∃ x, ∃ hx : x.val < k, t = .var x ∧ ρ.get x.val hx = .ref a ∧ isApp c.t = true ∧
      ∃ tm id, h.cells[a]? = some (.mk (.code (.clo c)) none tm id) := by
  unfold headCell at e
  split at e
  · rename_i x
    split at e
    · rename_i hx
      split at e
      · rename_i a' ha
        split at e
        · rename_i c' tm id hc
          split at e
          · rename_i ht
            cases e
            exact ⟨x, hx, rfl, ha, by rw [ht]; rfl, tm, id, hc⟩
          · cases e
        · cases e
      · cases e
    · cases e
  · cases e

omit hev in
theorem headCell_none {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {k : Nat} {x : Fin (n + k)}
    {ρ : Env d n k} (hx : x.val < k) (e : headCell h (.var x) ρ = none) (hw : Waiting h (ρ.get x.val hx)) :
    isApp ((ρ.get x.val hx).den τ) = false := by
  obtain ⟨a, s, tm, id, ha, hc⟩ := hw
  have ⟨h1, h2, _⟩ := (ok.cells a _ _ _ _ hc).code s rfl
  rw [ha, show (Arg.ref a).den τ = s.den τ from h2.symm]
  cases s with
  | app => exact h1.elim
  | elim c p => exact (isLam_setScrut (scrut_tsubst h1 _) _).2
  | clo c =>
      refine (isApp_tsubst h1.1 _).trans ?_
      simp only [headCell, hx, ↓reduceDIte, ha, hc] at e
      split at e
      · cases e
      · rename_i hn
        cases ht : c.t <;> first
          | rfl
          | (rename_i op _ _; cases op <;> first | rfl | exact (hn _ _ ht).elim)

theorem spine_post : ∀ (m : Nat) (u : Bool) (c : Clo d n) (xs : List (Arg d n)) (rs : List (Root d n))
    (h : Table d n) (τ : Nat → Tm d n), Good S Φ Γ full h τ → (∀ a, c.Refs a → h.Live a) →
    (∀ x ∈ xs, ∀ a, x.Refs a → h.Live a) → (∀ a, RootRefs rs a → h.Live a) →
    (isApp c.t = true ∨ xs ≠ []) →
    below (fun a => (τ a).size) (mkApps (c.den τ) (xs.map (·.den τ))).size h.cells.size < m →
    Post S Φ Γ full (RootRefs rs) h τ (Evals S Φ Γ u (mkApps (c.den τ) (xs.map (·.den τ))))
      (NoAns S Φ Γ (f + 1) u (mkApps (c.den τ) (xs.map (·.den τ)))) (spine ev S m u c xs rs h)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | m + 1, u, ⟨t, ρ, need, hn⟩, xs, rs, h, τ, g, hc, hx, hl, hne, hm => by
      rename_i k
      -- The head `s` and its arguments `us`.
      have e := mkApps_peelApps t []
      have hs := isApp_peelApps t []
      unfold spine
      dsimp only
      generalize (peelApps t []).1 = s at e hs ⊢
      generalize (peelApps t []).2 = us at e ⊢
      simp only [mkApps] at e
      subst e
      have hden : mkApps ((Clo.mk (mkApps s us) ρ need hn).den τ) (xs.map (·.den τ)) =
          mkApps (s.tsubst (ρ.sub τ)) (us.map (·.tsubst (ρ.sub τ)) ++ xs.map (·.den τ)) := by
        rw [mkApps_append, ← mkApps_tsubst]; rfl
      have hne' : us.map (·.tsubst (ρ.sub τ)) ++ xs.map (·.den τ) ≠ [] := by
        rcases hne with h | h
        · cases us with
          | nil => simp only [mkApps] at h; rw [h] at hs; cases hs
          | cons => exact List.cons_ne_nil _ _
        · cases xs with
          | nil => exact absurd rfl h
          | cons => exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hcs : ∀ a, (Clo.of s ρ).Refs a → h.Live a := fun a ha =>
        hc a (Env.refs_mono (fun i hi => (used_mkApps s us).2 (.inl hi)) ha)
      have hcu : ∀ w ∈ us, ∀ a, (Clo.of w ρ).Refs a →
          (Clo.of (mkApps .tt us) ρ).Refs a := fun w hw a ha =>
        Env.refs_mono (fun i hi => (used_mkApps .tt us).2 (.inr ⟨w, hw, hi⟩)) ha
      have hct : ∀ a, (Clo.of (mkApps .tt us) ρ).Refs a → h.Live a := fun a ha =>
        hc a (Env.refs_mono (fun i hi => (used_mkApps s us).2 (.inr (((used_mkApps .tt us).1 hi).resolve_left
          fun h => by simp only [Tm.used, Nat.zero_testBit] at h; cases h))) ha)
      have hsize : ∀ a, (Clo.mk (mkApps s us) ρ need hn).Refs a →
          (τ a).size < (mkApps ((Clo.mk (mkApps s us) ρ need hn).den τ) (xs.map (·.den τ))).size := by
        intro a ha
        have h1 := Clo.size_le (τ := τ) ha
        have h2 := size_le_mkApps ((Clo.mk (mkApps s us) ρ need hn).den τ) (xs.map (·.den τ))
        rcases hne with h | h
        · refine Nat.lt_of_lt_of_le (h1.2 ?_) h2.1
          dsimp only at h ⊢
          cases ht : mkApps s us <;> first | rfl | (rw [ht] at h; cases h)
        · refine Nat.lt_of_le_of_lt h1.1 (h2.2.1 ?_)
          cases xs with
          | nil => exact absurd rfl h
          | cons => exact List.cons_ne_nil _ _
      rw [hden] at hm hsize ⊢
      generalize hrs : (Root.code (.clo (.of (mkApps .tt us) ρ)) :: .args xs :: rs) = rs'
      have hrs' : ∀ a, RootRefs rs' a → h.Live a := by
        subst hrs
        intro a ha
        rcases rootRefs_cons.mp ha with ha | ha
        · exact hct a ha
        · rcases rootRefs_cons.mp ha with ⟨x, hx', ha⟩ | ha
          · exact hx x hx' a ha
          · exact hl a ha
      -- With the value of the head, the call goes on as `whnfTm` does.
      have go : ∀ v h' τ', Good S Φ Γ full h' τ' → Keep (RootRefs rs') h τ h' τ' → v.Ok →
          (∀ a, v.Refs a → h'.Live a) → Evals S Φ Γ true (s.tsubst (ρ.sub τ)) (v.den τ') →
          Post S Φ Γ full (RootRefs rs) h' τ'
            (Evals S Φ Γ u (mkApps (s.tsubst (ρ.sub τ)) (us.map (·.tsubst (ρ.sub τ)) ++ xs.map (·.den τ))))
            (NoAns S Φ Γ (f + 1) u
              (mkApps (s.tsubst (ρ.sub τ)) (us.map (·.tsubst (ρ.sub τ)) ++ xs.map (·.den τ))))
            (apply ev S u v (h'.delayAll ρ xs us).1 rs (h'.delayAll ρ xs us).2) := by
        intro v h' τ' g' k' hv hvl ⟨G, hG⟩
        subst hrs
        have kt : ∀ a, (Clo.of (mkApps .tt us) ρ).Refs a → h'.Live a ∧ τ' a = τ a := fun a ha =>
          k' a (rootRefs_cons.mpr (.inl ha)) (hct a ha)
        have kx : ∀ x ∈ xs, ∀ a, x.Refs a → h'.Live a ∧ τ' a = τ a := fun x hx' a ha =>
          k' a (rootRefs_cons.mpr (.inr (rootRefs_cons.mpr (.inl ⟨x, hx', ha⟩)))) (hx x hx' a ha)
        obtain ⟨τ₂, o₂, k₂, m₂, d₂, l₂⟩ := g'.ok.delayAll ρ xs us
          (fun w hw a ha => (kt a (hcu w hw a ha)).1) fun x hx' a ha => (kx x hx' a ha).1
        have hds : us.map (·.tsubst (ρ.sub τ')) ++ xs.map (·.den τ') =
            us.map (·.tsubst (ρ.sub τ)) ++ xs.map (·.den τ) := by
          congr 1
          · exact List.map_congr_left fun w hw => (Clo.of w ρ).den_congr fun a ha => (kt a (hcu w hw a ha)).2
          · exact List.map_congr_left fun x hx' => x.den_congr fun a ha => (kx x hx' a ha).2
        have hvd : v.den τ₂ = v.den τ' := v.den_congr fun a ha => (k₂ a trivial (hvl a ha)).2
        have := apply_post hev u (rs := rs) ⟨o₂, m₂.trans g'.none⟩ hv
          (fun a ha => (k₂ a trivial (hvl a ha)).1) l₂ fun a ha =>
            (k₂ a trivial (k' a (rootRefs_cons.mpr (.inr (rootRefs_cons.mpr (.inr ha)))) (hl a ha)).1).1
        rw [d₂, hds, hvd] at this
        refine Post.before k₂.keep (this.imp ?_ ?_)
        · rintro r ⟨F, hF⟩
          exact whnfTm_join hne' hG hF
        · intro hno r hr
          obtain ⟨w, hw, _, ha⟩ := whnfTm_split hne' hr
          cases Evals.unique ⟨G, hG⟩ ⟨_, hw⟩
          exact hno r ha
      have headNo : NoAns S Φ Γ (f + 1) true (s.tsubst (ρ.sub τ)) ∨
            isApp (s.tsubst (ρ.sub τ)) = false ∧ NoAns S Φ Γ f true (s.tsubst (ρ.sub τ)) →
          NoAns S Φ Γ (f + 1) u
            (mkApps (s.tsubst (ρ.sub τ)) (us.map (·.tsubst (ρ.sub τ)) ++ xs.map (·.den τ))) := by
        intro hno r hr
        obtain ⟨w, h1, h2, _⟩ := whnfTm_split hne' hr
        rcases hno with hno | ⟨ha, hno⟩
        · exact hno w h1
        · exact hno w (h2 ha)
      cases hh : headCell h s ρ with
      | some r =>
          obtain ⟨a, c'⟩ := r
          obtain ⟨x, hxk, rfl, hg, happ, tm, id, hcell⟩ := headCell_some hh
          have hsd : (Tm.var x).tsubst (ρ.sub τ) = τ a := by
            rw [Tm.tsubst, show ρ.sub τ x = (ρ.get x.val hxk).den τ from ρ.sub_lt τ x.val hxk x.isLt, hg]; rfl
          have ha : (Clo.of (.var x) ρ).Refs a := scrut_atom rfl hxk hg
          have ⟨h1, h2, h3⟩ := (g.ok.cells a _ _ _ _ hcell).code _ rfl
          have hlt := below_lt (fun a => (τ a).size)
            (hsize a (Env.refs_mono (fun i hi => (used_mkApps _ us).2 (.inl hi)) ha)) (hcs a ha).lt
          have ih := spine_post m false c' [] (.upd a :: rs') h τ g h3 (fun _ h => nomatch h)
            (fun b hb => by
              rcases rootRefs_cons.mp hb with rfl | hb
              · exact hcs _ ha
              · exact hrs' b hb) (.inl happ) (by
              simp only [List.map_nil, mkApps]
              rw [show c'.den τ = τ a from h2]
              omega)
          simp only [List.map_nil, mkApps] at ih
          rw [show c'.den τ = τ a from h2] at ih
          rw [hsd] at go headNo ⊢
          refine Post.bind (P := RootRefs rs') (N := NoAns S Φ Γ (f + 1) true (τ a))
            (E := Evals S Φ Γ true (τ a)) ?_ (fun b hb => ?_) (fun hno => headNo (.inl hno)) go
          · refine ih.bind (fun b hb => rootRefs_cons.mpr (.inr hb)) NoAns.of_folded ?_
            intro v h' τ' g' k' v1 v2 he
            have ka := k' a (rootRefs_cons.mpr (.inl rfl)) (hcs a ha)
            rw [← ka.2] at he
            have live := h'.live_setVal a v
            have := finish_post hev true (rs := rs') ⟨g'.ok.setVal a v1 he v2, g'.none⟩
              (fun b hb => (live b).2 (k' b (rootRefs_cons.mpr (.inr hb)) (hrs' b hb)).1) v1
              (fun b hb => (live b).2 (v2 b hb)) he
            rw [ka.2] at this
            exact Post.before (h' := h'.setVal a v) (τ' := τ') (fun b _ hb => ⟨(live b).2 hb, rfl⟩) this
          · subst hrs
            exact rootRefs_cons.mpr (.inr (rootRefs_cons.mpr (.inr hb)))
      | none =>
          refine Post.bind (P := RootRefs rs') (E := Evals S Φ Γ true (s.tsubst (ρ.sub τ)))
            (N := NoAns S Φ Γ (f + 1) true (s.tsubst (ρ.sub τ)) ∨
              isApp (s.tsubst (ρ.sub τ)) = false ∧ NoAns S Φ Γ f true (s.tsubst (ρ.sub τ)))
            ?_ (fun b hb => ?_) headNo go
          · cases hv : s.isVar with
            | false =>
                exact (run_post hev true s ρ g hcs hrs').imp (fun _ h => h) fun hno =>
                  .inr ⟨(isApp_tsubst hv _).trans hs, hno⟩
            | true =>
                cases s with
                | var x =>
                    by_cases hxk : x.val < k
                    · have hsd : (Tm.var x).tsubst (ρ.sub τ) = (ρ.get x.val hxk).den τ := by
                        rw [Tm.tsubst]; exact ρ.sub_lt τ x.val hxk x.isLt
                      rw [hsd]
                      simp only [run, hxk, ↓reduceDIte]
                      refine (force_post hev true _ g (fun a ha => ?_) hrs').imp (fun _ h => h) ?_
                      · cases hg : ρ.get x.val hxk with
                        | atom => rw [hg] at ha; exact ha.elim
                        | ref b => rw [hg] at ha; cases ha; exact hcs _ (scrut_atom rfl hxk hg)
                      · exact fun hno => hno.imp id fun ⟨hw, hno⟩ => ⟨headCell_none g.ok hxk hh hw, hno⟩
                    · have hsd : (Tm.var x).tsubst (ρ.sub τ) = .var ⟨x.val - k, by omega⟩ := by
                        rw [Tm.tsubst]; exact ρ.sub_ge τ x.val hxk x.isLt (by omega)
                      rw [hsd]
                      exact (hsd ▸ run_post hev true (.var x) ρ g hcs hrs').imp (fun _ h => h) fun hno =>
                        .inr ⟨rfl, hno⟩
                | _ => cases hv
          · subst hrs
            exact rootRefs_cons.mpr (.inr (rootRefs_cons.mpr (.inr hb)))

end

end Feijoa.Kernel.Shared
