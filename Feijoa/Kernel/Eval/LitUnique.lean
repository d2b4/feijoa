import Feijoa.Kernel.Eval.LitNoLoops

/-!
# An arithmetic term has one value (`Feijoa.Kernel.Eval.LitUnique`)

The rules of `ArithE` overlap: a sum can be found by its closed form (`recOp`), or step by step (`recIter`).
`ArithE.unique`: each way gives the same number. So evaluators that compute a term in different ways agree on it
(`Feijoa.Kernel.Eval.LitWay`).
-/

namespace Feijoa.Kernel

open Feijoa.Syntax

variable {S : Sig} {d n : Nat} {ρ : NatEnv n}

/-! ## The values of the parts -/

/-- A term under one more variable that it does not use has the value that it has without this variable. -/
private theorem ArithE.unshift {t : Tm d n} {k v : Nat} (h : ArithE S (ρ.push k) t.tshift v) : ArithE S ρ t v := by
  have h := h.tsubst1 (.natLit k)
  rwa [Tm.tsubst1_tshift] at h

private theorem subRec_inv {x y : Tm d n} {v : Nat} (h : ArithE S ρ (.app (subRec x) y) v) :
    ∃ xv yv, ArithE S ρ x xv ∧ (xv ≠ 0 → ArithE S ρ y yv) ∧ v = xv - yv := by
  cases h with
  | sub hf => cases hf
  | subRec hx hy => exact ⟨_, _, hx, hy, rfl⟩

/-- A recursion whose step applies a recognized operation goes through the values of its closed form. -/
theorem recOp_steps {a : Tm d n} {s : Tm d (n + 2)} {op : LitOp} {av : Nat} (hop : litStepOp? S s = some (op, a))
    (ha : ArithE S ρ a av) (r i : Nat) :
    ArithE S ((ρ.push i).push (op.iter av i r)) s (op.iter av (i + 1) r) := by
  obtain ⟨c, ls, hc, rfl⟩ := litStepOp_spec hop
  rw [LitOp.iter_succ]
  exact .litOp hc ((ha.tshift _).tshift _) (.var rfl)

/-- What the value of a recursion rests on: the number of steps `k`, and for `k = 0` the value of the base case. For
    `k = j + 1` it is the value of the last step, which may not use the result before it, or the last of the values
    `g 0`, …, `g (j + 1)` that the steps go through. -/
private theorem natRec_inv {z m : Tm d n} {s : Tm d (n + 2)} {v : Nat} (h : ArithE S ρ (.natRec .nat z s m) v) :
    ∃ k, ArithE S ρ m k ∧ ((k = 0 ∧ ArithE S ρ z v) ∨ ∃ j, k = j + 1 ∧
      ((∃ t, s = t.tshift ∧ ArithE S (ρ.push j) t v) ∨
        ∃ g : Nat → Nat, ArithE S ρ z (g 0) ∧
          (∀ i, i ≤ j → ArithE S ((ρ.push i).push (g i)) s (g (i + 1))) ∧ v = g (j + 1))) := by
  cases h with
  | recZero hm hz => exact ⟨0, hm, .inl ⟨rfl, hz⟩⟩
  | @recSucc _ _ _ _ r k hm hz =>
      refine ⟨k, hm, ?_⟩
      cases k with
      | zero => exact .inl ⟨rfl, hz⟩
      | succ j => exact .inr ⟨j, rfl, .inr ⟨fun i => r + i, hz, fun i _ => .succ (.var rfl), rfl⟩⟩
  | @recOp _ _ _ _ _ _ op r k av hop hm hz ha =>
      refine ⟨k, hm, ?_⟩
      cases k with
      | zero => rw [LitOp.iter_zero]; exact .inl ⟨rfl, hz⟩
      | succ j =>
          exact .inr ⟨j, rfl, .inr ⟨fun i => op.iter av i r, by dsimp only; rw [LitOp.iter_zero]; exact hz,
            fun i _ => recOp_steps hop ha r i, rfl⟩⟩
  | recConst hm ht => exact ⟨_, hm, .inr ⟨_, rfl, .inl ⟨_, rfl, ht⟩⟩⟩
  | @recIter _ _ _ _ _ k g hm hz hs =>
      refine ⟨k, hm, ?_⟩
      cases k with
      | zero => exact .inl ⟨rfl, hz⟩
      | succ j => exact .inr ⟨j, rfl, .inr ⟨g, hz, fun i hi => hs i (Nat.lt_succ_of_le hi), rfl⟩⟩
  | @subMatch _ _ x y xv yv hx hy =>
      refine ⟨yv, hy, ?_⟩
      cases yv with
      | zero => exact .inl ⟨rfl, .succ hx⟩
      | succ j =>
          refine .inr ⟨j, rfl, .inl ⟨.app (subRec x).tshift (.var 0), rfl, ?_⟩⟩
          rw [Nat.add_sub_add_right]
          exact .subRec (x := x.tshift) (hx.tshift j) fun _ => .var rfl

private theorem succ_inv {t : Tm d n} {v : Nat} (h : ArithE S ρ (.succ t) v) : ∃ w, ArithE S ρ t w ∧ v = w + 1 := by
  cases h with
  | succ h => exact ⟨_, h, rfl⟩

private theorem zero_inv {v : Nat} (h : ArithE S ρ (.zero : Tm d n) v) : v = 0 := by
  cases h with
  | zero => rfl

private theorem var_inv {x : Fin n} {v : Nat} (h : ArithE S ρ (.var x : Tm d n) v) : ρ x = some v := by
  cases h with
  | var h => exact h

/-- A recursion whose step is `succ`. -/
private theorem recSucc_inv {z m : Tm d n} {r v : Nat} (hz : ∀ r', ArithE S ρ z r' → r' = r)
    (h : ArithE S ρ (.natRec .nat z (.succ (.var 0)) m) v) : ∃ k, ArithE S ρ m k ∧ v = r + k := by
  obtain ⟨k, hm, ⟨rfl, h⟩ | ⟨j, rfl, ⟨t, e, _⟩ | ⟨g, h0, hs, rfl⟩⟩⟩ := natRec_inv h
  · exact ⟨0, hm, hz _ h⟩
  · cases t with
    | unOp op u => cases u <;> cases e
    | _ => cases e
  · refine ⟨j + 1, hm, ?_⟩
    have key : ∀ i, i ≤ j + 1 → g i = r + i := by
      intro i
      induction i with
      | zero => exact fun _ => hz _ h0
      | succ i ih =>
          intro hi
          obtain ⟨w, hw, e⟩ := succ_inv (hs i (Nat.le_of_succ_le_succ hi))
          cases var_inv hw
          rw [e, ih (Nat.le_of_succ_le hi)]; rfl
    exact key _ (Nat.le_refl _)

/-- A recognized operation applied to two terms, the second with the value `r`. -/
private theorem add_inv {c : DeclId} {ls : List Lvl} (hc : isAddConst S c ls = true) {a u : Tm d n} {r v : Nat}
    (hu : ∀ r', ArithE S ρ u r' → r' = r) (h : ArithE S ρ (.app (.app (.const c ls) a) u) v) :
    ∃ av, ArithE S ρ a av ∧ v = av + r := by
  have hb := isAddConst_spec hc
  cases h with
  | sub hf =>
      obtain ⟨_, _, e, hb'⟩ := subArg_spec hf
      cases e; rw [hb] at hb'; cases hb'
  | call2 hc' hl h =>
      rw [hb] at hc'; cases hc'
      cases hl
      obtain ⟨k, hk, rfl⟩ := recSucc_inv (z := u) (m := a) hu h
      exact ⟨k, hk, Nat.add_comm r k⟩

private theorem app_var0_ne {f : Tm d (n + 2)} {t : Tm d (n + 1)} : Tm.app f (.var 0) ≠ t.tshift := by
  intro e
  cases t with
  | binOp op a b => cases b <;> cases e
  | _ => cases e

private theorem litOp_inv {c : DeclId} {ls : List Lvl} {op : LitOp} (hc : litOp? S c ls = some op) {a u : Tm d n}
    {r v : Nat} (hu : ∀ r', ArithE S ρ u r' → r' = r) (h : ArithE S ρ (.app (.app (.const c ls) a) u) v) :
    ∃ av, ArithE S ρ a av ∧ v = op.eval av r := by
  unfold litOp? at hc
  split at hc
  · rename_i h1; cases hc; exact add_inv h1 hu h
  · split at hc
    · rename_i h1
      cases hc
      obtain ⟨c', ls', hb, hadd⟩ := isMulConst_spec h1
      cases h with
      | sub hf =>
          obtain ⟨_, _, e, hb'⟩ := subArg_spec hf
          cases e; rw [hb] at hb'; cases hb'
      | call2 hc' hl h =>
          rw [hb] at hc'; cases hc'
          cases hl
          have h : ArithE S ρ (.natRec .nat .zero (.app (.app (.const c' ls') u.tshift.tshift) (.var 0)) a) v := h
          obtain ⟨k, hm, ⟨rfl, h⟩ | ⟨j, rfl, ⟨t, e, _⟩ | ⟨g, h0, hs, rfl⟩⟩⟩ := natRec_inv h
          · refine ⟨0, hm, ?_⟩
            rw [zero_inv h]; exact (Nat.zero_mul r).symm
          · exact absurd e app_var0_ne
          · refine ⟨j + 1, hm, ?_⟩
            have key : ∀ i, i ≤ j + 1 → g i = i * r := by
              intro i
              induction i with
              | zero => intro _; rw [Nat.zero_mul]; exact zero_inv h0
              | succ i ih =>
                  intro hi
                  obtain ⟨w, hw, e⟩ := add_inv hadd (r := g i) (fun r' h => by cases var_inv h; rfl)
                    (hs i (Nat.le_of_succ_le_succ hi))
                  rw [e, hu _ hw.unshift.unshift, ih (Nat.le_of_succ_le hi), Nat.succ_mul, Nat.add_comm]
            exact key _ (Nat.le_refl _)
    · cases hc

/-- A recursion whose step applies a recognized operation to a fixed number. -/
theorem recOp_inv {a : Tm d n} {s : Tm d (n + 2)} {op : LitOp} (hop : litStepOp? S s = some (op, a)) {r j : Nat}
    {g : Nat → Nat} (h0 : g 0 = r) (hs : ∀ i, i ≤ j → ArithE S ((ρ.push i).push (g i)) s (g (i + 1))) :
    (∃ av, ArithE S ρ a av) ∧ ∀ av, (∀ av', ArithE S ρ a av' → av' = av) → g (j + 1) = op.iter av (j + 1) r := by
  obtain ⟨c, ls, hc, rfl⟩ := litStepOp_spec hop
  have step (i : Nat) (hi : i ≤ j) := litOp_inv hc (r := g i) (fun r' h => by cases var_inv h; rfl) (hs i hi)
  refine ⟨?_, fun av ha => ?_⟩
  · obtain ⟨av, h, _⟩ := step 0 (Nat.zero_le j)
    exact ⟨av, h.unshift.unshift⟩
  · have key : ∀ i, i ≤ j + 1 → g i = op.iter av i r := by
      intro i
      induction i with
      | zero => intro _; rw [LitOp.iter_zero, h0]
      | succ i ih =>
          intro hi
          obtain ⟨w, hw, e⟩ := step i (Nat.le_of_succ_le_succ hi)
          rw [e, ha _ hw.unshift.unshift, ih (Nat.le_of_succ_le hi), LitOp.iter_succ]
    exact key _ (Nat.le_refl _)

private theorem subMatch_inv {x y : Tm d n} {xv yv v : Nat} (hx : ∀ v, ArithE S ρ x v → v = xv)
    (hy : ∀ v, ArithE S ρ y v → v = yv) (h : ArithE S ρ (subMatch x y) v) : v = xv + 1 - yv := by
  -- The step at `j`, which subtracts one less.
  have step {n' : Nat} {ρ' : NatEnv n'} {x' : Tm d n'} {u : Fin n'} {j w : Nat} (hu : ρ' u = some j)
      (hx : ∀ x₂, ArithE S ρ' x' x₂ → x₂ = xv) (h : ArithE S ρ' (.app (subRec x') (.var u)) w) :
      w = xv + 1 - (j + 1) := by
    obtain ⟨x₂, y₂, h1, h2, rfl⟩ := subRec_inv h
    cases hx _ h1
    rw [Nat.add_sub_add_right]
    cases xv with
    | zero => rw [Nat.zero_sub, Nat.zero_sub]
    | succ xv => rw [Option.some.inj ((var_inv (h2 (Nat.succ_ne_zero xv))).symm.trans hu)]
  obtain ⟨k', hm, ⟨rfl, h⟩ | ⟨j, rfl, ⟨t, e, h⟩ | ⟨g, _, hs, rfl⟩⟩⟩ := natRec_inv h
  · cases hy _ hm
    obtain ⟨w, hw, rfl⟩ := succ_inv h
    rw [hx _ hw]; rfl
  · cases hy _ hm
    have e : (Tm.app (subRec x).tshift (.var 0)).tshift = t.tshift := e
    have e := congrArg (Tm.tsubst1 · .tt) e
    simp only [Tm.tsubst1_tshift] at e
    rw [← e] at h
    exact step (x' := x.tshift) rfl (fun _ h => hx _ h.unshift) h
  · cases hy _ hm
    exact step (x' := x.tshift.tshift) rfl (fun _ h => hx _ h.unshift.unshift) (hs j (Nat.le_refl j))

/-! ## One value -/

/-- **An arithmetic term has one value.** -/
theorem ArithE.unique {t : Tm d n} {v : Nat} (h : ArithE S ρ t v) : ∀ {v' : Nat}, ArithE S ρ t v' → v' = v := by
  induction h with
  | var hx => intro v' h'; cases h' with | var h => exact Option.some.inj (h.symm.trans hx)
  | natLit k => intro v' h'; cases h'; rfl
  | zero => intro v' h'; cases h'; rfl
  | succ _ ih => intro v' h'; cases h' with | succ h => rw [ih h]
  | ann _ ih => intro v' h'; cases h' with | ann h => exact ih h
  | const hc _ ih => intro v' h'; cases h' with | const hc' h => rw [hc] at hc'; cases hc'; exact ih h
  | call1 hc hb _ ih =>
      intro v' h'
      cases h' with
      | sub hf => cases hf
      | call1 hc' hb' h => rw [hc] at hc'; cases hc'; rw [hb] at hb'; cases hb'; exact ih h
  | call2 hc hb _ ih =>
      intro v' h'
      cases h' with
      | sub hf =>
          obtain ⟨_, _, e, hc'⟩ := subArg_spec hf
          cases e; rw [hc] at hc'; cases hc'; cases hb
      | call2 hc' hb' h => rw [hc] at hc'; cases hc'; rw [hb] at hb'; cases hb'; exact ih h
  | recZero _ _ ihm ihz =>
      intro v' h'
      obtain ⟨k, hm, ⟨rfl, h⟩ | ⟨j, rfl, _⟩⟩ := natRec_inv h'
      · exact ihz h
      · cases ihm hm
  | recSucc _ _ ihm ihz =>
      intro v' h'
      obtain ⟨k, hm, rfl⟩ := recSucc_inv (fun _ h => ihz h) h'
      rw [ihm hm]
  | @recOp _ _ _ _ _ _ op r k av hop _ _ _ ihm ihz iha =>
      intro v' h'
      obtain ⟨k', hm, ⟨rfl, h⟩ | ⟨j, rfl, ⟨t, rfl, _⟩ | ⟨g, h0, hs, rfl⟩⟩⟩ := natRec_inv h'
      · rw [← ihm hm, LitOp.iter_zero]; exact ihz h
      · obtain ⟨_, _, _, e⟩ := litStepOp_spec hop
        exact absurd e.symm app_var0_ne
      · rw [← ihm hm]
        exact (recOp_inv hop (ihz h0) hs).2 av fun _ h => iha h
  | recConst _ _ ihm iht =>
      intro v' h'
      obtain ⟨k', hm, ⟨rfl, _⟩ | ⟨j, rfl, ⟨t, e, h⟩ | ⟨g, _, hs, rfl⟩⟩⟩ := natRec_inv h'
      · cases ihm hm
      · cases ihm hm
        have e := congrArg (Tm.tsubst1 · .tt) e
        simp only [Tm.tsubst1_tshift] at e
        exact iht (e ▸ h)
      · cases ihm hm
        exact iht (hs _ (Nat.le_refl _)).unshift
  | @recIter _ _ _ _ _ k g _ _ _ ihm ihz ihs =>
      intro v' h'
      obtain ⟨k', hm, ⟨rfl, h⟩ | ⟨j, rfl, ⟨t, rfl, h⟩ | ⟨g', h0, hs, rfl⟩⟩⟩ := natRec_inv h'
      · cases ihm hm; exact ihz h
      · cases ihm hm
        exact ihs j (Nat.lt_succ_self j) (h.tshift (g j))
      · cases ihm hm
        have key : ∀ i, i ≤ j + 1 → g' i = g i := by
          intro i
          induction i with
          | zero => exact fun _ => ihz h0
          | succ i ih =>
              intro hi
              have h := hs i (Nat.le_of_succ_le_succ hi)
              rw [ih (Nat.le_of_succ_le hi)] at h
              exact ihs i hi h
        exact key _ (Nat.le_refl _)
  | @sub _ _ _ _ _ xv yv hf _ _ ihx ihy =>
      intro v' h'
      cases h' with
      | sub hf' hx hy =>
          rw [hf] at hf'; cases hf'
          rw [ihx hx] at hy ⊢
          cases xv with
          | zero => rw [Nat.zero_sub, Nat.zero_sub]
          | succ xv => rw [ihy (Nat.succ_ne_zero xv) (hy (Nat.succ_ne_zero xv))]
      | call1 => cases hf
      | call2 hc hb =>
          obtain ⟨_, _, e, hc'⟩ := subArg_spec hf
          cases e; rw [hc] at hc'; cases hc'; cases hb
      | subRec => cases hf
  | @divModFst _ _ _ _ _ _ _ xv yv qv uv hp _ _ _ _ ihx ihu ihy ihq =>
      intro v' h'
      cases h' with
      | divModFst hp' hx hu hy hq =>
          rw [hp] at hp'; cases hp'
          rw [ihx hx] at hu hy ⊢
          rw [ihq hq]
          by_cases h0 : xv = 0
          · subst h0; simp only [divModQuot, Nat.zero_le, ↓reduceIte]
          · rw [ihu h0 (hu h0)] at hy ⊢
            by_cases h1 : uv + 1 < xv
            · rw [ihy h1 (hy h1)]
            · unfold divModQuot
              split
              · rfl
              · rw [show xv - uv - 1 = 0 by omega, Nat.zero_div, Nat.zero_div]
  | @divModSnd _ _ _ _ _ _ _ xv yv uv hp _ _ _ ihx ihu ihy =>
      intro v' h'
      cases h' with
      | divModSnd hp' hx hu hy =>
          rw [hp] at hp'; cases hp'
          rw [ihx hx] at hy ⊢
          rw [ihu hu] at hy ⊢
          by_cases h1 : uv < xv
          · rw [ihy h1 (hy h1)]
          · simp only [divModRest, Nat.le_of_not_lt h1, ↓reduceIte]
  | @subRec _ _ _ _ xv yv _ _ ihx ihy =>
      intro v' h'
      obtain ⟨_, _, hx, hy, rfl⟩ := subRec_inv h'
      rw [ihx hx] at hy ⊢
      cases xv with
      | zero => rw [Nat.zero_sub, Nat.zero_sub]
      | succ xv => rw [ihy (Nat.succ_ne_zero xv) (hy (Nat.succ_ne_zero xv))]
  | subMatch _ _ ihx ihy => exact subMatch_inv (fun _ h => ihx h) fun _ h => ihy h

end Feijoa.Kernel
