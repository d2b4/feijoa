import Feijoa.Cost.SimpSteps

/-!
# How long the pass that makes loops takes (`Feijoa.Cost.LoopPassSteps`, ADR-35, ADR-40)

At each recursion, `IRExpr.optIndex` looks once at the step, to see whether it waits for a number, and once more for
each argument that it may pass on. `IRExpr.optIndex_steps_le` bounds all of this together.
-/

namespace Feijoa.Extract

count_steps IRPRen.passed IRPRen.passed2 Need.both Need.choose Need.strict Need.hide IRSet.cons IRExpr.isFn IRExpr.isGiven
  IRExpr.need IRExpr.canLoop IRExpr.foldFrom IRExpr.foldPass1 IRExpr.foldPass IRExpr.optIndex

theorem IRExpr.depth_of_fits : ∀ (k : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.fits k = true →
    e.depth < k
  | 0, _, _, _, h => by cases h
  | k + 1, _, _, e, h => by
      cases e <;> simp only [fits, Bool.and_eq_true] at h <;> simp only [depth] <;> first
        | omega
        | (have := depth_of_fits k _ h; omega)
        | (have := depth_of_fits k _ h.1; have := depth_of_fits k _ h.2; omega)
        | cases h

/-- A test with a limit on the size stops there. -/
theorem IRExpr.fits_steps_lt : ∀ (k : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), fits.steps k e < 2 ^ (k + 1)
  | 0, _, _, _ => Nat.le_refl 2
  | k + 1, _, _, e => by
      have hk := Nat.two_pow_pos k
      rw [Nat.pow_succ]
      cases e <;> unfold_steps <;> use_bounds [fits_steps_lt] <;> (try simp only [cond_eq_ite]) <;> (repeat' split) <;>
        simp only [Nat.pow_succ] at * <;> omega

theorem IRPRen.cons_steps_le {Δ Γ : List IRTy} {X : IRTy} (o : Option (IRMem Δ X)) (r : IRPRen Δ Γ)
    {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat} (hw : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w) {A : IRTy}
    (m : IRMem (X :: Γ) A) : IRPRen.cons.steps o r rs m ≤ w + 1 := by
  cases m with
  | here => exact Nat.le_add_left 1 w
  | there m => exact Nat.succ_le_succ (hw m)

theorem IRPRen.passed_steps_le {Γ : List IRTy} {A B C X : IRTy} (m : IRMem (A :: C :: .nat :: Γ) X) :
    IRPRen.passed.steps (B := B) m ≤ 4 :=
  Nat.succ_le_succ (cons_steps_le _ _ (w := 2) (fun m => cons_steps_le _ _ (w := 1) (fun m => cons_steps_le _ _ (w := 0)
    (fun _ => Nat.le_refl 0) m) m) m)

theorem IRPRen.passed2_steps_le {Γ : List IRTy} {A A2 B C X : IRTy} (m : IRMem (A2 :: A :: C :: .nat :: Γ) X) :
    IRPRen.passed2.steps (B := B) m ≤ 5 :=
  Nat.succ_le_succ (cons_steps_le _ _ (w := 3) (fun m => cons_steps_le _ _ (w := 2) (fun m => cons_steps_le _ _ (w := 1)
    (fun m => cons_steps_le _ _ (w := 0) (fun _ => Nat.le_refl 0) m) m) m) m)

/-! ### When the recursive result is needed -/

theorem Need.both_steps_le (a b : Need) : Need.both.steps a b ≤ 1 := by cases a <;> cases b <;> exact Nat.le_refl 1
theorem Need.choose_steps_le (a b c : Need) : Need.choose.steps a b c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> exact Nat.le_refl 1
theorem Need.strict_steps_le (a : Need) : Need.strict.steps a ≤ 1 := by cases a <;> exact Nat.le_refl 1
theorem Need.hide_steps_le (a : Need) : Need.hide.steps a ≤ 1 := by cases a <;> exact Nat.le_refl 1

theorem IRSet.cons_steps_le {Γ : List IRTy} {X : IRTy} (b : Bool) (r : IRSet Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
    (hw : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w) {A : IRTy} (m : IRMem (X :: Γ) A) : IRSet.cons.steps b r rs m ≤ w + 1 := by
  cases m with
  | here => exact Nat.le_add_left 1 w
  | there m => exact Nat.succ_le_succ (hw m)

theorem IRExpr.isFn_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : isFn.steps e ≤ e.nodes := by
  induction e <;> simp only [nodes] <;> unfold_steps <;> omega

theorem IRExpr.isGiven_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : isGiven.steps e ≤ 1 := by
  cases e <;> exact Nat.le_refl 1

/-- `K` bounds the work at one variable, and `N` the nodes of the whole expression. -/
theorem IRExpr.need_steps_le (K N : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (r : IRSet Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat} (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w),
      w + e.depth ≤ K → e.nodes ≤ N → need.steps r rs e ≤ e.nodes * (K + N + 5) := by
  induction e <;> intro r rs w hw h hN <;> simp only [depth, nodes] at h hN <;> simp only [nodes, Nat.add_mul, Nat.one_mul]
  case var m => have := hw m; unfold_steps; (try dsimp only); (repeat' split) <;> omega
  all_goals
    unfold_steps; (try dsimp only)
    use_bounds [Need.both_steps_le, Need.choose_steps_le, Need.strict_steps_le, Need.hide_steps_le, isFn_steps_le,
      isGiven_steps_le] using repeat' first | omega | exact hw _ | apply IRSet.cons_steps_le | intro
    (repeat' split) <;> omega

theorem IRExpr.canLoop_steps_le {Γ : List IRTy} {A B : IRTy} (s : IRExpr (B :: Γ) A) :
    canLoop.steps s ≤ s.nodes * (s.depth + s.nodes + 6) + 2 := by
  have := s.need_steps_le (1 + s.depth) s.nodes (IRSet.cons true fun _ => false)
    (rs := fun m => IRSet.cons.steps true (fun _ => false) (fun _ => 0) m) (w := 1)
    (IRSet.cons_steps_le true _ (w := 0) fun _ => Nat.le_refl 0) (Nat.le_refl _) (Nat.le_refl _)
  rw [show 1 + s.depth + s.nodes + 5 = s.depth + s.nodes + 6 by omega] at this
  unfold_steps; omega

/-! ### The loops -/

theorem IRExpr.weaken1_look_le {N D : Nat} {Γ : List IRTy} {A B : IRTy} (e : IRExpr Γ A) (h : e.nodes ≤ N)
    (hd : e.depth < D) : weaken1.steps (B := B) e ≤ N * D + 1 :=
  Nat.le_trans e.weaken1_steps_le (Nat.succ_le_succ (Nat.mul_le_mul h hd))

/-- `N` bounds the nodes of the parts, and `L` the variables at each place of the step. -/
theorem IRExpr.foldFrom_steps_le {N L : Nat} (hN : 1 ≤ N) {Γ : List IRTy} {A : IRTy} (z : IRExpr Γ A)
    (s : IRExpr (A :: .nat :: Γ) A) (n : IRExpr Γ .nat) (hz : z.nodes ≤ N) (hs : s.nodes ≤ N) (hdz : z.depth < L)
    (hds : Γ.length + s.depth + 2 ≤ L) : foldFrom.steps z s n ≤ 6 * (N * L) + 3000 * N := by
  have h1 := s.waits_steps_le (1 + 2 * s.depth) L 1 0 IRPRen.drop01 (rs := fun m => IRPRen.drop01.steps m) (w := 1)
    IRPRen.drop01_steps_le (Nat.le_refl _) (by simp only [List.length_cons]; omega)
  have h2 : s.nodes * (1 + 2 * s.depth + 2 * L + 10) ≤ N * (4 * L + 7) := Nat.mul_le_mul hs (by omega)
  have h3 : N * (4 * L + 7) = 4 * (N * L) + 7 * N := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm N 7]
  unfold_steps
  split
  · omega
  · rename_i m _ _
    have h4 := fits_steps_lt 8 m
    have h5 : (2 : Nat) ^ (8 + 1) = 512 := rfl
    split
    · omega
    · rename_i hf
      have hf : m.fits 8 = true := by simpa using hf
      have h6 := m.nodes_of_fits 8 hf; have h7 := m.depth_of_fits 8 hf
      have h8 := z.weaken1_look_le (B := .nat) hz hdz
      have h9 := m.weaken1_look_le (N := 255) (D := 8) (B := .nat) (Nat.le_of_lt_succ h6) h7
      have h10 : rename.steps (IRRen.lift (B := A) (IRRen.lift (B := .nat) (fun m => .there (B := .nat) m)))
          (fun m => IRRen.lift.steps (IRRen.lift (B := .nat) (fun m => .there (B := .nat) m))
            (fun m => IRRen.lift.steps (fun m => .there (B := .nat) m) (fun _ => 0) m) m) s ≤ s.nodes * (2 + s.depth + 1) := by
        refine s.rename_steps_le _ _ (w := 2) (fun m => ?_) (Nat.le_refl _)
        exact IRRen.lift_steps_le _ (w := 1) (fun m => IRRen.lift_steps_le _ (w := 0) (fun _ => Nat.le_refl 0) m) m
      have h11 : s.nodes * (2 + s.depth + 1) ≤ N * (L + 1) := Nat.mul_le_mul hs (by omega)
      have h12 : N * (L + 1) = N * L + N := Nat.mul_succ _ _
      omega
  · omega

/-- One search for recursive calls, in the step `s` of a recursion to functions. -/
theorem IRExpr.passOn_look_le {N L T : Nat} {hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool}
    {hs : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Nat} {B : IRTy}
    (hH : ∀ {Γ : List IRTy} {A : IRTy} (d : Nat) (e : IRExpr Γ A), hs d e ≤ 3 * Γ.length + 4)
    {Δ Γ : List IRTy} {A : IRTy} (s : IRExpr Γ A) (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} (q : IRMem Δ B)
    (hr : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ 5) (hN : s.nodes ≤ N) (hL : Γ.length + s.depth ≤ L) (hT : B.size ≤ T) :
    passOn.steps hit (fun d e => hs d e) r (fun m => rs m) 0 q s ≤ 5 * (N * L) + 17 * N + N * T := by
  have h1 := s.passOn_steps_le (hit := hit) (hs := fun d e => hs d e) (B := B) (3 * L + 4) (5 + 2 * s.depth) L
    (fun d e h => Nat.le_trans (hH d e) (by omega)) r (rs := fun m => rs m) 0 q hr (Nat.le_refl _) hL
  have h2 : s.nodes * (5 + 2 * s.depth + (3 * L + 4) + B.size + 8) ≤ N * (5 * L + 17 + T) := Nat.mul_le_mul hN (by omega)
  have h3 : N * (5 * L + 17 + T) = 5 * (N * L) + 17 * N + N * T := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm N 17]
  omega

section
variable {m L T : Nat}

/-- The work on a step in which the recursive calls are variables: whether it can be a loop, and a renaming. -/
theorem IRExpr.loop_parts_le {Γ Δ : List IRTy} {A B : IRTy} (s : IRExpr (B :: Γ) A) (hs : s.Within m) (hL : 4 * m + 8 ≤ L)
    (r : IRRen Δ (B :: Γ)) {rs : ∀ {A : IRTy}, IRMem (B :: Γ) A → Nat} (hr : ∀ {A : IRTy} (m : IRMem (B :: Γ) A), rs m ≤ 4) :
    canLoop.steps s ≤ 2 * (m * L) + 2 ∧ rename.steps r (fun m => rs m) s ≤ m * L := by
  have h1 := s.canLoop_steps_le; have h2 := hs.nodes; have h3 := hs.depth
  have h4 := Nat.mul_le_mul h2 (show s.depth + s.nodes + 6 ≤ 2 * L by omega)
  have h5 := s.rename_steps_le (4 + s.depth) r (rs := fun m => rs m) hr (Nat.le_refl _)
  have h6 := Nat.mul_le_mul h2 (show 4 + s.depth + 1 ≤ L by omega)
  rw [Nat.mul_left_comm] at h4
  exact ⟨by omega, by omega⟩

theorem IRExpr.foldPass1_steps_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat)
    (hm : z.grown succRoom + s.grown succRoom + n.grown succRoom + 532 ≤ m) (hL : Γ.length + 4 * m + 8 ≤ L) (hT : B.size ≤ T) :
    foldPass1.steps z s n ≤ 20 * look m (4 * m + 2) + 15 * (m * L) + 3050 * m + m * T := by
  have hz : z.Within m := show _ ≤ _ by omega
  have hs : s.Within m := show _ ≤ _ by omega
  have hn : n.Within m := show _ ≤ _ by omega
  have hN : 1 ≤ m := by omega
  have h1 := z.weaken1_look_le (B := .nat) hz.nodes (D := L) (by have := hz.depth; omega)
  have h3 := passOn_look_le (hs := fun d e => isCall1.steps d e) (hit := isCall1) (fun d e => e.isCall1_steps_le d) s
    IRPRen.passed (rs := fun m => IRPRen.passed.steps (B := B) m) (T := T) (.here (Γ := .nat :: A :: Γ))
    (fun m => Nat.le_succ_of_le (IRPRen.passed_steps_le m)) hs.nodes (L := L)
    (by have := hs.depth; simp only [List.length_cons]; omega) hT
  unfold_steps; split
  · omega
  · rename_i s' h
    have h5 : s'.Within m := Nat.le_trans (grown_passOn_le _ h _ (Nat.le_refl _)) hs
    have h5' : s'.grown succRoom ≤ s.grown succRoom := grown_passOn_le _ h _ (Nat.le_refl _)
    have ⟨h6, h7⟩ := loop_parts_le (L := L) s' h5 (by omega)
      (IRRen.lift (IRRen.lift (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))))
      (rs := fun m => IRRen.lift.steps (IRRen.lift (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m)))
        (fun m => IRRen.lift.steps (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))
          (fun m => IRRen.lift.steps (fun {_} m => .there (B := .arr A B) (.there (B := .nat) m)) (fun _ => 0) m) m) m)
      (fun m => Nat.le_succ_of_le (IRRen.lift_steps_le _ (w := 2) (fun m => IRRen.lift_steps_le _ (w := 1)
        (fun m => IRRen.lift_steps_le _ (w := 0) (fun _ => Nat.le_refl 0) m) m) m))
    split
    · have g1 := grown_foldFrom_le (.app (.var (.there .here)) (.var .here)) (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift
        fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))))) (.var (.there (.there .here)))
      have g2 := grown_letS_le z.weaken1 (.lam (foldFrom (.app (.var (.there .here)) (.var .here))
        (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m)))))
        (.var (.there (.there .here)))))
      simp only [grown, weaken1, grown_rename] at g1 g2
      have w1 : (z.weaken1 (B := .nat)).Within m := by unfold Within weaken1; rw [grown_rename]; exact hz
      have w2 : (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))))).Within
          m := by unfold Within; rw [grown_rename]; exact h5
      have w3 : Within m (.lam (foldFrom (.app (.var (.there .here)) (.var .here)) (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift
          fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))))) (.var (.there (.there .here))))) := by
        unfold Within; simp only [grown]; omega
      have w4 : Within m (letS z.weaken1 (.lam (foldFrom (.app (.var (.there .here)) (.var .here)) (s'.rename
          (IRRen.lift (IRRen.lift (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m)))))
          (.var (.there (.there .here)))))) := by unfold Within weaken1; omega
      have c1 := foldFrom_steps_le (L := L) hN (.app (.var (.there .here)) (.var .here)) (s'.rename (IRRen.lift (IRRen.lift
        (IRRen.lift fun {_} m => .there (B := .arr A B) (.there (B := .nat) m))))) (.var (.there (.there .here)))
        (by simp only [nodes]; omega) w2.nodes (by simp only [depth]; omega)
        (by have := w2.depth; simp only [List.length_cons]; omega)
      have hD : ∀ {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A}, e.Within m → e.depth + 2 ≤ 4 * m + 2 := fun h =>
        Nat.add_le_add_right h.depth 2
      have c2 := letS_steps_le hN (D := 4 * m + 2) (by omega) _ _ w1.nodes w3.nodes (hD w1) (hD w3)
      have c3 := letS_steps_le hN (D := 4 * m + 2) (by omega) _ _ hn.nodes w4.nodes (hD hn) (hD w4)
      omega
    · omega

theorem IRExpr.foldPass_steps_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat)
    (hm : z.grown succRoom + s.grown succRoom + n.grown succRoom + 532 ≤ m) (hL : Γ.length + 4 * m + 8 ≤ L) (hT : B.size ≤ T) :
    foldPass.steps z s n ≤ 20 * look m (4 * m + 2) + 22 * (m * L) + 3080 * m + 2 * (m * T) := by
  have h1 := z.foldPass1_steps_le s n hm hL hT
  have hl : ∀ {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)), lamBody?.steps f ≤ 1 := fun f => by
    unfold_steps; omega
  unfold_steps; split
  · rename_i A2 C z s
    have h2 := hl s
    split
    · omega
    · rename_i b hb
      have hb' : b.grown succRoom + 1 ≤ s.grown succRoom := by rw [lamBody?_some hb]; exact Nat.le_refl _
      have hz : z.Within m := show _ ≤ _ by omega
      have hbW : b.Within m := show _ ≤ _ by omega
      have hn : n.Within m := show _ ≤ _ by omega
      have hN : 1 ≤ m := by omega
      have hw := z.weaken1_look_le (B := .nat) hz.nodes (D := L) (by have := hz.depth; omega)
      have h3 := passOn_look_le (B := C) (hs := fun d e => isCall2.steps d e) (hit := isCall2) (fun d e => e.isCall2_steps_le d) b
        IRPRen.passed2 (rs := fun m => IRPRen.passed2.steps (B := C) m) (T := T) (.here (Γ := .nat :: A2 :: A :: Γ))
        (fun m => IRPRen.passed2_steps_le m) hbW.nodes (L := L)
        (by have := hbW.depth; simp only [List.length_cons]; omega) (by simp only [IRTy.size] at hT; omega)
      split
      · omega
      · rename_i s' h
        have h5' : s'.grown succRoom ≤ b.grown succRoom := grown_passOn_le _ h _ (Nat.le_refl _)
        have h5 : s'.Within m := Nat.le_trans h5' hbW
        have ⟨h6, h7⟩ := loop_parts_le (L := L) s' h5 (by omega) (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
            fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m)))))
          (rs := fun m => IRRen.lift.steps (IRRen.lift (IRRen.lift (IRRen.lift
              fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m))))
            (fun m => IRRen.lift.steps (IRRen.lift (IRRen.lift
                fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m)))
              (fun m => IRRen.lift.steps (IRRen.lift fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m))
                (fun m => IRRen.lift.steps (fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m))
                  (fun _ => 0) m) m) m) m)
          (fun m => IRRen.lift_steps_le _ (w := 3) (fun m => IRRen.lift_steps_le _ (w := 2) (fun m => IRRen.lift_steps_le _
            (w := 1) (fun m => IRRen.lift_steps_le _ (w := 0) (fun _ => Nat.le_refl 0) m) m) m) m)
        split
        · have g1 := grown_foldFrom_le (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
            (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
              fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m)))))) (.var (.there (.there (.there .here))))
          have g2 := grown_letS_le z.weaken1 (.lam (.lam (foldFrom
            (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
            (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
              fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m))))))
            (.var (.there (.there (.there .here)))))))
          simp only [grown, weaken1, grown_rename] at g1 g2
          have w1 : (z.weaken1 (B := .nat)).Within m := by unfold Within weaken1; rw [grown_rename]; exact hz
          have w2 : (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
              fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m)))))).Within m := by
            unfold Within; rw [grown_rename]; exact h5
          have w3 : Within m (.lam (.lam (foldFrom
              (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
              (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
                fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m))))))
              (.var (.there (.there (.there .here))))))) := by
            unfold Within; simp only [grown]; omega
          have w4 : Within m (letS z.weaken1 (.lam (.lam (foldFrom
              (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
              (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
                fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m))))))
              (.var (.there (.there (.there .here)))))))) := by unfold Within weaken1; omega
          have c1 := foldFrom_steps_le (L := L) hN
            (.app (.app (.var (.there (.there .here))) (.var (.there .here))) (.var .here))
            (s'.rename (IRRen.lift (IRRen.lift (IRRen.lift (IRRen.lift
              fun {_} m => .there (B := .arr A (.arr A2 C)) (.there (B := .nat) m)))))) (.var (.there (.there (.there .here))))
            (by simp only [nodes]; omega) w2.nodes (by simp only [depth]; omega)
            (by have := w2.depth; simp only [List.length_cons]; omega)
          have hD : ∀ {Γ : List IRTy} {A : IRTy} {e : IRExpr Γ A}, e.Within m → e.depth + 2 ≤ 4 * m + 2 := fun h =>
            Nat.add_le_add_right h.depth 2
          have c2 := letS_steps_le hN (D := 4 * m + 2) (by omega) _ _ w1.nodes w3.nodes (hD w1) (hD w3)
          have c3 := letS_steps_le hN (D := 4 * m + 2) (by omega) _ _ hn.nodes w4.nodes (hD hn) (hD w4)
          omega
        · omega
  · omega
end

/-- `n` bounds the nodes of the program, `L` the variables at each place, and `T` its types. -/
theorem IRExpr.optIndex_steps_le_of (n m L T : Nat) (hm : 533 * n ≤ m) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A)
    (hn : e.nodes ≤ n) (hL : Γ.length + e.depth + 4 * m + 8 ≤ L) (hT : e.typeSize ≤ T) :
    optIndex.steps e ≤ e.nodes * (20 * look m (4 * m + 2) + 22 * (m * L) + 3080 * m + 2 * (m * T) + 1) := by
  have part : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.optIndex.grown succRoom ≤ 2 * e.nodes + 531 * e.natFolds :=
    fun e => by
      have h1 := e.optIndex_grown_le _ (Nat.le_refl _); have h2 := e.grown_le _ (Nat.le_refl _); omega
  have hm1 : 1 ≤ m := by have := e.nodes_pos; omega
  generalize hK : 20 * look m (4 * m + 2) + 22 * (m * L) + 3080 * m + 2 * (m * T) + 1 = K
  induction e <;> simp only [nodes, depth, typeSize] at hn hL hT <;> simp only [nodes, Nat.add_mul, Nat.one_mul] <;>
    unfold_steps
  case succ ih | fst ih | snd ih | inl ih | inr ih => have := ih (by omega) (by omega) (by omega); omega
  case lam ih => have := ih (by omega) (by simp only [List.length_cons]; omega) (by omega); omega
  case letIn ha hb =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by simp only [List.length_cons]; omega) (by omega)
    omega
  case natOp ha hb | pair ha hb | cons ha hb | app ha hb =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by omega) (by omega); omega
  case ite ha hb hc =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by omega) (by omega)
    have := hc (by omega) (by omega) (by omega); omega
  case sumCase ha hb hc =>
    have := ha (by omega) (by simp only [List.length_cons]; omega) (by omega)
    have := hb (by omega) (by simp only [List.length_cons]; omega) (by omega)
    have := hc (by omega) (by omega) (by omega); omega
  case natFold z s i ha hb hc =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by simp only [List.length_cons]; omega) (by omega)
    have := hc (by omega) (by omega) (by omega)
    have pz := part z; have ps := part s; have := z.natFolds_lt_nodes; have := s.natFolds_lt_nodes
    have hz : z.optIndex.Within m := show _ ≤ _ by omega
    have hs : s.optIndex.Within m := show _ ≤ _ by omega
    have := foldFrom_steps_le (L := L) hm1 z.optIndex s.optIndex i.optIndex hz.nodes hs.nodes
      (by have := hz.depth; omega) (by have := hs.depth; omega)
    omega
  case natFoldFun z s i ha hb hc =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by simp only [List.length_cons]; omega) (by omega)
    have := hc (by omega) (by omega) (by omega)
    have := part z; have := part s; have := part i
    have := z.natFolds_lt_nodes; have := s.natFolds_lt_nodes; have := i.natFolds_lt_nodes
    have := foldPass_steps_le (L := L) (T := T) (m := m) z.optIndex s.optIndex i.optIndex (by omega) (by omega) (by omega)
    omega
  case natCase ha hb hc | natFoldStop ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc
     | listFoldStop ha hb hc =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by simp only [List.length_cons]; omega) (by omega)
    have := hc (by omega) (by omega) (by omega); omega
  all_goals omega

/-- With `n` for the size of the program, the pass takes on the order of `n ^ 4` steps at most, and `n ^ 2` for each unit
    of its types. The constants are large, because the bound lets each recursion wait for a number of 255 nodes. It is at
    most a few nodes in practice. -/
theorem IRExpr.optIndex_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    let m := 533 * e.nodes
    optIndex.steps e ≤ e.nodes * (20 * (m * ((4 * m + 2) * (4 * m + 2))) + 22 * (m * (Γ.length + e.depth + 4 * m + 8)) +
      3080 * m + 2 * (m * e.typeSize) + 1) :=
  e.optIndex_steps_le_of e.nodes _ _ e.typeSize (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

end Feijoa.Extract
