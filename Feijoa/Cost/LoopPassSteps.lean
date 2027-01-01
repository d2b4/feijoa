import Feijoa.Cost.SimpSteps

/-!
# How long the pass that makes loops takes (`Feijoa.Cost.LoopPassSteps`, ADR-35, ADR-40)

At each recursion, `IRExpr.optIndex` looks once at the step, to see whether it waits for a number, and once more for
each argument that it may pass on. `IRExpr.optIndex_steps_le` bounds all of this together.
-/

namespace Feijoa.Extract

count_steps IRPRen.passed IRPRen.passed2 IRExpr.foldFrom IRExpr.foldPass1 IRExpr.foldPass IRExpr.optIndex

theorem IRExpr.nodes_of_fits : ∀ (k : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.fits k = true →
    e.nodes < 2 ^ k
  | 0, _, _, _, h => by cases h
  | k + 1, _, _, e, h => by
      have hk := Nat.two_pow_pos k
      rw [Nat.pow_succ]
      cases e <;> simp only [fits, Bool.and_eq_true] at h <;> simp only [nodes] <;> first
        | omega
        | (have := nodes_of_fits k _ h; omega)
        | (have := nodes_of_fits k _ h.1; have := nodes_of_fits k _ h.2; omega)
        | cases h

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

/-- A program under one more binder is as large as before. -/
theorem IRExpr.weaken1_same {Γ : List IRTy} {A B : IRTy} (e : IRExpr Γ A) :
    (e.weaken1 (B := B)).nodes = e.nodes ∧ (e.weaken1 (B := B)).depth = e.depth ∧
      (e.weaken1 (B := B)).weight = e.weight ∧ (e.weaken1 (B := B)).runs = e.runs :=
  ⟨(e.nodes_rename _).1, (e.nodes_rename _).2, e.weight_rename _, (e.runs_rename _).1⟩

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

theorem IRExpr.foldPass1_steps_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) (hz : z.weight + 4 ≤ m ∧ z.runs ≤ m)
    (hs : s.Within m) (hn : n.Within m) (hL : Γ.length + 4 * m + 6 ≤ L) (hT : B.size ≤ T) :
    foldPass1.steps z s n ≤ 13 * (m * (m + 1) * L) + 3025 * (m * (m + 1)) + m * (m + 1) * T := by
  have hN : 1 ≤ m * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hz' : z.Within m := ⟨by omega, hz.2⟩
  have h1 := z.weaken1_look_le (B := A) hz'.nodes (D := L) (by have := hz'.depth; omega)
  have h2 := n.weaken1_look_le (B := A) hn.nodes (D := L) (by have := hn.depth; omega)
  have h3 := passOn_look_le (hs := fun d e => isCall1.steps d e) (hit := isCall1) (fun d e => e.isCall1_steps_le d) s
    IRPRen.passed (rs := fun m => IRPRen.passed.steps (B := B) m) (T := T) (.here (Γ := .nat :: A :: Γ))
    (fun m => Nat.le_succ_of_le (IRPRen.passed_steps_le m)) hs.nodes (L := L)
    (by have := hs.depth; simp only [List.length_cons]; omega) hT
  unfold_steps; split
  · omega
  · rename_i s' h
    have h4 : (IRExpr.app z.weaken1 (.var (.here (Γ := Γ) (A := A)))).Within m := by
      have ⟨_, _, _, _⟩ := z.weaken1_same (B := A)
      refine ⟨?_, ?_⟩ <;> simp only [weight, runs] <;> omega
    have h5 : s'.Within m := ⟨Nat.le_trans (weight_passOn_le _ h) hs.1, Nat.le_trans (runs_passOn_le _ h).1 hs.2⟩
    have h6 := foldFrom_steps_le (L := L) hN (.app z.weaken1 (.var .here)) s' n.weaken1 h4.nodes h5.nodes
      (by have := h4.depth; omega) (by have := h5.depth; simp only [List.length_cons]; omega)
    omega

theorem IRExpr.foldPass_steps_le {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ (.arr A B))
    (s : IRExpr (A :: .arr A B :: .nat :: Γ) B) (n : IRExpr Γ .nat) (hz : z.weight + 4 ≤ m ∧ z.runs ≤ m)
    (hs : s.Within m) (hn : n.Within m) (hL : Γ.length + 4 * m + 6 ≤ L) (hT : B.size ≤ T) :
    foldPass.steps z s n ≤ 18 * (m * (m + 1) * L) + 3050 * (m * (m + 1)) + 2 * (m * (m + 1) * T) := by
  have hN : 1 ≤ m * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h1 := z.foldPass1_steps_le s n hz hs hn hL hT
  have hl : ∀ {Γ : List IRTy} {A B : IRTy} (f : IRExpr Γ (.arr A B)), lamBody?.steps f ≤ 1 := fun f => by
    unfold_steps; omega
  unfold_steps; split
  · rename_i A2 C z s
    have h2 := hl s
    split
    · omega
    · rename_i b hb
      have hb' : b.weight + 1 ≤ m ∧ b.runs ≤ m := by rw [lamBody?_some hb] at hs; exact hs
      have hbW : b.Within m := ⟨by omega, hb'.2⟩
      have hz' : z.Within m := ⟨by omega, hz.2⟩
      have hzd := hz'.depth; have hnd := hn.depth
      have ⟨r1, r2, r3, r4⟩ := z.weaken1_same (B := A); have ⟨r5, r6, _, _⟩ := n.weaken1_same (B := A)
      have h3 := passOn_look_le (B := C) (hs := fun d e => isCall2.steps d e) (hit := isCall2) (fun d e => e.isCall2_steps_le d) b
        IRPRen.passed2 (rs := fun m => IRPRen.passed2.steps (B := C) m) (T := T) (.here (Γ := .nat :: A2 :: A :: Γ))
        (fun m => IRPRen.passed2_steps_le m) hbW.nodes (L := L)
        (by have := hbW.depth; simp only [List.length_cons]; omega) (by simp only [IRTy.size] at hT; omega)
      have w1 := z.weaken1_look_le (B := A) hz'.nodes (D := L) (by omega)
      have w2 := n.weaken1_look_le (B := A) hn.nodes (D := L) (by omega)
      have w3 := z.weaken1.weaken1_look_le (N := m * (m + 1)) (B := A2) (by rw [r1]; exact hz'.nodes) (D := L)
        (by omega)
      have w4 := n.weaken1.weaken1_look_le (N := m * (m + 1)) (B := A2) (by rw [r5]; exact hn.nodes) (D := L)
        (by omega)
      split
      · omega
      · rename_i s' h
        have h4 : (IRExpr.app (.app z.weaken1.weaken1 (.var (.there (.here (Γ := Γ) (A := A))))) (.var (.here (A := A2)))).Within
            m := by
          have ⟨_, _, _, _⟩ := (z.weaken1 (B := A)).weaken1_same (B := A2)
          refine ⟨?_, ?_⟩ <;> simp only [weight, runs] <;> omega
        have h5 : s'.Within m :=
          ⟨Nat.le_trans (weight_passOn_le _ h) hbW.1, Nat.le_trans (runs_passOn_le _ h).1 hbW.2⟩
        have h6 := foldFrom_steps_le (L := L) hN (.app (.app z.weaken1.weaken1 (.var (.there .here))) (.var .here)) s'
          n.weaken1.weaken1 h4.nodes h5.nodes (by have := h4.depth; omega)
          (by have := h5.depth; simp only [List.length_cons]; omega)
        omega
  · omega
end

/-- `n` bounds the nodes of the program, `L` the variables at each place, and `T` its types. -/
theorem IRExpr.optIndex_steps_le_of (n m L T : Nat) (hm : 267 * n + 4 ≤ m) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A)
    (hn : e.nodes ≤ n) (hL : Γ.length + e.depth + 4 * m + 6 ≤ L) (hT : e.typeSize ≤ T) :
    optIndex.steps e ≤ e.nodes * (18 * (m * (m + 1) * L) + 3050 * (m * (m + 1)) + 2 * (m * (m + 1) * T) + 1) := by
  have part : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), e.nodes ≤ n →
      e.optIndex.weight + 4 ≤ m ∧ e.optIndex.runs ≤ m := fun e h => by
    have h1 := e.optIndex_weight_le; have h2 := e.natFolds_le_weight; have h3 := e.runs_optIndex_le
    have h4 := e.one_le_weight
    exact ⟨by omega, by omega⟩
  have hN : 1 ≤ m * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  generalize hK : 18 * (m * (m + 1) * L) + 3050 * (m * (m + 1)) + 2 * (m * (m + 1) * T) + 1 = K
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
    have pz := part z (by omega); have ps := part s (by omega)
    have hz : z.optIndex.Within m := ⟨by omega, pz.2⟩; have hs : s.optIndex.Within m := ⟨by omega, ps.2⟩
    have := foldFrom_steps_le (L := L) hN z.optIndex s.optIndex i.optIndex hz.nodes hs.nodes
      (by have := hz.depth; omega) (by have := hs.depth; omega)
    omega
  case natFoldFun z s i ha hb hc =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by simp only [List.length_cons]; omega) (by omega)
    have := hc (by omega) (by omega) (by omega)
    have ps := part s (by omega); have pi := part i (by omega)
    have := foldPass_steps_le (L := L) (T := T) z.optIndex s.optIndex i.optIndex (part z (by omega)) ⟨by omega, ps.2⟩
      ⟨by omega, pi.2⟩ (by omega) (by omega)
    omega
  case natCase ha hb hc | natFoldStop ha hb hc | listCase ha hb hc | listFold ha hb hc | listFoldFun ha hb hc
     | listFoldStop ha hb hc =>
    have := ha (by omega) (by omega) (by omega); have := hb (by omega) (by simp only [List.length_cons]; omega) (by omega)
    have := hc (by omega) (by omega) (by omega); omega
  all_goals omega

/-- With `n` for the size of the program, the pass takes on the order of `n ^ 4` steps at most, and `n ^ 3` for each unit
    of its types. The constants are large, because the bound lets each recursion wait for a number of 255 nodes. It is at
    most a few nodes in practice. -/
theorem IRExpr.optIndex_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    let m := 267 * e.nodes + 4
    optIndex.steps e ≤ e.nodes * (18 * (m * (m + 1) * (Γ.length + e.depth + 4 * m + 6)) + 3050 * (m * (m + 1)) +
      2 * (m * (m + 1) * e.typeSize) + 1) :=
  e.optIndex_steps_le_of e.nodes _ _ e.typeSize (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

end Feijoa.Extract
