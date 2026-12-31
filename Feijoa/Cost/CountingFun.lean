import Feijoa.Cost.CountingTerm

/-!
# What it costs to make the definitions of a counting function (ADR-33)

`ExtractedProg.stepTerm_steps_le` is the bound for the whole way from an extracted program to the definitions of
the module that counts its steps, and for the size of these definitions.
-/

namespace Feijoa.Extract

count_steps ArgVars.weaken ArgVars.run DataTy.toIR DataTy.arrows IRExpr.countFun ExtractedProg.stepFun
  ExtractedProg.stepTerm

/-! ## The type of the program -/

theorem DataTy.toIR_steps_le (D : DataTy) : toIR.steps D ≤ D.toIR.nodes := by
  induction D <;> (unfold_steps; simp only [IRTy.nodes]; omega)

/-- The number of nodes of the type of a function with the inputs `ins` and the output `B`. -/
def sigNodes : List IRTy → IRTy → Nat
  | [], B => B.nodes
  | A :: ins, B => A.nodes + sigNodes ins B + 1

theorem sigNodes_arrows (out : IRTy) : ∀ (ins : List DataTy), sigNodes (ins.map DataTy.toIR) out = (DataTy.arrows ins out).nodes
  | [] => rfl
  | D :: ins => by
      have := sigNodes_arrows out ins
      simp only [List.map, sigNodes, DataTy.arrows, List.foldr, IRTy.nodes] at *; omega

theorem length_le_sigNodes (out : IRTy) : ∀ (ins : List IRTy), ins.length ≤ sigNodes ins out
  | [] => Nat.zero_le _
  | _ :: ins => by have := length_le_sigNodes out ins; simp only [List.length, sigNodes]; omega

theorem stepFunTy_steps_le (B : IRTy) : ∀ (ins : List IRTy), stepFunTy.steps ins B ≤ sigNodes ins B + 1
  | [] => by have := B.withSteps_steps_le; unfold_steps; simp only [sigNodes]; omega
  | A :: ins => by
      have := stepFunTy_steps_le B ins; have := A.withSteps_steps_le
      unfold_steps; simp only [sigNodes]; omega

theorem stepFunTy_nodes_le (B : IRTy) : ∀ (ins : List IRTy), (stepFunTy ins B).nodes ≤ 8 * sigNodes ins B + 8
  | [] => by have := B.withSteps_nodes_le; simp only [stepFunTy, sigNodes, IRTy.nodes]; omega
  | A :: ins => by
      have := stepFunTy_nodes_le B ins; have := A.withSteps_nodes_le
      simp only [stepFunTy, sigNodes, IRTy.nodes]; omega

theorem map_toIR_steps_le (out : IRTy) : ∀ (ins : List DataTy),
    List.map.steps DataTy.toIR (fun D => DataTy.toIR.steps D) ins ≤ sigNodes (ins.map DataTy.toIR) out + 1
  | [] => by unfold_steps; omega
  | D :: ins => by
      have := map_toIR_steps_le out ins; have := D.toIR_steps_le
      unfold_steps; simp only [List.map, sigNodes]; omega

theorem arrows_foldr_steps_le (out : IRTy) : ∀ (ins : List DataTy),
    List.foldr.steps (fun (D : DataTy) acc => D.toIR.arr acc) (fun D _ => DataTy.toIR.steps D) out ins ≤
      sigNodes (ins.map DataTy.toIR) out + 1
  | [] => by unfold_steps; omega
  | D :: ins => by
      have := arrows_foldr_steps_le out ins; have := D.toIR_steps_le
      unfold_steps; simp only [List.map, sigNodes]; omega

theorem DataTy.arrows_steps_le (ins : List DataTy) (out : IRTy) :
    arrows.steps ins out ≤ sigNodes (ins.map DataTy.toIR) out + 2 := by
  have := arrows_foldr_steps_le out ins; unfold_steps; omega

/-! ## The arguments -/

def ArgVars.length {Δ : List IRTy} {A B : IRTy} : ArgVars Δ A B → Nat
  | .nil => 0
  | .snoc as _ => as.length + 1

theorem ArgVars.weaken_steps_le {Δ : List IRTy} {X A B : IRTy} (as : ArgVars Δ A B) :
    weaken.steps (X := X) as ≤ as.length + 1 := by
  induction as with
  | nil => unfold_steps; omega
  | snoc as m ih => unfold_steps; simp only [length]; omega

theorem ArgVars.weaken_length {Δ : List IRTy} {X A B : IRTy} (as : ArgVars Δ A B) :
    (as.weaken (X := X)).length = as.length := by
  induction as with
  | nil => rfl
  | snoc as m ih => simp only [weaken, length, ih]

theorem ArgVars.run_steps_le {Δ : List IRTy} {A B : IRTy} (e : StepExpr .run Δ A) (as : ArgVars Δ A B) :
    run.steps e as ≤ as.length + 1 := by
  induction as with
  | nil => unfold_steps; omega
  | snoc as m ih => unfold_steps; simp only [length]; omega

theorem ArgVars.nodes_le {Δ : List IRTy} {A B : IRTy} (as : ArgVars Δ A B) : B.nodes + 2 * as.length ≤ A.nodes := by
  induction as with
  | nil => exact Nat.le_refl _
  | snoc as m ih =>
      rename_i X C
      have : 1 ≤ X.nodes := by cases X <;> simp only [IRTy.nodes] <;> omega
      simp only [IRTy.nodes, length] at *; omega

theorem ArgVars.run_size {Δ : List IRTy} {A B : IRTy} (e : StepExpr .run Δ A) (as : ArgVars Δ A B) :
    (as.run e).nodes ≤ e.nodes + 5 * as.length ∧ (as.run e).reach ≤ e.reach + 1 ∧ (as.run e).widest ≤ e.widest := by
  induction as with
  | nil => exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _⟩
  | snoc as m ih =>
      have ⟨h1, h2, h3⟩ := ih; have h4 := as.nodes_le; have h5 := e.nodes_le_widest
      simp only [run, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes, length] at *
      exact ⟨by omega, by omega, by omega⟩

/-! ## The function that counts -/

/-- `f` has at most `n` nodes, looks variables up within `g` places, and has types of at most `T` nodes. -/
def StepFun.Fits (n g T : Nat) : {Γ ins : List IRTy} → {B : IRTy} → StepFun Γ ins B → Prop
  | _, _, _, .body e => e.nodes ≤ n ∧ e.reach ≤ g ∧ e.widest ≤ T
  | _, A :: ins, B, .arg f => sigNodes (A :: ins) B ≤ T ∧ f.Fits n g T

/-- Making the function that counts takes a number of steps that grows with the square of the program, and its
    size is in proportion to the program. `R` bounds the number of inputs. -/
theorem IRExpr.countFun_le {N T R : Nat} (out : IRTy) (ins : List DataTy) {Γ Δ : List IRTy} {A : IRTy} (n : Nat)
    (e : IRExpr Γ A) (r : Ren Δ Γ) (as : ArgVars Δ A (DataTy.arrows ins out)) :
    r.nodes + ins.length ≤ R → as.length + ins.length ≤ R → e.widest ≤ T → e.nodes ≤ N →
      sigNodes (ins.map DataTy.toIR) out ≤ T →
      countFun.steps ins n e r as ≤ ins.length * (30 * T + R + 30) + N * (R + 8 * N + 100) + R + 6 ∧
      (countFun ins n e r as).Fits (40 * N + 5 * R + 3) (24 * N + 1) (2 * T + 2) := by
  induction ins generalizing Γ Δ A n with
  | nil =>
      revert as
      show ∀ as : ArgVars Δ A out, _
      intro as hr ha hw hn hs
      have ha : as.length + 0 ≤ R := ha
      simp only [List.length] at *
      have h1 := e.flat_steps_le (M := R + 8 * N + 100) r (by omega)
      have h2 := Nat.mul_le_mul_right (R + 8 * N + 100) hn
      have h3 := (e.flat r).run_steps_le 0
      have ⟨h4, h5, h6⟩ := (e.flat_small r hw).run 0
      have h7 := as.run_steps_le ((e.flat r).run 0)
      have ⟨h8, h9, h10⟩ := as.run_size ((e.flat r).run 0)
      have ⟨h11, h12, h13⟩ := (as.run ((e.flat r).run 0)).tick'_size n
      have h14 := (as.run ((e.flat r).run 0)).tick'_steps_le n
      refine ⟨?_, ?_⟩
      · unfold_steps; omega
      · simp only [countFun, StepFun.Fits]; exact ⟨by omega, by omega, by omega⟩
  | cons D ins ih =>
      revert as
      show ∀ as : ArgVars Δ A (.arr D.toIR (DataTy.arrows ins out)), _
      intro as hr ha hw hn hs
      have ha : as.length + (ins.length + 1) ≤ R := ha
      have h1 := map_toIR_steps_le out ins; have h2 := D.toIR_steps_le
      have h3 := arrows_foldr_steps_le out ins; have h4 := DataTy.arrows_steps_le ins out
      have h5 := DataTy.arrows_steps_le (D :: ins) out
      have h6 := as.weaken_steps_le (X := D.toIR); have h7 := as.weaken_length (X := D.toIR)
      have hs' := hs
      simp only [List.length, List.map, sigNodes] at *
      have ⟨h8, h9⟩ := ih n e r.skip (.snoc as.weaken .here) (by simp only [Ren.nodes]; omega)
        (by simp only [ArgVars.length]; omega) hw hn (by omega)
      have fits : ∀ (f : StepFun (D.toIR :: Δ) (ins.map DataTy.toIR) out),
          f.Fits (40 * N + 5 * R + 3) (24 * N + 1) (2 * T + 2) →
            (StepFun.arg f).Fits (40 * N + 5 * R + 3) (24 * N + 1) (2 * T + 2) :=
        fun f h => ⟨by simp only [sigNodes]; omega, h⟩
      have cost := Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add h2 h2) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 h2) h4)
          (Nat.add_le_add (Nat.add_le_add h2 h5) h6)) h2)) h8))
      replace cost := Nat.le_trans cost (Nat.le_trans (m := (ins.length + 1) * (30 * T + R + 30) +
        N * (R + 8 * N + 100) + R + 6) (by rw [Nat.succ_mul ins.length]; omega) (Nat.le_refl _))
      cases e with
      | lam b =>
          cases as with
          | nil =>
              simp only [nodes, widest] at hn hw
              have ⟨h8, h9⟩ := ih (n + 2) b r.lift .nil (by simp only [Ren.nodes]; omega)
                (by simp only [ArgVars.length]; omega) (by omega) (by omega) (by omega)
              refine ⟨?_, fits _ h9⟩
              unfold_steps; rw [Nat.succ_mul ins.length]; dsimp only [DataTy.arrows] at *; omega
          | snoc as m =>
              refine ⟨?_, fits _ h9⟩
              unfold_steps; exact cost
      | _ =>
          refine ⟨?_, fits _ h9⟩
          unfold_steps; exact cost

theorem IRExpr.countFun_steps_le {N T R : Nat} (out : IRTy) (ins : List DataTy) {Γ Δ : List IRTy} {A : IRTy} (n : Nat)
    (e : IRExpr Γ A) (r : Ren Δ Γ) (as : ArgVars Δ A (DataTy.arrows ins out)) (hr : r.nodes + ins.length ≤ R)
    (ha : as.length + ins.length ≤ R) (hw : e.widest ≤ T) (hn : e.nodes ≤ N) (hs : sigNodes (ins.map DataTy.toIR) out ≤ T) :
    countFun.steps ins n e r as ≤ ins.length * (30 * T + R + 30) + N * (R + 8 * N + 100) + R + 6 :=
  (e.countFun_le out ins n r as hr ha hw hn hs).1

theorem StepFun.term_le {n g T₀ T G Q : Nat} (hT : 8 * T₀ + 8 ≤ T)
    (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q) {Γ ins : List IRTy} {B : IRTy} (f : StepFun Γ ins B) :
    ∀ {Δ : List IRTy} (r : StepRen Δ Γ) (s : {A : IRTy} → IRMem Γ A → (B : IRTy) → A.withSteps = B → Nat) (w : Nat),
      f.Fits n g T₀ → StepRen.Within r s w T → w + ins.length + g ≤ G →
        term.steps f r (fun m B h => s m B h) ≤ n * Q + ins.length * T + 1 ∧
        (f.term r).1.total ≤ n * Q + ins.length * T := by
  induction f with
  | body e =>
      intro Δ r s w ⟨h1, h2, h3⟩ h hG
      simp only [List.length] at hG
      have := StepExpr.TermCost.all (by omega) hQ e r s w 0 h (by omega) (by omega)
      have := Nat.mul_le_mul_right Q h1
      refine ⟨?_, ?_⟩
      · show StepExpr.term.steps e r (fun m B h => s m B h) 0 + 1 ≤ _; omega
      · show (e.term r 0).1.total ≤ _ + 0 * T; omega
  | @arg _ ins A B f ih =>
      intro Δ r s w ⟨h1, h2⟩ h hG
      simp only [List.length, sigNodes] at hG h1
      have h3 := A.withSteps_steps_le; have h4 := stepFunTy_steps_le B ins
      have ⟨h5, h6⟩ := ih _ _ _ h2 (h.lift (X := A) (by omega)) (by omega)
      refine ⟨?_, ?_⟩
      · unfold_steps; simp only [List.length]; rw [Nat.succ_mul]; omega
      · have h7 := A.withSteps_nodes_le
        show (f.term (StepRen.lift r)).1.total + A.withSteps.nodes + 1 ≤ _; simp only [List.length]; rw [Nat.succ_mul]; omega

theorem StepFun.term_steps_le {n g T₀ T G Q : Nat} (hT : 8 * T₀ + 8 ≤ T)
    (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q) {Γ ins : List IRTy} {B : IRTy} (f : StepFun Γ ins B)
    {Δ : List IRTy} (r : StepRen Δ Γ) (s : {A : IRTy} → IRMem Γ A → (B : IRTy) → A.withSteps = B → Nat) (w : Nat)
    (hf : f.Fits n g T₀) (h : StepRen.Within r s w T) (hG : w + ins.length + g ≤ G) :
    term.steps f r (fun m B h => s m B h) ≤ n * Q + ins.length * T + 1 :=
  (f.term_le hT hQ r s w hf h hG).1

/-- **Making the definitions of the module that counts `p`.** `M` is in proportion to the number of nodes of the
    program and the size of its largest type. The number of steps grows at most with the cube of `M`: one factor
    is the size of the program, and two are the number of variables in scope, once because a loop takes them as
    arguments, and once because de Bruijn indices are unary. The size of the definitions has the same bound. -/
theorem ExtractedProg.stepTerm_steps_le (p : ExtractedProg) {M : Nat} (hM : 25 * (p.ir.nodes + p.ir.widest + 2) ≤ M) :
    stepTerm.steps p ≤ 110 * (M * (M * M)) ∧
      (FjExpr.named (Γ := []) p.stepTerm.2 p.stepTerm.1).total ≤ 110 * (M * (M * M)) := by
  have e1 := sigNodes_arrows p.sig.output.toIR p.sig.inputs
  have e2 := IRExpr.nodes_le_widest (A := DataTy.arrows p.sig.inputs p.sig.output.toIR) p.ir
  have hM : 25 * (IRExpr.nodes (A := DataTy.arrows p.sig.inputs p.sig.output.toIR) p.ir +
    IRExpr.widest (A := DataTy.arrows p.sig.inputs p.sig.output.toIR) p.ir + 2) ≤ M := hM
  have e3 := length_le_sigNodes p.sig.output.toIR (p.sig.inputs.map DataTy.toIR)
  have e4 : (p.sig.inputs.map DataTy.toIR).length = p.sig.inputs.length := List.length_map ..
  have e5 := p.sig.output.toIR_steps_le
  have e6 := arrows_foldr_steps_le p.sig.output.toIR p.sig.inputs
  have e7 := map_toIR_steps_le p.sig.output.toIR p.sig.inputs
  have e8 : p.sig.output.toIR.nodes ≤ sigNodes (p.sig.inputs.map DataTy.toIR) p.sig.output.toIR := by
    generalize p.sig.inputs.map DataTy.toIR = ins
    induction ins with
    | nil => exact Nat.le_refl _
    | cons A ins ih => exact Nat.le_trans ih (by simp only [sigNodes]; omega)
  generalize hN : IRExpr.nodes (A := DataTy.arrows p.sig.inputs p.sig.output.toIR) p.ir = N at *
  generalize hW : IRExpr.widest (A := DataTy.arrows p.sig.inputs p.sig.output.toIR) p.ir = W at *
  have ⟨h1, h2⟩ := IRExpr.countFun_le (A := DataTy.arrows p.sig.inputs p.sig.output.toIR) (N := N) (T := W) (R := W + 1) p.sig.output.toIR p.sig.inputs 0 p.ir .id .nil
    (by simp only [Ren.nodes]; omega) (by simp only [ArgVars.length]; omega) (by omega) (by omega) (by omega)
  have p1 : 50 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  have p2 : M * M ≤ M * (M * M) := Nat.le_mul_of_pos_left _ (by omega)
  have p3 : (40 * N + 5 * (W + 1) + 3) * (50 * (M * M)) ≤ (2 * M) * (50 * (M * M)) := Nat.mul_le_mul_right _ (by omega)
  have p4 : p.sig.inputs.length * (30 * W + (W + 1) + 30) ≤ M * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
  have p5 : N * (W + 1 + 8 * N + 100) ≤ M * (3 * M) := Nat.mul_le_mul (by omega) (by omega)
  have p6 : p.sig.inputs.length * M ≤ M * M := Nat.mul_le_mul_right _ (by omega)
  have ⟨h3, h4⟩ := p.stepFun.term_le (T := M) (G := M) (Q := 50 * (M * M)) (by omega) (by omega)
    (Δ := []) (fun m _ _ => nomatch m) (fun _ _ _ => 0) 0 h2 ⟨Nat.le_refl _, fun _ h => (nomatch h), fun m => (nomatch m)⟩ (by omega)
  rw [e4] at h3 h4
  rw [Nat.mul_left_comm M 2] at p4; rw [Nat.mul_left_comm M 3] at p5
  rw [Nat.mul_assoc 2, Nat.mul_left_comm M 50] at p3
  have h5 : stepFun.steps p ≤ 5 * (M * M) + 7 * M + 40 := by
    show DataTy.toIR.steps p.sig.output + _ + _ + (_ + _) + _ + 1 ≤ _
    refine Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e5 e6) e5)
      (Nat.add_le_add e5 e6)) h1)) ?_
    omega
  have h6 := stepFunTy_nodes_le p.sig.output.toIR (p.sig.inputs.map DataTy.toIR)
  refine ⟨?_, Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add h4 h6)) (by omega)⟩
  exact Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e7 e5) h5) h3)) (by omega)

end Feijoa.Extract
