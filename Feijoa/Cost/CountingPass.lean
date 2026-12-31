import Feijoa.Cost.Lists
import Feijoa.Extract.Counting.Print

/-!
# What the counting pass costs (ADR-33)

`IRExpr.flat` puts a program in the form in which every call, branch and loop has a name: a monadic normal form.
The best known way visits each part once, and `flat` does. `IRExpr.flat_steps_le` bounds its steps by the number
of nodes of the program times a number `M` that is in proportion to the nodes plus the length of the renaming.
The second factor is there because a variable is looked up by walking over the variables bound since: de Bruijn
indices are unary. A program of constant depth is translated in linear time.
-/

namespace Feijoa.Extract

count_steps Ren.get Ren.comp' StepExpr.tick' StepExpr.renRun StepExpr.renValue StepExpr.bndVar StepExpr.bndRet
  StepExpr.bnd' StepExpr.appLam StepExpr.app' Runs.seq' Runs.andThen Flat.pure Flat.map Flat.seq Flat.call Flat.run
  StepExpr.stopStep IRTy.step IRExpr.flat

def Ren.nodes : {Δ Γ : List IRTy} → Ren Δ Γ → Nat
  | _, _, .id | _, _, .inst _ => 1
  | _, _, .skip r | _, _, .lift r => r.nodes + 1
  | _, _, .comp r q => r.nodes + q.nodes + 1

theorem Ren.get_steps_le {A : IRTy} : ∀ {Δ Γ : List IRTy} (r : Ren Δ Γ) (m : IRMem Γ A), get.steps r m ≤ r.nodes
  | _, _, .id, _ => Nat.le_refl _
  | _, _, .skip r, m => Nat.succ_le_succ (r.get_steps_le m)
  | _, _, .lift _, .here => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, .lift r, .there m => Nat.succ_le_succ (r.get_steps_le m)
  | _, _, .inst _, .here | _, _, .inst _, .there _ => Nat.le_refl _
  | _, _, .comp r q, m => by
      have := q.get_steps_le m; have := r.get_steps_le (q.get m)
      unfold_steps; simp only [nodes]; omega

theorem Ren.comp'_nodes_le {Δ Θ Γ : List IRTy} (r : Ren Δ Θ) (q : Ren Θ Γ) :
    (r.comp' q).nodes ≤ r.nodes + q.nodes + 1 := by
  unfold comp'; split <;> simp only [nodes] <;> omega

theorem Ren.comp'_steps_le {Δ Θ Γ : List IRTy} (r : Ren Δ Θ) (q : Ren Θ Γ) : comp'.steps r q ≤ 1 := by
  cases r <;> first | exact Nat.le_refl _ | (cases q <;> exact Nat.le_refl _)

def IRExpr.nodes {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.nodes + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.nodes + b.nodes + 1
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .sumCase a b c | .listCase a b c
  | .listFold a b c | .listFoldFun a b c | .natFoldStop a b c | .listFoldStop a b c =>
      a.nodes + b.nodes + c.nodes + 1

def Runs.nodes : {Γ Δ : List IRTy} → Runs Γ Δ → Nat
  | _, _, .none | _, _, .one _ => 1
  | _, _, .seq p q => p.nodes + q.nodes + 1

theorem Runs.seq'_nodes_le {Γ Δ Θ : List IRTy} (p : Runs Γ Δ) (q : Runs Δ Θ) :
    (p.seq' q).nodes ≤ p.nodes + q.nodes + 1 := by
  unfold seq'; split <;> simp only [nodes] <;> omega

theorem Runs.seq'_steps_le {Γ Δ Θ : List IRTy} (p : Runs Γ Δ) (q : Runs Δ Θ) : seq'.steps p q ≤ 1 := by
  cases p <;> first | exact Nat.le_refl _ | (cases q <;> exact Nat.le_refl _)

theorem StepExpr.tick'_steps_le {Γ : List IRTy} {A : IRTy} (n : Nat) (e : StepExpr .run Γ A) : tick'.steps n e ≤ 1 := by
  cases e <;> exact Nat.le_refl _

theorem StepExpr.renRun_steps_le {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) (e : StepExpr .run Γ A) :
    renRun.steps r e ≤ 1 := by
  cases e <;> exact Nat.le_refl _

theorem StepExpr.renValue_steps_le {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) (e : StepExpr .value Γ A) :
    renValue.steps r e ≤ r.nodes + 1 := by
  cases e <;> first | exact Nat.le_add_left _ _ | exact Nat.succ_le_succ (r.get_steps_le _)

theorem StepExpr.bnd'_steps_le {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run Γ A) (k : StepExpr .run (A :: Γ) B) :
    bnd'.steps e k ≤ 3 := by
  cases k with
  | ret n v => cases n <;> cases v <;> first | exact Nat.le_of_ble_eq_true rfl | (rename IRMem _ _ => m; cases m <;> exact Nat.le_of_ble_eq_true rfl)
  | _ => exact Nat.le_of_ble_eq_true rfl

theorem StepExpr.appLam_steps_le {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run (A :: Γ) B)
    (u : StepExpr .value Γ A) : appLam.steps e u ≤ 2 := by
  cases u <;> first | exact Nat.le_of_ble_eq_true rfl | exact Nat.succ_le_succ (renRun_steps_le _ e)

theorem StepExpr.app'_steps_le {Γ : List IRTy} {A B : IRTy} (f : StepExpr .value Γ (.arr A B))
    (u : StepExpr .value Γ A) : app'.steps f u ≤ 4 := by
  unfold app'.steps
  split <;> use_bounds [appLam_steps_le, renRun_steps_le] <;> omega

/-- Putting the runs in front of an expression takes at most four steps for each. -/
theorem Runs.andThen_steps_le {A : IRTy} : ∀ {Γ Δ : List IRTy} (p : Runs Γ Δ) (k : StepExpr .run Δ A),
    andThen.steps p k ≤ 4 * p.nodes
  | _, _, .none, _ => Nat.le_of_ble_eq_true rfl
  | _, _, .one e, k => Nat.succ_le_succ (StepExpr.bnd'_steps_le e k)
  | _, _, .seq p q, k => by
      have := q.andThen_steps_le k; have := p.andThen_steps_le (q.andThen k)
      unfold_steps; simp only [nodes]; omega

theorem Flat.seq_steps_le {Γ : List IRTy} {A B : IRTy} (p : Flat Γ A) (q : Flat p.after B) : seq.steps p q ≤ 3 := by
  unfold_steps; use_bounds [Ren.comp'_steps_le, Runs.seq'_steps_le]; omega

theorem Flat.call_steps_le {Γ : List IRTy} {A B : IRTy} (p : Flat Γ A) (e : StepExpr .run p.after B) :
    call.steps p e ≤ 2 := by
  unfold_steps; use_bounds [Runs.seq'_steps_le]; omega

theorem Flat.run_steps_le {Γ : List IRTy} {A : IRTy} (p : Flat Γ A) (n : Nat) :
    run.steps p n ≤ 4 * p.runs.nodes + 2 := by
  unfold_steps; use_bounds [StepExpr.tick'_steps_le, Runs.andThen_steps_le]; omega

/-- What `flat` returns is no larger than the program. -/
theorem IRExpr.flat_nodes_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} (r : Ren Δ Γ),
    (e.flat r).past.nodes + 1 ≤ 2 * e.nodes ∧ (e.flat r).runs.nodes + 1 ≤ 2 * e.nodes := by
  have two : ∀ {Δ : List IRTy} {A B : IRTy} (p : Flat Δ A) (q : Flat p.after B) {a b : Nat},
      p.past.nodes + 1 ≤ 2 * a ∧ p.runs.nodes + 1 ≤ 2 * a → q.past.nodes + 1 ≤ 2 * b ∧ q.runs.nodes + 1 ≤ 2 * b →
      (p.seq q).past.nodes + 1 ≤ 2 * (a + b) ∧ (p.seq q).runs.nodes + 1 ≤ 2 * (a + b) := by
    intro Δ A B p q a b hp hq
    have := q.past.comp'_nodes_le p.past; have := p.runs.seq'_nodes_le q.runs
    exact ⟨by show (q.past.comp' p.past).nodes + 1 ≤ _; omega, by show (p.runs.seq' q.runs).nodes + 1 ≤ _; omega⟩
  have call : ∀ {Δ : List IRTy} {A B : IRTy} (p : Flat Δ A) (e : StepExpr .run p.after B) {a b : Nat},
      p.past.nodes + 1 ≤ 2 * a ∧ p.runs.nodes + 1 ≤ 2 * a →
      (p.call e).past.nodes + 1 ≤ 2 * (a + b + 1) ∧ (p.call e).runs.nodes + 1 ≤ 2 * (a + b + 1) := by
    intro Δ A B p e a b hp
    have := p.runs.seq'_nodes_le (.one e)
    exact ⟨by show p.past.nodes + 1 + 1 ≤ _; omega,
      by show (p.runs.seq' (.one e)).nodes + 1 ≤ _; simp only [Runs.nodes] at this; omega⟩
  have map : ∀ {Δ : List IRTy} {A B : IRTy} (p : Flat Δ A) (f : StepExpr .value p.after A → StepExpr .value p.after B)
      {a b : Nat}, p.past.nodes + 1 ≤ 2 * a ∧ p.runs.nodes + 1 ≤ 2 * a →
      (p.map f).past.nodes + 1 ≤ 2 * (a + b + 1) ∧ (p.map f).runs.nodes + 1 ≤ 2 * (a + b + 1) :=
    fun p f _ _ h => ⟨by show p.past.nodes + 1 ≤ _; omega, by show p.runs.nodes + 1 ≤ _; omega⟩
  induction e with
  | var | unitLit | bLit | nLit | nil => intro Δ r; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | lam e ih => intro Δ r; exact ⟨by show 1 + 1 ≤ 2 * (e.nodes + 1); omega, by show 1 + 1 ≤ 2 * (e.nodes + 1); omega⟩
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih => intro Δ r; exact map (b := 0) _ _ (ih r)
  | pair a b iha ihb | cons a b iha ihb => intro Δ r; exact map (b := 0) _ _ (two _ _ (iha r) (ihb _))
  | natOp o a b iha ihb =>
      intro Δ r
      cases o <;> first | exact map (b := 0) _ _ (two _ _ (iha r) (ihb _)) | exact call (b := 0) _ _ (two _ _ (iha r) (ihb _))
  | app a b iha ihb => intro Δ r; exact call (b := 0) _ _ (two _ _ (iha r) (ihb _))
  | letIn a b iha ihb => intro Δ r; exact call _ _ (iha r)
  | ite a b c iha ihb ihc => intro Δ r; rw [nodes, Nat.add_assoc a.nodes]; exact call _ _ (iha r)
  | natCase a b c iha ihb ihc | sumCase a b c iha ihb ihc | listCase a b c iha ihb ihc
  | natFoldStop a b c iha ihb ihc | listFoldStop a b c iha ihb ihc =>
      intro Δ r; rw [nodes, Nat.add_comm (a.nodes + b.nodes)]; exact call _ _ (ihc r)
  | natFold a b c iha ihb ihc | listFold a b c iha ihb ihc =>
      intro Δ r; rw [nodes, Nat.add_right_comm a.nodes]; exact call _ _ (two _ _ (iha r) (ihc _))
  | natFoldFun a b c iha ihb ihc | listFoldFun a b c iha ihb ihc =>
      intro Δ r; rw [nodes, Nat.add_right_comm a.nodes]; exact map _ _ (two _ _ (iha r) (ihc _))

theorem IRTy.step_steps_le (A : IRTy) : step.steps A ≤ 1 := Nat.le_refl _

theorem StepExpr.stopStep_steps_le {Γ : List IRTy} {A : IRTy} (ih : IRMem Γ (.pair .nat A)) : stopStep.steps ih ≤ 1 :=
  Nat.le_refl _

theorem IRExpr.flat_past_le {Δ Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (r : Ren Δ Γ) :
    ((e.flat r).past.comp' r).nodes ≤ 2 * e.nodes + r.nodes := by
  have := (e.flat r).past.comp'_nodes_le r; have := (e.flat_nodes_le r).1; omega

/-- One expression after another. -/
theorem IRExpr.flat_two {Γ : List IRTy} {A B : IRTy} (a : IRExpr Γ A) (b : IRExpr Γ B) {M : Nat}
    (iha : ∀ {Δ : List IRTy} (r : Ren Δ Γ),
      r.nodes + 8 * a.nodes + 100 ≤ M → flat.steps a r + 4 * (a.flat r).runs.nodes ≤ a.nodes * M)
    (ihb : ∀ {Δ : List IRTy} (r : Ren Δ Γ),
      r.nodes + 8 * b.nodes + 100 ≤ M → flat.steps b r + 4 * (b.flat r).runs.nodes ≤ b.nodes * M)
    {Δ : List IRTy} (r : Ren Δ Γ) (h : r.nodes + 8 * (a.nodes + b.nodes) + 100 ≤ M) :
    let p := a.flat r
    let q := b.flat (p.past.comp' r)
    flat.steps a r + Ren.comp'.steps p.past r + flat.steps b (p.past.comp' r) + 20 * Flat.seq.steps p q
      + StepExpr.renValue.steps q.past p.value + 4 * (p.seq q).runs.nodes ≤ (a.nodes + b.nodes) * M + 2 * b.nodes + 70 := by
  intro p q
  have : flat.steps a r + 4 * p.runs.nodes ≤ _ := iha r (by omega); have := a.flat_past_le r; have h' : (p.past.comp' r).nodes ≤ _ := a.flat_past_le r; have := ihb (p.past.comp' r) (by omega)
  have : flat.steps b (p.past.comp' r) + 4 * q.runs.nodes ≤ _ := this
  have : q.past.nodes + 1 ≤ _ := (b.flat_nodes_le (p.past.comp' r)).1
  have : (p.seq q).runs.nodes ≤ _ := Runs.seq'_nodes_le p.runs q.runs
  have := StepExpr.renValue_steps_le q.past p.value
  have := Ren.comp'_steps_le p.past r
  have := Flat.seq_steps_le p q
  rw [Nat.add_mul]
  omega

theorem IRExpr.flat_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) {M : Nat} : ∀ {Δ : List IRTy} (r : Ren Δ Γ),
    r.nodes + 8 * e.nodes + 100 ≤ M → flat.steps e r + 4 * (e.flat r).runs.nodes ≤ e.nodes * M := by
  induction e with
  | var m => intro Δ r h; have := r.get_steps_le m; show Ren.get.steps r m + 1 + 1 + 4 * 1 ≤ 1 * M; omega
  | unitLit | bLit | nLit | nil => intro Δ r h; show 1 + 1 + 4 * 1 ≤ 1 * M; omega
  | lam e ih =>
      intro Δ r h
      simp only [nodes] at h
      have := ih r.lift (by simp only [Ren.nodes]; omega)
      have := (e.flat r.lift).run_steps_le 0
      show flat.steps e r.lift + Flat.run.steps (e.flat r.lift) 0 + 1 + 1 + 4 * 1 ≤ _
      simp only [nodes, Nat.add_mul]
      omega
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      intro Δ r h
      simp only [nodes] at h
      have := ih r (by omega)
      show _ + 4 * (e.flat r).runs.nodes ≤ _
      unfold_steps
      unfold Flat.map.steps
      simp only [nodes, Nat.add_mul]
      omega
  | pair a b iha ihb | cons a b iha ihb =>
      intro Δ r h
      simp only [nodes] at h
      have h2 := flat_two a b iha ihb r (by omega)
      dsimp only at h2
      show _ + 4 * ((a.flat r).seq (b.flat ((a.flat r).past.comp' r))).runs.nodes ≤ _
      unfold_steps
      unfold Flat.map.steps
      dsimp only
      simp only [nodes, Nat.add_mul] at h2 ⊢
      omega
  | natOp o a b iha ihb =>
      intro Δ r h
      simp only [nodes] at h
      have h2 := flat_two a b iha ihb r (by omega)
      dsimp only at h2
      cases o with
      | pow =>
          unfold_steps
          dsimp only [flat]
          use_bounds [Flat.call_steps_le]
          have := Runs.seq'_nodes_le (Runs.seq' (a.flat r).runs (b.flat ((a.flat r).past.comp' r)).runs) (.one
            (.powRun ((a.flat r).value.renValue (b.flat ((a.flat r).past.comp' r)).past)
              (b.flat ((a.flat r).past.comp' r)).value))
          simp only [nodes, Nat.add_mul, Runs.nodes] at h2 this ⊢
          omega
      | _ =>
          show _ + 4 * ((a.flat r).seq (b.flat ((a.flat r).past.comp' r))).runs.nodes ≤ _
          unfold_steps
          unfold Flat.map.steps
          dsimp only
          simp only [nodes, Nat.add_mul] at h2 ⊢
          omega
  | app a b iha ihb =>
      intro Δ r h
      simp only [nodes] at h
      have h2 := flat_two a b iha ihb r (by omega)
      dsimp only at h2
      unfold_steps
      dsimp only [flat]
      use_bounds [StepExpr.app'_steps_le, Flat.call_steps_le]
      have := Runs.seq'_nodes_le (Runs.seq' (a.flat r).runs (b.flat ((a.flat r).past.comp' r)).runs) (.one
        (((a.flat r).value.renValue (b.flat ((a.flat r).past.comp' r)).past).app' (b.flat ((a.flat r).past.comp' r)).value))
      simp only [nodes, Nat.add_mul, Runs.nodes] at h2 this ⊢
      omega
  | letIn a b iha ihb =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := a.flat_past_le r
      have hc := iha r (by omega)
      have hb := ihb ((a.flat r).past.comp' r).lift (by simp only [Ren.nodes]; omega)
      unfold_steps
      dsimp only [flat]
      use_bounds [StepExpr.app'_steps_le, Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le, StepExpr.stopStep_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le (a.flat r).runs (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | ite c a b ihc iha ihb =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := c.flat_past_le r
      have hc := ihc r (by omega)
      have ha := iha ((c.flat r).past.comp' r) (by omega)
      have hb := ihb ((c.flat r).past.comp' r) (by omega)
      unfold_steps
      dsimp only [flat]
      use_bounds [IRTy.step_steps_le, Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le, StepExpr.stopStep_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le (c.flat r).runs (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | natCase a b c iha ihb ihc | natFoldStop a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := c.flat_past_le r
      have hc := ihc r (by omega)
      have ha := iha ((c.flat r).past.comp' r) (by omega)
      have hb := ihb (((c.flat r).past.comp' r)).lift (by simp only [Ren.nodes]; omega)
      unfold_steps
      dsimp only [flat]
      use_bounds [IRTy.step_steps_le, Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le, StepExpr.stopStep_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le (c.flat r).runs (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | sumCase a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := c.flat_past_le r
      have hc := ihc r (by omega)
      have ha := iha (((c.flat r).past.comp' r)).lift (by simp only [Ren.nodes]; omega)
      have hb := ihb (((c.flat r).past.comp' r)).lift (by simp only [Ren.nodes]; omega)
      unfold_steps
      dsimp only [flat]
      use_bounds [IRTy.step_steps_le, Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le, StepExpr.stopStep_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le (c.flat r).runs (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | listCase a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := c.flat_past_le r
      have hc := ihc r (by omega)
      have ha := iha ((c.flat r).past.comp' r) (by omega)
      have hb := ihb (((c.flat r).past.comp' r)).lift.lift (by simp only [Ren.nodes]; omega)
      unfold_steps
      dsimp only [flat]
      use_bounds [IRTy.step_steps_le, Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le, StepExpr.stopStep_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le (c.flat r).runs (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | @listFoldStop _ _ B a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := c.flat_past_le r
      have hc := ihc r (by omega)
      have ha := iha ((c.flat r).past.comp' r) (by omega)
      have hb := ihb (((c.flat r).past.comp' r).lift.lift.skip (A := .pair .nat B)) (by simp only [Ren.nodes]; omega)
      unfold_steps
      dsimp only [flat]
      use_bounds [IRTy.step_steps_le, Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le, StepExpr.stopStep_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le (c.flat r).runs (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | @natFold _ B a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := a.flat_past_le r
      have h1' := c.flat_past_le ((a.flat r).past.comp' r)
      have h2 := flat_two a c iha ihc r (by omega)
      have hb := ihb ((((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.skip (A := .pair .nat B)).lift) (by simp only [Ren.nodes]; omega)
      dsimp only at h2
      unfold_steps
      dsimp only [flat]
      use_bounds [Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le
        (Runs.seq' (a.flat r).runs (c.flat ((a.flat r).past.comp' r)).runs) (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | @listFold _ _ B a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := a.flat_past_le r
      have h1' := c.flat_past_le ((a.flat r).past.comp' r)
      have h2 := flat_two a c iha ihc r (by omega)
      have hb := ihb ((((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.lift.skip (A := .pair .nat B)).lift) (by simp only [Ren.nodes]; omega)
      dsimp only at h2
      unfold_steps
      dsimp only [flat]
      use_bounds [Flat.call_steps_le, Ren.comp'_steps_le, Flat.run_steps_le]
      simp only [nodes, Nat.add_mul] at *
      have hn := fun {B : IRTy} e => Runs.seq'_nodes_le
        (Runs.seq' (a.flat r).runs (c.flat ((a.flat r).past.comp' r)).runs) (.one (A := B) e)
      simp only [Runs.nodes] at hn
      generalize hx : Runs.nodes (Runs.seq' _ (.one _)) = x
      have := hx ▸ hn _
      omega
  | natFoldFun a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := a.flat_past_le r
      have h1' := c.flat_past_le ((a.flat r).past.comp' r)
      have h2 := flat_two a c iha ihc r (by omega)
      have hb := ihb (((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.lift.lift) (by simp only [Ren.nodes]; omega)
      dsimp only at h2
      unfold_steps
      unfold Flat.map.steps
      dsimp only [flat]
      use_bounds [Ren.comp'_steps_le, Flat.run_steps_le]
      simp only [nodes, Nat.add_mul] at *
      omega
  | listFoldFun a b c iha ihb ihc =>
      intro Δ r h
      simp only [nodes] at h
      have h1 := a.flat_past_le r
      have h1' := c.flat_past_le ((a.flat r).past.comp' r)
      have h2 := flat_two a c iha ihc r (by omega)
      have hb := ihb (((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.lift.lift.lift) (by simp only [Ren.nodes]; omega)
      dsimp only at h2
      unfold_steps
      unfold Flat.map.steps
      dsimp only [flat]
      use_bounds [Ren.comp'_steps_le, Flat.run_steps_le]
      simp only [nodes, Nat.add_mul] at *
      omega

end Feijoa.Extract
