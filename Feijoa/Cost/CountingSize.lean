import Feijoa.Cost.CountingPass

/-!
# How large the result of the counting pass is (ADR-33)

A pass that builds a term can double it at every level while each call is cheap. `IRExpr.flat_small` says that
the counting program has at most a constant times as many nodes as the program that it counts for, that it uses
types that are no larger, and how many variables are in scope in it. An earlier version of the pass wrote
the base of a power twice, so nested powers doubled the text, and there this proof failed.
-/

namespace Feijoa.Extract

def IRTy.nodes : IRTy → Nat
  | .unit | .bool | .nat => 1
  | .pair A B | .sum A B | .arr A B => A.nodes + B.nodes + 1
  | .list A => A.nodes + 1

/-- The number of nodes of the largest type of a part of `e`. -/
def IRExpr.widest {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => A.nodes
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => max A.nodes e.widest
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => max A.nodes (max a.widest b.widest)
  | .ite a b c | .natCase a b c | .natFold a b c | .natFoldFun a b c | .sumCase a b c | .listCase a b c
  | .listFold a b c | .listFoldFun a b c | .natFoldStop a b c | .listFoldStop a b c =>
      max A.nodes (max a.widest (max b.widest c.widest))

def StepExpr.nodes {m : StepMode} {Γ : List IRTy} {A : IRTy} : StepExpr m Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e | .ret _ e | .ofPair e | .tick _ e | .ren _ e => e.nodes + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .bnd a b | .powRun a b => a.nodes + b.nodes + 1
  | .ite a b c | .natCase a b c | .natRec a b c | .natFun a b c | .sumCase a b c | .listCase a b c
  | .listRec a b c | .listFun a b c | .stopFold a b c => a.nodes + b.nodes + c.nodes + 1

/-- The number of nodes of the largest type of a part of `e`. -/
def StepExpr.widest {m : StepMode} {Γ : List IRTy} {A : IRTy} : StepExpr m Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => A.nodes
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e | .ret _ e | .ofPair e | .tick _ e | .ren _ e =>
      max A.nodes e.widest
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .bnd a b | .powRun a b => max A.nodes (max a.widest b.widest)
  | .ite a b c | .natCase a b c | .natRec a b c | .natFun a b c | .sumCase a b c | .listCase a b c
  | .listRec a b c | .listFun a b c | .stopFold a b c => max A.nodes (max a.widest (max b.widest c.widest))

/-- What it takes to look up a variable at the deepest place of `e`, more than outside of `e`: one step for each
    binder on the way, five for a loop, and the renamings that it passes. -/
def StepExpr.reach {m : StepMode} {Γ : List IRTy} {A : IRTy} : StepExpr m Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 0
  | .succ e | .fst e | .snd e | .inl e | .inr e | .ret _ e | .ofPair e | .tick _ e => e.reach
  | .lam e => e.reach + 1
  | .ren r e => r.nodes + e.reach
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .powRun a b => max a.reach b.reach
  | .bnd a b => max a.reach (b.reach + 1)
  | .ite a b c | .natCase a b c | .natRec a b c | .natFun a b c | .sumCase a b c | .listCase a b c
  | .listRec a b c | .listFun a b c | .stopFold a b c => max a.reach (max b.reach c.reach) + 5

/-- The nodes of the runs themselves. -/
def Runs.size : {Γ Δ : List IRTy} → Runs Γ Δ → Nat
  | _, _, .none => 0
  | _, _, .one e => e.nodes
  | _, _, .seq p q => p.size + q.size

def Runs.widest : {Γ Δ : List IRTy} → Runs Γ Δ → Nat
  | _, _, .none => 0
  | _, _, .one e => e.widest
  | _, _, .seq p q => max p.widest q.widest

/-- A run is under a binder for each one before it. -/
def Runs.reach : {Γ Δ : List IRTy} → Runs Γ Δ → Nat
  | _, _, .none => 0
  | _, _, .one e => e.reach
  | _, _, .seq p q => max p.reach (q.reach + p.nodes)

theorem StepExpr.nodes_le_widest {m : StepMode} {Γ : List IRTy} {A : IRTy} (e : StepExpr m Γ A) : A.nodes ≤ e.widest := by
  cases e <;> simp only [widest] <;> omega

theorem IRExpr.nodes_le_widest {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : A.nodes ≤ e.widest := by
  cases e <;> simp only [widest] <;> omega

theorem StepExpr.tick'_size {Γ : List IRTy} {A : IRTy} (n : Nat) (e : StepExpr .run Γ A) :
    (e.tick' n).nodes ≤ e.nodes + 1 ∧ (e.tick' n).reach = e.reach ∧ (e.tick' n).widest = e.widest := by
  have := e.nodes_le_widest
  cases e <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [tick', nodes, reach, widest] at * <;> omega

theorem StepExpr.renRun_size {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) (e : StepExpr .run Γ A) :
    (e.renRun r).nodes ≤ e.nodes + 1 ∧ (e.renRun r).reach ≤ r.nodes + e.reach ∧ (e.renRun r).widest = e.widest := by
  have := e.nodes_le_widest
  cases e <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [renRun, nodes, reach, widest] at * <;> omega

theorem StepExpr.renValue_size {Δ Γ : List IRTy} {A : IRTy} (r : Ren Δ Γ) (e : StepExpr .value Γ A) :
    (e.renValue r).nodes ≤ e.nodes + 1 ∧ (e.renValue r).reach ≤ r.nodes + e.reach ∧ (e.renValue r).widest = e.widest := by
  have := e.nodes_le_widest
  cases e <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [renValue, nodes, reach, widest] at * <;> omega

theorem StepExpr.bnd'_size {Γ : List IRTy} {A B : IRTy} (e : StepExpr .run Γ A) (k : StepExpr .run (A :: Γ) B) :
    (e.bnd' k).nodes ≤ e.nodes + k.nodes + 1 ∧ (e.bnd' k).reach ≤ max e.reach (k.reach + 1) ∧
      (e.bnd' k).widest ≤ max e.widest k.widest := by
  have := e.nodes_le_widest; have := k.nodes_le_widest
  cases k with
  | ret n v =>
      cases n <;> cases v <;>
        first
        | (simp only [bnd', bndRet, nodes, reach, widest] at *; exact ⟨by omega, by omega, by omega⟩)
        | (rename IRMem _ _ => m; cases m <;> simp only [bnd', bndRet, bndVar, nodes, reach, widest] at * <;> exact ⟨by omega, by omega, by omega⟩)
  | _ => simp only [bnd', nodes, reach, widest] at *; exact ⟨by omega, by omega, by omega⟩

theorem StepExpr.app'_size {Γ : List IRTy} {A B : IRTy} (f : StepExpr .value Γ (.arr A B)) (u : StepExpr .value Γ A) :
    (f.app' u).nodes ≤ f.nodes + u.nodes + 1 ∧ (f.app' u).reach ≤ max f.reach u.reach + 3 ∧
      (f.app' u).widest ≤ max f.widest u.widest := by
  have app : ∀ (f : StepExpr .value Γ (.arr A B)), (StepExpr.app f u).nodes ≤ f.nodes + u.nodes + 1 ∧
      (StepExpr.app f u).reach ≤ max f.reach u.reach + 3 ∧ (StepExpr.app f u).widest ≤ max f.widest u.widest := by
    intro f
    have := f.nodes_le_widest
    simp only [nodes, reach, widest, IRTy.nodes] at *; exact ⟨by omega, by omega, by omega⟩
  have appLam : ∀ (e : StepExpr .run (A :: Γ) B), (e.appLam u).nodes ≤ e.nodes + u.nodes + 2 ∧
      (e.appLam u).reach ≤ max (e.reach + 1) u.reach + 2 ∧
      (e.appLam u).widest ≤ max (max (IRTy.arr A B).nodes e.widest) u.widest := by
    intro e
    cases u with
    | var m =>
        have := e.renRun_size (.inst m)
        simp only [StepExpr.appLam, nodes, reach, widest, Ren.nodes] at *; exact ⟨by omega, by omega, by omega⟩
    | _ => have := app (.lam e); simp only [StepExpr.appLam, nodes, reach, widest] at *; exact ⟨by omega, by omega, by omega⟩
  unfold app'
  split
  · next e => have := appLam e; simp only [nodes, reach, widest] at *; exact ⟨by omega, by omega, by omega⟩
  · next r e =>
      have := appLam (e.renRun r.lift); have := e.renRun_size r.lift
      simp only [nodes, reach, widest, Ren.nodes] at *; exact ⟨by omega, by omega, by omega⟩
  · exact app _

theorem Runs.andThen_size {A : IRTy} : ∀ {Γ Δ : List IRTy} (p : Runs Γ Δ) (k : StepExpr .run Δ A),
    (p.andThen k).nodes ≤ p.size + p.nodes + k.nodes ∧ (p.andThen k).reach ≤ max p.reach (k.reach + p.nodes) ∧
      (p.andThen k).widest ≤ max p.widest k.widest
  | _, _, .none, k => by simp only [andThen, size, nodes, reach, widest]; exact ⟨by omega, by omega, by omega⟩
  | _, _, .one e, k => by have := e.bnd'_size k; simp only [andThen, size, nodes, reach, widest]; exact ⟨by omega, by omega, by omega⟩
  | _, _, .seq p q, k => by
      have := q.andThen_size k; have := p.andThen_size (q.andThen k)
      simp only [andThen, size, nodes, reach, widest]; exact ⟨by omega, by omega, by omega⟩

theorem Runs.seq'_size {Γ Δ Θ : List IRTy} (p : Runs Γ Δ) (q : Runs Δ Θ) :
    (p.seq' q).size = p.size + q.size ∧ (p.seq' q).reach ≤ max p.reach (q.reach + p.nodes) ∧
      (p.seq' q).widest = max p.widest q.widest := by
  unfold seq'
  split <;> refine ⟨?_, ?_, ?_⟩ <;> simp only [size, reach, widest, nodes] <;> omega

/-- What `flat` makes of a program with `n` nodes, whose types have at most `T`. -/
structure Flat.Small {Γ : List IRTy} {A : IRTy} (p : Flat Γ A) (n T : Nat) : Prop where
  past : p.past.nodes + 1 ≤ 2 * n
  runs : p.runs.nodes + 1 ≤ 2 * n
  nodes : p.value.nodes + p.runs.size + p.runs.nodes ≤ 40 * n
  reach : p.value.reach + p.runs.nodes ≤ 24 * n
  reachRuns : p.runs.reach ≤ 24 * n
  value : p.value.widest ≤ 2 * T + 2
  widest : p.runs.widest ≤ 2 * T + 2

/-- A run of a program with `n` nodes, whose types have at most `T`. -/
structure StepExpr.Small {Γ : List IRTy} {A : IRTy} (e : StepExpr .run Γ A) (n T : Nat) : Prop where
  nodes : e.nodes ≤ 40 * n + 2
  reach : e.reach ≤ 24 * n
  widest : e.widest ≤ 2 * T + 2

namespace Flat
variable {Γ : List IRTy} {A B : IRTy} {n k T : Nat}

theorem Small.run {p : Flat Γ A} (h : p.Small n T) (i : Nat) : (p.run i).Small n T := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h
  have := p.value.nodes_le_widest
  have := p.runs.andThen_size (.ret 0 p.value); have := (p.runs.andThen (.ret 0 p.value)).tick'_size (i + p.steps)
  constructor <;> simp only [Flat.run, StepExpr.nodes, StepExpr.reach, StepExpr.widest] at * <;> omega

theorem Small.seq {p : Flat Γ A} (h1 : p.Small n T) {q : Flat p.after B} (h2 : q.Small k T) :
    (p.value.renValue q.past).nodes + (p.seq q).value.nodes + (p.seq q).runs.size + (p.seq q).runs.nodes ≤
        40 * (n + k) + 2 ∧
      (p.value.renValue q.past).reach + (p.seq q).runs.nodes ≤ 24 * (n + k) + 1 ∧
      (p.value.renValue q.past).widest ≤ 2 * T + 2 ∧ (p.seq q).past.nodes + 1 ≤ 2 * (n + k) ∧
      (p.seq q).runs.nodes + 1 ≤ 2 * (n + k) ∧
      (p.seq q).value.reach + (p.seq q).runs.nodes ≤ 24 * (n + k) + 1 ∧
      (p.seq q).runs.reach ≤ 24 * (n + k) ∧ (p.seq q).value.widest ≤ 2 * T + 2 ∧ (p.seq q).runs.widest ≤ 2 * T + 2 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := h1
  obtain ⟨_, _, _, _, _, _, _⟩ := h2
  have := p.value.renValue_size q.past
  have := q.past.comp'_nodes_le p.past
  have := p.runs.seq'_nodes_le q.runs
  have := p.runs.seq'_size q.runs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega

/-- The run of a call, a branch or a loop, after what is at most `n` large, in `k` more nodes. -/
theorem Small.call {p : Flat Γ A} {e : StepExpr .run p.after B} (hp : p.past.nodes + 1 ≤ 2 * n)
    (hr : p.runs.nodes + 1 ≤ 2 * n) (hn : e.nodes + p.runs.size + p.runs.nodes ≤ 40 * (n + k) + 36)
    (he : e.reach + p.runs.nodes ≤ 24 * (n + k + 1)) (hrr : p.runs.reach ≤ 24 * (n + k + 1))
    (hw : e.widest ≤ 2 * T + 2) (hrw : p.runs.widest ≤ 2 * T + 2) {N : Nat} (hN : N = n + k + 1) :
    (p.call e).Small N T := by
  subst hN
  have := p.runs.seq'_nodes_le (.one e)
  have := p.runs.seq'_size (.one e)
  have := e.nodes_le_widest
  constructor <;> simp only [Flat.call, StepExpr.nodes, StepExpr.reach, StepExpr.widest, Ren.nodes, Runs.nodes,
    Runs.size, Runs.reach, Runs.widest] at * <;> omega

end Flat

theorem IRExpr.flat_small {T : Nat} {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} (r : Ren Δ Γ),
    e.widest ≤ T → (e.flat r).Small e.nodes T := by
  induction e with
  | var | unitLit | bLit | nLit | nil =>
      intro Δ r h
      constructor <;> simp only [flat, Flat.pure, StepExpr.nodes, StepExpr.reach, StepExpr.widest, Ren.nodes,
        Runs.nodes, Runs.size, Runs.reach, Runs.widest, nodes, widest] at * <;> omega
  | lam e ih =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _⟩ := (ih r.lift (by omega)).run 0
      constructor <;> simp only [flat, Flat.pure, StepExpr.nodes, StepExpr.reach, StepExpr.widest, Ren.nodes,
        Runs.nodes, Runs.size, Runs.reach, Runs.widest, nodes] at * <;> omega
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _, _, _, _, _⟩ := ih r (by omega)
      constructor <;> simp only [flat, Flat.map, StepExpr.nodes, StepExpr.reach, StepExpr.widest, nodes] at * <;> omega
  | pair a b iha ihb | cons a b iha ihb =>
      intro Δ r h
      simp only [widest] at h
      have := (iha r (by omega)).seq (ihb ((a.flat r).past.comp' r) (by omega))
      constructor <;> simp only [flat, Flat.map, Flat.seq, StepExpr.nodes, StepExpr.reach, StepExpr.widest, nodes] at * <;> omega
  | letIn a b iha ihb =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _, _, _, _, _⟩ := iha r (by omega)
      have := a.nodes_le_widest
      have := (a.flat r).value.nodes_le_widest
      obtain ⟨_, _, _⟩ := (ihb (((a.flat r).past.comp' r).lift) (by omega)).run 0
      have := b.nodes_le_widest
      have := StepExpr.app'_size (.lam ((b.flat (((a.flat r).past.comp' r).lift)).run 0)) (a.flat r).value
      refine Flat.Small.call (n := a.nodes) (k := (b.nodes)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes] at * <;> omega
  | ite c a b ihc iha ihb =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _, _, _, _, _⟩ := ihc r (by omega)
      have := c.nodes_le_widest
      obtain ⟨_, _, _⟩ := (iha ((c.flat r).past.comp' r) (by omega)).run 0
      have := a.nodes_le_widest
      obtain ⟨_, _, _⟩ := (ihb ((c.flat r).past.comp' r) (by omega)).run 0
      have := b.nodes_le_widest
      refine Flat.Small.call (n := c.nodes) (k := (a.nodes + b.nodes)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes] at * <;> omega
  | natCase a b c iha ihb ihc | natFoldStop a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _, _, _, _, _⟩ := ihc r (by omega)
      have := c.nodes_le_widest
      obtain ⟨_, _, _⟩ := (iha ((c.flat r).past.comp' r) (by omega)).run 0
      have := a.nodes_le_widest
      obtain ⟨_, _, _⟩ := (ihb (((c.flat r).past.comp' r).lift) (by omega)).run 0
      have := b.nodes_le_widest
      refine Flat.Small.call (n := c.nodes) (k := (a.nodes + b.nodes)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes] at * <;> omega
  | sumCase a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _, _, _, _, _⟩ := ihc r (by omega)
      have := c.nodes_le_widest
      obtain ⟨_, _, _⟩ := (iha (((c.flat r).past.comp' r).lift) (by omega)).run 0
      have := a.nodes_le_widest
      obtain ⟨_, _, _⟩ := (ihb (((c.flat r).past.comp' r).lift) (by omega)).run 0
      have := b.nodes_le_widest
      refine Flat.Small.call (n := c.nodes) (k := (a.nodes + b.nodes)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes] at * <;> omega
  | listCase a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _, _, _, _, _⟩ := ihc r (by omega)
      have := c.nodes_le_widest
      obtain ⟨_, _, _⟩ := (iha ((c.flat r).past.comp' r) (by omega)).run 0
      have := a.nodes_le_widest
      obtain ⟨_, _, _⟩ := (ihb (((c.flat r).past.comp' r).lift.lift) (by omega)).run 0
      have := b.nodes_le_widest
      refine Flat.Small.call (n := c.nodes) (k := (a.nodes + b.nodes)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes] at * <;> omega
  | @listFoldStop _ _ B a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      obtain ⟨_, _, _, _, _, _, _⟩ := ihc r (by omega)
      have := c.nodes_le_widest
      obtain ⟨_, _, _⟩ := (iha ((c.flat r).past.comp' r) (by omega)).run 0
      have := a.nodes_le_widest
      obtain ⟨_, _, _⟩ := (ihb (((c.flat r).past.comp' r).lift.lift.skip (A := .pair .nat B)) (by omega)).run 0
      have := b.nodes_le_widest
      refine Flat.Small.call (n := c.nodes) (k := (a.nodes + b.nodes)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes, StepExpr.stopStep] at * <;> omega
  | app a b iha ihb =>
      intro Δ r h
      simp only [widest] at h
      have := (iha r (by omega)).seq (ihb ((a.flat r).past.comp' r) (by omega))
      have := StepExpr.app'_size ((a.flat r).value.renValue (b.flat ((a.flat r).past.comp' r)).past)
        (b.flat ((a.flat r).past.comp' r)).value
      have := a.nodes_le_widest
      refine Flat.Small.call (n := a.nodes + b.nodes) (k := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes] at * <;> omega
  | natOp o a b iha ihb =>
      intro Δ r h
      simp only [widest] at h
      have := (iha r (by omega)).seq (ihb ((a.flat r).past.comp' r) (by omega))
      cases o with
      | pow =>
          refine Flat.Small.call (n := a.nodes + b.nodes) (k := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest] at * <;> omega
      | _ =>
          constructor <;> simp only [flat, StepExpr.nodes, StepExpr.reach, StepExpr.widest, nodes] at * <;> omega
  | @natFold _ B a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      have := (iha r (by omega)).seq (ihc ((a.flat r).past.comp' r) (by omega))
      obtain ⟨_, _, _⟩ := (ihb ((((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.skip (A := .pair .nat B)).lift) (by omega)).run 0
      have := a.nodes_le_widest; have := b.nodes_le_widest; have := c.nodes_le_widest
      refine Flat.Small.call (n := a.nodes + c.nodes) (k := b.nodes) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes] at * <;> omega
  | @listFold _ _ B a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      have := (iha r (by omega)).seq (ihc ((a.flat r).past.comp' r) (by omega))
      obtain ⟨_, _, _⟩ := (ihb ((((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.lift.skip (A := .pair .nat B)).lift) (by omega)).run 0
      have := a.nodes_le_widest; have := b.nodes_le_widest; have := c.nodes_le_widest
      refine Flat.Small.call (n := a.nodes + c.nodes) (k := b.nodes) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [nodes, StepExpr.nodes, StepExpr.reach, StepExpr.widest, IRTy.nodes] at * <;> omega
  | natFoldFun a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      have := (iha r (by omega)).seq (ihc ((a.flat r).past.comp' r) (by omega))
      obtain ⟨_, _, _⟩ := (ihb (((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.lift.lift) (by omega)).run 1
      constructor <;> simp only [flat, StepExpr.nodes, StepExpr.reach, StepExpr.widest, nodes] at * <;> omega
  | listFoldFun a b c iha ihb ihc =>
      intro Δ r h
      simp only [widest] at h
      have := (iha r (by omega)).seq (ihc ((a.flat r).past.comp' r) (by omega))
      obtain ⟨_, _, _⟩ := (ihb (((c.flat ((a.flat r).past.comp' r)).past.comp' ((a.flat r).past.comp' r)).lift.lift.lift.lift) (by omega)).run 1
      constructor <;> simp only [flat, StepExpr.nodes, StepExpr.reach, StepExpr.widest, nodes] at * <;> omega

end Feijoa.Extract
