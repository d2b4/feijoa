import CountSteps
import Feijoa.Cost.Recast
import Feijoa.Extract.CoreIR.Loops

/-!
# How long the walks of the loop pass take (`Feijoa.Cost.LoopSteps`, ADR-35, ADR-40)

A walk looks at each node once. At a variable it does more: it finds the variable, or follows a renaming through the
binders above it. So the bounds are the size of the program times a number `K`, which has to be as large as the work at
one variable, with the binders counted.
-/

namespace Feijoa.Extract

/-- The number of nodes. -/
def IRExpr.size {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.size + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b | .letIn a b => a.size + b.size + 1
  | .ite c t e => c.size + t.size + e.size + 1
  | .natCase z s n | .natFold z s n | .natFoldFun z s n | .natFoldStop z s n => z.size + s.size + n.size + 1
  | .sumCase u v s => u.size + v.size + s.size + 1
  | .listCase z c xs | .listFold z c xs | .listFoldFun z c xs | .listFoldStop z c xs => z.size + c.size + xs.size + 1

/-- The largest number of variables bound above a node. -/
def IRExpr.depth {Γ : List IRTy} {A : IRTy} : IRExpr Γ A → Nat
  | .var _ | .unitLit | .bLit _ | .nLit _ | .nil => 0
  | .succ e | .fst e | .snd e | .inl e | .inr e => e.depth
  | .lam e => e.depth + 1
  | .natOp _ a b | .pair a b | .cons a b | .app a b => max a.depth b.depth
  | .letIn a b => max a.depth (b.depth + 1)
  | .ite c t e => max c.depth (max t.depth e.depth)
  | .natCase z s n | .natFoldStop z s n => max z.depth (max (s.depth + 1) n.depth)
  | .natFold z s n => max z.depth (max (s.depth + 2) n.depth)
  | .natFoldFun z s n => max z.depth (max (s.depth + 3) n.depth)
  | .sumCase u v s => max (u.depth + 1) (max (v.depth + 1) s.depth)
  | .listCase z c xs | .listFoldStop z c xs => max z.depth (max (c.depth + 2) xs.depth)
  | .listFold z c xs => max z.depth (max (c.depth + 3) xs.depth)
  | .listFoldFun z c xs => max z.depth (max (c.depth + 4) xs.depth)

count_steps IRMem.isAt IRExpr.uses IRExpr.isValue IRExpr.fits IRMem.idx IRExpr.counter? optMap optBind
  IRPRen.lift IRExpr.prename IRRen.lift IRExpr.rename IRExpr.weaken1 IRSub.lift IRExpr.subst
  IRPRen.cons IRPRen.past IRExpr.isAtom IRExpr.subS IRExpr.maxS IRExpr.settled IRExpr.settles IRExpr.waits

theorem IRExpr.size_pos {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : 1 ≤ e.size := by
  induction e <;> simp only [size] <;> omega

theorem IRExpr.size_rename {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRRen Δ Γ), (e.rename r).size = e.size ∧ (e.rename r).depth = e.depth := by
  induction e <;> intro Δ r <;> simp only [rename, size, depth, *, and_self]

theorem IRMem.isAt_steps_le {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : ∀ i, isAt.steps m i ≤ i + 1 := by
  induction m with
  | here => intro i; cases i <;> (unfold_steps; omega)
  | there m ih => intro i; cases i with
    | zero => unfold_steps; omega
    | succ i => have := ih i; unfold_steps; omega

theorem IRMem.idx_steps_le {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : idx.steps m ≤ Γ.length := by
  induction m with
  | here => unfold_steps; simp only [List.length]; omega
  | there m ih => unfold_steps; simp only [List.length]; omega

/-- Counting the uses of a variable. -/
theorem IRExpr.uses_steps_le (K : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ i, i + e.depth ≤ K → uses.steps i e ≤ e.size * (K + 2) := by
  induction e <;> intro i h <;> simp only [depth] at h <;> simp only [size, Nat.add_mul, Nat.one_mul]
  all_goals (unfold_steps; use_bounds [IRMem.isAt_steps_le] using omega)
  all_goals omega

theorem IRExpr.isValue_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : isValue.steps e ≤ e.size := by
  induction e <;> simp only [size] <;> unfold_steps <;> (try simp only [cond_eq_ite]) <;> (repeat' split) <;> omega

theorem IRExpr.fits_steps_le : ∀ (k : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A), fits.steps k e ≤ e.size
  | 0, _, _, e => by have := e.size_pos; unfold_steps; omega
  | k + 1, _, _, e => by
      cases e <;> simp only [size] <;> unfold_steps <;> use_bounds [fits_steps_le] <;> (try simp only [cond_eq_ite]) <;>
        (repeat' split) <;> omega

theorem IRExpr.counter?_steps_le {Γ : List IRTy} {A : IRTy} (k : Nat) (e : IRExpr Γ A) :
    counter?.steps k e ≤ e.size + Γ.length := by
  induction e <;> simp only [size] <;> unfold_steps <;> use_bounds [IRMem.idx_steps_le] <;> (repeat' split) <;> omega

/-! ### Renaming and substitution

`w` bounds the work of the renaming at one variable, and each binder adds to it. -/

theorem IRRen.lift_steps_le {Δ Γ : List IRTy} {X : IRTy} (r : IRRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
    (hw : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w) {A : IRTy} (m : IRMem (X :: Γ) A) :
    IRRen.lift.steps (B := X) r rs m ≤ w + 1 := by
  cases m with
  | here => unfold_steps; omega
  | there m => have := hw m; unfold_steps; (try dsimp only); omega

theorem IRExpr.rename_steps_le (K : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
      (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w), w + e.depth ≤ K → rename.steps r rs e ≤ e.size * (K + 1) := by
  induction e <;> intro Δ r rs w hw h <;> simp only [depth] at h <;> simp only [size, Nat.add_mul, Nat.one_mul]
  case var m => have := hw m; unfold_steps; (try dsimp only); omega
  all_goals
    unfold_steps
    use_bounds [] using repeat' first | omega | exact hw _ | apply IRRen.lift_steps_le | intro
    omega

theorem IRPRen.lift_steps_le {Δ Γ : List IRTy} {X : IRTy} (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
    (hw : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w) {A : IRTy} (m : IRMem (X :: Γ) A) :
    IRPRen.lift.steps (B := X) r rs m ≤ w + 2 := by
  cases m with
  | here => unfold_steps; omega
  | there m =>
      have := hw m; unfold_steps; (try dsimp only); unfold Option.map.steps; (repeat' split) <;> (try dsimp only) <;> omega

theorem IRExpr.prename_steps_le (K : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
      (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w), w + 2 * e.depth ≤ K → prename.steps r rs e ≤ e.size * (K + 4) := by
  induction e <;> intro Δ r rs w hw h <;> simp only [depth] at h <;> simp only [size, Nat.add_mul, Nat.one_mul]
  case var m =>
    have := hw m; unfold_steps; (try dsimp only); unfold optMap.steps; (repeat' split) <;> (try dsimp only) <;> omega
  all_goals
    unfold_steps; (try dsimp only); (try unfold optBind.steps); (try unfold optMap.steps)
    use_bounds [] using repeat' first | omega | exact hw _ | apply IRPRen.lift_steps_le | intro
    (repeat' split) <;> (try dsimp only) <;> omega

theorem IRExpr.weaken1_steps_le {Γ : List IRTy} {A B : IRTy} (e : IRExpr Γ A) :
    weaken1.steps (B := B) e ≤ e.size * (e.depth + 1) + 1 := by
  have := e.rename_steps_le e.depth (fun m => .there (B := B) m) (rs := fun _ => 0) (w := 0) (fun _ => Nat.le_refl _)
    (by omega)
  unfold_steps; omega

/-- What it costs to put a value under one more binder, and two more. -/
def IRExpr.moveCost {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : Nat := e.size * (e.depth + 1) + 2

theorem IRSub.lift_moveCost_le {Δ Γ : List IRTy} {X : IRTy} (σ : IRSub Δ Γ) {C : Nat} (h3 : 3 ≤ C)
    (hC : ∀ {A : IRTy} (m : IRMem Γ A), (σ m).moveCost ≤ C) {A : IRTy} (m : IRMem (X :: Γ) A) :
    (σ.lift m).moveCost ≤ C := by
  cases m with
  | here => exact h3
  | there m =>
      have h := (σ m).size_rename (fun m => .there (B := X) m)
      have := hC m
      unfold IRExpr.moveCost at *
      simp only [lift, IRExpr.weaken1, h.1, h.2]; exact this

theorem IRSub.lift_steps_le {Δ Γ : List IRTy} {X : IRTy} (σ : IRSub Δ Γ) {σs : ∀ {A : IRTy}, IRMem Γ A → Nat} {C j : Nat}
    (hC : ∀ {A : IRTy} (m : IRMem Γ A), (σ m).moveCost ≤ C)
    (hw : ∀ {A : IRTy} (m : IRMem Γ A), σs m ≤ j * C) (h3 : 3 ≤ C) {A : IRTy} (m : IRMem (X :: Γ) A) :
    IRSub.lift.steps (B := X) σ σs m ≤ (j + 1) * C := by
  rw [Nat.succ_mul]
  cases m with
  | here => unfold_steps; omega
  | there m =>
      have := hw m; have := hC m; have := (σ m).weaken1_steps_le (B := X)
      unfold IRExpr.moveCost at *; unfold_steps; dsimp only; omega

/-- A substitution: `C` bounds the cost of moving a value under a binder, and `J` counts the binders. -/
theorem IRExpr.subst_steps_le (C J : Nat) (h3 : 3 ≤ C) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRSub Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {j : Nat}
      (_ : ∀ {A : IRTy} (m : IRMem Γ A), (r m).moveCost ≤ C) (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ j * C),
      j + e.depth ≤ J → subst.steps r rs e ≤ e.size * (J * C + 2) := by
  induction e <;> intro Δ r rs j hC hw h <;> simp only [depth] at h <;> simp only [size, Nat.add_mul, Nat.one_mul]
  case var m =>
    have := hw m; have := Nat.mul_le_mul_right C (Nat.le_trans (Nat.le_add_right _ _) h)
    unfold_steps; (try dsimp only); omega
  all_goals
    unfold_steps
    use_bounds [] using
      repeat' first | omega | exact hC _ | exact hw _ | apply IRSub.lift_steps_le | apply IRSub.lift_moveCost_le | intro
    omega

/-! ### When a recursion waits for its counter -/

theorem IRPRen.past_steps_le {Δ Γ : List IRTy} {X : IRTy} (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
    (hw : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w) {A : IRTy} (m : IRMem (X :: Γ) A) :
    IRPRen.past.steps (X := X) r rs m ≤ w + 2 := by
  cases m with
  | here => exact Nat.le_add_left 2 w
  | there m => exact Nat.succ_le_succ (Nat.succ_le_succ (hw m))

theorem IRExpr.isAtom_steps_le {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : isAtom.steps e ≤ 1 := by
  cases e <;> exact Nat.le_refl _

theorem IRExpr.subS_steps_le {Γ : List IRTy} (e : IRExpr Γ .nat) (p : Nat) : subS.steps e p ≤ 1 := by
  unfold_steps; omega

theorem IRExpr.maxS_steps_le {Γ : List IRTy} (a b : IRExpr Γ .nat) : maxS.steps a b ≤ 1 := by
  unfold_steps; (repeat' split) <;> omega

theorem IRExpr.settled_steps_le (K : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) (k : Nat) {Δ : List IRTy}
    (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat} (hw : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w)
    (h : w + 2 * e.depth ≤ K) : settled.steps k r rs e ≤ e.size * (K + 2 * Γ.length + 10) := by
  have hp := e.size_pos
  cases e with
  | natOp o a b =>
      simp only [depth] at h
      have h1 := a.counter?_steps_le k; have h2 := b.counter?_steps_le k
      have h3 := a.prename_steps_le K r (rs := fun a => rs a) hw (by omega)
      have h4 := b.prename_steps_le K r (rs := fun a => rs a) hw (by omega)
      have h5 := Nat.mul_le_mul_left a.size (show K + 5 ≤ K + 2 * Γ.length + 10 by omega)
      have h6 := Nat.mul_le_mul_left b.size (show K + 5 ≤ K + 2 * Γ.length + 10 by omega)
      have h7 : a.size * (K + 5) = a.size * (K + 4) + a.size := Nat.mul_succ _ _
      have h8 : b.size * (K + 5) = b.size * (K + 4) + b.size := Nat.mul_succ _ _
      simp only [size, Nat.add_mul, Nat.one_mul]
      cases o <;> unfold_steps <;> (try dsimp only) <;> (repeat' split) <;>
        (try use_bounds [isAtom_steps_le, subS_steps_le]) <;> omega
  | _ => simp only [size, Nat.add_mul, Nat.one_mul]; unfold_steps; omega

/-- Reading off the value of a condition: `L` bounds the number of variables. -/
theorem IRExpr.settles_steps_le (K L : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (k : Nat) {Δ : List IRTy} (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
      (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w), w + 2 * e.depth ≤ K → Γ.length + e.depth ≤ L →
      settles.steps k r rs e ≤ e.size * (K + 2 * L + 10) := by
  induction e <;> intro k Δ r rs w hw h hL <;> simp only [size, Nat.add_mul, Nat.one_mul]
  case natCase Γ' _ z s c ihz ihs _ =>
    simp only [depth] at h hL
    have h1 := c.settled_steps_le K k r (rs := fun a => rs a) hw (by omega)
    have h2 := Nat.mul_le_mul_left c.size (show K + 2 * Γ'.length + 10 ≤ K + 2 * L + 10 by omega)
    have h3 := ihz k r (rs := fun a => rs a) hw (by omega) (by omega)
    have h4 := ihs (k + 1) (IRPRen.past r) (rs := fun a => IRPRen.past.steps r rs a) (IRPRen.past_steps_le r hw) (by omega)
      (by simp only [List.length]; omega)
    unfold_steps; (try dsimp only); (repeat' split) <;> (try use_bounds [maxS_steps_le]) <;> omega
  all_goals (unfold_steps; omega)

theorem IRExpr.waits_steps_le (K L : Nat) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ (k i : Nat) {Δ : List IRTy} (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat}
      (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w), w + 2 * e.depth ≤ K → Γ.length + e.depth ≤ L →
      waits.steps k i r rs e ≤ e.size * (K + 2 * L + 10) := by
  induction e <;> intro k i Δ r rs w hw h hL <;> simp only [size, Nat.add_mul, Nat.one_mul]
  case var m => have := m.idx_steps_le; unfold_steps; omega
  case natCase Γ' _ z s c ihz ihs _ =>
    simp only [depth] at h hL
    have h1 := c.settled_steps_le K k r (rs := fun a => rs a) hw (by omega)
    have h2 := Nat.mul_le_mul_left c.size (show K + 2 * Γ'.length + 10 ≤ K + 2 * L + 10 by omega)
    have h3 := ihz k i r (rs := fun a => rs a) hw (by omega) (by omega)
    have h4 := ihs (k + 1) (i + 1) (IRPRen.past r) (rs := fun a => IRPRen.past.steps r rs a) (IRPRen.past_steps_le r hw)
      (by omega) (by simp only [List.length]; omega)
    unfold_steps; (try dsimp only); (repeat' split) <;> (try unfold optMap.steps) <;> (repeat' split) <;>
      (try dsimp only) <;> (try use_bounds [maxS_steps_le]) <;> omega
  case ite c t e _ iht ihe =>
    simp only [depth] at h hL
    have h1 := c.settles_steps_le K L k r (rs := fun a => rs a) hw (by omega) (by omega)
    have h3 := iht k i r (rs := fun a => rs a) hw (by omega) (by omega)
    have h4 := ihe k i r (rs := fun a => rs a) hw (by omega) (by omega)
    unfold_steps; (try dsimp only); (repeat' split) <;> (try unfold optMap.steps) <;> (repeat' split) <;>
      (try dsimp only) <;> (try use_bounds [maxS_steps_le]) <;> omega
  all_goals (unfold_steps; omega)

count_steps IRExpr.isVar IRExpr.isCall1 IRExpr.isCall2 IRExpr.passOn

theorem same_steps_le_left (A : IRTy) : ∀ B, IRTy.same.steps A B ≤ A.size := by
  induction A <;> intro B <;> cases B <;> unfold_steps <;> simp only [IRTy.size] <;> use_bounds [] <;> (repeat' split) <;>
    omega

theorem IRExpr.isVar_steps_le {Γ : List IRTy} {A : IRTy} (i : Nat) (e : IRExpr Γ A) : isVar.steps i e ≤ Γ.length + 1 := by
  cases e <;> unfold_steps <;> use_bounds [IRMem.idx_steps_le] <;> omega

theorem IRExpr.isCall1_steps_le {Γ : List IRTy} {A : IRTy} (d : Nat) (e : IRExpr Γ A) :
    isCall1.steps d e ≤ 3 * Γ.length + 4 := by
  unfold_steps; split
  · use_bounds [isVar_steps_le]; simp only [Bool.cond_eq_ite]; (repeat' split) <;> omega
  · omega

theorem IRExpr.isCall2_steps_le {Γ : List IRTy} {A : IRTy} (d : Nat) (e : IRExpr Γ A) :
    isCall2.steps d e ≤ 3 * Γ.length + 4 := by
  unfold_steps; split
  · use_bounds [isVar_steps_le]; simp only [Bool.cond_eq_ite]; (repeat' split) <;> omega
  · omega

/-- Finding the recursive calls that pass the arguments on: `H` bounds the work to recognize one call. -/
theorem IRExpr.passOn_steps_le {hit : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Bool}
    {hs : ∀ {Γ : List IRTy} {A : IRTy}, Nat → IRExpr Γ A → Nat} {B : IRTy} (H K L : Nat)
    (hH : ∀ {Γ : List IRTy} {A : IRTy} (d : Nat) (e : IRExpr Γ A), Γ.length ≤ L → hs d e ≤ H)
    {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ {Δ : List IRTy} (r : IRPRen Δ Γ) {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat} (d : Nat) (q : IRMem Δ B)
      (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w), w + 2 * e.depth ≤ K → Γ.length + e.depth ≤ L →
      passOn.steps hit (fun d e => hs d e) r rs d q e ≤ e.size * (K + H + B.size + 8) := by
  have base : ∀ {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) {Δ : List IRTy} (r : IRPRen Δ Γ)
      {rs : ∀ {A : IRTy}, IRMem Γ A → Nat} {w : Nat} (_ : ∀ {A : IRTy} (m : IRMem Γ A), rs m ≤ w),
      w + 2 * e.depth ≤ K → prename.steps r (fun a => rs a) e + 1 ≤ e.size * (K + H + B.size + 8) := by
    intro Γ A e Δ r rs w hw h
    have h1 := e.prename_steps_le K r (rs := fun a => rs a) hw h
    have h2 := Nat.mul_le_mul_left e.size (show K + 5 ≤ K + H + B.size + 8 by omega)
    have h3 : e.size * (K + 5) = e.size * (K + 4) + e.size := Nat.mul_succ _ _
    have := e.size_pos
    omega
  induction e <;> intro Δ r rs w d q hw h hL
  case var | unitLit | bLit | nLit | nil | lam | natFold | natFoldFun | natFoldStop | listFold | listFoldFun | listFoldStop =>
    all_goals (unfold_steps; exact base _ r hw h)
  all_goals (try (rename_i f a _ _; have := hH d (.app f a) (by omega)))
  all_goals
    simp only [depth] at h hL; simp only [size, Nat.add_mul, Nat.one_mul]
    unfold_steps; (try dsimp only); (try unfold optBind.steps); (try unfold optMap.steps)
    use_bounds [same_steps_le_left] using
      repeat' first | omega | exact hw _ | apply IRPRen.lift_steps_le | (simp only [List.length]; omega) | intro
    (repeat' split) <;> (try dsimp only) <;> omega

end Feijoa.Extract
