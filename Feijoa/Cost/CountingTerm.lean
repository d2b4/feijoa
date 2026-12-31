import Feijoa.Cost.CountingSize
import Feijoa.Extract.Counting.ToTermSound

/-!
# What the translation of a counting program into core terms costs (ADR-33)

`StepExpr.term` gives each loop a definition of its own, with the variables that the loop reads as arguments. This
is lambda lifting without the search for shared arguments, since a loop is called at one place. For each loop it
walks over the body, once to see what it reads and once to rename that.

`StepExpr.TermCost.all` bounds the steps and the size of the result by `Q` for each node, where `Q` is in proportion
to `G * T + G * G`, `G` is the number of variables in scope with the loops around, and `T` the size of the
largest type. There is one lemma for each constructor, so that Lean checks each case by itself.
-/


namespace Feijoa.Extract

count_steps StepExpr.isRet IRTy.hasFun IRMem.idx FjExpr.reads Keep.of Keep.find PartRen.lift FjExpr.restrict arrows FjExpr.lams Keep.apps
  FjExpr.define IRTy.withSteps StepMode.ty StepRen.there StepRen.lift FjExpr.app2 FjExpr.natOp FjExpr.tickOf FjExpr.bndOf
  FjExpr.lit? FjExpr.finished? FjExpr.useValue
  StepExpr.term stepFunTy StepFun.term

theorem cond_le {b : Bool} {x y n : Nat} (hx : x ≤ n) (hy : y ≤ n) : (bif b then x else y) ≤ n := by
  cases b <;> assumption

/-- The number of nodes of `e`, where a variable counts for its place, because de Bruijn indices are written in
    unary, and a definition that `e` names counts for one. -/
def FjExpr.size {Γ : List IRTy} {A : IRTy} : FjExpr Γ A → Nat
  | .var m => m.idx + 1
  | .lib _ | .named _ _ | .unitLit | .bLit _ | .nLit _ | .nil => 1
  | .succ e | .fst e | .snd e | .inl e | .inr e | .lam e => e.size + 1
  | .pair a b | .cons a b | .app a b => a.size + b.size + 1
  | .ite a b c | .natRec a b c | .sumRec a b c | .listRec a b c => a.size + b.size + c.size + 1

/-- The size of the types that a function of `lib/` is applied to. -/
def StepLib.types {A : IRTy} : StepLib A → Nat
  | .op _ | .divMod | .powRun => 0
  | .tick A | .resume A | .stopTwice A | .stopFold A => A.nodes
  | .bnd A B => A.nodes + B.nodes

/-- The size of `A` if `e` is written with its type. -/
def FjExpr.typed {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : Nat := match e.needsType with
  | true => A.nodes
  | false => 0

/-- The size of the core term of `e` and of its text: the number of nodes with those of the types that are
    written, where the definitions that `e` names count at every place that names them. -/
def FjExpr.total : {Γ : List IRTy} → {A : IRTy} → FjExpr Γ A → Nat
  | _, _, .var m => m.idx + 1
  | _, A, .named _ e => e.total + A.nodes + 1
  | _, _, .lib l => l.types + 1
  | _, _, .unitLit | _, _, .bLit _ | _, _, .nLit _ => 1
  | _, .list A, .nil => A.nodes + 2
  | _, _, .succ e => e.total + 1
  | _, _, .fst e | _, _, .snd e => e.total + e.typed + 1
  | _, .sum A B, .inl e => e.total + (A.nodes + B.nodes) + 2
  | _, .sum A B, .inr e => e.total + (A.nodes + B.nodes) + 2
  | _, .arr A _, .lam e => e.total + A.nodes + 1
  | _, _, .pair a b | _, _, .cons a b => a.total + b.total + 1
  | _, _, .app a b => a.total + a.typed + b.total + 1
  | _, C, .ite a b c | _, C, .natRec a b c | _, C, .sumRec a b c => a.total + b.total + c.total + C.nodes + 1
  | _, C, .listRec a b c => a.total + b.total + c.total + c.typed + C.nodes + 1

theorem FjExpr.typed_var {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : (FjExpr.var m).typed = 0 := rfl

theorem FjExpr.typed_lib {Γ : List IRTy} {A : IRTy} (l : StepLib A) : (FjExpr.lib (Γ := Γ) l).typed = 0 := rfl

theorem FjExpr.typed_app {Γ : List IRTy} {A B : IRTy} (f : FjExpr Γ (.arr A B)) (u : FjExpr Γ A) :
    (f.app u).typed = 0 := rfl

theorem FjExpr.typed_le {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : e.typed ≤ A.nodes := by
  unfold typed; split <;> omega

theorem IRMem.idx_steps {Γ : List IRTy} {A : IRTy} (m : IRMem Γ A) : idx.steps m = m.idx + 1 := by
  induction m with
  | here => rfl
  | there m ih => unfold_steps; simp only [idx]; omega

theorem FjExpr.reads_steps_le {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : reads.steps e ≤ 2 * e.size := by
  induction e with
  | var m => have := m.idx_steps; unfold_steps; simp only [size]; omega
  | _ => unfold_steps; simp only [size]; omega

theorem Keep.of_steps_le : ∀ (Γ : List IRTy) (mask : Nat), Keep.of.steps Γ mask ≤ Γ.length + 1
  | [], _ => Nat.le_refl _
  | _ :: Γ, mask => by have := Keep.of_steps_le Γ (mask >>> 1); unfold_steps; simp only [List.length]; omega

theorem Keep.length_le {Δ Γ : List IRTy} (k : Keep Δ Γ) : Δ.length ≤ Γ.length := by
  induction k <;> simp only [List.length] <;> omega

theorem Keep.find_steps_le {Δ Γ : List IRTy} {A : IRTy} (k : Keep Δ Γ) (m : IRMem Γ A) :
    find.steps k m ≤ 2 * m.idx + 1 := by
  induction k with
  | nil => cases m
  | keep k ih =>
      cases m with
      | here => exact Nat.le_of_ble_eq_true rfl
      | there m => have := ih m; unfold_steps; simp only [IRMem.idx, Option.map_steps_eq]; omega
  | drop k ih =>
      cases m with
      | here => exact Nat.le_of_ble_eq_true rfl
      | there m => have := ih m; unfold_steps; simp only [IRMem.idx]; omega

/-- `r` finds a variable in time proportional to its place, and moves none outward. -/
structure PartRen.Near {Δ Γ : List IRTy} (r : PartRen Δ Γ) (r_steps : {A : IRTy} → IRMem Γ A → Nat) : Prop where
  steps : ∀ {A : IRTy} (m : IRMem Γ A), r_steps m ≤ 3 * m.idx + 2
  idx : ∀ {A : IRTy} (m : IRMem Γ A) (m' : IRMem Δ A), r m = some m' → m'.idx ≤ m.idx

theorem PartRen.Near.lift {Δ Γ : List IRTy} {B : IRTy} {r : PartRen Δ Γ} {r_steps : {A : IRTy} → IRMem Γ A → Nat}
    (h : PartRen.Near r r_steps) : PartRen.Near (PartRen.lift (B := B) r)
      (fun m => PartRen.lift.steps r (fun m => r_steps m) m) where
  steps m := by
    cases m with
    | here => exact Nat.le_of_ble_eq_true rfl
    | there m => have := h.steps m; unfold_steps; simp only [IRMem.idx, Option.map_steps_eq]; omega
  idx m m' e := by
    cases m with
    | here => cases e; exact Nat.le_refl _
    | there m =>
        obtain ⟨m0, h0, rfl⟩ := Option.map_eq_some_iff.mp e
        exact Nat.succ_le_succ (h.idx m m0 h0)

theorem Keep.find_near {Δ Γ : List IRTy} (k : Keep Δ Γ) : PartRen.Near k.find (find.steps k) where
  steps m := by have := k.find_steps_le m; omega
  idx := by
    intro A m m' e
    induction k with
    | nil => cases m
    | keep k ih =>
        cases m with
        | here => cases e; exact Nat.le_refl _
        | there m =>
            obtain ⟨m0, h0, rfl⟩ := Option.map_eq_some_iff.mp e
            exact Nat.succ_le_succ (ih m m0 h0)
    | drop k ih =>
        cases m with
        | here => cases e
        | there m => exact Nat.le_succ_of_le (ih m m' e)

theorem FjExpr.restrict_steps_le {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : ∀ {Δ : List IRTy} (r : PartRen Δ Γ)
    (r_steps : {A : IRTy} → IRMem Γ A → Nat), PartRen.Near r r_steps → restrict.steps e r r_steps ≤ 6 * e.size := by
  induction e with
  | var m => intro Δ r s h; have := h.steps m; unfold_steps; simp only [size, Option.map_steps_eq]; omega
  | lib | named | unitLit | bLit | nLit | nil => intro Δ r s h; exact Nat.le_of_ble_eq_true rfl
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      intro Δ r s h; have := ih r (fun m => s m) h; unfold_steps; simp only [size, Option.map_steps_eq]; omega
  | lam e ih =>
      intro Δ r s h; unfold_steps; simp only [size, Option.map_steps_eq]
      exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (ih _ _ h.lift))) (by omega)
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro Δ r s h; have := iha r (fun m => s m) h; have := ihb r (fun m => s m) h; unfold_steps; simp only [size]; omega
  | ite a b c iha ihb ihc =>
      intro Δ r s h; have := iha r (fun m => s m) h; have := ihb r (fun m => s m) h; have := ihc r (fun m => s m) h
      unfold_steps; simp only [size]; omega
  | natRec a b c iha ihb ihc =>
      intro Δ r s h; have := iha r (fun m => s m) h; have := ihb _ _ h.lift.lift; have := ihc r (fun m => s m) h
      unfold_steps; simp only [size]; omega
  | sumRec a b c iha ihb ihc =>
      intro Δ r s h; have := iha _ _ h.lift; have := ihb _ _ h.lift; have := ihc r (fun m => s m) h
      unfold_steps; simp only [size]; omega
  | listRec a b c iha ihb ihc =>
      intro Δ r s h; have := iha r (fun m => s m) h; have := ihb _ _ h.lift.lift.lift; have := ihc r (fun m => s m) h
      unfold_steps; simp only [size]; omega

/-- The part of a context that `e` reads is enough for `e`. -/
theorem FjExpr.restrict_isSome {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : ∀ {Δ : List IRTy} (r : PartRen Δ Γ),
    (∀ {A : IRTy} (m : IRMem Γ A), e.reads.testBit m.idx = true → (r m).isSome) → (e.restrict r).isSome := by
  have lift : ∀ {Γ Δ : List IRTy} {B : IRTy} {r : PartRen Δ Γ} {n : Nat},
      (∀ {A : IRTy} (m : IRMem Γ A), (n >>> 1).testBit m.idx = true → (r m).isSome) →
      ∀ {A : IRTy} (m : IRMem (B :: Γ) A), n.testBit m.idx = true → ((PartRen.lift r) m).isSome := by
    intro Γ Δ B r n h A m hm
    cases m with
    | here => rfl
    | there m =>
        have := h m (by rw [Nat.testBit_shiftRight, Nat.add_comm]; exact hm)
        show ((r m).map IRMem.there).isSome
        rw [Option.isSome_map]; exact this
  induction e with
  | var m => intro Δ r h; have := h m (by simp [reads]); simpa [restrict] using this
  | lib | named | unitLit | bLit | nLit | nil => intro Δ r h; rfl
  | succ e ih | fst e ih | snd e ih | inl e ih | inr e ih =>
      intro Δ r h; have := ih r h; simpa [restrict] using this
  | lam e ih => intro Δ r h; have := ih _ (lift h); simpa [restrict] using this
  | pair a b iha ihb | cons a b iha ihb | app a b iha ihb =>
      intro Δ r h
      obtain ⟨a', ha⟩ := Option.isSome_iff_exists.mp (iha r fun m hm => h m (by simp [reads, hm]))
      obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp (ihb r fun m hm => h m (by simp [reads, hm]))
      simp [restrict, ha, hb]
  | ite a b c iha ihb ihc =>
      intro Δ r h
      obtain ⟨a', ha⟩ := Option.isSome_iff_exists.mp (iha r fun m hm => h m (by simp [reads, hm]))
      obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp (ihb r fun m hm => h m (by simp [reads, hm]))
      obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp (ihc r fun m hm => h m (by simp [reads, hm]))
      simp [restrict, ha, hb, hc]
  | natRec a b c iha ihb ihc =>
      intro Δ r h
      obtain ⟨a', ha⟩ := Option.isSome_iff_exists.mp (iha r fun m hm => h m (by simp [reads, hm]))
      obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp (ihb _ (lift (lift fun m hm => h m (by
        rw [← Nat.shiftRight_add] at hm; simp [reads, hm]))))
      obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp (ihc r fun m hm => h m (by simp [reads, hm]))
      simp [restrict, ha, hb, hc]
  | sumRec a b c iha ihb ihc =>
      intro Δ r h
      obtain ⟨a', ha⟩ := Option.isSome_iff_exists.mp (iha _ (lift fun m hm => h m (by simp only [reads, Nat.testBit_or, hm, Bool.true_or])))
      obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp (ihb _ (lift fun m hm => h m (by simp only [reads, Nat.testBit_or, hm, Bool.or_true, Bool.true_or])))
      obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp (ihc r fun m hm => h m (by simp [reads, hm]))
      simp [restrict, ha, hb, hc]
  | listRec a b c iha ihb ihc =>
      intro Δ r h
      obtain ⟨a', ha⟩ := Option.isSome_iff_exists.mp (iha r fun m hm => h m (by simp [reads, hm]))
      obtain ⟨b', hb⟩ := Option.isSome_iff_exists.mp (ihb _ (lift (lift (lift fun m hm => h m (by
        rw [← Nat.shiftRight_add, ← Nat.shiftRight_add] at hm; simp [reads, hm])))))
      obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp (ihc r fun m hm => h m (by simp [reads, hm]))
      simp [restrict, ha, hb, hc]

theorem Keep.find_isSome : ∀ {Γ : List IRTy} {A : IRTy} (mask : Nat) (m : IRMem Γ A), mask.testBit m.idx = true →
    ((Keep.of Γ mask).2.find m).isSome
  | B :: Γ, _, mask, .here, h => by
      have : mask % 2 = 1 := by simpa [IRMem.idx, Nat.testBit_zero] using h
      have e : Keep.of (B :: Γ) mask = ⟨_, .keep (Keep.of Γ (mask >>> 1)).2⟩ := ite_eq_left this
      rw [e]; rfl
  | B :: Γ, _, mask, .there m, h => by
      have ih := Keep.find_isSome (mask >>> 1) m (by rw [Nat.testBit_shiftRight, Nat.add_comm]; exact h)
      by_cases h : mask % 2 = 1
      · have e : Keep.of (B :: Γ) mask = ⟨_, .keep (Keep.of Γ (mask >>> 1)).2⟩ := ite_eq_left h
        rw [e]; show (((Keep.of Γ (mask >>> 1)).2.find m).map IRMem.there).isSome
        rw [Option.isSome_map]; exact ih
      · have e : Keep.of (B :: Γ) mask = ⟨_, .drop (Keep.of Γ (mask >>> 1)).2⟩ := ite_eq_right h
        rw [e]; exact ih

theorem FjExpr.restrict_typed {Δ Γ : List IRTy} {A : IRTy} {e : FjExpr Γ A} {r : PartRen Δ Γ} {e' : FjExpr Δ A}
    (h : e.restrict r = some e') : e'.typed = e.typed := by
  cases e with
  | lib | named | unitLit | bLit | nLit | nil => cases h; rfl
  | var | succ | fst | snd | inl | inr | lam => obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | pair | cons | app | ite | natRec | sumRec | listRec => simp only [restrict] at h; split at h <;> cases h; rfl

theorem FjExpr.restrict_size {Γ : List IRTy} {A : IRTy} (e : FjExpr Γ A) : ∀ {Δ : List IRTy} {r : PartRen Δ Γ}
    {r_steps : {A : IRTy} → IRMem Γ A → Nat} {e' : FjExpr Δ A}, PartRen.Near r r_steps → e.restrict r = some e' →
    e'.total ≤ e.total := by
  induction e with
  | var m =>
      intro Δ r s e' h he
      obtain ⟨m', hm, rfl⟩ := Option.map_eq_some_iff.mp he
      exact Nat.succ_le_succ (h.idx m m' hm)
  | lib | named | unitLit | bLit | nLit | nil => intro Δ r s e' h he; cases he; exact Nat.le_refl _
  | succ e ih | inl e ih | inr e ih =>
      intro Δ r s e' h he
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
      have := ih h ha; simp only [total]; omega
  | fst e ih | snd e ih =>
      intro Δ r s e' h he
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
      have := ih h ha; have := restrict_typed ha; simp only [total]; omega
  | lam e ih =>
      intro Δ r s e' h he
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
      have := ih h.lift ha; simp only [total]; omega
  | app a b iha ihb | pair a b iha ihb | cons a b iha ihb =>
      intro Δ r s e' h he
      simp only [restrict] at he; split at he
      · next ha hb => cases he; have := iha h ha; have := ihb h hb; have := restrict_typed ha; simp only [total]; omega
      · cases he
  | ite a b c iha ihb ihc =>
      intro Δ r s e' h he
      simp only [restrict] at he; split at he
      · next ha hb hc => cases he; have := iha h ha; have := ihb h hb; have := ihc h hc; simp only [total]; omega
      · cases he
  | natRec a b c iha ihb ihc =>
      intro Δ r s e' h he
      simp only [restrict] at he; split at he
      · next ha hb hc => cases he; have := iha h ha; have := ihb h.lift.lift hb; have := ihc h hc; simp only [total]; omega
      · cases he
  | sumRec a b c iha ihb ihc =>
      intro Δ r s e' h he
      simp only [restrict] at he; split at he
      · next ha hb hc => cases he; have := iha h.lift ha; have := ihb h.lift hb; have := ihc h hc; simp only [total]; omega
      · cases he
  | listRec a b c iha ihb ihc =>
      intro Δ r s e' h he
      simp only [restrict] at he; split at he
      · next ha hb hc =>
          cases he; have := iha h ha; have := ihb h.lift.lift.lift hb; have := ihc h hc; have := restrict_typed hc
          simp only [total]; omega
      · cases he

theorem arrows_steps_le : ∀ (Δ : List IRTy) (B : IRTy), arrows.steps Δ B ≤ Δ.length + 1
  | [], _ => Nat.le_refl _
  | A :: Δ, B => by have := arrows_steps_le Δ (.arr A B); unfold_steps; simp only [List.length]; omega

theorem FjExpr.lams_steps_le : ∀ {Δ : List IRTy} {B : IRTy} (e : FjExpr Δ B), lams.steps e ≤ Δ.length + 1
  | [], _, _ => Nat.le_refl _
  | A :: Δ, B, e => by have := e.lam.lams_steps_le; unfold_steps; simp only [List.length]; omega

theorem FjExpr.lams_total {T : Nat} : ∀ {Δ : List IRTy} {B : IRTy} (e : FjExpr Δ B), (∀ A ∈ Δ, A.nodes ≤ T) →
    e.lams.total ≤ e.total + Δ.length * (T + 1)
  | [], _, _, _ => Nat.le_add_right _ _
  | A :: Δ, B, e, h => by
      have := e.lam.lams_total fun A h' => h A (.tail _ h'); have := h A (.head _)
      show e.lam.lams.total ≤ _; simp only [total, List.length, Nat.succ_mul] at *; omega

theorem arrows_nodes_le {T : Nat} : ∀ (Δ : List IRTy) (B : IRTy), (∀ A ∈ Δ, A.nodes ≤ T) →
    (arrows Δ B).nodes ≤ B.nodes + Δ.length * (T + 1)
  | [], _, _ => Nat.le_add_right _ _
  | A :: Δ, B, h => by
      have := arrows_nodes_le Δ (.arr A B) fun A h' => h A (.tail _ h'); have := h A (.head _)
      show (arrows Δ (.arr A B)).nodes ≤ _; simp only [IRTy.nodes, List.length, Nat.succ_mul] at *; omega

theorem Keep.mem {Δ Γ : List IRTy} (k : Keep Δ Γ) : ∀ A ∈ Δ, A ∈ Γ := by
  induction k with
  | nil => intro A h; exact h
  | keep k ih => intro A h; cases h with | head => exact .head _ | tail _ h => exact .tail _ (ih A h)
  | drop k ih => intro A h; exact .tail _ (ih A h)

/-- Applied to variables, a definition needs no type. -/
theorem Keep.apps_typed : ∀ {Δ Γ Θ : List IRTy} {B : IRTy} (k : Keep Δ Γ)
    (w : {A : IRTy} → IRMem Γ A → IRMem Θ A) (f : FjExpr Θ (arrows Δ B)), f.needsType = false →
      (k.apps w f).needsType = false
  | _, _, _, _, .nil, _, _, h => h
  | _, _, _, _, .keep _, _, _, _ => rfl
  | _, _, _, _, .drop k, w, f, h => k.apps_typed (fun m => w (.there m)) f h

theorem Keep.apps_steps_le : ∀ {Δ Γ Θ : List IRTy} {B : IRTy} (k : Keep Δ Γ)
    (w : {A : IRTy} → IRMem Γ A → IRMem Θ A) (f : FjExpr Θ (arrows Δ B)),
    apps.steps k w (fun _ => 0) f ≤ Γ.length + 1
  | _, _, _, _, .nil, _, _ => Nat.le_refl _
  | _, _, _, _, .keep k, w, f => by
      have := k.apps_steps_le (fun m => w (.there m)) f; unfold_steps; simp only [List.length]; omega
  | _, _, _, _, .drop k, w, f => by
      have := k.apps_steps_le (fun m => w (.there m)) f; unfold_steps; simp only [List.length]; omega

theorem Keep.apps_size {M : Nat} : ∀ {Δ Γ Θ : List IRTy} {B : IRTy} (k : Keep Δ Γ)
    (w : {A : IRTy} → IRMem Γ A → IRMem Θ A) (f : FjExpr Θ (arrows Δ B)),
    f.needsType = false → (∀ {A : IRTy} (m : IRMem Γ A), (w m).idx + 2 ≤ M) →
      (k.apps w f).size ≤ f.size + Γ.length * M ∧ (k.apps w f).total ≤ f.total + Γ.length * M
  | _, _, _, _, .nil, _, _, _, _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | _, _, _, B, .keep (Δ := Δ) (A := A) k, w, f, hf, h => by
      have := h .here; have ⟨h1, h2⟩ := k.apps_size (fun m => w (.there m)) f hf fun m => h (.there m)
      have h3 := k.apps_typed (fun m => w (.there m)) f hf
      simp only [apps, FjExpr.size, FjExpr.total, FjExpr.typed, h3, List.length, Nat.succ_mul]
      show _ ≤ FjExpr.size (A := arrows Δ (.arr A B)) f + _ ∧ _ ≤ FjExpr.total (A := arrows Δ (.arr A B)) f + _
      exact ⟨by omega, by omega⟩
  | _, _, _, _, .drop k, w, f, hf, h => by
      have ⟨h1, h2⟩ := k.apps_size (fun m => w (.there m)) f hf fun m => h (.there m)
      simp only [apps, List.length, Nat.succ_mul]; exact ⟨by omega, by omega⟩

/-- Giving a loop its definition takes time in proportion to the loop, without the loops inside it, and to the
    number of variables in scope. The definition is always found, so the loop is never left in place. -/
theorem FjExpr.define_le {T : Nat} {Γ : List IRTy} {A B : IRTy} (i : Nat) (body : FjExpr (A :: Γ) B)
    (hΓ : ∀ A ∈ Γ, A.nodes ≤ T) :
    define.steps i body ≤ 8 * body.size + 4 * Γ.length + 6 ∧
    (define i body).size ≤ 1 + Γ.length * (Γ.length + 1) ∧
    (define i body).total ≤ body.total + 2 * A.nodes + B.nodes + 3 + 2 * (Γ.length * (T + 1)) +
      Γ.length * (Γ.length + 1) := by
  have some : (body.restrict (PartRen.lift (Keep.of Γ (body.reads >>> 1)).2.find)).isSome := by
    refine body.restrict_isSome _ fun m hm => ?_
    cases m with
    | here => rfl
    | there m =>
        have := Keep.find_isSome (body.reads >>> 1) m (by rw [Nat.testBit_shiftRight, Nat.add_comm]; exact hm)
        show (((Keep.of Γ (body.reads >>> 1)).2.find m).map IRMem.there).isSome
        rw [Option.isSome_map]; exact this
  have h1 := body.reads_steps_le
  have h2 := Keep.of_steps_le Γ (body.reads >>> 1)
  unfold define; unfold_steps
  generalize Keep.of Γ (body.reads >>> 1) = k at *
  have h3 := body.restrict_steps_le _ _ k.2.find_near.lift
  have h4 := k.2.length_le
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp some
  have h5 := body.restrict_size k.2.find_near.lift hb
  have h6 := arrows_steps_le k.1 (.arr A B)
  have h7 := b.lam.lams_steps_le
  have h8 := k.2.apps_steps_le (fun m => m) (.named i b.lam.lams)
  have ⟨h9, h9'⟩ := k.2.apps_size (M := Γ.length + 1) (fun m => m) (.named i b.lam.lams) rfl fun m => Nat.succ_le_succ m.idx_lt
  have h10 := b.lam.lams_total fun A h => hΓ A (k.2.mem A h)
  have h12 := arrows_nodes_le k.1 (.arr A B) fun A h => hΓ A (k.2.mem A h)
  simp only [IRTy.nodes] at h12
  have h11 := Nat.mul_le_mul_right (T + 1) h4
  simp only [size, total] at h9 h9' h10
  simp only [hb]
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## The translation -/

theorem IRTy.withSteps_steps_le (A : IRTy) : withSteps.steps A ≤ A.nodes := by
  induction A <;> (unfold_steps; simp only [nodes]; omega)

theorem IRTy.withSteps_nodes_le (A : IRTy) : A.withSteps.nodes + 2 ≤ 3 * A.nodes := by
  induction A <;> simp only [nodes] <;> omega

theorem StepMode.ty_steps_le (m : StepMode) (A : IRTy) : ty.steps m A ≤ A.nodes + 1 := by
  have := A.withSteps_steps_le; cases m <;> (unfold_steps; omega)

theorem FjExpr.app2_steps_le {Γ : List IRTy} {A B C : IRTy} (f : FjExpr Γ (.arr A (.arr B C))) (a : FjExpr Γ A)
    (b : FjExpr Γ B) : app2.steps f a b ≤ 1 := Nat.le_refl _

theorem FjExpr.natOp_steps_le {Γ : List IRTy} (o : NatOp) (a b : FjExpr Γ .nat) : natOp.steps o a b ≤ 2 := Nat.le_refl _

theorem IRTy.hasFun_steps_le (A : IRTy) : hasFun.steps A ≤ A.nodes := by
  induction A with
  | unit | bool | nat | arr => unfold_steps; simp only [nodes]; omega
  | pair A B iha ihb | sum A B iha ihb =>
      unfold_steps; simp only [nodes]
      exact Nat.succ_le_succ (Nat.add_le_add iha (cond_le (Nat.zero_le _) ihb))
  | list A ih => exact Nat.succ_le_succ ih

theorem FjExpr.finished_steps_le {Γ : List IRTy} {A B : IRTy} (e : FjExpr Γ (.pair A B)) : finished?.steps e ≤ 3 := by
  cases e with
  | pair a b => cases a <;> exact Nat.le_refl _
  | _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem FjExpr.tickOf_steps_le {Γ : List IRTy} {A : IRTy} (n : Nat) (e : FjExpr Γ (.pair .nat A)) :
    tickOf.steps n e ≤ 2 := Nat.le_refl _

theorem FjExpr.bndOf_steps_le {Γ : List IRTy} {A B : IRTy} (e : FjExpr Γ (.pair .nat A))
    (k : FjExpr (A :: Γ) (.pair .nat B)) : bndOf.steps e k ≤ 2 := Nat.le_refl _

theorem FjExpr.useValue_steps_le {Γ : List IRTy} {A B : IRTy} (e : FjExpr Γ (.pair .nat A))
    (k : FjExpr (A :: Γ) (.pair .nat B)) : useValue.steps e k ≤ 6 := by
  unfold useValue.steps; have := e.finished_steps_le
  split
  · next n v _ => have := tickOf_steps_le n (.app (.lam k) v); omega
  · have := bndOf_steps_le e k; omega

theorem FjExpr.size_of_finished {Γ : List IRTy} {A : IRTy} {e : FjExpr Γ (.pair .nat A)} {n : Nat} {v : FjExpr Γ A}
    (h : e.finished? = some (n, v)) : e.size = v.size + 2 ∧ e.total = v.total + 2 := by
  rw [eq_of_finished h]; simp only [size, total]; exact ⟨by omega, by omega⟩

theorem FjExpr.useValue_size {Γ : List IRTy} {A B : IRTy} (e : FjExpr Γ (.pair .nat A))
    (k : FjExpr (A :: Γ) (.pair .nat B)) : (useValue e k).size ≤ e.size + k.size + 5 ∧
      (useValue e k).total ≤ e.total + k.total + 2 * A.nodes + 2 * B.nodes + 10 := by
  unfold useValue; split
  · next h =>
      have ⟨h1, h2⟩ := size_of_finished h; have h3 := (FjExpr.lam k).typed_le
      simp only [tickOf, app2, size, total, typed_app, typed_lib, StepLib.types, IRTy.nodes] at *
      exact ⟨by omega, by omega⟩
  · simp only [bndOf, app2, size, total, typed_app, typed_lib, StepLib.types]; exact ⟨by omega, by omega⟩

/-- `r` leads to a place among at most `w` variables, and finds it in at most `w * T` steps. -/
structure StepRen.Within {Δ Γ : List IRTy} (r : StepRen Δ Γ)
    (r_steps : {A : IRTy} → IRMem Γ A → (B : IRTy) → A.withSteps = B → Nat) (w T : Nat) : Prop where
  length : Δ.length ≤ w
  types : ∀ A ∈ Δ, A.nodes ≤ T
  steps : ∀ {A : IRTy} (m : IRMem Γ A) (B : IRTy) (h : A.withSteps = B), r_steps m B h ≤ w * T

section
variable {Δ Γ : List IRTy} {r : StepRen Δ Γ}
  {s : {A : IRTy} → IRMem Γ A → (B : IRTy) → A.withSteps = B → Nat} {w T : Nat}

theorem StepRen.Within.there {X : IRTy} (h : Within r s w T) (hT : X.nodes + 1 ≤ T) :
    Within (StepRen.there (X := X) r) (fun m B e => there.steps (X := X) r (fun m B e => s m B e) m B e) (w + 1) T where
  length := Nat.succ_le_succ h.length
  types := by
    intro A hA
    cases hA with
    | head => omega
    | tail _ hA => exact h.types A hA
  steps m B e := by have := h.steps m B e; unfold_steps; dsimp only; rw [Nat.succ_mul]; omega

/-- With `c` steps on the way, such as for the types in between. -/
theorem StepRen.Within.there' {X : IRTy} (c : Nat) (h : Within r s w T) (hT : c + X.nodes + 1 ≤ T) :
    Within (StepRen.there (X := X) r) (fun m B e => c + there.steps (X := X) r (fun m B e => s m B e) m B e) (w + 1) T where
  length := Nat.succ_le_succ h.length
  types := by
    intro A hA
    cases hA with
    | head => omega
    | tail _ hA => exact h.types A hA
  steps m B e := by have := h.steps m B e; unfold_steps; dsimp only; rw [Nat.succ_mul]; omega

theorem StepRen.Within.lift {X : IRTy} (h : Within r s w T) (hT : 3 * X.nodes + 1 ≤ T) :
    Within (StepRen.lift (X := X) r) (fun m B e => lift.steps (X := X) r (fun m B e => s m B e) m B e) (w + 1) T where
  length := Nat.succ_le_succ h.length
  types := by
    intro A hA
    cases hA with
    | head => have := X.withSteps_nodes_le; omega
    | tail _ hA => exact h.types A hA
  steps m B e := by
    have := X.withSteps_steps_le
    cases m with
    | here => unfold_steps; rw [Nat.succ_mul]; omega
    | there m => have := h.steps m B e; unfold_steps; dsimp only; rw [Nat.succ_mul]; omega

theorem StepRen.Within.lift' {X : IRTy} (c : Nat) (h : Within r s w T) (hT : c + 3 * X.nodes + 1 ≤ T) :
    Within (StepRen.lift (X := X) r) (fun m B e => c + lift.steps (X := X) r (fun m B e => s m B e) m B e) (w + 1) T where
  length := Nat.succ_le_succ h.length
  types := by
    intro A hA
    cases hA with
    | head => have := X.withSteps_nodes_le; omega
    | tail _ hA => exact h.types A hA
  steps m B e := by
    have := X.withSteps_steps_le
    cases m with
    | here => unfold_steps; rw [Nat.succ_mul]; omega
    | there m => have := h.steps m B e; unfold_steps; dsimp only; rw [Nat.succ_mul]; omega

theorem StepRen.Within.ren {Θ : List IRTy} (h : Within r s w T) (q : Ren Γ Θ) (hT : 1 ≤ T) :
    Within (fun m => r (q.get m)) (fun m B e => Ren.get.steps q m + s (q.get m) B e) (w + q.nodes) T where
  length := Nat.le_trans h.length (Nat.le_add_right _ _)
  types := h.types
  steps m B e := by
    have := h.steps (q.get m) B e; have := q.get_steps_le m; have := Nat.mul_le_mul_left q.nodes hT
    rw [Nat.add_mul]; omega
end

/-- A loop, given its definition and applied to `n`. -/
theorem FjExpr.loop_le {G T Q : Nat} (hQ : 20 * (G * T) + 20 * (G * G) + 30 * G + 30 ≤ Q) {Γ : List IRTy}
    {A B : IRTy} (hG : Γ.length ≤ G) (hΓ : ∀ A ∈ Γ, A.nodes ≤ T) (i : Nat) (body : FjExpr (A :: Γ) B) (n : FjExpr Γ A) :
    define.steps i body + 8 * ((define i body).app n).size + ((define i body).app n).total + 10 * G ≤
      8 * body.size + body.total + 8 * n.size + n.total + 3 * A.nodes + 2 * B.nodes + Q := by
  have ⟨h3, h4, h5⟩ := define_le i body hΓ
  have h1 : Γ.length * (Γ.length + 1) ≤ G * (G + 1) := Nat.mul_le_mul hG (Nat.succ_le_succ hG)
  have h2 : G * (G + 1) = G * G + G := Nat.mul_succ G G
  have h6 : Γ.length * (T + 1) ≤ G * (T + 1) := Nat.mul_le_mul_right _ hG
  have h7 : G * (T + 1) = G * T + G := Nat.mul_succ G T
  have h8 := (define i body).typed_le
  simp only [size, total, IRTy.nodes] at *
  omega

/-- The cost of the translation of `e`, together with the size of its result: at most `Q` for each node of `e`.
    A loop reads its translated body again, so the bound also pays for the size of what is left to read. -/
def StepExpr.TermCost (G T Q : Nat) {m : StepMode} {Γ : List IRTy} {A : IRTy} (e : StepExpr m Γ A) : Prop :=
  ∀ {Δ : List IRTy} (r : StepRen Δ Γ) (s : {A : IRTy} → IRMem Γ A → (B : IRTy) → A.withSteps = B → Nat) (w i : Nat),
    StepRen.Within r s w T → w + e.reach ≤ G → 8 * e.widest + 8 ≤ T →
      term.steps e r (fun m B h => s m B h) i + 8 * (e.term r i).1.size + (e.term r i).1.total ≤ e.nodes * Q

/-! The cases below unfold the same definitions, and not every case has all of them. -/

open Lean.Parser.Tactic in
local macro "open_types" loc:(location)? : tactic =>
  `(tactic| simp only [StepExpr.reach, StepExpr.widest, IRTy.nodes, IRTy.step] $[$loc]?)

local macro "open_term" : tactic =>
  `(tactic| simp only [StepExpr.term, StepExpr.nodes, Nat.succ_mul, Nat.add_mul, FjExpr.natOp, FjExpr.tickOf,
      FjExpr.app2, FjExpr.size, FjExpr.total])

open Lean.Parser.Tactic in
local macro "open_typed" loc:(location)? : tactic =>
  `(tactic| try simp only [StepMode.ty, IRTy.withSteps, IRTy.nodes, FjExpr.typed_var, FjExpr.typed_lib,
      FjExpr.typed_app, StepLib.types] $[$loc]?)

open Lean.Parser.Tactic in
local macro "open_size" loc:(location)? : tactic =>
  `(tactic| simp only [FjExpr.size, FjExpr.total, FjExpr.app2, IRMem.idx] $[$loc]?)

namespace StepExpr.TermCost

variable {G T Q : Nat} {Γ : List IRTy} {m : StepMode}

theorem natFun (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .value Γ (.arr A B)} {b : StepExpr .run (A :: .arr A B :: .nat :: Γ) B}
    {c : StepExpr .value Γ .nat}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) :
    TermCost G T Q (StepExpr.natFun a b c) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have nat : IRTy.withSteps.steps .nat = 1 := rfl
  have arr := (IRTy.arr A B).withSteps_steps_le
  simp only [IRTy.nodes] at arr
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 (h.there (X := .nat) (by open_typed; omega)) (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 (((((h.there (X := .nat) (by open_typed; omega)).lift (X := .nat) (by open_types; omega)).lift' (X := .arr A B)
    (IRTy.withSteps.steps .nat) (by open_types; omega)).lift' (X := A) (IRTy.withSteps.steps (.arr A B) + IRTy.withSteps.steps .nat) (by omega))) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  have h4 := FjExpr.loop_le (Q := Q - 40 * T) (G := G) (T := T) (by omega) (Nat.le_trans h.length (by omega)) h.types z.2
    (.natRec y.1 (.lam z.1) .v0) x.1
  open_size at h4 ⊢
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz h4 ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem listFun (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B C : IRTy} {a : StepExpr .value Γ (.arr B C)} {b : StepExpr .run (B :: .arr B C :: .list A :: A :: Γ) C}
    {c : StepExpr .value Γ (.list A)}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) :
    TermCost G T Q (StepExpr.listFun a b c) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have wC := C.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have nat : IRTy.withSteps.steps .nat = 1 := rfl
  have arr := (IRTy.arr B C).withSteps_steps_le
  simp only [IRTy.nodes] at arr
  have elem := A.withSteps_steps_le; have list := (IRTy.list A).withSteps_steps_le
  simp only [IRTy.nodes] at list
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 (h.there' (X := (IRTy.list A).withSteps) (IRTy.withSteps.steps (.list A))
    (by open_typed; omega)) (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 (((((h.there' (X := (IRTy.list A).withSteps) (IRTy.withSteps.steps (.list A))
    (by open_typed; omega)).lift' (X := A)
    (IRTy.withSteps.steps (.list A)) (by omega)).lift' (X := .list A) (IRTy.withSteps.steps A + IRTy.withSteps.steps (.list A))
    (by open_types; omega)).lift' (X := .arr B C) (IRTy.withSteps.steps (.list A) + (IRTy.withSteps.steps A + IRTy.withSteps.steps (.list A)))
    (by open_types; omega)).lift' (X := B)
    (IRTy.withSteps.steps (.arr B C) + (IRTy.withSteps.steps (.list A) + (IRTy.withSteps.steps A + IRTy.withSteps.steps (.list A)))) (by omega)) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  have h4 := FjExpr.loop_le (Q := Q - 40 * T) (G := G) (T := T) (by omega) (Nat.le_trans h.length (by omega)) h.types z.2
    (.listRec y.1 (.lam z.1) .v0) x.1
  open_size at h4 ⊢
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz h4 ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem natRec (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {B : IRTy} {a : StepExpr .run Γ B} {b : StepExpr .run (.pair .nat B :: .nat :: Γ) B}
    {c : StepExpr .value Γ .nat}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) :
    TermCost G T Q (StepExpr.natRec a b c) := by
  intro Δ r s w i h hG hw
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have nat : IRTy.withSteps.steps .nat = 1 := rfl
  have pair := (IRTy.pair .nat B).withSteps_steps_le
  simp only [IRTy.nodes] at pair
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 (h.there (X := .nat) (by open_typed; omega)) (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 (((h.there (X := .nat) (by open_typed; omega)).lift (X := .nat) (by open_types; omega)).lift' (X := .pair .nat B)
    (IRTy.withSteps.steps .nat) (by open_types; omega)) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  have h4 := FjExpr.loop_le (Q := Q - 40 * T) (G := G) (T := T) (by omega) (Nat.le_trans h.length (by omega)) h.types z.2
    (.natRec y.1 z.1 .v0) x.1
  open_size at h4 ⊢
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz h4 ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem listRec (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .run Γ B} {b : StepExpr .run (.pair .nat B :: .list A :: A :: Γ) B}
    {c : StepExpr .value Γ (.list A)}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) :
    TermCost G T Q (StepExpr.listRec a b c) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have nat : IRTy.withSteps.steps .nat = 1 := rfl
  have pair := (IRTy.pair .nat B).withSteps_steps_le
  simp only [IRTy.nodes] at pair
  have elem := A.withSteps_steps_le; have list := (IRTy.list A).withSteps_steps_le
  simp only [IRTy.nodes] at list
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 (h.there' (X := (IRTy.list A).withSteps) (IRTy.withSteps.steps (.list A))
    (by open_typed; omega)) (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 ((((h.there' (X := (IRTy.list A).withSteps) (IRTy.withSteps.steps (.list A))
    (by open_typed; omega)).lift' (X := A)
    (IRTy.withSteps.steps (.list A)) (by omega)).lift' (X := .list A) (IRTy.withSteps.steps A + IRTy.withSteps.steps (.list A))
    (by open_types; omega)).lift' (X := .pair .nat B) (IRTy.withSteps.steps (.list A) + (IRTy.withSteps.steps A + IRTy.withSteps.steps (.list A)))
    (by open_types; omega)) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  have h4 := FjExpr.loop_le (Q := Q - 40 * T) (G := G) (T := T) (by omega) (Nat.le_trans h.length (by omega)) h.types z.2
    (.listRec y.1 z.1 .v0) x.1
  open_size at h4 ⊢
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz h4 ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem natOp (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    (o : NatOp) {a b : StepExpr .value Γ .nat} (ha : TermCost G T Q a) (hb : TermCost G T Q b) :
    TermCost G T Q (StepExpr.natOp o a b) := by
  intro Δ r s w i h hG hw
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest
  open_types at hG hw na nb
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term r i = x at *
  have h2 := hb _ _ _ x.2 h (by omega) (by omega)
  generalize b.term _ x.2 = y at *
  clear ha hb
  have tx := x.1.typed_le; have ty := y.1.typed_le
  open_typed at tx ty ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem powRun (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {a b : StepExpr .value Γ .nat} (ha : TermCost G T Q a) (hb : TermCost G T Q b) :
    TermCost G T Q (StepExpr.powRun a b) := by
  intro Δ r s w i h hG hw
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest
  open_types at hG hw na nb
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term r i = x at *
  have h2 := hb _ _ _ x.2 h (by omega) (by omega)
  generalize b.term _ x.2 = y at *
  clear ha hb
  have tx := x.1.typed_le; have ty := y.1.typed_le
  open_typed at tx ty ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem pair (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .value Γ A} {b : StepExpr .value Γ B} (ha : TermCost G T Q a) (hb : TermCost G T Q b) :
    TermCost G T Q (StepExpr.pair a b) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest
  open_types at hG hw na nb
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term r i = x at *
  have h2 := hb _ _ _ x.2 h (by omega) (by omega)
  generalize b.term _ x.2 = y at *
  clear ha hb
  have tx := x.1.typed_le; have ty := y.1.typed_le
  open_typed at tx ty ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem cons (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A : IRTy} {a : StepExpr .value Γ A} {b : StepExpr .value Γ (.list A)} (ha : TermCost G T Q a) (hb : TermCost G T Q b) :
    TermCost G T Q (StepExpr.cons a b) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest
  open_types at hG hw na nb
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term r i = x at *
  have h2 := hb _ _ _ x.2 h (by omega) (by omega)
  generalize b.term _ x.2 = y at *
  clear ha hb
  have tx := x.1.typed_le; have ty := y.1.typed_le
  open_typed at tx ty ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem app (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .value Γ (.arr A B)} {b : StepExpr .value Γ A} (ha : TermCost G T Q a) (hb : TermCost G T Q b) :
    TermCost G T Q (StepExpr.app a b) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest
  open_types at hG hw na nb
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term r i = x at *
  have h2 := hb _ _ _ x.2 h (by omega) (by omega)
  generalize b.term _ x.2 = y at *
  clear ha hb
  have tx := x.1.typed_le; have ty := y.1.typed_le
  open_typed at tx ty ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem bnd (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .run Γ A} {b : StepExpr .run (A :: Γ) B} (ha : TermCost G T Q a) (hb : TermCost G T Q b) :
    TermCost G T Q (StepExpr.bnd a b) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest
  open_types at hG hw na nb
  have isRet : StepExpr.isRet.steps a ≤ 1 := by cases a <;> exact Nat.le_refl _
  have hasFun := A.hasFun_steps_le
  have cond := cond_le (b := a.isRet) hasFun (Nat.zero_le _)
  cases ret : a.isRet && A.hasFun
  case true =>
    unfold_steps; simp only [term, ret, ite_true]
    have h1 := hb _ _ _ i (h.lift (by omega)) (by omega) (by omega)
    simp only [nodes, Nat.succ_mul, Nat.add_mul]
    generalize b.term _ i = y at *
    have h2 := ha _ _ _ y.2 h (by omega) (by omega)
    generalize a.term r y.2 = x at *
    clear ha hb
    have ⟨_, _⟩ := x.1.useValue_size y.1
    open_typed at *
    use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.useValue_steps_le]
    try open_types at *
    omega
  case false =>
    unfold_steps; simp only [term, ret, Bool.false_eq_true, ite_false]
    have h1 := ha _ _ _ i h (by omega) (by omega)
    simp only [nodes, Nat.succ_mul, Nat.add_mul, FjExpr.bndOf, FjExpr.app2, FjExpr.size, FjExpr.total]
    generalize a.term r i = x at *
    have h2 := hb _ _ _ x.2 (h.lift (by omega)) (by omega) (by omega)
    generalize b.term _ x.2 = y at *
    clear ha hb
    have tx := x.1.typed_le; have ty := y.1.typed_le
    open_typed at tx ty ⊢
    use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.bndOf_steps_le]
    try open_types at *
    omega

theorem ite (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A : IRTy} {a : StepExpr .value Γ .bool} {b c : StepExpr .run Γ A}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) : TermCost G T Q (StepExpr.ite a b c) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term r i = x at *
  have h2 := hb _ _ _ x.2 h (by omega) (by omega)
  generalize b.term _ x.2 = y at *
  have h3 := hc _ _ _ y.2 h (by omega) (by omega)
  generalize c.term _ y.2 = z at *
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem sumCase (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B C : IRTy} {a : StepExpr .run (A :: Γ) C} {b : StepExpr .run (B :: Γ) C} {c : StepExpr .value Γ (.sum A B)}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) : TermCost G T Q (StepExpr.sumCase a b c) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have wC := C.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 (h.lift (by omega)) (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 (h.lift (by omega)) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem natCase (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A : IRTy} {a : StepExpr .run Γ A} {b : StepExpr .run (.nat :: Γ) A}
    {c : StepExpr .value Γ .nat}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) : TermCost G T Q (StepExpr.natCase a b c) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have nat : IRTy.withSteps.steps .nat = 1 := rfl
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 h (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 ((h.lift (X := .nat) (by open_types; omega)).there' (X := .pair .nat A.withSteps)
    (IRTy.withSteps.steps .nat + StepMode.ty.steps .run A) (by have := StepMode.run.ty_steps_le A; simp only [IRTy.nodes]; omega)) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem listCase (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .run Γ B} {b : StepExpr .run (.list A :: A :: Γ) B} {c : StepExpr .value Γ (.list A)}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) : TermCost G T Q (StepExpr.listCase a b c) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have elem := A.withSteps_steps_le; have list := (IRTy.list A).withSteps_steps_le
  simp only [IRTy.nodes] at list
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 h (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 (((h.lift (X := A) (by omega)).lift' (X := .list A) (IRTy.withSteps.steps A)
    (by open_types; omega)).there' (X := .pair .nat B.withSteps)
    (IRTy.withSteps.steps (.list A) + IRTy.withSteps.steps A + StepMode.ty.steps .run B)
    (by have := StepMode.run.ty_steps_le B; simp only [IRTy.nodes]; omega)) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem var (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A : IRTy} (m : IRMem Γ A) : TermCost G T Q (StepExpr.var m) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have h1 := h.steps m (StepMode.value.ty _) rfl
  have h2 := (r m (StepMode.value.ty _) rfl).idx_lt
  have h3 := h.length
  simp only [reach, widest] at hG hw
  have h4 : w * T ≤ G * T := Nat.mul_le_mul_right _ (by omega)
  unfold_steps; open_term
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem unitLit (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    : TermCost G T Q (StepExpr.unitLit : StepExpr .value Γ .unit) := by
  intro Δ r s w i h hG hw
  open_types at hG hw
  unfold_steps; open_term
  open_typed at  ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem bLit (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    (b : Bool) : TermCost G T Q (StepExpr.bLit b : StepExpr .value Γ .bool) := by
  intro Δ r s w i h hG hw
  open_types at hG hw
  unfold_steps; open_term
  open_typed at  ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem nLit (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    (n : Nat) : TermCost G T Q (StepExpr.nLit n : StepExpr .value Γ .nat) := by
  intro Δ r s w i h hG hw
  open_types at hG hw
  unfold_steps; open_term
  open_typed at  ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem nil (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A : IRTy} : TermCost G T Q (StepExpr.nil : StepExpr .value Γ (.list A)) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  open_types at hG hw
  unfold_steps; open_term
  open_typed at  ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem succ (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {a : StepExpr .value Γ .nat} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.succ a) := by
  intro Δ r s w i h hG hw
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem fst (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .value Γ (.pair A B)} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.fst a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem snd (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .value Γ (.pair A B)} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.snd a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem inl (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .value Γ A} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.inl (B := B) a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem inr (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .value Γ B} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.inr (A := A) a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem ret (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    (n : Nat) {A : IRTy} {a : StepExpr .value Γ A} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.ret n a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem ofPair (_hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A : IRTy} {a : StepExpr .value Γ (.pair .nat A)} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.ofPair a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem tick (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    (n : Nat) {A : IRTy} {a : StepExpr .run Γ A} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.tick n a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem lam (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {A B : IRTy} {a : StepExpr .run (A :: Γ) B} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.lam a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i (h.lift (by omega)) (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem ren (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {Δ : List IRTy} {A : IRTy} (q : Ren Δ Γ) {a : StepExpr m Γ A} (ha : TermCost G T Q a) : TermCost G T Q (StepExpr.ren q a) := by
  intro Δ r s w i h hG hw
  have wA := A.withSteps_nodes_le
  have na := a.nodes_le_widest
  open_types at hG hw na
  have h1 := ha _ _ _ i (h.ren q (by omega)) (by omega) (by omega)
  unfold_steps; open_term
  generalize a.term _ i = x at *
  clear ha
  have tx := x.1.typed_le
  open_typed at tx ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem stopFold (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q)
    {B : IRTy} {a : StepExpr .run Γ B} {b : StepExpr .run (.nat :: Γ) B.step}
    {c : StepExpr .value Γ .nat}
    (ha : TermCost G T Q a) (hb : TermCost G T Q b) (hc : TermCost G T Q c) :
    TermCost G T Q (StepExpr.stopFold a b c) := by
  intro Δ r s w i h hG hw
  have wB := B.withSteps_nodes_le
  have na := a.nodes_le_widest; have nb := b.nodes_le_widest; have nc := c.nodes_le_widest
  open_types at hG hw na nb nc
  have nat : IRTy.withSteps.steps .nat = 1 := rfl
  have pair := (IRTy.pair .nat B).withSteps_steps_le
  simp only [IRTy.nodes] at pair
  have h1 := hc _ _ _ i h (by omega) (by omega)
  unfold_steps; open_term
  generalize c.term r i = x at *
  have h2 := ha _ _ _ x.2 (h.there (X := .nat) (by open_typed; omega)) (by omega) (by omega)
  generalize a.term _ x.2 = y at *
  have h3 := hb _ _ _ y.2 ((h.there (X := .nat) (by open_typed; omega)).lift (X := .nat) (by open_types; omega)) (by omega) (by omega)
  generalize b.term _ y.2 = z at *
  have h4 := FjExpr.loop_le (Q := Q - 40 * T) (G := G) (T := T) (by omega) (Nat.le_trans h.length (by omega)) h.types z.2
    (.app2 (.app2 (.lib (.stopFold _)) y.1 (.lam z.1)) .v0 (.nLit 1000000)) x.1
  open_size at h4 ⊢
  clear ha hb hc
  have tx := x.1.typed_le; have ty := y.1.typed_le; have tz := z.1.typed_le
  open_typed at tx ty tz h4 ⊢
  use_bounds [StepMode.ty_steps_le, IRTy.step_steps_le, IRTy.withSteps_steps_le, FjExpr.app2_steps_le, FjExpr.natOp_steps_le,
    FjExpr.tickOf_steps_le, FjExpr.bndOf_steps_le]
  try open_types at *
  omega

theorem all (hT : 8 ≤ T) (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q) {A : IRTy}
    (e : StepExpr m Γ A) : TermCost G T Q e := by
  induction e with
  | var x => exact var hT hQ x
  | unitLit => exact unitLit hT hQ
  | bLit b => exact bLit hT hQ b
  | nLit n => exact nLit hT hQ n
  | nil => exact nil hT hQ
  | succ _ h => exact succ hT hQ h
  | fst _ h => exact fst hT hQ h
  | snd _ h => exact snd hT hQ h
  | inl _ h => exact inl hT hQ h
  | inr _ h => exact inr hT hQ h
  | lam _ h => exact lam hT hQ h
  | ret n _ h => exact ret hT hQ n h
  | ofPair _ h => exact ofPair hT hQ h
  | tick n _ h => exact tick hT hQ n h
  | ren q _ h => exact ren hT hQ q h
  | natOp o _ _ ha hb => exact natOp hT hQ o ha hb
  | powRun _ _ ha hb => exact powRun hT hQ ha hb
  | pair _ _ ha hb => exact pair hT hQ ha hb
  | cons _ _ ha hb => exact cons hT hQ ha hb
  | app _ _ ha hb => exact app hT hQ ha hb
  | bnd _ _ ha hb => exact bnd hT hQ ha hb
  | ite _ _ _ ha hb hc => exact ite hT hQ ha hb hc
  | natCase _ _ _ ha hb hc => exact natCase hT hQ ha hb hc
  | sumCase _ _ _ ha hb hc => exact sumCase hT hQ ha hb hc
  | listCase _ _ _ ha hb hc => exact listCase hT hQ ha hb hc
  | natFun _ _ _ ha hb hc => exact natFun hT hQ ha hb hc
  | listFun _ _ _ ha hb hc => exact listFun hT hQ ha hb hc
  | natRec _ _ _ ha hb hc => exact natRec hT hQ ha hb hc
  | listRec _ _ _ ha hb hc => exact listRec hT hQ ha hb hc
  | stopFold _ _ _ ha hb hc => exact stopFold hT hQ ha hb hc

end StepExpr.TermCost

theorem StepExpr.term_steps_le {G T Q : Nat} (hT : 8 ≤ T)
    (hQ : 20 * (G * T) + 20 * (G * G) + 40 * G + 40 * T + 80 ≤ Q) {m : StepMode} {Γ : List IRTy} {A : IRTy}
    (e : StepExpr m Γ A) {Δ : List IRTy} (r : StepRen Δ Γ)
    (s : {A : IRTy} → IRMem Γ A → (B : IRTy) → A.withSteps = B → Nat) (w i : Nat) (h : StepRen.Within r s w T)
    (hG : w + e.reach ≤ G) (hw : 8 * e.widest + 8 ≤ T) : term.steps e r (fun m B h => s m B h) i ≤ e.nodes * Q :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (TermCost.all hT hQ e r s w i h hG hw)

end Feijoa.Extract
