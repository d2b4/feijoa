import Feijoa.Cost.DemandVisits
import Feijoa.Extract.CoreIR.DemandSound

/-!
# The program that the pass gives is at most as large as its steps allow (`Feijoa.Cost.DemandSize`, issue #631)

`IRExpr.optDemand` may write a small value at several places, and puts functions around values that several branches use.
`IRExpr.optDemand_nodes_le` bounds the program that comes out: with `IRExpr.optDemand_steps_le`, a chain of values that each
use the one before twice does not double it at each level.
-/

namespace Feijoa.Extract

theorem IRExpr.rename_nodes {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) : ∀ {Δ : List IRTy} (r : IRRen Δ Γ),
    (e.rename r).nodes = e.nodes := by
  induction e <;> intro Δ r <;> simp only [rename, nodes, *]

namespace Places

/-- The expressions that may be copied have at most seven nodes. -/
def Light {Γ Δ : List IRTy} : Places Γ Δ → Prop
  | .nil => True
  | .here _ ρ | .wait _ _ _ _ _ ρ | .absent ρ => ρ.Light
  | .copy e ρ => e.nodes ≤ 7 ∧ ρ.Light

theorem Light.shift {Γ Δ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} (h : ρ.Light) : (ρ.shift (X := X)).Light := by
  induction ρ with
  | nil => trivial
  | here _ _ ih | wait _ _ _ _ _ _ ih | absent _ ih => exact ih h
  | copy e ρ ih => exact ⟨Nat.le_trans (Nat.le_of_eq (e.rename_nodes _)) h.1, ih h.2⟩

theorem Light.lift {Γ Δ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} (h : ρ.Light) : (ρ.lift (X := X)).Light := h.shift

theorem Light.absent {Γ Δ : List IRTy} {X : IRTy} {ρ : Places Γ Δ} (h : ρ.Light) : (Places.absent (A := X) ρ).Light := h

theorem Light.id : ∀ {Γ : List IRTy}, (Places.id : Places Γ Γ).Light
  | [] => trivial
  | _ :: _ => Light.id.lift

theorem Light.tail {Γ Δ : List IRTy} {X : IRTy} {ρ : Places (X :: Γ) Δ} (h : ρ.Light) : ρ.tail.Light := by
  cases ρ <;> first | exact h.2 | exact h

theorem Light.drop {Γ Γ' Δ : List IRTy} (w : Skip Γ Γ') : ∀ {ρ : Places Γ Δ}, ρ.Light → (ρ.drop w).Light := by
  induction w with
  | stay => exact fun h => h
  | next w ih => exact fun h => ih h.tail

theorem Light.give {Γ Δ : List IRTy} {A : IRTy} (r : IRMem Γ A) (m : IRMem Δ A) : ∀ {ρ : Places Γ Δ}, ρ.Light →
    (ρ.give r m).Light := by
  induction r with
  | here => intro ρ h; cases ρ <;> exact h
  | there r ih =>
      intro ρ h
      cases ρ with
      | copy => exact ⟨h.1, ih m h.2⟩
      | here | wait | absent => exact ih (ρ := _) m h

/-- What one variable stands for is light too. -/
def Found.Light {Δ : List IRTy} {A : IRTy} : Found Δ A → Prop
  | .wait _ _ ρ => ρ.Light
  | .copy e => e.nodes ≤ 7
  | _ => True

theorem Light.find {Γ Δ : List IRTy} {A : IRTy} (m : IRMem Γ A) : ∀ {ρ : Places Γ Δ}, ρ.Light → (ρ.find m).Light := by
  induction m with
  | here =>
      intro ρ h
      cases ρ with
      | here | absent => trivial
      | wait e u w _ _ ρ => exact Light.drop w h
      | copy => exact h.1
  | there m ih => exact fun h => ih h.tail

def Pick.Light {Γ Δ : List IRTy} : Pick Γ Δ → Prop
  | .val _ _ ρ' ρ | .fn _ _ ρ' ρ => ρ'.Light ∧ ρ.Light
  | .small e ρ => e.nodes ≤ 7 ∧ ρ.Light

theorem Pick.Light.map {Γ Γ₂ Δ : List IRTy} (f : {Y : IRTy} → Places Γ (Y :: Δ) → Places Γ₂ (Y :: Δ))
    (hf : ∀ {Y : IRTy} {ρ : Places Γ (Y :: Δ)}, ρ.Light → (f ρ).Light) {p : Pick Γ Δ} (h : p.Light) : (p.map f).Light := by
  cases p <;> exact ⟨h.1, hf h.2⟩

theorem Light.pick {Γ Δ : List IRTy} {now : Bool} {ρ : Places Γ Δ} : ∀ {i : Nat} {p : Pick Γ Δ}, ρ.Light → ρ.pick now i = some p →
    p.Light := by
  induction ρ with
  | nil => intro i p _ hp; cases i <;> cases hp
  | here m ρ ih =>
      intro i p h hp
      cases i with
      | zero => cases hp
      | succ i =>
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact .map (Γ₂ := _ :: _) (fun ρ => .here (.there m) ρ) (by intro _ _ h; exact h) (ih h hq)
  | absent ρ ih =>
      intro i p h hp
      cases i with
      | zero => cases hp
      | succ i =>
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact .map (Γ₂ := _ :: _) (fun ρ => .absent ρ) (by intro _ _ h; exact h) (ih h hq)
  | wait e u w us su ρ ih =>
      intro i p h hp
      cases i with
      | zero =>
          unfold Places.pick at hp
          cases now <;> cases hp
          · exact ⟨Light.drop w h, by show 3 ≤ 7; decide, Light.shift (ρ := ρ) h⟩
          · exact ⟨Light.drop w h, Light.shift (ρ := ρ) h⟩
      | succ i =>
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact .map (Γ₂ := _ :: _) (fun ρ => .wait e u w us su ρ) (by intro _ _ h; exact h) (ih h hq)
  | copy e ρ ih =>
      intro i p h hp
      cases i with
      | zero => cases hp; exact ⟨h.1, h.2.shift⟩
      | succ i =>
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
          exact .map (Γ₂ := _ :: _) (fun ρ => .copy e.weaken1 ρ)
            (by intro _ _ h'; exact ⟨Nat.le_trans (Nat.le_of_eq (e.rename_nodes _)) h.1, h'⟩) (ih h.2 hq)

end Places

/-- The copy of a small expression has at most `2 ^ (n + 1) - 1` nodes. -/
theorem IRExpr.small?_nodes {Γ Δ : List IRTy} (ρ : Places Γ Δ) : ∀ (n : Nat) {A : IRTy} (e : IRExpr Γ A) {e' : IRExpr Δ A},
    e.small? ρ n = some e' → e'.nodes + 1 ≤ 2 ^ (n + 1) := by
  intro n
  have one : ∀ n, 1 + 1 ≤ 2 ^ (n + 1) := fun n => by have := Nat.one_le_two_pow (n := n); rw [Nat.pow_succ]; omega
  induction n with
  | zero =>
      intro A e e' h
      cases e with
      | var m => unfold small? at h; split at h <;> cases h; exact one 0
      | unitLit | bLit | nLit | nil => cases h; exact one 0
      | _ => cases h
  | succ n ih =>
      intro A e e' h
      have two : ∀ {a b : Nat}, a + 1 ≤ 2 ^ (n + 1) → b + 1 ≤ 2 ^ (n + 1) → a + b + 1 + 1 ≤ 2 ^ (n + 1 + 1) := by
        intro a b h1 h2; rw [Nat.pow_succ 2 (n + 1)]; omega
      have up : ∀ {a : Nat}, a + 1 ≤ 2 ^ (n + 1) → a + 1 + 1 ≤ 2 ^ (n + 1 + 1) := by
        intro a h1; have := one n; rw [Nat.pow_succ 2 (n + 1)]; omega
      cases e with
      | var m => unfold small? at h; split at h <;> cases h; exact one _
      | unitLit | bLit | nLit | nil => cases h; exact one _
      | succ | fst | snd | inl | inr => obtain ⟨a, ha, rfl⟩ := Places.optMap_some h; exact up (ih _ ha)
      | natOp | pair | cons =>
          obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, rfl⟩ := Places.optMap_some h
          exact two (ih _ ha) (ih _ hb)
      | _ => cases h

theorem Places.Light.bind {Γ Γ' Δ : List IRTy} {A : IRTy} {ρ : Places Γ Δ} (e : IRExpr Γ' A) (u : Uses) (w : Skip Γ Γ')
    (h : ρ.Light) : (ρ.bind e u w).Light := by
  unfold Places.bind
  split
  · exact h
  · next e' he => obtain ⟨m, _, hm⟩ := Places.optMap_some he; have := (h.drop w).find m; rw [hm] at this; exact ⟨this, h⟩
  · split
    · next he => exact ⟨Nat.le_of_succ_le_succ (IRExpr.small?_nodes _ 2 _ he), h⟩
    · exact h

theorem Then.close_nodes {Γ Δ : List IRTy} {A C : IRTy} (k : Then Γ A C) : ∀ {e : IRExpr Δ A} {e' : IRExpr Δ C},
    k.close e = some e' → e'.nodes + 1 ≤ e.nodes + close.steps k e := by
  induction k with
  | done => intro e e' h; cases h; exact Nat.le_refl _
  | fst k ih =>
      intro e e' h; have := ih (e := .fst e) h
      show _ ≤ e.nodes + (close.steps k (.fst e) + 1)
      simp only [IRExpr.nodes] at this; omega
  | snd k ih =>
      intro e e' h; have := ih (e := .snd e) h
      show _ ≤ e.nodes + (close.steps k (.snd e) + 1)
      simp only [IRExpr.nodes] at this; omega
  | arg | stop => intro e e' h; cases h

theorem IRExpr.lamBody?_nodes {Γ : List IRTy} {A B : IRTy} {e : IRExpr Γ (.arr A B)} {b : IRExpr (A :: Γ) B}
    (h : e.lamBody? = some b) : e.nodes = b.nodes + 1 := by cases e <;> cases h; rfl

theorem IRExpr.listFoldFun?_nodes {Γ : List IRTy} {A B : IRTy} (z : IRExpr Γ B) (c : IRExpr (B :: .list A :: A :: Γ) B)
    (xs : IRExpr Γ (.list A)) : (listFoldFun? z c xs).nodes ≤ z.nodes + c.nodes + xs.nodes + 1 := by
  unfold listFoldFun?
  split
  · split
    · next h => have := lamBody?_nodes h; simp only [nodes]; omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- A program has at most eight nodes for each step that the walk took for it. -/
def Sized (go : Rec) (gs : RecSteps) : Prop :=
  ∀ {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} {u : Uses} {e : IRExpr Γ A} {k : Then Γ A C} {r : IRExpr Δ C}, ρ.Light →
    go ρ u e k = some r → r.nodes ≤ 8 * gs ρ u e k

theorem optBind_steps_some {α β : Type} {o : Option α} {a : α} (f : α → Option β) (t : α → Nat) (h : o = some a) :
    optBind.steps o f t = t a + 1 := by rw [h]; rfl

theorem Sized.at {go : Rec} {gs : RecSteps} (hg : Sized go gs) {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} {u : Uses}
    {e : IRExpr Γ A} {k : Then Γ A C} {r : IRExpr Δ C} (hρ : ρ.Light) (h : go ρ u e k = some r) : r.nodes ≤ 8 * gs ρ u e k :=
  hg hρ h

section
variable {go : Rec} {gs : RecSteps} (hg : Sized go gs) {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} (hρ : ρ.Light)
include hg hρ

theorem IRExpr.build_size {u : Uses} {e : IRExpr Γ A} {k : Then Γ A C} {r : IRExpr Δ C} (h : e.build go ρ u k = some r) :
    r.nodes ≤ 8 * build.steps go gs ρ u e k := by
  cases e with
  | var m =>
      have hf := hρ.find m
      revert h
      unfold build build.steps
      dsimp only
      generalize ρ.find m = f at hf
      cases f with
      | here m => intro h; have := k.close_nodes h; simp only [nodes] at this; dsimp only; omega
      | copy e => intro h; have := k.close_nodes h; have : e.nodes ≤ 7 := hf; dsimp only; omega
      | absent => intro h; cases h
      | wait e u ρ' =>
          intro h
          obtain ⟨a, ha, h⟩ := Places.optBind_some h
          have h1 := hg.at hf ha; have h2 := k.close_nodes h
          dsimp only; rw [optBind_steps_some _ _ ha]; omega
  | unitLit | bLit | nLit | nil =>
      have := k.close_nodes h; simp only [nodes] at this; unfold build.steps; dsimp only; omega
  | succ | inl | inr | fst | snd =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h
      have h1 := hg.at hρ ha; have h2 := k.close_nodes h
      simp only [nodes] at h2
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha]; omega
  | natOp | cons | pair | app =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h
      have h1 := hg.at hρ ha; have h2 := hg.at hρ hb; have h3 := k.close_nodes h
      simp only [nodes] at h3
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb]; omega
  | ite | natCase | sumCase | listCase =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h
      obtain ⟨c, hc, h⟩ := Places.optBind_some h; cases h
      have h1 := hg.at (by first | exact hρ | exact hρ.lift) ha
      have h2 := hg.at (by first | exact hρ | exact hρ.lift | exact hρ.lift.lift) hb
      have h3 := hg.at hρ hc
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb, optBind_steps_some _ _ hc]
      simp only [nodes]; omega
  | natFoldFun | natFoldStop | listFoldFun | listFoldStop =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h
      obtain ⟨c, hc, h⟩ := Places.optBind_some h
      have h1 := hg.at hρ ha
      have h2 := hg.at (by first | exact hρ.lift | exact hρ.lift.lift | exact hρ.lift.lift.lift | exact hρ.lift.lift.lift.lift) hb
      have h3 := hg.at hρ hc
      have h4 := k.close_nodes h
      simp only [nodes] at h4
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb, optBind_steps_some _ _ hc]
      omega
  | lam =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h
      have h1 := hg.at hρ.lift ha; have h2 := k.close_nodes h
      simp only [nodes] at h2
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha]; omega
  | letIn =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h; cases h
      have h1 := hg.at hρ ha; have h2 := hg.at hρ.lift hb
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb]
      simp only [nodes]; omega
  | natFold z s n =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h
      have h1 := hg.at hρ ha; have h2 := hg.at hρ hb
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb]
      cases hs : u.b.stops 1 1 with
      | true =>
          rw [ite_eq_left hs] at h
          obtain ⟨c, hc, h⟩ := Places.optBind_some h
          have h3 := hg.at hρ.lift.absent hc; have h4 := k.close_nodes h
          simp only [nodes] at h4
          simp only [↓reduceIte]; rw [optBind_steps_some _ _ hc]; omega
      | false =>
          rw [ite_eq_right (by rw [hs]; exact Bool.noConfusion)] at h
          obtain ⟨c, hc, h⟩ := Places.optBind_some h
          have h3 := hg.at hρ.lift.lift hc; have h4 := k.close_nodes h
          simp only [nodes] at h4
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [optBind_steps_some _ _ hc]; omega
  | listFold z c xs =>
      obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h
      have h1 := hg.at hρ ha; have h2 := hg.at hρ hb
      unfold build.steps; dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb]
      cases hs : !u.b.isFn && u.b.stops 1 1 with
      | true =>
          rw [ite_eq_left hs] at h
          obtain ⟨c, hc, h⟩ := Places.optBind_some h
          have h3 := hg.at hρ.lift.lift.absent hc; have h4 := k.close_nodes h
          simp only [nodes] at h4
          simp only [↓reduceIte]; rw [optBind_steps_some _ _ hc]; omega
      | false =>
          rw [ite_eq_right (by rw [hs]; exact Bool.noConfusion)] at h
          obtain ⟨c, hc, h⟩ := Places.optBind_some h
          have h3 := hg.at hρ.lift.lift.lift hc; have h4 := k.close_nodes h
          have h5 := listFoldFun?_nodes a c b
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [optBind_steps_some _ _ hc]; omega

theorem IRExpr.goOn_size {B : IRTy} {u : Uses} {e : IRExpr Γ A} {m : IRMem Γ B} {k : Then Γ A B} {r : IRExpr Δ B.step}
    (h : e.goOn go ρ u m k = some r) : r.nodes ≤ 8 * goOn.steps go gs ρ u e m k := by
  obtain ⟨a, ha, h⟩ := Places.optBind_some h
  have h1 := hg.at ((hρ.shift (X := B)).give m .here) ha
  unfold goOn.steps; rw [optBind_steps_some _ _ ha]
  split at h <;> cases h <;> simp only [nodes] at h1 ⊢ <;> omega

theorem IRExpr.settle_size {u : Uses} {e : IRExpr Γ A} {k : Then Γ A C} {r : IRExpr Δ C} (h : e.settle go ρ u k = some r) :
    r.nodes ≤ 8 * settle.steps go gs ρ u e k := by
  revert h
  unfold settle settle.steps
  have up : ∀ {x y : Nat}, r.nodes ≤ 8 * y → r.nodes ≤ 8 * (x + y + 1) := by omega
  cases ρ.sweep u.toSweep 0 none with
  | none => exact fun h => up (IRExpr.build_size hg hρ h)
  | some x =>
      obtain ⟨i, now⟩ := x
      dsimp only
      cases hp : ρ.pick now i with
      | none => intro h; cases h
      | some p =>
          have hl := hρ.pick hp
          cases p with
          | small v ρ =>
              intro h
              obtain ⟨a, ha, h⟩ := Places.optBind_some h; cases h
              have h1 := hg.at hl.2 ha; have h2 : v.nodes ≤ 7 := hl.1
              dsimp only; rw [optBind_steps_some _ _ ha]; simp only [nodes]; omega
          | val v uv ρ' ρ =>
              intro h
              obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h; cases h
              have h1 := hg.at hl.1 ha; have h2 := hg.at hl.2 hb
              dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb]; simp only [nodes]; omega
          | fn v uv ρ' ρ =>
              intro h
              obtain ⟨a, ha, h⟩ := Places.optBind_some h; obtain ⟨b, hb, h⟩ := Places.optBind_some h; cases h
              have h1 := hg.at hl.1.shift ha; have h2 := hg.at hl.2 hb
              dsimp only; rw [optBind_steps_some _ _ ha, optBind_steps_some _ _ hb]; simp only [nodes]; omega

theorem IRExpr.node_size {u : Uses} {e : IRExpr Γ A} {k : Then Γ A C} {r : IRExpr Δ C} (h : e.node go ρ u k = some r) :
    r.nodes ≤ 8 * node.steps go gs ρ u e k := by
  revert h
  unfold node node.steps
  have up : ∀ {n x y : Nat}, n ≤ 8 * y → n ≤ 8 * (x + y + 1) := by omega
  have up2 : ∀ {n x y z w : Nat}, n ≤ 8 * z → n ≤ 8 * (x + (w + (y + z)) + 1) := by omega
  have up3 : ∀ {n x y z w v : Nat}, n ≤ 8 * z → n ≤ 8 * (x + (v + (y + (z + w))) + 1) := by omega
  cases k.stop? with
  | none => exact fun h => up (IRExpr.settle_size hg hρ h)
  | some x =>
      obtain ⟨B, m, k', hC⟩ := x
      subst hC
      dsimp only
      cases ρ.reaches u.used m.idx with
      | true =>
          cases ρ.splits u m.idx with
          | true => simp only [↓reduceIte]; exact fun h => up2 (IRExpr.settle_size hg hρ h)
          | false =>
              intro h
              obtain ⟨a, ha, rfl⟩ := Places.optMap_some h
              simp only [↓reduceIte, Bool.false_eq_true]; exact up3 (IRExpr.goOn_size hg hρ ha)
      | false =>
          intro h
          obtain ⟨a, ha, rfl⟩ := Places.optMap_some h
          have := hg.at hρ ha
          simp only [↓reduceIte, Bool.false_eq_true, nodes]; omega

end

theorem IRExpr.place_size (n : Nat) : Sized (place n) (place.steps n) := by
  induction n with
  | zero => intro Γ Δ A C ρ u e k r _ h; cases h
  | succ n ih =>
      intro Γ Δ A C ρ u e k r hρ h
      have up : ∀ {x y : Nat}, r.nodes ≤ 8 * y → r.nodes ≤ 8 * (x + y + 1) := by omega
      have up0 : ∀ {y : Nat}, r.nodes ≤ 8 * y → r.nodes ≤ 8 * (y + 1) := by omega
      cases e with
      | letIn a b => exact up (ih.at (hρ.bind a u.a .stay) h)
      | fst p | snd p => exact up0 (ih.at hρ h)
      | pair a b =>
          cases k with
          | fst k | snd k => exact up0 (ih.at hρ h)
          | done | stop => exact up0 (IRExpr.node_size ih hρ h)
      | lam b =>
          cases k with
          | arg a w k => exact up (ih.at (hρ.bind a u.a w) h)
          | done | stop => exact up0 (IRExpr.node_size ih hρ h)
      | app f a =>
          have h : (if f.takes = 0 then _ else _) = some r := h
          show _ ≤ 8 * (_ + (if f.takes = 0 then _ else _) + 1)
          by_cases h0 : f.takes = 0
          · rw [ite_eq_left h0] at h ⊢; exact up (IRExpr.node_size ih hρ h)
          · rw [ite_eq_right h0] at h ⊢; exact up (ih.at hρ h)
      | _ => exact up0 (IRExpr.node_size ih hρ h)

theorem IRExpr.place_nodes (n : Nat) {Γ Δ : List IRTy} {A C : IRTy} {ρ : Places Γ Δ} {u : Uses} {e : IRExpr Γ A}
    {k : Then Γ A C} {r : IRExpr Δ C} (hρ : ρ.Light) (h : e.place n ρ u k = some r) : r.nodes ≤ 8 * place.steps n ρ u e k :=
  IRExpr.place_size n hρ h

/-- The new program has at most eight nodes for each step of the pass, and so at most `8800 * (height + 1)` for each node of the
    old one. -/
theorem IRExpr.optDemand_nodes_le {A : IRTy} (e : IRExpr [] A) : e.optDemand.nodes ≤ 8800 * (e.height + 1) * e.nodes := by
  have h1 := e.optDemand_steps_le
  have h2 : e.optDemand.nodes ≤ 8 * optDemand.steps e := by
    have h3 := e.nodes_steps
    unfold optDemand optDemand.steps placeAll.steps
    cases h : e.placeAll with
    | none => dsimp only; omega
    | some r =>
        have h : e.place (1100 * ((5 * e.nodes + 1) * e.nodes)) .id (e.usesIn []) .done = some r := h
        have := IRExpr.place_nodes _ Places.Light.id h; dsimp only; omega
  rw [Nat.mul_assoc] at h1 ⊢; omega

end Feijoa.Extract
