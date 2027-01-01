import Feijoa.Cost.Steps
import Feijoa.Extract.EmitLean.TypeNamesSound
import Feijoa.Extract.EmitLean.Defs
import Feijoa.Cost.Nodes

/-!
# How long it takes to name the types of a program (`Feijoa.Cost.TypeNames`)

`Feijoa/Extract/EmitLean/TypeNames.lean` numbers the types with hash-consing. The best known bound is one search for each
node of the types, and these theorems say that the code has it, with a trie whose searches take logarithmic time:

- `NatMap.get_steps_le`, `NatMap.set_steps_le`: as many steps as the number has bits, and one;
- `TyTable.addAll_steps_le`: all types of a program, at most five searches for each node;
- `TyTable.ref_steps_le`: finding what to write for one type;
- `IRExpr.types_steps_le`: collecting the types.
-/

namespace Feijoa.Extract

count_steps nameLimit NatMap.get NatMap.set TyRef.nodes TyKind.code TyKind.ref TyTable.find? TyTable.add TyTable.number TyTable.entry?
count_steps TyRef.ofTy TyTable.ref TyTable.addAll IRExpr.types

private theorem log2_mono {m n : Nat} (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero m)) h)

private theorem log2_half {k : Nat} (h : k / 2 ≠ 0) : Nat.log2 k = Nat.log2 (k / 2) + 1 := by
  rw [Nat.log2_def]; split <;> omega

private theorem half_bound {k s : Nat} (hs : s ≤ if k / 2 = 0 then 1 else Nat.log2 (k / 2) + 2) :
    s + 1 ≤ Nat.log2 k + 2 := by
  split at hs
  · omega
  · next h => rw [log2_half h]; omega

private theorem NatMap.get_steps {α : Type} (m : NatMap α) :
    ∀ k, get.steps m k ≤ if k = 0 then 1 else Nat.log2 k + 2 := by
  induction m with
  | empty => intro k; unfold_steps; split <;> omega
  | node z e o ihe iho =>
      intro k; unfold_steps
      by_cases h0 : k = 0
      · rw [ite_eq_left h0, ite_eq_left h0]; omega
      · rw [ite_eq_right h0, ite_eq_right h0]
        have := half_bound (ihe (k / 2)); have := half_bound (iho (k / 2))
        split <;> omega

theorem NatMap.get_steps_le {α : Type} (m : NatMap α) (k : Nat) : get.steps m k ≤ Nat.log2 k + 2 := by
  have := m.get_steps k; split at this <;> omega

private theorem NatMap.set_steps {α : Type} (v : α) :
    ∀ (fuel : Nat) (m : NatMap α) (k : Nat), set.steps v fuel m k ≤ if k = 0 then 1 else Nat.log2 k + 2
  | 0, m, k => by unfold_steps; split <;> omega
  | fuel + 1, m, k => by
      cases m <;> unfold_steps <;>
      · by_cases h0 : k = 0
        · rw [ite_eq_left h0, ite_eq_left h0]; omega
        · rw [ite_eq_right h0, ite_eq_right h0]
          have := fun m => half_bound (set_steps v fuel m (k / 2))
          split <;> use_bounds [this] <;> omega

theorem NatMap.set_steps_le {α : Type} (v : α) (fuel : Nat) (m : NatMap α) (k : Nat) :
    set.steps v fuel m k ≤ Nat.log2 k + 2 := by
  have := m.set_steps v fuel k; split at this <;> omega

private theorem nameLimit_steps : nameLimit.steps = 1 := rfl

theorem TyRef.nodes_steps_le (r : TyRef) : nodes.steps r ≤ r.nodes := by
  induction r <;> unfold_steps <;> dsimp only [nodes, nameLimit] <;> (try have := nameLimit_steps) <;> omega

namespace TyTable

private theorem code_le (c : TyKind) : c.code ≤ 3 := by cases c <;> decide

private theorem kind_steps (c : TyKind) (a b : TyRef) : TyKind.code.steps c ≤ 1 ∧ TyKind.ref.steps c a b ≤ 1 := by
  cases c <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem find?_steps_le (t : TyTable) (c : TyKind) {i j N : Nat} (hi : 4 * i + 3 ≤ N) (hj : j ≤ N) :
    find?.steps t c i j ≤ 2 * Nat.log2 N + 6 := by
  have h1 := (t.parts.get_steps_le (4 * i + c.code))
  have h2 := log2_mono (show 4 * i + c.code ≤ N by have := code_le c; omega)
  have h3 := log2_mono hj
  have h4 := (kind_steps c .unit .unit).1
  unfold_steps
  split
  · next m _ => have := m.get_steps_le j; omega
  · omega

/-- One type with known parts: two searches, and three more if it is new. -/
theorem add_steps_le (t : TyTable) (c : TyKind) {a b : TyEntry} {N : Nat} (hi : 4 * a.id + 3 ≤ N) (hj : b.id ≤ N)
    (ha : a.ref.nodes ≤ nameLimit) (hb : b.ref.nodes ≤ nameLimit) : add.steps t c a b ≤ 5 * Nat.log2 N + 33 := by
  have h1 := t.find?_steps_le c hi hj
  have h2 := kind_steps c a.ref b.ref
  have hk := log2_mono (show 4 * a.id + c.code ≤ N by have := code_le c; omega)
  have hj := log2_mono hj
  have h3 := t.parts.get_steps_le (4 * a.id + c.code)
  have h4 := (c.ref a.ref b.ref).nodes_steps_le
  have h5 := nodes_ref a.ref b.ref c
  have h6 := nameLimit_steps
  have h7 : nameLimit = 8 := rfl
  unfold_steps
  split
  · omega
  · dsimp only []
    split <;> next =>
      have h8 := fun e m => NatMap.set_steps_le (α := TyEntry) e (b.id + 1) m b.id
      have h9 := fun m => NatMap.set_steps_le m (4 * a.id + c.code + 1) t.parts (4 * a.id + c.code)
      use_bounds [h8, h9]
      omega

private theorem add_next (t : TyTable) (c : TyKind) (a b : TyEntry) : (t.add c a b).2.next ≤ t.next + 1 := by
  unfold add
  split
  · exact Nat.le_succ _
  · dsimp only []; split <;> exact Nat.le_refl _

private theorem number_next : ∀ (A : IRTy) (t : TyTable), (number A t).2.next + 1 ≤ t.next + sizeOf A + 1
  | .unit, _ | .bool, _ | .nat, _ => by unfold number; exact Nat.succ_le_succ (Nat.le_add_right _ _)
  | .pair A B, t | .sum A B, t | .arr A B, t => by
      have h1 := number_next A t
      have h2 := number_next B (number A t).2
      refine Nat.le_trans (Nat.succ_le_succ (add_next _ _ _ _)) ?_
      simp only [IRTy.pair.sizeOf_spec, IRTy.sum.sizeOf_spec, IRTy.arr.sizeOf_spec]; omega
  | .list A, t => by
      have h1 := number_next A t
      refine Nat.le_trans (Nat.succ_le_succ (add_next _ _ _ _)) ?_
      simp only [IRTy.list.sizeOf_spec]; omega

/-- Numbering a type takes at most five searches for each of its nodes. -/
theorem number_steps_le : ∀ (A : IRTy) {t : TyTable} {As Ts : List IRTy} {N : Nat}, Ok t As Ts →
    4 * (t.next + sizeOf A) + 3 ≤ N → number.steps A t ≤ sizeOf A * (5 * Nat.log2 N + 34)
  | .unit, _, _, _, _, _, _ | .bool, _, _, _, _, _, _ | .nat, _, _, _, _, _, _ => by
      unfold_steps; simp only [IRTy.unit.sizeOf_spec, IRTy.bool.sizeOf_spec, IRTy.nat.sizeOf_spec]; omega
  | .pair A B, t, As, Ts, N, h, hN | .sum A B, t, As, Ts, N, h, hN | .arr A B, t, As, Ts, N, h, hN => by
      simp only [IRTy.pair.sizeOf_spec, IRTy.sum.sizeOf_spec, IRTy.arr.sizeOf_spec] at hN ⊢
      obtain ⟨As₁, Ts₁, h₁, ha, _⟩ := Ok.number A h
      obtain ⟨As₂, Ts₂, h₂, hb, _⟩ := Ok.number B h₁
      have n1 := number_next A t
      have n2 := number_next B (number A t).2
      have i1 := h₂.id_lt (ha.append As₂ Ts₂)
      have i2 := h₂.id_lt hb
      have s1 := number_steps_le A h (N := N) (by omega)
      have s2 := number_steps_le B h₁ (N := N) (by omega)
      have s3 := fun c => add_steps_le (number B (number A t).2).2 c (N := N) (by omega) (by omega) ha.nodes hb.nodes
      unfold_steps
      use_bounds [s1, s2, s3]
      simp only [Nat.add_mul, Nat.one_mul]; omega
  | .list A, t, As, Ts, N, h, hN => by
      simp only [IRTy.list.sizeOf_spec] at hN ⊢
      obtain ⟨As₁, Ts₁, h₁, ha, _⟩ := Ok.number A h
      have n1 := number_next A t
      have i1 := h₁.id_lt ha
      have s1 := number_steps_le A h (N := N) (by omega)
      have s3 := add_steps_le (number A t).2 .list (b := ⟨0, .unit⟩) (N := N) (by omega) (Nat.zero_le _) ha.nodes (by decide)
      unfold_steps
      simp only [Nat.add_mul, Nat.one_mul]; omega

/-- The nodes of all these types. -/
noncomputable def total : List IRTy → Nat
  | [] => 0
  | A :: As => sizeOf A + total As

private theorem sizeOf_pos (A : IRTy) : 0 < sizeOf A := by
  cases A <;> simp only [IRTy.unit.sizeOf_spec, IRTy.bool.sizeOf_spec, IRTy.nat.sizeOf_spec, IRTy.pair.sizeOf_spec,
    IRTy.sum.sizeOf_spec, IRTy.list.sizeOf_spec, IRTy.arr.sizeOf_spec] <;> omega

private theorem addAll_steps : ∀ (Bs : List IRTy) {t : TyTable} {As Ts : List IRTy} {N : Nat}, Ok t As Ts →
    4 * (t.next + total Bs) + 3 ≤ N → addAll.steps Bs t ≤ total Bs * (5 * Nat.log2 N + 35) + 1
  | [], _, _, _, _, _, _ => by unfold_steps; exact Nat.le_add_left _ _
  | B :: Bs, t, As, Ts, N, h, hN => by
      have e : total (B :: Bs) = sizeOf B + total Bs := rfl
      rw [e] at hN ⊢
      obtain ⟨As₁, Ts₁, h₁, -, -⟩ := Ok.number B h
      have n1 := number_next B t
      have s1 := number_steps_le B h (N := N) (by omega)
      have s2 := addAll_steps Bs h₁ (N := N) (by omega)
      have := sizeOf_pos B
      have : sizeOf B * (5 * Nat.log2 N + 34) + sizeOf B = sizeOf B * (5 * Nat.log2 N + 35) := rfl
      unfold_steps
      rw [Nat.add_mul]; omega

/-- Naming the types of a program: at most five searches and 35 steps more for each node of a type that the program has.
    A search takes logarithmic time in the number of nodes. -/
theorem addAll_steps_le (As : List IRTy) :
    addAll.steps As {} ≤ total As * (5 * Nat.log2 (4 * total As + 15) + 35) + 1 :=
  addAll_steps As Ok.empty (by rw [show ({} : TyTable).next = 3 from rfl]; omega)

private theorem entry?_steps : ∀ (A : IRTy) {t : TyTable} {As Ts : List IRTy} {N : Nat}, Ok t As Ts → 4 * t.next + 3 ≤ N →
    entry?.steps t A ≤ sizeOf A * (2 * Nat.log2 N + 7)
  | .unit, _, _, _, _, _, _ | .bool, _, _, _, _, _, _ | .nat, _, _, _, _, _, _ => by
      unfold_steps; simp only [IRTy.unit.sizeOf_spec, IRTy.bool.sizeOf_spec, IRTy.nat.sizeOf_spec]; omega
  | .pair A B, t, As, Ts, N, h, hN | .sum A B, t, As, Ts, N, h, hN | .arr A B, t, As, Ts, N, h, hN => by
      simp only [IRTy.pair.sizeOf_spec, IRTy.sum.sizeOf_spec, IRTy.arr.sizeOf_spec]
      have s1 := entry?_steps A h hN
      have s2 := entry?_steps B h hN
      unfold_steps
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      split
      · next a b ha hb =>
          have := h.id_lt (h.entry A ha)
          have := h.id_lt (h.entry B hb)
          have := fun c => t.find?_steps_le c (i := a.id) (j := b.id) (N := N) (by omega) (by omega)
          use_bounds [this]; omega
      · omega
  | .list A, t, As, Ts, N, h, hN => by
      simp only [IRTy.list.sizeOf_spec]
      have s1 := entry?_steps A h hN
      unfold_steps
      rw [Nat.add_mul, Nat.one_mul]
      split
      · next a ha =>
          have := h.id_lt (h.entry A ha)
          have := t.find?_steps_le .list (i := a.id) (j := 0) (N := N) (by omega) (Nat.zero_le _)
          omega
      · omega

private theorem addAll_next : ∀ (Bs : List IRTy) (t : TyTable), (addAll Bs t).next ≤ t.next + total Bs
  | [], _ => Nat.le_add_right _ _
  | B :: Bs, t => by
      have h1 := number_next B t
      have h2 := addAll_next Bs (number B t).2
      have e : total (B :: Bs) = sizeOf B + total Bs := rfl
      rw [e]
      refine Nat.le_trans h2 ?_; omega

private theorem ofTy_steps (A : IRTy) : TyRef.ofTy.steps A ≤ sizeOf A := by
  induction A <;> (unfold_steps; simp only [IRTy.unit.sizeOf_spec, IRTy.bool.sizeOf_spec, IRTy.nat.sizeOf_spec,
    IRTy.pair.sizeOf_spec, IRTy.sum.sizeOf_spec, IRTy.list.sizeOf_spec, IRTy.arr.sizeOf_spec]; omega)

/-- Finding what to write for a type: at most two searches and eight steps more for each of its nodes. -/
theorem ref_steps_le (As : List IRTy) (A : IRTy) :
    ref.steps (addAll As {}) A ≤ sizeOf A * (2 * Nat.log2 (4 * total As + 15) + 8) + 1 := by
  obtain ⟨As', Ts, h, _, _⟩ := Ok.empty.addAll As
  have h1 := addAll_next As {}
  rw [show ({} : TyTable).next = 3 from rfl] at h1
  have h2 := entry?_steps A h (N := 4 * total As + 15) (by omega)
  have h3 := ofTy_steps A
  have : sizeOf A * (2 * Nat.log2 (4 * total As + 15) + 7) + sizeOf A =
    sizeOf A * (2 * Nat.log2 (4 * total As + 15) + 8) := rfl
  unfold_steps
  split <;> omega

end TyTable

/-- The types of a program are collected in one step for each of its nodes. -/
theorem IRExpr.types_steps_le (ast : Bool) {Γ : List IRTy} {A : IRTy} (e : IRExpr Γ A) :
    ∀ k : List IRTy, types.steps ast e k ≤ e.nodes := by
  induction e <;> intro k <;> unfold_steps <;> dsimp only [nodes] <;> (try split) <;> use_bounds [] <;> omega

end Feijoa.Extract
