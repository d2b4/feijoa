import Feijoa.Extract.EmitLean.TypeNames

/-!
# The names of types mean what they should (`Feijoa/Extract/EmitLean/TypeNamesSound.lean`)

- `NatMap.get_set`: a value is found where it was put, and the others stay.
- `nameTypes_sound`: each definition uses names of earlier definitions only, no type has two names, what the
  printer writes for a type stands for that type, and it is a name or has at most `nameLimit` constructors.
-/

namespace Feijoa.Extract

theorem NatMap.get_empty {α : Type} (k : Nat) : (NatMap.empty : NatMap α).get k = none := rfl

theorem NatMap.get_node {α : Type} (z : Option α) (e o : NatMap α) (k : Nat) :
    (NatMap.node z e o).get k = if k = 0 then z else if k % 2 = 0 then e.get (k / 2) else o.get (k / 2) := rfl

private theorem half_lt {k n : Nat} (h : k < n + 1) (h0 : k ≠ 0) : k / 2 < n := by omega

private theorem half_ne {k l : Nat} (h : l ≠ k) (hm : l % 2 = k % 2) : l / 2 ≠ k / 2 := by omega

theorem NatMap.get_set_self {α : Type} (v : α) :
    ∀ (fuel : Nat) (m : NatMap α) (k : Nat), k < fuel → (m.set v fuel k).get k = some v
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, h => by
      cases m <;> unfold set <;> split
      · next h0 => subst h0; rfl
      · next h0 =>
          split <;> next h2 => rw [get_node, ite_eq_right h0]; first | rw [ite_eq_left h2] | rw [ite_eq_right h2]
                               exact get_set_self v fuel _ _ (half_lt h h0)
      · next h0 => subst h0; rfl
      · next h0 =>
          split <;> next h2 => rw [get_node, ite_eq_right h0]; first | rw [ite_eq_left h2] | rw [ite_eq_right h2]
                               exact get_set_self v fuel _ _ (half_lt h h0)

theorem NatMap.get_set_ne {α : Type} (v : α) :
    ∀ (fuel : Nat) (m : NatMap α) {k l : Nat}, l ≠ k → (m.set v fuel k).get l = m.get l
  | 0, _, _, _, _ => rfl
  | fuel + 1, m, k, l, h => by
      cases m <;> unfold set <;> split
      · next h0 => subst h0; rw [get_node, ite_eq_right h]; split <;> rfl
      · next h0 =>
          split <;> next h2 =>
            rw [get_node]; split
            · rfl
            · split <;> first
                | rfl
                | (next h3 => exact get_set_ne v fuel _ (half_ne h (by omega)))
      · next h0 => subst h0; rw [get_node, get_node, ite_eq_right h, ite_eq_right h]
      · next h0 =>
          split <;> next h2 =>
            rw [get_node, get_node]; split
            · rfl
            · split <;> first
                | rfl
                | (next h3 => exact get_set_ne v fuel _ (half_ne h (by omega)))

namespace TyTable

/-! ## 1. What is in the table stays there -/

theorem key_inj {c c' : TyKind} {i i' : Nat} (h : 4 * i + c.code = 4 * i' + c'.code) : c = c' ∧ i = i' := by
  cases c <;> cases c' <;> dsimp only [TyKind.code] at h <;> first
    | exact ⟨rfl, by omega⟩
    | exact absurd h (by omega)

/-- What `add` does to a table without the type. -/
theorem add_new {t : TyTable} {c : TyKind} {a b : TyEntry} (h : t.find? c a.id b.id = none) :
    ∀ c' i j, (t.add c a b).2.find? c' i j =
      if c' = c ∧ i = a.id ∧ j = b.id then some (t.add c a b).1 else t.find? c' i j := by
  have key : ∀ (e : TyEntry) (n k : Nat) (ds : List TyRef) c' i j,
      TyTable.find? ⟨t.parts.set ((match t.parts.get (4 * a.id + c.code) with | some m => m | none => .empty).set e
        (b.id + 1) b.id) (4 * a.id + c.code + 1) (4 * a.id + c.code), n, ds, k⟩ c' i j =
      if c' = c ∧ i = a.id ∧ j = b.id then some e else t.find? c' i j := by
    intro e n k ds c' i j
    unfold find?
    by_cases hk : 4 * i + c'.code = 4 * a.id + c.code
    · obtain ⟨rfl, rfl⟩ := key_inj hk
      rw [NatMap.get_set_self _ _ _ _ (Nat.lt_succ_self _)]
      by_cases hj : j = b.id
      · subst hj
        rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
        exact NatMap.get_set_self _ _ _ _ (Nat.lt_succ_self _)
      · rw [ite_eq_right (fun h => hj h.2.2)]
        dsimp only []
        rw [NatMap.get_set_ne _ _ _ hj]
        cases t.parts.get (4 * a.id + c'.code) <;> rfl
    · dsimp only []
      rw [NatMap.get_set_ne _ _ _ hk, ite_eq_right (fun h => hk (by rw [h.1, h.2.1]))]
  unfold add
  rw [h]
  dsimp only []
  split <;> exact key _ _ _ _

theorem add_old {t : TyTable} {c : TyKind} {a b e : TyEntry} (h : t.find? c a.id b.id = some e) :
    t.add c a b = (e, t) := by
  unfold add; rw [h]

/-- `t'` has at least what `t` has. -/
def Le (t t' : TyTable) : Prop := ∀ c i j e, t.find? c i j = some e → t'.find? c i j = some e

theorem Le.trans {t t' t'' : TyTable} (h : t.Le t') (h' : t'.Le t'') : t.Le t'' :=
  fun c i j e he => h' c i j e (h c i j e he)

theorem add_le (t : TyTable) (c : TyKind) (a b : TyEntry) : t.Le (t.add c a b).2 := by
  cases h : t.find? c a.id b.id with
  | some e => rw [add_old h]; exact fun _ _ _ _ he => he
  | none =>
      intro c' i j e he
      rw [add_new h]
      split
      · next h' => obtain ⟨rfl, rfl, rfl⟩ := h'; rw [h] at he; cases he
      · exact he

theorem add_find (t : TyTable) (c : TyKind) (a b : TyEntry) :
    (t.add c a b).2.find? c a.id b.id = some (t.add c a b).1 := by
  cases h : t.find? c a.id b.id with
  | some e => rw [add_old h]; exact h
  | none => rw [add_new h, ite_eq_left ⟨rfl, rfl, rfl⟩]

theorem number_le : ∀ (A : IRTy) (t : TyTable), t.Le (number A t).2
  | .unit, _ | .bool, _ | .nat, _ => fun _ _ _ _ h => h
  | .pair A B, t | .sum A B, t | .arr A B, t =>
      ((number_le A t).trans (number_le B _)).trans (add_le _ _ _ _)
  | .list A, t => (number_le A t).trans (add_le _ _ _ _)

theorem Le.entry {t t' : TyTable} (h : t.Le t') : ∀ (A : IRTy) {e : TyEntry}, t.entry? A = some e → t'.entry? A = some e
  | .unit, _, he | .bool, _, he | .nat, _, he => he
  | .pair A B, e, he | .sum A B, e, he | .arr A B, e, he => by
      unfold entry? at he ⊢
      cases ha : t.entry? A with
      | none => rw [ha] at he; cases he
      | some a =>
        cases hb : t.entry? B with
        | none => rw [ha, hb] at he; cases he
        | some b => rw [ha, hb] at he; rw [h.entry A ha, h.entry B hb]; exact h _ _ _ _ he
  | .list A, e, he => by
      unfold entry? at he ⊢
      cases ha : t.entry? A with
      | none => rw [ha] at he; cases he
      | some a => rw [ha] at he; rw [h.entry A ha]; exact h _ _ _ _ he

/-- A type that was numbered is found. -/
theorem number_entry : ∀ (A : IRTy) (t : TyTable), (number A t).2.entry? A = some (number A t).1
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .pair A B, t | .sum A B, t | .arr A B, t => by
      have h := add_le (number B (number A t).2).2
      unfold entry? number
      dsimp only []
      rw [((number_le B _).trans (h _ _ _)).entry A (number_entry A t), (h _ _ _).entry B (number_entry B _)]
      exact add_find _ _ _ _
  | .list A, t => by
      have h := add_le (number A t).2
      unfold entry? number
      dsimp only []
      rw [(h .list _ ⟨0, .unit⟩).entry A (number_entry A t)]
      exact add_find _ _ _ ⟨0, .unit⟩

theorem addAll_le : ∀ (As : List IRTy) (t : TyTable), t.Le (addAll As t)
  | [], _ => fun _ _ _ _ h => h
  | A :: As, t => (number_le A t).trans (addAll_le As _)

/-! ## 2. What the numbers and the names mean -/

/-- The type with a number, if `As` has the types with parts in the order in which they were numbered. -/
def typeAt (As : List IRTy) : Nat → Option IRTy
  | 0 => some .unit
  | 1 => some .bool
  | 2 => some .nat
  | n + 3 => As[n]?

/-- `e` is the entry of `A`. -/
structure Good (As Ts : List IRTy) (e : TyEntry) (A : IRTy) : Prop where
  id : typeAt As e.id = some A
  ref : e.ref.expand Ts = some A
  nodes : e.ref.nodes ≤ nameLimit

/-- `T` is `A` or a part of it. -/
def _root_.Feijoa.Extract.IRTy.PartOf (T : IRTy) : IRTy → Prop
  | .unit => T = .unit
  | .bool => T = .bool
  | .nat => T = .nat
  | .pair A B => T = .pair A B ∨ T.PartOf A ∨ T.PartOf B
  | .sum A B => T = .sum A B ∨ T.PartOf A ∨ T.PartOf B
  | .list A => T = .list A ∨ T.PartOf A
  | .arr A B => T = .arr A B ∨ T.PartOf A ∨ T.PartOf B

/-- The table is right for the types `As` that it numbered and the types `Ts` that it named. -/
structure Ok (t : TyTable) (As Ts : List IRTy) : Prop where
  next : t.next = As.length + 3
  named : t.named = Ts.length
  count : t.defs.length = Ts.length
  sub : ∀ T ∈ Ts, T ∈ As
  nodupTs : Ts.Nodup
  nodup : As.Nodup
  parts : ∀ T ∈ As, ∃ c A B i j, T = TyKind.ty c A B ∧ typeAt As i = some A ∧ typeAt As j = some B
  defs : ∀ (n : Nat) (r : TyRef), t.defs.reverse[n]? = some r → (∃ T, Ts[n]? = some T ∧ r.expand (Ts.take n) = some T) ∧
    r.nodes ≤ 2 * nameLimit + 1
  sound : ∀ c i j e, t.find? c i j = some e → ∃ A B, typeAt As i = some A ∧ typeAt As j = some B ∧
    Good As Ts e (TyKind.ty c A B)
  complete : ∀ c i j A B, typeAt As i = some A → typeAt As j = some B → (c = .list → B = .unit) →
    TyKind.ty c A B ∈ As → ∃ e, t.find? c i j = some e

theorem ty_inj {c c' : TyKind} {A B A' B' : IRTy} (h : c.ty A B = c'.ty A' B') :
    c = c' ∧ A = A' ∧ (c = .list ∨ B = B') := by
  cases c <;> cases c' <;> cases h <;> first
    | exact ⟨rfl, rfl, .inr rfl⟩
    | exact ⟨rfl, rfl, .inl rfl⟩

theorem ty_ne_atom (c : TyKind) (A B : IRTy) : c.ty A B ≠ .unit ∧ c.ty A B ≠ .bool ∧ c.ty A B ≠ .nat := by
  cases c <;> exact ⟨nofun, nofun, nofun⟩

theorem getElem?_append_some {α : Type} {xs : List α} {n : Nat} {a : α} (h : xs[n]? = some a) (ys : List α) :
    (xs ++ ys)[n]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem getElem?_snoc {α : Type} (xs : List α) (a : α) : (xs ++ [a])[xs.length]? = some a := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

theorem typeAt_append {As : List IRTy} {A : IRTy} : ∀ {i : Nat}, typeAt As i = some A → ∀ Bs, typeAt (As ++ Bs) i = some A
  | 0, h, _ | 1, h, _ | 2, h, _ => h
  | _ + 3, h, Bs => getElem?_append_some h Bs

theorem _root_.Feijoa.Extract.TyRef.expand_append {Ts : List IRTy} (Us : List IRTy) : ∀ (r : TyRef) {A : IRTy},
    r.expand Ts = some A → r.expand (Ts ++ Us) = some A
  | .name _, _, h => getElem?_append_some h Us
  | .unit, _, h | .bool, _, h | .nat, _, h => h
  | .pair a b, _, h | .sum a b, _, h | .arr a b, _, h => by
      unfold TyRef.expand at h ⊢
      cases ha : a.expand Ts with
      | none => rw [ha] at h; cases h
      | some A =>
        cases hb : b.expand Ts with
        | none => rw [ha, hb] at h; cases h
        | some B => rw [ha, hb] at h; rw [a.expand_append Us ha, b.expand_append Us hb]; exact h
  | .list a, _, h => by
      unfold TyRef.expand at h ⊢
      cases ha : a.expand Ts with
      | none => rw [ha] at h; cases h
      | some A => rw [ha] at h; rw [a.expand_append Us ha]; exact h

theorem Good.append {As Ts : List IRTy} {e : TyEntry} {A : IRTy} (h : Good As Ts e A) (Bs Us : List IRTy) :
    Good (As ++ Bs) (Ts ++ Us) e A :=
  ⟨typeAt_append h.id Bs, e.ref.expand_append Us h.ref, h.nodes⟩

theorem expand_ref {Ts : List IRTy} {a b : TyRef} {A B : IRTy} (ha : a.expand Ts = some A) (hb : b.expand Ts = some B)
    (c : TyKind) : (c.ref a b).expand Ts = some (c.ty A B) := by
  cases c <;> dsimp only [TyKind.ref, TyRef.expand] <;> simp only [ha, hb] <;> rfl

theorem nodes_ref (a b : TyRef) (c : TyKind) : (c.ref a b).nodes ≤ a.nodes + b.nodes + 1 := by
  cases c <;> dsimp only [TyKind.ref, TyRef.nodes] <;> omega

variable {t : TyTable} {As Ts : List IRTy}

/-- A type has one number. -/
theorem typeAt_inj (nodup : As.Nodup)
    (parts : ∀ T ∈ As, ∃ c A B i j, T = TyKind.ty c A B ∧ typeAt As i = some A ∧ typeAt As j = some B)
    {i j : Nat} {A : IRTy} (hi : typeAt As i = some A) (hj : typeAt As j = some A) : i = j := by
  have no : ∀ {n : Nat} {A : IRTy}, As[n]? = some A → A ≠ .unit ∧ A ≠ .bool ∧ A ≠ .nat := by
    intro n A hn
    obtain ⟨c, X, Y, _, _, rfl, _⟩ := parts _ (List.mem_of_getElem? hn)
    exact ty_ne_atom c X Y
  match i, j, hi, hj with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ => rfl
  | 0, 1, h1, h2 | 0, 2, h1, h2 | 1, 0, h1, h2 | 1, 2, h1, h2 | 2, 0, h1, h2 | 2, 1, h1, h2 =>
      exact absurd (h1.trans h2.symm) nofun
  | 0, j + 3, h1, h2 | j + 3, 0, h2, h1 => cases h1; exact absurd rfl (no h2).1
  | 1, j + 3, h1, h2 | j + 3, 1, h2, h1 => cases h1; exact absurd rfl (no h2).2.1
  | 2, j + 3, h1, h2 | j + 3, 2, h2, h1 => cases h1; exact absurd rfl (no h2).2.2
  | i + 3, j + 3, h1, h2 =>
      rw [(nodup.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1).1 (h1.trans h2.symm)]

theorem mem_of_typeAt {c : TyKind} {A B : IRTy} : ∀ {i : Nat}, typeAt As i = some (c.ty A B) → c.ty A B ∈ As
  | 0, h => absurd (Option.some.inj h).symm (ty_ne_atom c A B).1
  | 1, h => absurd (Option.some.inj h).symm (ty_ne_atom c A B).2.1
  | 2, h => absurd (Option.some.inj h).symm (ty_ne_atom c A B).2.2
  | _ + 3, h => List.mem_of_getElem? h

theorem nodup_snoc {α : Type} {xs : List α} {a : α} (h : xs.Nodup) (ha : a ∉ xs) : (xs ++ [a]).Nodup :=
  List.nodup_append.2 ⟨h, List.nodup_cons.2 ⟨nofun, List.nodup_nil⟩, fun x hx b hb => by
    cases hb with
    | head => exact fun e => ha (e ▸ hx)
    | tail _ h => cases h⟩

private theorem one_le : 1 ≤ nameLimit := by decide

/-- One step: the table stays right, and has at most one type more. -/
theorem Ok.add (h : Ok t As Ts) {c : TyKind} {a b : TyEntry} {A B : IRTy} (ha : Good As Ts a A) (hb : Good As Ts b B)
    (hc : c = .list → B = .unit) :
    ∃ As' Ts', Ok (t.add c a b).2 (As ++ As') (Ts ++ Ts') ∧ Good (As ++ As') (Ts ++ Ts') (t.add c a b).1 (c.ty A B) ∧
      ∀ T ∈ As', T = c.ty A B := by
  cases hf : t.find? c a.id b.id with
  | some e =>
      obtain ⟨A', B', hA, hB, he⟩ := h.sound _ _ _ _ hf
      cases Option.some.inj (ha.id.symm.trans hA)
      cases Option.some.inj (hb.id.symm.trans hB)
      refine ⟨[], [], ?_, ?_, nofun⟩ <;> rw [add_old hf, List.append_nil, List.append_nil]
      · exact h
      · exact he
  | none =>
      have hnew : c.ty A B ∉ As := fun hm => by
        obtain ⟨e, he⟩ := h.complete _ _ _ _ _ ha.id hb.id hc hm
        rw [hf] at he; cases he
      have hnewT : c.ty A B ∉ Ts := fun hm => hnew (h.sub _ hm)
      have hid : typeAt (As ++ [c.ty A B]) t.next = some (c.ty A B) := by rw [h.next]; exact getElem?_snoc _ _
      have hr := expand_ref ha.ref hb.ref c
      have hn : (c.ref a.ref b.ref).nodes ≤ 2 * nameLimit + 1 := by
        have := nodes_ref a.ref b.ref c; have := ha.nodes; have := hb.nodes; omega
      have hnodup := nodup_snoc h.nodup hnew
      have hparts : ∀ T ∈ As ++ [c.ty A B], ∃ c' A' B' i j, T = TyKind.ty c' A' B' ∧
          typeAt (As ++ [c.ty A B]) i = some A' ∧ typeAt (As ++ [c.ty A B]) j = some B' := by
        intro T hT
        cases List.mem_append.1 hT with
        | inl hT =>
            obtain ⟨c', A', B', i, j, e, hi, hj⟩ := h.parts T hT
            exact ⟨c', A', B', i, j, e, typeAt_append hi _, typeAt_append hj _⟩
        | inr hT =>
            cases List.mem_singleton.1 hT
            exact ⟨c, A, B, a.id, b.id, rfl, typeAt_append ha.id _, typeAt_append hb.id _⟩
      -- what holds whether or not the type gets a name
      have fin : ∀ (e : TyEntry) (Us : List IRTy) (t' : TyTable), t'.next = t.next + 1 → t'.named = (Ts ++ Us).length →
          t'.defs.length = (Ts ++ Us).length → (∀ T ∈ Us, T = c.ty A B) → (Ts ++ Us).Nodup →
          (∀ (n : Nat) (r : TyRef), t'.defs.reverse[n]? = some r → (∃ T, (Ts ++ Us)[n]? = some T ∧ r.expand ((Ts ++ Us).take n) = some T) ∧
            r.nodes ≤ 2 * nameLimit + 1) →
          (∀ c' i j, t'.find? c' i j = if c' = c ∧ i = a.id ∧ j = b.id then some e else t.find? c' i j) →
          Good (As ++ [c.ty A B]) (Ts ++ Us) e (c.ty A B) → Ok t' (As ++ [c.ty A B]) (Ts ++ Us) := by
        intro e Us t' h1 h2 h3 h4 h5 h6 h7 h8
        refine ⟨?_, h2, h3, ?_, h5, hnodup, hparts, h6, ?_, ?_⟩
        · rw [h1, h.next, List.length_append]; exact Nat.add_right_comm _ _ _
        · intro T hT
          cases List.mem_append.1 hT with
          | inl hT => exact List.mem_append_left _ (h.sub T hT)
          | inr hT => exact List.mem_append_right _ (List.mem_singleton.2 (h4 T hT))
        · intro c' i j e' he
          rw [h7] at he
          split at he
          · next hk =>
              obtain ⟨rfl, rfl, rfl⟩ := hk
              cases he
              exact ⟨A, B, typeAt_append ha.id _, typeAt_append hb.id _, h8⟩
          · obtain ⟨A', B', hA, hB, hg⟩ := h.sound _ _ _ _ he
            exact ⟨A', B', typeAt_append hA _, typeAt_append hB _, hg.append _ _⟩
        · intro c' i j A' B' hA' hB' hc' hm
          rw [h7]
          split
          · exact ⟨e, rfl⟩
          · next hk =>
              cases List.mem_append.1 hm with
              | inl hm =>
                  obtain ⟨c₂, A₂, B₂, i₂, j₂, he, hi, hj⟩ := h.parts _ hm
                  obtain ⟨rfl, rfl, hB⟩ := ty_inj he
                  cases typeAt_inj hnodup hparts hA' (typeAt_append hi _)
                  refine h.complete _ _ _ _ _ hi ?_ hc' hm
                  cases hB with
                  | inl hl => cases hc' hl; cases typeAt_inj hnodup hparts (j := 0) hB' rfl; rfl
                  | inr hB => cases hB; cases typeAt_inj hnodup hparts hB' (typeAt_append hj _); exact hj
              | inr hm =>
                  obtain ⟨rfl, rfl, hB⟩ := ty_inj (List.mem_singleton.1 hm)
                  have hB : B' = B := by
                    cases hB with
                    | inl hl => rw [hc' hl, hc hl]
                    | inr hB => exact hB
                  cases hB
                  exact absurd ⟨rfl, typeAt_inj hnodup hparts hA' (typeAt_append ha.id _),
                    typeAt_inj hnodup hparts hB' (typeAt_append hb.id _)⟩ hk
      by_cases hl : (c.ref a.ref b.ref).nodes ≤ nameLimit
      · have he : (t.add c a b).1 = ⟨t.next, c.ref a.ref b.ref⟩ := by
          unfold TyTable.add; rw [hf]; dsimp only []; rw [ite_eq_left hl]
        have hg : Good (As ++ [c.ty A B]) (Ts ++ []) (t.add c a b).1 (c.ty A B) := by
          rw [he]; exact ⟨hid, (c.ref a.ref b.ref).expand_append [] hr, hl⟩
        have h1 : (t.add c a b).2.next = t.next + 1 ∧ (t.add c a b).2.named = t.named ∧ (t.add c a b).2.defs = t.defs := by
          unfold TyTable.add; rw [hf]; dsimp only []; rw [ite_eq_left hl]; exact ⟨rfl, rfl, rfl⟩
        refine ⟨[c.ty A B], [], fin _ [] _ h1.1 ?_ ?_ nofun ?_ ?_ (add_new hf) hg, hg, fun _ => List.mem_singleton.1⟩ <;>
          rw [List.append_nil]
        · rw [h1.2.1]; exact h.named
        · rw [h1.2.2]; exact h.count
        · exact h.nodupTs
        · rw [h1.2.2]; exact h.defs
      · have he : (t.add c a b).1 = ⟨t.next, .name t.named⟩ := by
          unfold TyTable.add; rw [hf]; dsimp only []; rw [ite_eq_right hl]
        have hg : Good (As ++ [c.ty A B]) (Ts ++ [c.ty A B]) (t.add c a b).1 (c.ty A B) := by
          rw [he]; exact ⟨hid, by dsimp only [TyRef.expand]; rw [h.named]; exact getElem?_snoc _ _, Nat.le_refl _⟩
        have h1 : (t.add c a b).2.next = t.next + 1 ∧ (t.add c a b).2.named = t.named + 1 ∧
            (t.add c a b).2.defs = c.ref a.ref b.ref :: t.defs := by
          unfold TyTable.add; rw [hf]; dsimp only []; rw [ite_eq_right hl]; exact ⟨rfl, rfl, rfl⟩
        refine ⟨[c.ty A B], [c.ty A B], fin _ _ _ h1.1 ?_ ?_ (fun _ => List.mem_singleton.1) (nodup_snoc h.nodupTs hnewT)
          ?_ (add_new hf) hg, hg, fun _ => List.mem_singleton.1⟩
        · rw [h1.2.1, h.named, List.length_append]; rfl
        · rw [h1.2.2, List.length_cons, h.count, List.length_append]; rfl
        · intro n r hnr
          rw [h1.2.2, List.reverse_cons] at hnr
          have hlen : t.defs.reverse.length = Ts.length := by rw [List.length_reverse, h.count]
          by_cases hlt : n < Ts.length
          · rw [List.getElem?_append_left (by rw [hlen]; exact hlt)] at hnr
            obtain ⟨⟨T, hT, hx⟩, hb⟩ := h.defs n r hnr
            refine ⟨⟨T, getElem?_append_some hT _, ?_⟩, hb⟩
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact hx
          · have hn' := (List.getElem?_eq_some_iff.1 hnr).1
            rw [List.length_append, hlen] at hn'
            have hn' : n = Ts.length := Nat.le_antisymm (Nat.le_of_lt_succ hn') (Nat.le_of_not_lt hlt)
            subst hn'
            rw [← hlen, getElem?_snoc] at hnr
            cases hnr
            refine ⟨⟨_, getElem?_snoc _ _, ?_⟩, hn⟩
            rw [List.take_left']
            · exact hr
            · rfl

theorem Ok.empty : Ok {} [] [] where
  next := rfl
  named := rfl
  count := rfl
  sub := nofun
  nodupTs := List.nodup_nil
  nodup := List.nodup_nil
  parts := nofun
  defs := nofun
  sound := nofun
  complete := nofun

/-- The case of a constructor with two parts in `Ok.number`. -/
theorem Ok.two {As₁ Ts₁ : List IRTy} {A B : IRTy} (c : TyKind) (hl : c ≠ .list)
    {a : TyEntry} (ha : Good (As ++ As₁) (Ts ++ Ts₁) a A) (p₁ : ∀ T ∈ As₁, T.PartOf A)
    (hB : ∃ As₂ Ts₂, Ok (TyTable.number B t).2 (As ++ As₁ ++ As₂) (Ts ++ Ts₁ ++ Ts₂) ∧
      Good (As ++ As₁ ++ As₂) (Ts ++ Ts₁ ++ Ts₂) (TyTable.number B t).1 B ∧ ∀ T ∈ As₂, T.PartOf B) :
    ∃ As' Ts', Ok ((TyTable.number B t).2.add c a (TyTable.number B t).1).2 (As ++ As') (Ts ++ Ts') ∧
      Good (As ++ As') (Ts ++ Ts') ((TyTable.number B t).2.add c a (TyTable.number B t).1).1 (c.ty A B) ∧
      ∀ T ∈ As', T = c.ty A B ∨ T.PartOf A ∨ T.PartOf B := by
  obtain ⟨As₂, Ts₂, h₂, hb, p₂⟩ := hB
  obtain ⟨As₃, Ts₃, h₃, hc, p₃⟩ := h₂.add (ha.append As₂ Ts₂) hb (fun h => absurd h hl)
  refine ⟨As₁ ++ As₂ ++ As₃, Ts₁ ++ Ts₂ ++ Ts₃, ?_⟩
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  refine ⟨h₃, hc, fun T hT => ?_⟩
  cases List.mem_append.1 hT with
  | inr h => exact .inl (p₃ T h)
  | inl h => cases List.mem_append.1 h with
    | inl h => exact .inr (.inl (p₁ T h))
    | inr h => exact .inr (.inr (p₂ T h))

/-- Numbering a type: the table stays right, and what is new are parts of the type. -/
theorem Ok.number : ∀ (A : IRTy) {t : TyTable} {As Ts : List IRTy}, Ok t As Ts →
    ∃ As' Ts', Ok (number A t).2 (As ++ As') (Ts ++ Ts') ∧ Good (As ++ As') (Ts ++ Ts') (number A t).1 A ∧
      ∀ T ∈ As', T.PartOf A
  | .unit, t, As, Ts, h => ⟨[], [], by rw [List.append_nil, List.append_nil]; exact ⟨h, ⟨rfl, rfl, one_le⟩, nofun⟩⟩
  | .bool, t, As, Ts, h => ⟨[], [], by rw [List.append_nil, List.append_nil]; exact ⟨h, ⟨rfl, rfl, one_le⟩, nofun⟩⟩
  | .nat, t, As, Ts, h => ⟨[], [], by rw [List.append_nil, List.append_nil]; exact ⟨h, ⟨rfl, rfl, one_le⟩, nofun⟩⟩
  | .pair A B, _, _, _, h => have ⟨_, _, h₁, ha, p₁⟩ := Ok.number A h; Ok.two .pair nofun ha p₁ (Ok.number B h₁)
  | .sum A B, _, _, _, h => have ⟨_, _, h₁, ha, p₁⟩ := Ok.number A h; Ok.two .sum nofun ha p₁ (Ok.number B h₁)
  | .arr A B, _, _, _, h => have ⟨_, _, h₁, ha, p₁⟩ := Ok.number A h; Ok.two .arr nofun ha p₁ (Ok.number B h₁)
  | .list A, t, As, Ts, h => by
      obtain ⟨As₁, Ts₁, h₁, ha, p₁⟩ := Ok.number A h
      obtain ⟨As₃, Ts₃, h₃, hc, p₃⟩ := h₁.add (c := .list) (b := ⟨0, .unit⟩) (B := .unit) ha ⟨rfl, rfl, one_le⟩ (fun _ => rfl)
      refine ⟨As₁ ++ As₃, Ts₁ ++ Ts₃, ?_⟩
      rw [← List.append_assoc, ← List.append_assoc]
      refine ⟨h₃, hc, fun T hT => ?_⟩
      cases List.mem_append.1 hT with
      | inr h => exact .inl (p₃ T h)
      | inl h => exact .inr (p₁ T h)

theorem Ok.addAll : ∀ (Bs : List IRTy) {t : TyTable} {As Ts : List IRTy}, Ok t As Ts →
    ∃ As' Ts', Ok (addAll Bs t) (As ++ As') (Ts ++ Ts') ∧ (∀ T ∈ As', ∃ B ∈ Bs, T.PartOf B) ∧
      ∀ B ∈ Bs, ∃ e, (TyTable.addAll Bs t).entry? B = some e ∧ Good (As ++ As') (Ts ++ Ts') e B
  | [], t, As, Ts, h => ⟨[], [], by rw [List.append_nil, List.append_nil]; exact ⟨h, nofun, nofun⟩⟩
  | B :: Bs, t, As, Ts, h => by
      obtain ⟨As₁, Ts₁, h₁, hb, p₁⟩ := Ok.number B h
      obtain ⟨As₂, Ts₂, h₂, p₂, h₃⟩ := Ok.addAll Bs h₁
      refine ⟨As₁ ++ As₂, Ts₁ ++ Ts₂, ?_⟩
      rw [← List.append_assoc, ← List.append_assoc]
      refine ⟨h₂, fun T hT => ?_, fun C hC => ?_⟩
      · cases List.mem_append.1 hT with
        | inl h => exact ⟨B, .head _, p₁ T h⟩
        | inr h => obtain ⟨C, hC, p⟩ := p₂ T h; exact ⟨C, .tail _ hC, p⟩
      · cases hC with
        | head => exact ⟨_, (addAll_le Bs _).entry B (number_entry B t), hb.append _ _⟩
        | tail _ hC => exact h₃ C hC

/-- An entry that is found is the entry of the type. -/
theorem Ok.entry (h : Ok t As Ts) : ∀ (A : IRTy) {e : TyEntry}, t.entry? A = some e → Good As Ts e A
  | .unit, _, he | .bool, _, he | .nat, _, he => by cases he; exact ⟨rfl, rfl, one_le⟩
  | .pair A B, e, he | .sum A B, e, he | .arr A B, e, he => by
      unfold entry? at he
      cases ha : t.entry? A with
      | none => rw [ha] at he; cases he
      | some a =>
        cases hb : t.entry? B with
        | none => rw [ha, hb] at he; cases he
        | some b =>
            rw [ha, hb] at he
            obtain ⟨A', B', hA, hB, hg⟩ := h.sound _ _ _ _ he
            cases Option.some.inj ((h.entry A ha).id.symm.trans hA)
            cases Option.some.inj ((h.entry B hb).id.symm.trans hB)
            exact hg
  | .list A, e, he => by
      unfold entry? at he
      cases ha : t.entry? A with
      | none => rw [ha] at he; cases he
      | some a =>
          rw [ha] at he
          obtain ⟨A', B', hA, hB, hg⟩ := h.sound _ _ _ _ he
          cases Option.some.inj ((h.entry A ha).id.symm.trans hA)
          exact hg

/-- The numbers of the types are below the next free one. -/
theorem Ok.id_lt (h : Ok t As Ts) {e : TyEntry} {A : IRTy} (he : Good As Ts e A) : e.id < t.next := by
  rw [h.next]
  have := he.id
  match hi : e.id with
  | 0 | 1 | 2 => omega
  | n + 3 => rw [hi] at this; exact Nat.add_lt_add_right (List.getElem?_eq_some_iff.1 this).1 3

end TyTable

theorem TyRef.expand_ofTy (Ts : List IRTy) : ∀ A : IRTy, (ofTy A).expand Ts = some A
  | .unit | .bool | .nat => rfl
  | .pair A B | .sum A B | .arr A B => by unfold ofTy expand; rw [expand_ofTy Ts A, expand_ofTy Ts B]
  | .list A => by unfold ofTy expand; rw [expand_ofTy Ts A]

/-- **The names mean what they should.** The definitions stand for different types `Ts`, and each is a part of a type
    that was entered. The `n`-th uses the names of earlier ones only. What the printer writes for a type stands for that
    type, and for a type that was entered it is a name or has at most `nameLimit` constructors. -/
theorem nameTypes_sound (As : List IRTy) :
    ∃ Ts : List IRTy, Ts.Nodup ∧ (∀ T ∈ Ts, ∃ A ∈ As, T.PartOf A) ∧
      (TyTable.addAll As {}).named = Ts.length ∧ (TyTable.addAll As {}).defs.length = Ts.length ∧
      (∀ (n : Nat) (r : TyRef), (TyTable.addAll As {}).defs.reverse[n]? = some r →
        (∃ T, Ts[n]? = some T ∧ r.expand (Ts.take n) = some T) ∧ r.nodes ≤ 2 * nameLimit + 1) ∧
      (∀ A, ((TyTable.addAll As {}).ref A).expand Ts = some A) ∧
      ∀ A ∈ As, ((TyTable.addAll As {}).ref A).nodes ≤ nameLimit := by
  obtain ⟨As', Ts, h, hp, he⟩ := TyTable.Ok.empty.addAll As
  refine ⟨Ts, h.nodupTs, fun T hT => hp T (h.sub T hT), h.named, h.count, h.defs, fun A => ?_, fun A hA => ?_⟩
  · unfold TyTable.ref
    split
    · next e hA => exact (h.entry A hA).ref
    · exact TyRef.expand_ofTy Ts A
  · obtain ⟨e, h1, h2⟩ := he A hA
    unfold TyTable.ref; rw [h1]; exact h2.nodes

end Feijoa.Extract
