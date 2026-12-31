import Feijoa.Kernel.Eval.Shared.Meaning

/-!
# The table is right

`Table.Ok` says what the evaluator relies on (ADR-36): what each cell holds agrees with the term
`τ a` that the cell stands for. This file proves that adding cells and values keeps it so.
`ReadSound.lean` has reading back, and `CollectSound.lean` the collection.

`full` says that no collection of this evaluation drops a source. Then reading back always works.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

variable [cmp : GlueCmp] {d n : Nat}

/-- `r` is the weak-head normal form of `t` for `whnfTm`, with some fuel. -/
def Evals (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (u : Bool) (t r : Tm d n) : Prop :=
  ∃ F, whnfTm F u S Φ Γ t = .ok r

theorem Evals.unique {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {u : Bool} {t r r' : Tm d n}
    (h : Evals S Φ Γ u t r) (h' : Evals S Φ Γ u t r') : r = r' := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  have h := whnfTm_mono_ok (Nat.le_add_right F F') h
  rw [whnfTm_mono_ok (Nat.le_add_left F' F) h'] at h
  exact (CheckOutcome.ok.inj h).symm

/-! ## The invariant -/

omit cmp in
/-- The cell `a` is in use. -/
def Table.Live (h : Table d n) (a : Nat) : Prop :=
  ∃ src val tm id, h.cells[a]? = some (.mk src val tm id)

namespace Tree
/-- `v` is stored for `key` somewhere in the tree. -/
def Mem {α : Type} (key : Nat) (v : α) : Tree α → Prop
  | .leaf => False
  | .node k w l r => (key = k ∧ v = w) ∨ l.Mem key v ∨ r.Mem key v

omit cmp in
theorem mem_of_find {α : Type} {key : Nat} {v : α} : ∀ {t : Tree α} {path : Nat},
    t.find key path = some v → t.Mem key v
  | .leaf, _, h => nomatch h
  | .node k w l r, path, h => by
      rw [find] at h
      split at h
      · rename_i e; exact .inl ⟨e, (Option.some.inj h).symm⟩
      · split at h
        · exact .inr (.inl (mem_of_find h))
        · exact .inr (.inr (mem_of_find h))

omit cmp in
theorem mem_insert {α : Type} {key k' : Nat} {v w : α} : ∀ {t : Tree α} {path : Nat},
    (t.insert key v path).Mem k' w → (k' = key ∧ w = v) ∨ t.Mem k' w
  | .leaf, _, h => by
      rcases h with h | h | h
      · exact .inl h
      · exact h.elim
      · exact h.elim
  | .node k x l r, path, h => by
      rw [insert] at h
      split at h
      · rename_i e
        rcases h with h | h | h
        · exact .inl (e ▸ h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
      · split at h
        · rcases h with h | h | h
          · exact .inr (.inl h)
          · exact (mem_insert h).imp id fun h => .inr (.inl h)
          · exact .inr (.inr (.inr h))
        · rcases h with h | h | h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact (mem_insert h).imp id fun h => .inr (.inr h)
end Tree

section
variable (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool)

/-- What a cell holds agrees with the term `t` that it stands for. `L` are the cells in use. -/
structure CellOk (L : Nat → Prop) (τ : Nat → Tm d n) (t : Tm d n) (src : Src d n) (val : Option (Val d n))
    (tm : Option (Tm d n)) : Prop where
  code : ∀ s, src = .code s → s.Stored ∧ s.den τ = t ∧ ∀ a, s.Refs a → L a
  same : src = .same → ∃ v, val = some v ∧ v.den τ = t ∧ ∀ r, Evals S Φ Γ false t r → r = t
  gone : src = .gone → full = false ∧ isLam t = false
  val : ∀ v, val = some v → v.Ok ∧ Evals S Φ Γ false t (v.den τ) ∧ ∀ a, v.Refs a → L a
  tm : ∀ t', tm = some t' → t' = t

structure Table.Ok (h : Table d n) (τ : Nat → Tm d n) : Prop where
  cells : ∀ a src val tm id, h.cells[a]? = some (.mk src val tm id) →
    CellOk S Φ Γ full h.Live τ (τ a) src val tm
  defs : ∀ c vs, h.defs.Mem c vs → ∀ w ∈ vs, w.2.Ok ∧ Evals S Φ Γ true (.const c w.1) (w.2.den τ) ∧
    ∀ a, w.2.Refs a → h.Live a
end

/-- The cells in use that `P` holds for are still in use, and stand for the same terms. -/
def Keep (P : Nat → Prop) (h : Table d n) (τ : Nat → Tm d n) (h' : Table d n) (τ' : Nat → Tm d n) : Prop :=
  ∀ a, P a → h.Live a → h'.Live a ∧ τ' a = τ a

/-- All cells in use are kept. -/
abbrev Ext (h : Table d n) (τ : Nat → Tm d n) (h' : Table d n) (τ' : Nat → Tm d n) : Prop :=
  Keep (fun _ => True) h τ h' τ'

section
omit cmp
variable {P : Nat → Prop} {h h₁ h₂ : Table d n} {τ τ₁ τ₂ : Nat → Tm d n}

theorem Keep.refl : Keep P h τ h τ := fun _ _ hl => ⟨hl, rfl⟩
theorem Keep.trans (k₁ : Keep P h τ h₁ τ₁) (k₂ : Keep P h₁ τ₁ h₂ τ₂) : Keep P h τ h₂ τ₂ := fun a hP hl =>
  have ⟨l, e⟩ := k₁ a hP hl
  have ⟨l', e'⟩ := k₂ a hP l
  ⟨l', e'.trans e⟩
theorem Keep.weaken {Q : Nat → Prop} (k : Keep P h τ h₁ τ₁) (i : ∀ a, Q a → P a) : Keep Q h τ h₁ τ₁ :=
  fun a hQ hl => k a (i a hQ) hl
theorem Ext.keep (k : Ext h τ h₁ τ₁) : Keep P h τ h₁ τ₁ := k.weaken fun _ _ => trivial
end

section
variable {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {full : Bool}

theorem CellOk.mono {L L' : Nat → Prop} {τ τ' : Nat → Tm d n} {t : Tm d n} {src : Src d n}
    {val : Option (Val d n)} {tm : Option (Tm d n)} (h : CellOk S Φ Γ full L τ t src val tm)
    (hL : ∀ a, L a → L' a ∧ τ' a = τ a) : CellOk S Φ Γ full L' τ' t src val tm where
  code s hs := by
    have ⟨h1, h2, h3⟩ := h.code s hs
    exact ⟨h1, (s.den_congr fun a ha => (hL a (h3 a ha)).2).trans h2, fun a ha => (hL a (h3 a ha)).1⟩
  same hs := by
    have ⟨v, hv, h1, h2⟩ := h.same hs
    exact ⟨v, hv, (v.den_congr fun a ha => (hL a ((h.val v hv).2.2 a ha)).2).trans h1, h2⟩
  gone := h.gone
  val v hv := by
    have ⟨h1, h2, h3⟩ := h.val v hv
    exact ⟨h1, by rwa [v.den_congr fun a ha => (hL a (h3 a ha)).2], fun a ha => (hL a (h3 a ha)).1⟩
  tm := h.tm

/-- The parts of a table that does not have the same cells any more. -/
theorem Table.Ok.defs_mono {h h' : Table d n} {τ τ' : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ)
    (k : Ext h τ h' τ') : ∀ c vs, h.defs.Mem c vs → ∀ w ∈ vs, w.2.Ok ∧
      Evals S Φ Γ true (.const c w.1) (w.2.den τ') ∧ ∀ a, w.2.Refs a → h'.Live a := by
  intro c vs hm w hw
  have ⟨h1, h2, h3⟩ := ok.defs c vs hm w hw
  exact ⟨h1, by rwa [w.2.den_congr fun a ha => (k a trivial (h3 a ha)).2],
    fun a ha => (k a trivial (h3 a ha)).1⟩

/-! ## Adding cells and values -/

/-- An argument for `t`, and a table with perhaps one cell more. -/
def Added (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool) (h : Table d n) (τ : Nat → Tm d n)
    (r : Arg d n × Table d n) (t : Tm d n) : Prop :=
  ∃ τ', r.2.Ok S Φ Γ full τ' ∧ Ext h τ r.2 τ' ∧ r.2.missing = h.missing ∧ r.1.den τ' = t ∧
    ∀ a, r.1.Refs a → r.2.Live a

omit cmp in
/-- `alloc` changes one place, which was not in use. -/
theorem Table.alloc_eq (h : Table d n) (src : Src d n) (val : Option (Val d n)) :
    ∃ a, (h.alloc src val).1 = .ref a ∧ ¬ h.Live a ∧
      (∃ id, (h.alloc src val).2.cells[a]? = some (.mk src val none id)) ∧
      (∀ b, b ≠ a → (h.alloc src val).2.cells[b]? = h.cells[b]?) ∧
      (h.alloc src val).2.defs = h.defs ∧ (h.alloc src val).2.missing = h.missing := by
  obtain ⟨cs, ds, fr, l, dr, ms, id, wa⟩ := h
  have push : ¬ Table.Live ⟨cs, ds, fr, l, dr, ms, id, wa⟩ cs.size ∧
      (∃ i, (cs.push (Cell.mk src val none id))[cs.size]? = some (.mk src val none i)) ∧
      (∀ b, b ≠ cs.size → (cs.push (Cell.mk src val none id))[b]? = cs[b]?) := by
    refine ⟨?_, ⟨id, Array.getElem?_push_size⟩, fun b hb => ?_⟩
    · rintro ⟨_, _, _, _, e⟩
      simp only [Array.getElem?_size, reduceCtorEq] at e
    · rcases Nat.lt_or_gt_of_ne hb with hb | hb
      · exact Array.getElem?_push_lt hb |>.trans (Array.getElem?_eq_getElem hb).symm
      · rw [Array.getElem?_eq_none (Nat.le_of_lt hb), Array.getElem?_eq_none]
        rw [Array.size_push]; exact hb
  unfold Table.alloc
  dsimp only
  split
  · split
    · rename_i a _ _ ha
      refine ⟨a, rfl, ?_, ⟨id, ?_⟩, fun b hb => ?_, rfl, rfl⟩
      · rintro ⟨_, _, _, _, e⟩
        simp only [ha, reduceCtorEq, Option.some.injEq] at e
      · have : a < cs.size := by
          rcases Nat.lt_or_ge a cs.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at ha; cases ha
        simp only [Array.getElem?_setIfInBounds_self_of_lt this]
      · simp only [Array.getElem?_setIfInBounds_ne hb.symm]
    · exact ⟨cs.size, rfl, push.1, push.2.1, push.2.2, rfl, rfl⟩
  · exact ⟨cs.size, rfl, push.1, push.2.1, push.2.2, rfl, rfl⟩

theorem Table.Ok.alloc {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {t : Tm d n}
    {src : Src d n} {val : Option (Val d n)} (hc : CellOk S Φ Γ full h.Live τ t src val none) :
    Added S Φ Γ full h τ (h.alloc src val) t := by
  obtain ⟨a, h1, h2, ⟨id, h3⟩, h4, h5, h6⟩ := h.alloc_eq src val
  have k : Ext h τ (h.alloc src val).2 (fun b => if b = a then t else τ b) := by
    intro b _ hb
    have : b ≠ a := fun e => h2 (e ▸ hb)
    refine ⟨?_, by simp only [this, ↓reduceIte]⟩
    obtain ⟨_, _, _, _, e⟩ := hb
    exact ⟨_, _, _, _, (h4 b this).trans e⟩
  refine ⟨_, ⟨fun b src' val' tm' id' e => ?_, ?_⟩, k, h6, ?_, ?_⟩
  · by_cases hb : b = a
    · subst hb
      rw [h3] at e
      cases e
      simp only [↓reduceIte]
      exact hc.mono fun a ha => k a trivial ha
    · rw [h4 b hb] at e
      simp only [hb, ↓reduceIte]
      exact (ok.cells b _ _ _ _ e).mono fun a ha => k a trivial ha
  · rw [h5]
    exact ok.defs_mono k
  · rw [h1]; simp only [Arg.den, ↓reduceIte]
  · rw [h1]
    intro b hb
    cases hb
    exact ⟨_, _, _, _, h3⟩

theorem Added.same {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {x : Arg d n}
    (hx : ∀ a, x.Refs a → h.Live a) : Added S Φ Γ full h τ (x, h) (x.den τ) :=
  ⟨τ, ok, .refl, rfl, rfl, hx⟩

theorem Table.Ok.alloc_code {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {s : Code d n}
    (hs : s.Stored) (hl : ∀ a, s.Refs a → h.Live a) :
    Added S Φ Γ full h τ (h.alloc (.code s) none) (s.den τ) :=
  ok.alloc
    { code := fun s' e => by cases e; exact ⟨hs, rfl, hl⟩
      same := nofun
      gone := nofun
      val := nofun
      tm := nofun }

theorem evals_intro (u : Bool) {t : Tm d n} (h : isLam t = true ∨ ∃ b, t = .plam b) :
    Evals S Φ Γ u t t := by
  rcases h with h | ⟨b, rfl⟩
  · exact ⟨1, whnfTm_lam_ok h⟩
  · exact ⟨1, rfl⟩

theorem Table.Ok.alloc_fun {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {c : Clo d n}
    (hc : isLam c.t = true ∨ ∃ b, c.t = .plam b) (hl : ∀ a, c.Refs a → h.Live a) :
    Added S Φ Γ full h τ (h.alloc .same (some (.clo c))) (c.den τ) := by
  have hd : isLam (c.den τ) = true ∨ ∃ b, c.den τ = .plam b := by
    rcases hc with h | ⟨b, h⟩
    · refine .inl ?_
      rw [Clo.den, isLam_tsubst ?_ _]
      · exact h
      · cases e : c.t <;> first | rfl | (rw [e] at h; cases h)
    · exact .inr ⟨_, by rw [Clo.den, h]; rfl⟩
  exact ok.alloc
    { code := nofun
      same := fun _ => ⟨_, rfl, rfl, fun r hr => hr.unique (evals_intro false hd)⟩
      gone := nofun
      val := fun v e => by cases e; exact ⟨hc, evals_intro false hd, hl⟩
      tm := nofun }

theorem Table.Ok.delay {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {k : Nat}
    (t : Tm d (n + k)) (ρ : Env d n k) (hl : ∀ a, (Clo.of t ρ).Refs a → h.Live a) :
    Added S Φ Γ full h τ (h.delay t ρ) (t.tsubst (ρ.sub τ)) := by
  unfold Table.delay
  split
  · rename_i x
    split
    · rename_i hx
      rw [Tm.tsubst, show ρ.sub τ x = (ρ.get x.val hx).den τ from ρ.sub_lt τ x.val hx x.isLt]
      refine .same ok fun a ha => hl a (ρ.refs_get _ _ hx ?_ ha)
      simp only [Clo.of, Tm.used, Nat.zero_le, Nat.zero_add, hx, and_self, ↓reduceIte, Nat.sub_zero,
        Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · rename_i hx
      rw [Tm.tsubst, show ρ.sub τ x = .var ⟨x.val - k, by omega⟩ from ρ.sub_ge τ x.val hx x.isLt (by omega)]
      exact .same ok nofun
  · exact .same ok nofun
  · exact .same ok nofun
  · exact ok.alloc_fun (.inl rfl) hl
  · exact ok.alloc_fun (.inr ⟨_, rfl⟩) hl
  · rename_i h1 _ _ h2 _
    refine ok.alloc_code (s := .clo (.of t ρ)) ⟨?_, ?_⟩ hl
    · cases t <;> first | rfl | exact absurd rfl (h1 _)
    · cases t <;> first | rfl | exact absurd rfl (h2 _ _)

/-- Several arguments for `ts`. -/
def AddedAll (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool) (h : Table d n) (τ : Nat → Tm d n)
    (r : List (Arg d n) × Table d n) (ts : List (Tm d n)) : Prop :=
  ∃ τ', r.2.Ok S Φ Γ full τ' ∧ Ext h τ r.2 τ' ∧ r.2.missing = h.missing ∧ r.1.map (·.den τ') = ts ∧
    ∀ x ∈ r.1, ∀ a, x.Refs a → r.2.Live a

theorem Table.Ok.delayAll {k : Nat} (ρ : Env d n k) (xs : List (Arg d n)) :
    ∀ (us : List (Tm d (n + k))) {h : Table d n} {τ : Nat → Tm d n}, h.Ok S Φ Γ full τ →
    (∀ u ∈ us, ∀ a, (Clo.of u ρ).Refs a → h.Live a) → (∀ x ∈ xs, ∀ a, x.Refs a → h.Live a) →
    AddedAll S Φ Γ full h τ (h.delayAll ρ xs us) (us.map (·.tsubst (ρ.sub τ)) ++ xs.map (·.den τ))
  | [], h, τ, ok, _, hx => ⟨τ, ok, .refl, rfl, rfl, hx⟩
  | u :: us, h, τ, ok, hu, hx => by
      obtain ⟨τ₁, ok₁, k₁, m₁, d₁, l₁⟩ := ok.delay u ρ (hu u (List.mem_cons_self ..))
      have hu' := fun v hv a ha => hu v (List.mem_cons_of_mem u hv) a ha
      obtain ⟨τ₂, ok₂, k₂, m₂, d₂, l₂⟩ := Table.Ok.delayAll ρ xs us ok₁
        (fun v hv a ha => (k₁ a trivial (hu' v hv a ha)).1) fun x hx' a ha => (k₁ a trivial (hx x hx' a ha)).1
      refine ⟨τ₂, ok₂, k₁.trans k₂, m₂.trans m₁, ?_, ?_⟩
      · simp only [Table.delayAll, List.map_cons, List.cons_append, List.cons.injEq]
        refine ⟨((Arg.den_congr _ fun a ha => (k₂ a trivial (l₁ a ha)).2)).trans d₁, d₂.trans ?_⟩
        congr 1
        · exact List.map_congr_left fun v hv => (Clo.of v ρ).den_congr fun a ha => (k₁ a trivial (hu' v hv a ha)).2
        · exact List.map_congr_left fun x hx' => x.den_congr fun a ha => (k₁ a trivial (hx x hx' a ha)).2
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact fun a ha => (k₂ a trivial (l₁ a ha)).1
        · exact l₂ x hx'

omit cmp in
theorem Table.setVal_cells (h : Table d n) (a : Nat) (v : Val d n) (b : Nat) :
    (h.setVal a v).cells[b]? = if a = b then h.cells[b]?.map (·.setVal v) else h.cells[b]? := by
  simp only [Table.setVal, Array.getElem?_modify]

omit cmp in
theorem Table.live_setVal (h : Table d n) (a : Nat) (v : Val d n) (b : Nat) :
    (h.setVal a v).Live b ↔ h.Live b := by
  unfold Table.Live
  rw [Table.setVal_cells]
  split
  · constructor
    · rintro ⟨_, _, _, _, e⟩
      cases hc : h.cells[b]? with
      | none => rw [hc] at e; cases e
      | some c =>
          cases c with
          | free => rw [hc] at e; cases e
          | mk => exact ⟨_, _, _, _, rfl⟩
    · rintro ⟨_, _, _, _, e⟩
      exact ⟨_, _, _, _, by rw [e]; rfl⟩
  · exact Iff.rfl

theorem Table.Ok.setVal {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) (a : Nat)
    {v : Val d n} (hv : v.Ok) (he : Evals S Φ Γ false (τ a) (v.den τ)) (hl : ∀ b, v.Refs b → h.Live b) :
    (h.setVal a v).Ok S Φ Γ full τ where
  cells b src val tm id e := by
    have hL : ∀ c, h.Live c → (h.setVal a v).Live c ∧ τ c = τ c := fun c hc =>
      ⟨(h.live_setVal a v c).2 hc, rfl⟩
    rw [Table.setVal_cells] at e
    split at e
    · rename_i hab
      subst hab
      cases hc : h.cells[a]? with
      | none => rw [hc] at e; cases e
      | some c =>
          cases c with
          | free => rw [hc] at e; cases e
          | mk src' val' tm' id' =>
              rw [hc] at e
              cases e
              have := (ok.cells a _ _ _ _ hc).mono hL
              exact { this with
                same := fun hs => by
                  have ⟨_, _, _, h2⟩ := this.same hs
                  exact ⟨v, rfl, h2 _ he, h2⟩
                val := fun w hw => by cases hw; exact ⟨hv, he, fun b hb => (hL b (hl b hb)).1⟩ }
    · exact (ok.cells b _ _ _ _ e).mono hL
  defs := ok.defs_mono fun c _ hc => ⟨(h.live_setVal a v c).2 hc, rfl⟩

theorem Table.Ok.setDef {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) (c : DeclId)
    (ls : List Lvl) {v : Val d n} (hv : v.Ok) (he : Evals S Φ Γ true (.const c ls) (v.den τ))
    (hl : ∀ b, v.Refs b → h.Live b) : (h.setDef c ls v).Ok S Φ Γ full τ where
  cells := ok.cells
  defs c' vs hm w hw := by
    rcases Tree.mem_insert hm with ⟨rfl, rfl⟩ | hm
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨hv, he, hl⟩
      · split at hw
        · rename_i e
          exact ok.defs _ _ (Tree.mem_of_find e) w hw
        · cases hw
    · exact ok.defs c' vs hm w hw

theorem Table.Ok.getDef {h : Table d n} {τ : Nat → Tm d n} (ok : h.Ok S Φ Γ full τ) {c : DeclId}
    {ls : List Lvl} {v : Val d n} (e : h.getDef c ls = some v) :
    v.Ok ∧ Evals S Φ Γ true (.const c ls) (v.den τ) ∧ ∀ a, v.Refs a → h.Live a := by
  unfold Table.getDef at e
  split at e
  · rename_i vs hf
    have key : ∀ (l : List (List Lvl × Val d n)), l.lookup ls = some v → (ls, v) ∈ l := by
      intro l
      induction l with
      | nil => exact nofun
      | cons w l ih =>
          intro h
          rw [List.lookup_cons] at h
          split at h
          · rename_i hb
            cases h
            rw [eq_of_beq hb]
            exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih h)
    exact ok.defs c vs (Tree.mem_of_find hf) _ (key vs e)
  · cases e

end

end Feijoa.Kernel.Shared
