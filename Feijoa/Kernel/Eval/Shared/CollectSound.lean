import Feijoa.Kernel.Eval.Shared.TableSound

/-!
# A collection keeps what is needed

`Table.Ok.collect`: after a collection the table is still right, and the cells that the waiting steps
need are still in use and stand for the same terms.

The marks are right because of what holds during `Mark.scan` (`Scanned`): each marked cell is still to
do, or everything that it refers to is marked.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

variable {d n : Nat}

/-! ## Marks -/

def Marked (on : Array Nat) (a : Nat) : Prop := ∃ b, on[a]? = some b ∧ b ≠ 0

/-- `m'` has the marks of `m` and marks for the cells in `R`. Where a mark changed, the cell is to do. -/
structure Marks (m m' : Mark) (R : Nat → Prop) : Prop where
  size : m'.on.size = m.on.size
  todo : ∀ a ∈ m.todo, a ∈ m'.todo
  old : ∀ a, Marked m.on a → Marked m'.on a
  same : ∀ a, a ∈ m'.todo ∨ m'.on[a]? = m.on[a]?
  new : ∀ a, R a → a < m.on.size → Marked m'.on a

namespace Marks
variable {m m₁ m₂ : Mark} {R R₁ R₂ : Nat → Prop}

theorem refl (h : ∀ a, ¬ R a) : Marks m m R :=
  ⟨rfl, fun _ h => h, fun _ h => h, fun _ => .inr rfl, fun a ha => absurd ha (h a)⟩

theorem trans (h₁ : Marks m m₁ R₁) (h₂ : Marks m₁ m₂ R₂) (i : ∀ a, R a → R₁ a ∨ R₂ a) : Marks m m₂ R where
  size := h₂.size.trans h₁.size
  todo a ha := h₂.todo a (h₁.todo a ha)
  old a ha := h₂.old a (h₁.old a ha)
  same a := by
    rcases h₂.same a with h | h
    · exact .inl h
    · rcases h₁.same a with h' | h'
      · exact .inl (h₂.todo a h')
      · exact .inr (h.trans h')
  new a ha hl := by
    rcases i a ha with h | h
    · exact h₂.old a (h₁.new a h hl)
    · exact h₂.new a h (h₁.size ▸ hl)

theorem imp (h : Marks m m₁ R₁) (i : ∀ a, R a → R₁ a) : Marks m m₁ R :=
  { h with new := fun a ha => h.new a (i a ha) }

theorem work (h : Marks m m₁ R) (w : Nat) : Marks m { m₁ with work := w } R :=
  ⟨h.size, h.todo, h.old, h.same, h.new⟩
end Marks

theorem marks_arg {l : Nat} (hl : l ≠ 0) (m : Mark) (x : Arg d n) : Marks m (m.arg l x) x.Refs := by
  cases x with
  | atom => exact .refl fun _ h => h
  | ref a =>
      obtain ⟨on, todo, w⟩ := m
      simp only [Mark.arg]
      split
      · rename_i e
        refine ⟨rfl, fun _ h => h, fun _ h => h, fun _ => .inr rfl, fun b hb hs => ?_⟩
        cases hb
        rw [Array.getElem?_eq_getElem hs] at e; cases e
      · rename_i b e
        split
        · rename_i hb
          refine ⟨rfl, fun _ h => h, fun _ h => h, fun _ => .inr rfl, fun a' ha _ => ?_⟩
          cases ha
          refine ⟨b, e, fun h => hl ?_⟩
          rw [h] at hb
          exact (Nat.or_eq_zero_iff.mp hb).2
        · have hne : b ||| l ≠ 0 := fun h => hl (Nat.or_eq_zero_iff.mp h).2
          have hs : a < on.size := by
            rcases Nat.lt_or_ge a on.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at e; cases e
          have self : (on.setIfInBounds a (b ||| l))[a]? = some (b ||| l) :=
            Array.getElem?_setIfInBounds_self_of_lt hs
          refine ⟨Array.size_setIfInBounds, fun _ h => List.mem_cons_of_mem _ h, fun c hc => ?_, fun c => ?_, ?_⟩
          · by_cases h : a = c
            · subst h; exact ⟨_, self, hne⟩
            · obtain ⟨b', h1, h2⟩ := hc
              exact ⟨b', by rwa [Array.getElem?_setIfInBounds_ne h], h2⟩
          · by_cases h : a = c
            · subst h; exact .inl (List.mem_cons_self ..)
            · exact .inr (Array.getElem?_setIfInBounds_ne h)
          · intro c hc _
            cases hc
            exact ⟨_, self, hne⟩

theorem env_refs_zero {a : Nat} : ∀ {k : Nat} (ρ : Env d n k), ¬ ρ.Refs 0 a
  | _, .nil, h => h
  | _, .cons ρ _, h => by
      rcases h with ⟨h, _⟩ | h
      · cases h
      · exact env_refs_zero ρ h

theorem marks_env {l : Nat} (hl : l ≠ 0) : ∀ {k : Nat} (ρ : Env d n k) (m : Mark) (need : Nat),
    Marks m (m.env l need ρ) (ρ.Refs need)
  | _, .nil, _, _ => .refl fun _ h => h
  | _, .cons ρ x, m, need => by
      simp only [Mark.env]
      split
      · rename_i h; subst h
        exact .refl fun _ => env_refs_zero _
      · by_cases hb : need % 2 = 1
        · simp only [hb, ↓reduceIte]
          exact (marks_arg hl m x).trans (marks_env hl ρ _ _) fun a ha => ha.imp And.right id
        · simp only [hb, ↓reduceIte]
          exact (marks_env hl ρ _ _).imp fun a ha => ha.resolve_left fun h => hb h.1

theorem marks_args {l : Nat} (hl : l ≠ 0) : ∀ (xs : List (Arg d n)) (m : Mark),
    Marks m (m.args l xs) (fun a => ∃ x ∈ xs, x.Refs a)
  | [], _ => .refl fun _ ⟨_, h, _⟩ => nomatch h
  | x :: xs, m => (marks_arg hl m x).trans (marks_args hl xs _) fun a ⟨y, hy, ha⟩ => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl ha
      · exact .inr ⟨y, hy, ha⟩

theorem marks_clo {l : Nat} (hl : l ≠ 0) (c : Clo d n) (m : Mark) : Marks m (m.clo l c) c.Refs := by
  obtain ⟨t, ρ, need, hn⟩ := c
  cases ρ with
  | nil => exact .refl fun _ h => h
  | cons ρ x => exact (marks_env hl (.cons ρ x) m need.get).imp fun a ha => by rwa [hn]

theorem marks_code {l : Nat} (hl : l ≠ 0) (s : Code d n) (m : Mark) : Marks m (m.code l s) s.Refs := by
  cases s with
  | clo c => exact marks_clo hl c m
  | elim c p => exact (marks_clo hl c m).trans (marks_arg hl _ p) fun _ h => h
  | app c xs => exact (marks_clo hl c m).trans (marks_args hl xs _) fun _ h => h

theorem marks_val {l : Nat} (hl : l ≠ 0) (v : Val d n) (m : Mark) : Marks m (m.val l v) v.Refs := by
  cases v with
  | clo c => exact marks_clo hl c m
  | con1 _ x => exact marks_arg hl m x
  | con2 _ x y => exact (marks_arg hl m x).trans (marks_arg hl _ y) fun _ h => h
  | tm => exact .refl fun _ h => h

theorem marks_roots : ∀ (rs : List (Root d n)) (m : Mark), Marks m (m.roots rs) (RootRefs rs)
  | [], _ => .refl fun _ ⟨_, h, _⟩ => nomatch h
  | r :: rs, m => by
      have split : ∀ a, RootRefs (r :: rs) a → r.Refs a ∨ RootRefs rs a := fun a ⟨y, hy, ha⟩ => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inl ha
        · exact .inr ⟨y, hy, ha⟩
      cases r with
      | code s => exact ((marks_code Nat.one_ne_zero s m).work _).trans (marks_roots rs _) split
      | args xs => exact (marks_args Nat.one_ne_zero xs m).trans (marks_roots rs _) split
      | upd a =>
          exact (marks_arg (d := d) (n := n) (by decide) m (.ref a)).trans (marks_roots rs _) split

theorem marks_vals : ∀ (vs : List (List Lvl × Val d n)) (m : Mark),
    Marks m (m.vals vs) (fun a => ∃ w ∈ vs, w.2.Refs a)
  | [], _ => .refl fun _ ⟨_, h, _⟩ => nomatch h
  | v :: vs, m => (marks_val Nat.one_ne_zero v.2 m).trans (marks_vals vs _) fun a ⟨y, hy, ha⟩ => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl ha
      · exact .inr ⟨y, hy, ha⟩

theorem marks_defs : ∀ (t : Tree (List (List Lvl × Val d n))) (m : Mark),
    Marks m (m.defs t) (fun a => ∃ c vs, t.Mem c vs ∧ ∃ w ∈ vs, w.2.Refs a)
  | .leaf, _ => .refl fun _ ⟨_, _, h, _⟩ => h
  | .node _ vs l r, m =>
      ((marks_vals vs m).trans (marks_defs l _) (R := fun a => (∃ w ∈ vs, w.2.Refs a) ∨
        ∃ c vs, l.Mem c vs ∧ ∃ w ∈ vs, w.2.Refs a) fun _ h => h).trans (marks_defs r _)
        fun a ⟨c, vs', hm, h⟩ => by
          rcases hm with ⟨_, rfl⟩ | hm | hm
          · exact .inl (.inl h)
          · exact .inl (.inr ⟨c, vs', hm, h⟩)
          · exact .inr ⟨c, vs', hm, h⟩

/-- The cells that a cell refers to. -/
def Cell.Refs : Cell d n → Nat → Prop
  | .free, _ => False
  | .mk src val _ _, a => (∃ s, src = .code s ∧ s.Refs a) ∨ ∃ v, val = some v ∧ v.Refs a

theorem level_ne_zero (b : Nat) : level b ≠ 0 := by
  unfold level; split
  · exact Nat.one_ne_zero
  · assumption

theorem marks_cell (b : Nat) (c : Cell d n) (m : Mark) : Marks m (Mark.cell b m c) c.Refs := by
  cases c with
  | free => exact .refl fun _ h => h
  | mk src val tm id =>
      have hs : ∀ (m : Mark), Marks m (match (motive := Src d n → Option (Val d n) → Mark) src, val with
          | .code s, some _ => m.code 2 s
          | .code s, none => m.code (level b) s
          | _, _ => m) (fun a => ∃ s, src = .code s ∧ s.Refs a) := by
        intro m
        cases src with
        | code s =>
            cases val with
            | none => exact (marks_code (level_ne_zero b) s m).imp fun _ ⟨_, e, h⟩ => by cases e; exact h
            | some => exact (marks_code (by decide) s m).imp fun _ ⟨_, e, h⟩ => by cases e; exact h
        | same => exact .refl fun _ ⟨_, e, _⟩ => nomatch e
        | gone => exact .refl fun _ ⟨_, e, _⟩ => nomatch e
      have hv : ∀ (m : Mark), Marks m (match (motive := Src d n → Option (Val d n) → Mark) src, val with
          | _, none => m
          | .same, some v => m.val (level b) v
          | _, some v => m.val 1 v) (fun a => ∃ v, val = some v ∧ v.Refs a) := by
        intro m
        cases val with
        | none => cases src <;> exact .refl fun _ ⟨_, e, _⟩ => nomatch e
        | some v =>
            cases src with
            | same => exact (marks_val (level_ne_zero b) v m).imp fun _ ⟨_, e, h⟩ => by cases e; exact h
            | code => exact (marks_val Nat.one_ne_zero v m).imp fun _ ⟨_, e, h⟩ => by cases e; exact h
            | gone => exact (marks_val Nat.one_ne_zero v m).imp fun _ ⟨_, e, h⟩ => by cases e; exact h
      exact (hs m).trans (hv _) fun _ h => h

/-! ## Scanning -/

section
variable (drop : Bool) (want : Tree Unit) (cs : Array (Cell d n))

/-- What is left of a cell that is marked with `b`. -/
def Cell.left (drop : Bool) (want : Tree Unit) (b : Nat) (c : Cell d n) : Cell d n :=
  c.strip (keepBits drop want b c)

/-- Each marked cell is still to do, or all that it refers to is marked. -/
structure Scanned (on : Array Nat) (todo : List Nat) : Prop where
  size : on.size = cs.size
  refs : ∀ a b c, on[a]? = some b → b ≠ 0 → cs[a]? = some c → a ∈ todo ∨
    ∀ r, (c.left drop want b).Refs r → r < cs.size → Marked on r

variable {drop want cs}

theorem Scanned.marks {m m' : Mark} {R : Nat → Prop} (h : Scanned drop want cs m.on m.todo)
    (g : Marks m m' R) : Scanned drop want cs m'.on m'.todo where
  size := g.size.trans h.size
  refs a b c hb hne hc := by
    rcases g.same a with h' | h'
    · exact .inl h'
    · rcases h.refs a b c (h' ▸ hb) hne hc with h'' | h''
      · exact .inl (g.todo a h'')
      · exact .inr fun r hr hs => g.old r (h'' r hr hs)

theorem Scanned.scan : ∀ (fuel : Nat) (m m' : Mark), Scanned drop want cs m.on m.todo →
    m.scan drop want cs fuel = some m' →
    Scanned drop want cs m'.on [] ∧ ∀ a, Marked m.on a → Marked m'.on a
  | 0, _, _, _, e => nomatch e
  | fuel + 1, ⟨on, [], w⟩, m', h, e => by cases e; exact ⟨h, fun _ h => h⟩
  | fuel + 1, ⟨on, a :: todo, w⟩, m', h, e => by
      simp only [Mark.scan] at e
      split at e
      · rename_i c b hc hb
        have g := marks_cell (keepBits drop want b c) (c.left drop want b) ⟨on, todo, w + 1⟩
        have := Scanned.scan fuel _ m' ?_ e
        · exact ⟨this.1, fun x hx => this.2 x (g.old x hx)⟩
        · refine ⟨g.size.trans h.size, fun a' b' c' hb' hne hc' => ?_⟩
          rcases g.same a' with h' | h'
          · exact .inl h'
          · by_cases e : a' = a
            · subst e
              refine .inr fun r hr hs => g.new r ?_ (h.size ▸ hs)
              rw [hc] at hc'; cases hc'
              cases hb.symm.trans (h'.symm.trans hb')
              exact hr
            · rcases h.refs a' b' c' (h' ▸ hb') hne hc' with h'' | h''
              · exact .inl (g.todo a' ((List.mem_cons.mp h'').resolve_left e))
              · exact .inr fun r hr hs => g.old r (h'' r hr hs)
      · rename_i hn
        refine Scanned.scan fuel ⟨on, todo, w + 1⟩ m' ⟨h.size, fun a' b' c' hb' hne hc' => ?_⟩ e
        refine (h.refs a' b' c' hb' hne hc').imp_left fun h' => ?_
        refine (List.mem_cons.mp h').resolve_left ?_
        rintro rfl
        exact hn _ _ hc' hb'
end

/-! ## Freeing -/

theorem sweep_get (drop : Bool) (want : Tree Unit) (on : Array Nat) : ∀ (i : Nat) (cs : Array (Cell d n))
    (fr : Array Nat) (a : Nat), (sweep drop want on i cs fr).1[a]? =
      if a < i then
        match on[a]? with
        | some (b + 1) => (cs[a]?).map (Cell.left drop want (b + 1))
        | _ => (cs[a]?).map fun _ => .free
      else cs[a]?
  | 0, _, _, a => by simp only [sweep, Nat.not_lt_zero, ↓reduceIte]
  | i + 1, cs, fr, a => by
      have key : ∀ (f : Cell d n → Cell d n) (fr : Array Nat),
          (∀ x : Option (Cell d n), (match on[i]? with
            | some (b + 1) => x.map (Cell.left drop want (b + 1))
            | _ => x.map fun _ => .free) = x.map f) →
          (sweep drop want on i (cs.modify i f) fr).1[a]? =
            if a < i + 1 then
              match on[a]? with
              | some (b + 1) => (cs[a]?).map (Cell.left drop want (b + 1))
              | _ => (cs[a]?).map fun _ => .free
            else cs[a]? := by
        intro f fr hf
        rw [sweep_get drop want on i, Array.getElem?_modify]
        rcases Nat.lt_trichotomy a i with h | h | h
        · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_right (Nat.ne_of_gt h)]
        · subst h
          rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), ite_eq_left rfl, hf]
        · rw [ite_eq_right (Nat.lt_asymm h), ite_eq_right (Nat.ne_of_lt h), ite_eq_right (by omega)]
      simp only [sweep]
      split
      · rename_i b hb
        exact key _ _ fun x => by rw [hb]; rfl
      · rename_i hb
        refine key _ _ fun x => ?_
        split
        · rename_i b hb'; exact absurd hb' (hb b)
        · rfl

/-! ## The collection -/

variable [cmp : GlueCmp] {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {full : Bool} {τ : Nat → Tm d n}

theorem whnfTm_isNormal {t : Tm d n} (h : isNormal t = true) (F : Nat) (u : Bool) :
    whnfTm (F + 1) u S Φ Γ t = .ok t := by
  cases t with
  | unOp op => cases op <;> first | rfl | cases h
  | binOp op => cases op <;> first | rfl | cases h
  | leaf k => cases k <;> rfl
  | cBinder op => cases op <;> rfl
  | _ => first | rfl | cases h

omit cmp in
theorem Code.isNormal_den {s : Code d n} (h : s.isIntro = true) (τ : Nat → Tm d n) :
    isNormal (s.den τ) = true := by
  cases s with
  | clo c =>
      obtain ⟨t, ρ, _, _⟩ := c
      cases t with
      | unOp op => cases op <;> first | rfl | cases h
      | binOp op => cases op <;> first | rfl | cases h
      | _ => first | rfl | cases h
  | _ => cases h

omit cmp in
theorem or3_and (b : Nat) : (b ||| 3) &&& 2 ≠ 0 ∧ (b ||| 3) &&& 1 ≠ 0 ∧ (b ||| 3) &&& 6 ≠ 4 := by
  have bit : ∀ (x i : Nat), x.testBit i = true → x ≠ 0 := fun x i h e => by
    rw [e, Nat.zero_testBit] at h; cases h
  refine ⟨bit _ 1 ?_, bit _ 0 ?_, fun e => ?_⟩
  · rw [Nat.testBit_and, Nat.testBit_or, show Nat.testBit 3 1 = true from rfl, Bool.or_true]; rfl
  · rw [Nat.testBit_and, Nat.testBit_or, show Nat.testBit 3 0 = true from rfl, Bool.or_true]; rfl
  · have := congrArg (·.testBit 1) e
    simp only [Nat.testBit_and, Nat.testBit_or, show Nat.testBit 3 1 = true from rfl, Bool.or_true] at this
    cases this

/-- What is left of a cell is right, if what that refers to is still in use. -/
theorem CellOk.left {L L' : Nat → Prop} {t : Tm d n} {src src' : Src d n} {val val' : Option (Val d n)}
    {tm tm' : Option (Tm d n)} {id id' : Nat} {drop : Bool} {want : Tree Unit} {b : Nat}
    (h : CellOk S Φ Γ full L τ t src val tm) (hd : full = true → drop = false)
    (e : (Cell.mk src val tm id).left drop want b = .mk src' val' tm' id')
    (hL : ∀ a, (Cell.mk src' val' tm' id').Refs a → L' a) : CellOk S Φ Γ full L' τ t src' val' tm' := by
  -- The three forms that the result can have.
  have keep : src' = src → val' = val → tm' = tm → CellOk S Φ Γ full L' τ t src' val' tm' := by
    rintro rfl rfl rfl
    exact { h with
      code := fun s hs => ⟨(h.code s hs).1, (h.code s hs).2.1, fun a ha => hL a (.inl ⟨s, hs, ha⟩)⟩
      val := fun v hv => ⟨(h.val v hv).1, (h.val v hv).2.1, fun a ha => hL a (.inr ⟨v, hv, ha⟩)⟩ }
  have hb : full = true → keepBits drop want b (.mk src val tm id) = b ||| 3 := fun hf => by
    simp only [keepBits, hd hf, Bool.not_false, Bool.true_or, ↓reduceIte]
  unfold Cell.left at e
  generalize keepBits drop want b (.mk src val tm id) = b' at e hb
  cases src with
  | code s =>
      have ⟨st, hden, _⟩ := h.code s rfl
      cases val with
      | some v =>
          simp only [Cell.strip] at e
          split at e
          · rename_i h2
            have hf : full = false := by
              cases full with
              | false => rfl
              | true => rw [hb rfl] at h2; exact absurd h2 (or3_and b).1
            cases e
            have ⟨h1, h2, _⟩ := h.val v rfl
            refine
              { code := fun s' hs => ?_
                same := fun hs => ?_
                gone := fun _ => ⟨hf, hden ▸ st.not_lam⟩
                val := fun w hw => by cases hw; exact ⟨h1, h2, fun a ha => hL a (.inr ⟨v, rfl, ha⟩)⟩
                tm := h.tm }
            · split at hs <;> cases hs
            · split at hs
              · rename_i hi
                have hn := s.isNormal_den hi τ
                rw [hden] at hn
                have uniq : ∀ r, Evals S Φ Γ false t r → r = t := fun r hr =>
                  hr.unique ⟨1, whnfTm_isNormal hn 0 false⟩
                exact ⟨v, rfl, uniq _ h2, uniq⟩
              · cases hs
          · split at e
            · cases e
              exact
                { code := fun s' hs => by
                    cases hs; exact ⟨st, hden, fun a ha => hL a (.inl ⟨s, rfl, ha⟩)⟩
                  same := nofun, gone := nofun, val := nofun, tm := h.tm }
            · cases e; exact keep rfl rfl rfl
      | none =>
          simp only [Cell.strip] at e
          split at e
          · rename_i h2
            have hf : full = false := by
              cases full with
              | false => rfl
              | true => rw [hb rfl] at h2; exact absurd h2 (or3_and b).2.2
            cases e
            exact
              { code := nofun, same := nofun, gone := fun _ => ⟨hf, hden ▸ st.not_lam⟩, val := nofun
                tm := h.tm }
          · cases e; exact keep rfl rfl rfl
  | same => cases e; exact keep rfl rfl rfl
  | gone => cases e; exact keep rfl rfl rfl

omit cmp in
theorem left_free {drop : Bool} {want : Tree Unit} {b : Nat} {c : Cell d n} :
    c.left drop want b = .free ↔ c = .free := by
  constructor
  · intro h
    cases c with
    | free => rfl
    | mk src val tm id =>
        unfold Cell.left at h
        generalize keepBits drop want b (.mk src val tm id) = b' at h
        cases src <;> cases val <;> simp only [Cell.strip] at h <;> repeat (first | cases h | split at h)
  · rintro rfl; rfl

omit cmp in
theorem left_refs {drop : Bool} {want : Tree Unit} {b r : Nat} {c : Cell d n}
    (h : (c.left drop want b).Refs r) : c.Refs r := by
  cases c with
  | free => exact h
  | mk src val tm id =>
      unfold Cell.left at h
      generalize keepBits drop want b (.mk src val tm id) = b' at h
      cases src with
      | code s =>
          cases val with
          | some v =>
              simp only [Cell.strip] at h
              split at h
              · rcases h with ⟨s', e, _⟩ | h
                · split at e <;> cases e
                · exact .inr h
              · split at h
                · rcases h with h | ⟨_, e, _⟩
                  · exact .inl h
                  · cases e
                · exact h
          | none =>
              simp only [Cell.strip] at h
              split at h
              · rcases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> cases e
              · exact h
      | same => exact h
      | gone => exact h

theorem Table.Ok.collect {h : Table d n} (ok : h.Ok S Φ Γ full τ) (rs : List (Root d n))
    (hl : ∀ a, RootRefs rs a → h.Live a) :
    (h.collect full rs).Ok S Φ Γ full τ ∧ Keep (RootRefs rs) h τ (h.collect full rs) τ ∧
      (h.collect full rs).missing = h.missing := by
  obtain ⟨cs, ds, fr, l, dr, ms, id, wa⟩ := h
  unfold Table.collect
  dsimp only
  split
  · exact ⟨ok, .refl, rfl⟩
  · rename_i m hm
    have start : Scanned (dr && !full) wa cs (Array.replicate cs.size 0) [] := by
      refine ⟨Array.size_replicate, fun a b c hb hne _ => absurd ?_ hne⟩
      rw [Array.getElem?_replicate] at hb
      split at hb <;> cases hb
      rfl
    have gr := marks_roots rs ⟨Array.replicate cs.size 0, [], 0⟩
    have gd := marks_defs ds (Mark.roots ⟨Array.replicate cs.size 0, [], 0⟩ rs)
    have ⟨done, hold⟩ := ((start.marks (m := ⟨_, [], 0⟩) gr).marks gd).scan _ _ _ hm
    have hroot : ∀ a, RootRefs rs a → a < cs.size → Marked m.on a := fun a ha hs =>
      hold a (gd.old a (gr.new a ha (by rwa [Array.size_replicate])))
    have hdef : ∀ c vs, ds.Mem c vs → ∀ w ∈ vs, ∀ a, w.2.Refs a → a < cs.size → Marked m.on a :=
      fun c vs hc w hw a ha hs =>
        hold a (gd.new a ⟨c, vs, hc, w, hw, ha⟩ (by rw [gr.size, Array.size_replicate]; exact hs))
    have hget := sweep_get (dr && !full) wa m.on cs.size cs #[]
    generalize hsw : sweep (dr && !full) wa m.on cs.size cs #[] = sw at hget
    obtain ⟨cs', fr'⟩ := sw
    dsimp only at hget ⊢
    have lt : ∀ {a : Nat} {c : Cell d n}, cs[a]? = some c → a < cs.size := fun {a c} e => by
      rcases Nat.lt_or_ge a cs.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at e; cases e
    -- The cells in use afterwards are those in use before that are marked.
    have live : ∀ {l' dr'} a, Table.Live ⟨cs, ds, fr, l, dr, ms, id, wa⟩ a → Marked m.on a →
        Table.Live ⟨cs', ds, fr', l', dr', ms, id, wa⟩ a := by
      rintro _ _ a ⟨src, val, tm, i, e⟩ ⟨b, hb, hne⟩
      cases b with
      | zero => exact absurd rfl hne
      | succ b =>
          have := hget a
          dsimp only at e
          rw [ite_eq_left (lt e), hb, e] at this
          simp only [Option.map_some] at this
          cases hc : (Cell.mk src val tm i).left (dr && !full) wa (b + 1) with
          | free => cases left_free.mp hc
          | mk => exact ⟨_, _, _, _, this.trans (congrArg some hc)⟩
    have hfull : full = true → (dr && !full) = false := by rintro rfl; exact Bool.and_false _
    refine ⟨⟨fun a src val tm i e => ?_, fun c vs hc w hw => ?_⟩, fun a ha hl => ?_, rfl⟩
    · dsimp only at e
      have e' := hget a
      split at e'
      · split at e'
        · rename_i b hb
          rw [e] at e'
          cases hc : cs[a]? with
          | none => rw [hc] at e'; cases e'
          | some c =>
              rw [hc] at e'
              simp only [Option.map_some, Option.some.injEq] at e'
              cases c with
              | free => cases e'
              | mk src₀ val₀ tm₀ i₀ =>
                  have ok₀ := ok.cells a _ _ _ _ hc
                  refine ok₀.left hfull e'.symm fun r hr => ?_
                  have hr₀ : Table.Live ⟨cs, ds, fr, l, dr, ms, id, wa⟩ r := by
                    rw [e'] at hr
                    rcases left_refs hr with ⟨s, hs, hr⟩ | ⟨v, hv, hr⟩
                    · exact (ok₀.code s hs).2.2 r hr
                    · exact (ok₀.val v hv).2.2 r hr
                  refine live r hr₀ ?_
                  refine ((done.refs a (b + 1) _ hb (Nat.succ_ne_zero b) hc).resolve_left nofun) r ?_ ?_
                  · rw [← e']; exact hr
                  · obtain ⟨_, _, _, _, e⟩ := hr₀; exact lt e
        · rw [e] at e'
          cases hc : cs[a]? <;> rw [hc] at e' <;> cases e'
      · rename_i hs
        rw [e] at e'
        exact absurd (lt e'.symm) hs
    · have ⟨h1, h2, h3⟩ := ok.defs c vs hc w hw
      refine ⟨h1, h2, fun a ha => live a (h3 a ha) (hdef c vs hc w hw a ha ?_)⟩
      obtain ⟨_, _, _, _, e⟩ := h3 a ha; exact lt e
    · refine ⟨live a hl (hroot a ha ?_), rfl⟩
      obtain ⟨_, _, _, _, e⟩ := hl; exact lt e

end Feijoa.Kernel.Shared
