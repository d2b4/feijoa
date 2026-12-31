import Feijoa.Frontend.Surface.Validate.Place
import Feijoa.Frontend.Surface.Validate.Same
import Feijoa.Frontend.Surface.Validate.Search

/-!
# The matcher decides whether core says the text (`Feijoa.Frontend.Surface.Numbered.check`)

`Validate/Numbered.lean` has the rules, and `Validate/Smaller.lean` proves that every comparison leads to smaller
ones. So the depth has a bound that `check` works out from its input, and `search` finds the answer without asking
twice (#668). It finds an earlier answer by the numbers of the text and the core (`Validate/Place.lean`), so a
question costs the same however large its text is.
-/

namespace Feijoa.Frontend.Surface.Numbered
open Feijoa.Frontend Feijoa.Frontend.Surface

variable {T : Array SurfaceExpr} {C : Array ETm}

/-! ## The first question

Everything in it gets its numbers here: the text and the core, the values in scope and the types of the parameters. -/

/-- What the names of a scope stand for, with numbers from the last argument on, and the next free number. -/
def markAll : List Entry → Nat → List Mark × Nat
  | [], i => ([], i)
  | k :: ks, i =>
      let (m, i) := markAll ks i
      match k with
      | .val _ e =>
          let (x, i) := number SurfaceExpr.kids e.size e i
          (⟨mix (scopeKey m) x.id, some x⟩ :: m, i)
      | k => (⟨k.key (scopeKey m), none⟩ :: m, i)

/-- The numbers of a question: `ss` are its names in scope, `tys` the types of the parameters to come, `e` its text and
    `t` its core. -/
def Ask.placeWith (q : Ask) (ss : List Entry) (tys : List SurfaceExpr) (e : SurfaceExpr) (t : ETm) : Placed :=
  let (m, i) := markAll ss 0
  let (left, i) := numberAll (fun e => number SurfaceExpr.kids e.size e) tys i
  { ask := q, text := (number SurfaceExpr.kids e.size e i).1, core := (number ETm.kids t.size t 0).1, scope := m, left := left }

/-- A question with its numbers. This is the only place where the matcher reads all of the text and the core
    before it compares them. -/
def Ask.place : Ask → Placed
  | .expr (c, e, t) => (Ask.expr (c, e, t)).placeWith c.scope [] e t
  | .body a e t => (Ask.body a e t).placeWith a.c.scope (a.left.map SurfaceParam.ty) e t

private theorem number_text (e : SurfaceExpr) (s : Array SurfaceExpr) :
    ∃ t, TextIs t (number SurfaceExpr.kids e.size e s.size).1 e ∧ Begins s t ∧ t.size = (number SurfaceExpr.kids e.size e s.size).2 :=
  have ⟨t, h1, h2, h3⟩ := number_right SurfaceExpr.kids_size s (Nat.le_refl _)
  ⟨t, ⟨h1, h2⟩, h3⟩

theorem MarksAre.mono {s s' : Array SurfaceExpr} (h : Begins s s') : ∀ {m : List Mark} {ks : List Entry},
    MarksAre s m ks → MarksAre s' m ks
  | [], [], _ => trivial
  | _ :: _, k :: _, ⟨h1, h2⟩ => ⟨by
      cases k with
      | val => exact have ⟨x, h3, h4, h5⟩ := h1; ⟨x, h3, h4, h5.mono h⟩
      | _ => exact h1, h2.mono h⟩

theorem markAll_right : ∀ (ks : List Entry) (s : Array SurfaceExpr),
    ∃ t, MarksAre t (markAll ks s.size).1 ks ∧ Begins s t ∧ t.size = (markAll ks s.size).2
  | [], s => ⟨s, trivial, fun _ _ h => h, rfl⟩
  | k :: ks, s => by
      have ⟨t, h1, h2, h3⟩ := markAll_right ks s
      unfold markAll
      cases k with
      | val x e =>
          have ⟨u, h4, h5, h6⟩ := number_text e t
          rw [h3] at h4 h6
          exact ⟨u, ⟨⟨_, rfl, h4⟩, h1.mono h5⟩, h2.trans h5, h6⟩
      | _ => exact ⟨t, ⟨rfl, h1⟩, h2, h3⟩

private theorem textsAre_of {s : Array SurfaceExpr} : ∀ {xs : List Text} {es : List SurfaceExpr}, xs.map Part.val = es →
    (∀ x ∈ xs, x.Right SurfaceExpr.kids s) → TextsAre s xs es
  | [], [], _, _ => trivial
  | x :: _, _ :: _, h, h' => by
      injection h with h1 h2
      exact ⟨⟨h1, h' x (List.mem_cons_self ..)⟩, textsAre_of h2 fun x hx => h' x (List.mem_cons_of_mem _ hx)⟩

/-- The numbers of the first question are right. -/
theorem Ask.place_right (q : Ask) : q.place.ask = q ∧ ∃ T C, q.place.Right T C := by
  have h (ss tys) (e : SurfaceExpr) (t : ETm) : ∃ T C, TextIs T (q.placeWith ss tys e t).text e ∧
      CoreIs C (q.placeWith ss tys e t).core t ∧ MarksAre T (q.placeWith ss tys e t).scope ss ∧
      TextsAre T (q.placeWith ss tys e t).left tys := by
    have ⟨s, h1, _, h2⟩ := markAll_right ss #[]
    have ⟨s', h3, h4, h5, h6⟩ := numberAll_right (as := tys) (f := fun e => number SurfaceExpr.kids e.size e) s
      fun e _ s => number_right SurfaceExpr.kids_size s (Nat.le_refl _)
    have ⟨T, h7, h8, _⟩ := number_text e s'
    have ⟨C, h9, h10, _⟩ := number_right ETm.kids_size #[] (Nat.le_refl t.size)
    rw [h6] at h7
    rw [h2] at h7 h3 h4
    exact ⟨T, C, h7, ⟨h9, h10⟩, (h1.mono h5).mono h8, textsAre_of h3 fun x hx => (h4 x hx).mono h8⟩
  cases q with
  | expr g => exact ⟨rfl, have ⟨T, C, h1, h2, h3, _⟩ := h g.1.scope [] g.2.1 g.2.2; ⟨T, C, h1, h2, h3⟩⟩
  | body a e t => exact ⟨rfl, h a.c.scope (a.left.map SurfaceParam.ty) e t⟩

/-! ## Finding an answer again -/

deriving instance DecidableEq for SurfaceParam
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Ctx
deriving instance DecidableEq for At

/-- The number by which the answer to a question is found again. It takes three steps, however large the question. -/
def Placed.key (p : Placed) : Nat := mix (mix (scopeKey p.scope) p.text.id) p.core.id

theorem Placed.key_lt (p : Placed) : p.key < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- Whether two scopes are the same. Values of `let`s are compared by their numbers. -/
def sameScope : List Entry → List Mark → List Entry → List Mark → Bool
  | [], _, [], _ => true
  | k :: s, m :: ms, k' :: s', m' :: ms' =>
      (match k, k', m.val, m'.val with
       | .val x _, .val x' _, some e, some e' => nameEq x x' && Nat.beq e.id e'.id
       | .val .., _, _, _ | _, .val .., _, _ => false
       | k, k', _, _ => decide (k = k')) && sameScope s ms s' ms'
  | _, _, _, _ => false

/-- Whether two questions are the same, by their numbers. -/
def Placed.same (p q : Placed) : Bool :=
  Nat.beq p.text.id q.text.id && Nat.beq p.core.id q.core.id && match p.ask, q.ask with
    | .expr (c, _, _), .expr (c', _, _) =>
        Nat.beq c.vars c'.vars && Nat.beq c.dims c'.dims && sameScope c.scope p.scope c'.scope q.scope
    | .body a _ _, .body a' _ _ => decide (a = a')
    | _, _ => false

theorem sameScope_eq : ∀ {s s' : List Entry} {m m' : List Mark}, sameScope s m s' m' = true →
    MarksAre T m s → MarksAre T m' s' → s = s'
  | [], [], _, _, _, _, _ => rfl
  | _ :: _, [], m, m', h, _, _ | [], _ :: _, m, m', h, _, _ => by cases m <;> cases m' <;> cases h
  | k :: s, k' :: s', m :: ms, m' :: ms', h, ⟨h1, h2⟩, ⟨h3, h4⟩ => by
      have ⟨h5, h6⟩ := (Bool.and_eq_true _ _).mp h
      rw [sameScope_eq h6 h2 h4]
      congr 1
      split at h5
      · rename_i e e' he he'
        have ⟨h7, h8⟩ := (Bool.and_eq_true _ _).mp h5
        have ⟨x, hx, hx1, hx2⟩ := h1
        have ⟨x', hx', hx1', hx2'⟩ := h3
        cases he.symm.trans hx
        cases he'.symm.trans hx'
        rw [nameEq_true_iff.mp h7, ← hx1, ← hx1', hx2.same hx2' (Nat.eq_of_beq_eq_true h8)]
      · cases h5
      · cases h5
      · exact of_decide_eq_true h5

theorem Placed.same_eq {p q : Placed} (h : p.same q = true) (hp : p.Right T C) (hq : q.Right T C) : p.ask = q.ask := by
  obtain ⟨p, x, y, m, l⟩ := p
  obtain ⟨q, x', y', m', l'⟩ := q
  unfold Placed.same at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  match p, q, hp, hq with
  | .expr ⟨c, e, t⟩, .expr ⟨c', e', t'⟩, ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5⟩, ⟨⟨q1, q2⟩, ⟨q3, q4⟩, q5⟩ =>
      simp only [Bool.and_eq_true] at h3
      obtain ⟨⟨h4, h5⟩, h6⟩ := h3
      have h6 := sameScope_eq h6 p5 q5
      have h4 := Nat.eq_of_beq_eq_true h4
      have h5 := Nat.eq_of_beq_eq_true h5
      obtain ⟨s, v, d⟩ := c
      obtain ⟨s', v', d'⟩ := c'
      cases h4; cases h5; cases h6
      rw [← p1, ← q1, ← p3, ← q3, p2.same q2 h1, p4.same q4 h2]
  | .body a e t, .body a' e' t', ⟨⟨p1, p2⟩, ⟨p3, p4⟩, _⟩, ⟨⟨q1, q2⟩, ⟨q3, q4⟩, _⟩ =>
      cases of_decide_eq_true h3
      rw [← p1, ← q1, ← p3, ← q3, p2.same q2 h1, p4.same q4 h2]
  | .expr _, .body .., _, _ | .body .., .expr _, _, _ => cases h3

private theorem sameScope_self : ∀ {s : List Entry} {m : List Mark}, MarksAre T m s → sameScope s m s m = true
  | [], [], _ => rfl
  | k :: s, m :: ms, ⟨h1, h2⟩ => by
      unfold sameScope
      refine (Bool.and_eq_true _ _).mpr ⟨?_, sameScope_self h2⟩
      cases k with
      | val x e =>
          have ⟨x', h, _⟩ := h1
          rw [h]
          exact (Bool.and_eq_true _ _).mpr ⟨nameEq_true_iff.mpr rfl, Nat.beq_refl _⟩
      | _ => exact decide_eq_true rfl

/-- So the search finds the answer to a question that it has asked. -/
theorem Placed.same_self {p : Placed} (h : p.Right T C) : p.same p = true := by
  obtain ⟨p, x, y, m, l⟩ := p
  unfold same
  match p, h with
  | .expr ⟨c, e, t⟩, ⟨_, _, h⟩ => simp only [Nat.beq_refl, sameScope_self h, Bool.and_true]
  | .body a e t, _ => simp only [Nat.beq_refl, decide_true, Bool.and_true]

/-! ## The checker, and its proof -/

/-- Whether the answer to `q` is yes. -/
def Ask.holds (G : Globals) (q : Ask) : Bool :=
  (search (Placed.ways G) Placed.key Placed.same (q.rank + 1) q.place .none).1

/-- Whether `t` says `e`. -/
def check (G : Globals) (c : Ctx) (e : SurfaceExpr) (t : ETm) : Bool := (Ask.expr (c, e, t)).holds G

/-- Whether `t` is the body `e`. -/
def checkBody (G : Globals) (a : At) (e : SurfaceExpr) (t : ETm) : Bool := (Ask.body a e t).holds G

/-- What a question asks. -/
def Ask.Holds (G : Globals) : Ask → Prop
  | .expr g => Matches G g.1 g.2.1 g.2.2
  | .body a e t => Body G a e t

theorem Ask.holds_iff_ways {G : Globals} : ∀ q : Ask, q.Holds G ↔ ∃ qs ∈ q.ways G, ∀ r ∈ qs, r.Holds G
  | .expr g => by
      constructor
      · intro ⟨hm, hs⟩
        refine ⟨_, List.mem_map_of_mem hm, fun r hr => ?_⟩
        have ⟨g, hg, e⟩ := List.mem_map.mp hr
        exact e ▸ hs g hg
      · intro ⟨qs, hq, hs⟩
        have ⟨gs, hg, e⟩ := List.mem_map.mp hq
        subst e
        exact .way hg fun g hg => hs _ (List.mem_map_of_mem hg)
  | .body a e t => by
      constructor
      · intro h
        cases h with
        | last hm hs =>
            refine ⟨_, List.mem_map_of_mem hm, fun r hr => ?_⟩
            have ⟨g, hg, e⟩ := List.mem_map.mp (List.append_nil _ ▸ hr)
            exact e ▸ hs g hg
        | step hm hs hb =>
            refine ⟨_, List.mem_map_of_mem hm, fun r hr => ?_⟩
            rcases List.mem_append.mp hr with hr | hr
            · have ⟨g, hg, e⟩ := List.mem_map.mp hr
              exact e ▸ hs g hg
            · cases List.mem_singleton.mp hr; exact hb
      · intro ⟨qs, hq, hs⟩
        have ⟨⟨gs, r⟩, hg, e⟩ := List.mem_map.mp hq
        subst e
        have h := fun g hg => hs _ (List.mem_append_left _ (List.mem_map_of_mem (f := Ask.expr) (a := g) hg))
        match r with
        | none => exact .last hg h
        | some _ => exact .step hg h (hs _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))

/-- What `WaysAre` says of one question of one way. -/
theorem WaysAre.right {ws qs} (h : WaysAre T C ws qs) {w} (hw : w ∈ ws) {p : Placed} (hp : p ∈ w) :
    p.Right T C ∧ ∃ rs ∈ qs, p.ask ∈ rs :=
  ⟨h.2 w hw p hp, _, h.1 ▸ List.mem_map_of_mem hw, List.mem_map_of_mem hp⟩

theorem WaysAre.holds {ws qs} (h : WaysAre T C ws qs) (M : Ask → Prop) :
    (∃ rs ∈ qs, ∀ r ∈ rs, M r) ↔ ∃ w ∈ ws, ∀ p ∈ w, M p.ask := by
  rw [← h.1]
  constructor
  · intro ⟨rs, hr, hM⟩
    have ⟨w, hw, e⟩ := List.mem_map.mp hr
    exact ⟨w, hw, fun p hp => hM _ (e ▸ List.mem_map_of_mem hp)⟩
  · intro ⟨w, hw, hM⟩
    refine ⟨_, List.mem_map_of_mem hw, fun r hr => ?_⟩
    have ⟨p, hp, e⟩ := List.mem_map.mp hr
    exact e ▸ hM p hp

theorem Ask.holds_iff {G : Globals} (q : Ask) : q.holds G = true ↔ q.Holds G := by
  have ⟨h1, T, C, h2⟩ := q.place_right
  have hw (p : Placed) (hp : p.Right T C) := p.ways_right G hp
  have h := search_right (key := Placed.key) (V := Placed.Right T C) (M := fun p => p.ask.Holds G) (rank := fun p => p.ask.rank)
    (fun p hp => (Ask.holds_iff_ways p.ask).trans ((hw p hp).holds fun q => q.Holds G))
    (fun p r hp hr he => by rw [Placed.same_eq he hp hr])
    (fun p hp _ hg _ hr => ((hw p hp).right hg hr).1)
    (fun p hp _ hg _ hr =>
      have ⟨_, qs, hq, hm⟩ := (hw p hp).right hg hr
      Nat.lt_of_le_of_lt (rank_le_sum hm) (Ask.falls hq))
    (by rw [h1]; exact Nat.lt_succ_self _) h2 Seen.none_right
  rw [h1] at h
  exact h.1

/-- **`check` accepts exactly what the rules allow.** -/
theorem check_iff {G : Globals} {c e t} : check G c e t = true ↔ Matches G c e t := Ask.holds_iff _

theorem checkBody_iff {G : Globals} {a e t} : checkBody G a e t = true ↔ Body G a e t := Ask.holds_iff _

end Feijoa.Frontend.Surface.Numbered
