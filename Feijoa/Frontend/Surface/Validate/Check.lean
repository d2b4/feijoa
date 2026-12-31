import Feijoa.Frontend.Surface.Validate.Key
import Feijoa.Frontend.Surface.Validate.Numbered
import Feijoa.Frontend.Surface.Validate.Same
import Feijoa.Frontend.Surface.Validate.Search
import Feijoa.Frontend.Surface.Validate.Size

/-!
# The matcher decides whether core says the text (`Feijoa.Frontend.Surface.Numbered.check`)

`Validate/Numbered.lean` has the rules. Each way of comparing leads to smaller comparisons: to parts of the
core that do not overlap, or to the same core with less text to read (`Ask.ways_less`). So the depth has a
bound that `check` works out from its input, and `search` finds the answer without asking twice (#668).
-/

namespace Feijoa.Frontend.Surface.Numbered
open Feijoa.Frontend Feijoa.Frontend.Surface

/-! ## Comparisons get smaller -/

/-- The size of the values that the scope holds. -/
def valSize : List Entry → Nat
  | [] => 0
  | .val _ e :: s => e.size + valSize s
  | _ :: s => valSize s

/-- How much text there is to read: `e`, and the values that its names can stand for. -/
def textSize (c : Ctx) (e : SurfaceExpr) : Nat := e.size + valSize c.scope

def coreSize : List Goal → Nat
  | [] => 0
  | g :: gs => g.2.2.size + coreSize gs

/-- What a way of comparing leaves: smaller parts of core, or the same core and less text. -/
def Smaller (P n : Nat) (gs : List Goal) : Prop :=
  (coreSize gs < n ∧ ∀ g ∈ gs, textSize g.1 g.2.1 ≤ P) ∨
  ∃ g, gs = [g] ∧ g.2.2.size ≤ n ∧ textSize g.1 g.2.1 < P

theorem coreSize_append : ∀ (gs hs : List Goal), coreSize (gs ++ hs) = coreSize gs + coreSize hs
  | [], _ => (Nat.zero_add _).symm
  | g :: gs, hs => by simp only [List.cons_append, coreSize, coreSize_append gs hs, Nat.add_assoc]

theorem of_given {b : Bool} {gs gs' : List Goal} : given b gs = some gs' → gs' = gs := by
  cases b
  · exact nofun
  · exact fun h => (Option.some.inj h).symm

/-- What is left is parts of the text, against parts of core that do not overlap. -/
def Parts (c : Ctx) (P n : Nat) (gs : List Goal) : Prop :=
  coreSize gs < n ∧ ∀ g ∈ gs, valSize g.1.scope = valSize c.scope ∧ g.2.1.size < P

theorem opt_parts (c : Ctx) (A? A') : coreSize (opt c A? A') ≤ A'.size ∧
    ∀ g ∈ opt c A? A', valSize g.1.scope = valSize c.scope ∧ g.2.1.size ≤ SurfaceExpr.sizeOpt A? := by
  cases A? with
  | none => exact ⟨Nat.zero_le _, nofun⟩
  | some A => exact ⟨Nat.le_refl _, fun g h => by cases h with | head => exact ⟨rfl, Nat.le_refl _⟩ | tail _ h => cases h⟩

theorem mot_parts (c : Ctx) (m? C') : coreSize (mot c m? C') ≤ C'.size ∧
    ∀ g ∈ mot c m? C', valSize g.1.scope = valSize c.scope ∧ g.2.1.size ≤ SurfaceExpr.sizeMotive m? := by
  cases m? with
  | none => exact ⟨Nat.zero_le _, nofun⟩
  | some A => exact ⟨Nat.le_refl _, fun g h => by cases h with | head => exact ⟨rfl, Nat.le_refl _⟩ | tail _ h => cases h⟩

theorem forall_cons {p : Goal → Prop} {g : Goal} {gs : List Goal} (h : p g) (h' : ∀ g ∈ gs, p g) :
    ∀ k ∈ g :: gs, p k := fun k hk => (List.mem_cons.mp hk).elim (fun e => by rw [e]; exact h) (h' k)

theorem forall_nil {p : Goal → Prop} : ∀ g ∈ ([] : List Goal), p g := fun _ h => absurd h List.not_mem_nil

theorem forall_append {p : Goal → Prop} {gs hs : List Goal} (h : ∀ g ∈ gs, p g) (h' : ∀ g ∈ hs, p g) :
    ∀ g ∈ gs ++ hs, p g := fun g hg => (List.mem_append.mp hg).elim (h g) (h' g)

theorem opt_core (c : Ctx) (A? A') : coreSize (opt c A? A') = if A?.isSome then A'.size else 0 := by
  cases A? <;> rfl

theorem mot_core (c : Ctx) (m? C') : coreSize (mot c m? C') = if m?.isSome then C'.size else 0 := by
  cases m? <;> rfl

theorem opt_text {c : Ctx} {A?} {n : Nat} (h : SurfaceExpr.sizeOpt A? < n) {A'} :
    ∀ g ∈ opt c A? A', valSize g.1.scope = valSize c.scope ∧ g.2.1.size < n := by
  cases A? with
  | none => exact forall_nil
  | some A => exact forall_cons (by exact ⟨rfl, h⟩) forall_nil

theorem mot_text {c : Ctx} {m?} {n : Nat} (h : SurfaceExpr.sizeMotive m? < n) {C'} :
    ∀ g ∈ mot c m? C', valSize g.1.scope = valSize c.scope ∧ g.2.1.size < n := by
  cases m? with
  | none => exact forall_nil
  | some A => exact forall_cons (by exact ⟨rfl, h⟩) forall_nil

local macro "text_part" : tactic => `(tactic|
  (repeat' first
    | exact forall_nil
    | refine forall_cons ?_ ?_
    | refine ⟨rfl, ?_⟩
    | refine forall_append ?_ ?_
    | refine opt_text ?_
    | refine mot_text ?_
   all_goals simp only [SurfaceExpr.size, SurfaceExpr.sizeOpt, SurfaceExpr.sizeMotive, SurfaceExpr.sizeBranches]; omega))

theorem same_parts {c e t gs} (h : same c e t = some gs) : Parts c e.size t.size gs := by
  unfold same branches at h
  repeat' first | split at h | (dsimp only at h; split at h)
  all_goals first
    | (cases h; done)
    | (first | have h := of_given h | have h := (Option.some.inj h).symm
       subst h
       refine ⟨?_, ?_⟩
       · first
         | exact ETm.size_pos _
         | (simp only [coreSize, coreSize_append, opt_core, mot_core, ETm.size]; omega)
         | (simp only [coreSize, coreSize_append, opt_core, mot_core, ETm.size]; repeat' split
            all_goals omega)
       · text_part)

theorem spine_size : ∀ (t : ETm) (acc : List ETm),
    (spine t acc).1.size + ETm.sizeList (spine t acc).2 + (spine t acc).2.length =
      t.size + ETm.sizeList acc + acc.length := by
  intro t acc
  induction t, acc using spine.induct with
  | case1 f a acc ih =>
      rw [spine, ih]
      simp only [ETm.sizeList, ETm.size, List.length_cons]; omega
  | case2 t acc h => rw [spine.eq_2 _ _ h]

theorem sizeList_mem : ∀ {ts : List ETm} {t}, t ∈ ts → t.size ≤ ETm.sizeList ts
  | _ :: _, _, .head _ => Nat.le_add_right ..
  | _ :: _, _, .tail _ h => Nat.le_trans (sizeList_mem h) (Nat.le_add_left ..)

theorem collect_size : ∀ (e : SurfaceExpr) (acc : List SurfaceExpr) (n : Nat), e.size ≤ n →
    (∀ a ∈ acc, a.size < n) → ∀ a ∈ (collectSurfaceAppAux e acc).2, a.size < n := by
  intro e acc
  induction e, acc using collectSurfaceAppAux.induct with
  | case1 f u acc ih =>
      intro n hn ha
      rw [collectSurfaceAppAux]
      simp only [SurfaceExpr.size] at hn
      exact ih n (by omega) fun a h => (List.mem_cons.mp h).elim (fun e => by rw [e]; omega) (ha a)
  | case2 e acc h => intro n hn ha; rw [collectSurfaceAppAux.eq_2 _ _ h]; exact ha

theorem args_parts {G : Globals} {c : Ctx} {n : Nat} : ∀ {ms as ts gs}, args G c ms as ts = some gs →
    (∀ a ∈ as, a.size < n) → coreSize gs ≤ ETm.sizeList ts ∧
      ∀ g ∈ gs, valSize g.1.scope = valSize c.scope ∧ g.2.1.size < n := by
  intro ms as ts
  fun_induction args G c ms as ts with
  | case1 => intro gs h _; cases h; exact ⟨Nat.le_refl _, forall_nil⟩
  | case2 ms as t ts ih | case4 ms as t ts _ _ ih =>
      intro gs h ha
      have h := ih h ha
      exact ⟨Nat.le_trans h.1 (Nat.le_add_left ..), h.2⟩
  | case3 ms a as t ts ih =>
      intro gs h ha
      match hr : args G c ms as ts, h with
      | some gs, h =>
          cases h
          have h := ih hr fun a h => ha a (List.mem_cons_of_mem _ h)
          have h1 := ha _ (List.mem_cons_self ..)
          simp only [SurfaceExpr.size] at h1
          exact ⟨Nat.add_le_add_left h.1 _, forall_cons ⟨rfl, by dsimp only; omega⟩ h.2⟩
  | case5 => intro _ h; cases h
  | case6 ms a as t ts ih | case7 a as t ts ih =>
      intro gs h ha
      match hr : args G c _ as ts, h with
      | some gs, h =>
          cases h
          have h := ih hr fun a h => ha a (List.mem_cons_of_mem _ h)
          exact ⟨Nat.add_le_add_left h.1 _, forall_cons ⟨rfl, ha _ (List.mem_cons_self ..)⟩ h.2⟩
  | case8 => intro _ h; cases h

theorem spine_nil (t : ETm) : (spine t []).1.size + ETm.sizeList (spine t []).2 + (spine t []).2.length = t.size := by
  have h := spine_size t []
  simp only [ETm.sizeList, List.length_nil] at h; omega

theorem spine_eq {t : ETm} {ts : List ETm} {f} (h : spine t [] = (f, ts)) :
    f.size + ETm.sizeList ts + ts.length = t.size := by
  have h1 := spine_nil t; rwa [h] at h1

theorem spine_lt {t : ETm} {ts : List ETm} {f} (h : spine t [] = (f, ts)) : ETm.sizeList ts < t.size := by
  have h1 := spine_nil t; rw [h] at h1
  have := f.size_pos
  dsimp only at h1; omega

theorem collect_lt (e : SurfaceExpr) : ∀ a ∈ (collectSurfaceApp e).2, a.size < e.size := by
  unfold collectSurfaceApp
  exact collect_size e [] e.size (Nat.le_refl _) (fun _ h => absurd h List.not_mem_nil)

theorem call_parts {G : Globals} {c : Ctx} {e t gs} (h : call G c e t = some gs) : Parts c e.size t.size gs := by
  have ha := collect_lt e
  unfold call at h
  split at h
  rename_i f as he
  rw [he] at ha
  split at h
  · rename_i ts hs
    have ht := spine_lt hs
    split at h
    · split at h
      · have h := args_parts h ha
        exact ⟨Nat.lt_of_le_of_lt h.1 ht, h.2⟩
      · cases h
    · split at h
      · split at h
        · cases h
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨_, _, _, _, _, _, h⟩ := h
          split at h
          · have h := args_parts h ha
            exact ⟨Nat.lt_of_le_of_lt h.1 ht, h.2⟩
          · cases h
      · cases h
  · cases h

theorem selfCall_nil {G : Globals} {c : Ctx} {e t gs} (h : selfCall G c e t = some gs) : gs = [] := by
  unfold selfCall at h
  split at h
  · dsimp only at h
    split at h
    · exact of_given h
    · exact of_given h
    · cases h
  · cases h

theorem projStep_lt {G : Globals} {t : ETm} {m p s} (h : projStep G t = some (m, p, s)) : s.size < t.size := by
  unfold projStep at h
  split at h
  · rename_i ts hs
    have ht := spine_lt hs
    dsimp only at h
    split at h
    · match hl : ts.getLast?, h with
      | some s, h => cases h; exact Nat.lt_of_le_of_lt (sizeList_mem (List.mem_of_getLast? hl)) ht
    · cases h
  · cases h

theorem mem_if {b : Prop} [Decidable b] {x gs : List Goal} (h : gs ∈ if b then [x] else []) : gs = x := by
  split at h
  · exact List.mem_singleton.mp h
  · exact absurd h List.not_mem_nil

theorem projs_parts {G : Globals} {c : Ctx} {e f} : ∀ {n done t gs}, gs ∈ projs G c e f n done t →
    ∃ s, gs = [(c, e, s)] ∧ s.size < t.size
  | 0, _, _, _, h => by unfold projs at h; cases h
  | n + 1, done, t, gs, h => by
      unfold projs at h
      split at h
      · cases h
      · rename_i m p s hs
        have hs := projStep_lt hs
        dsimp only at h
        rcases List.mem_append.mp h with h | h
        · exact ⟨s, mem_if h, hs⟩
        · have ⟨u, h1, h2⟩ := projs_parts h
          exact ⟨u, h1, Nat.lt_trans h2 hs⟩

theorem find_val {x : Name} : ∀ {sc : List Entry} {y e s}, find x sc = some (.val y e, s) → e.size + valSize s ≤ valSize sc
  | [], _, _, _, h => nomatch h
  | k :: sc, y, e, s, h => by
      unfold find at h
      have go : ∀ b : Bool, (if b then some (k, sc) else find x sc) = some (.val y e, s) →
          e.size + valSize s ≤ valSize (k :: sc) := fun b h => by
        cases b
        · exact Nat.le_trans (find_val h) (by cases k <;> simp only [valSize] <;> omega)
        · cases h; exact Nat.le_refl _
      exact go _ h

theorem ways_smaller {G : Globals} {c e t} : ∀ gs ∈ ways G c e t, Smaller (textSize c e) t.size gs := by
  have parts : ∀ {gs}, Parts c e.size t.size gs → Smaller (textSize c e) t.size gs := fun h =>
    .inl ⟨h.1, fun g hg => by have := h.2 g hg; unfold textSize; omega⟩
  have hpos := t.size_pos
  intro gs h
  unfold ways at h
  simp only [List.mem_append, Option.mem_toList] at h
  rcases h with (((h | h) | h) | h) | h
  · exact parts (same_parts h)
  · exact parts (call_parts h)
  · cases selfCall_nil h
    exact .inl ⟨hpos, forall_nil⟩
  · split at h
    · have h := mem_if h
      subst h
      refine .inl ⟨?_, ?_⟩
      · simp only [coreSize, ETm.size]; omega
      · refine forall_cons ?_ (forall_cons ?_ forall_nil) <;> simp only [textSize, SurfaceExpr.size] <;> omega
    · split at h
      · rename_i a T t a' T' ts hs
        have h := mem_if h
        subst h
        have hl := spine_eq hs
        refine .inl ⟨?_, ?_⟩
        · simp only [coreSize, ETm.size] at hl ⊢; omega
        · refine forall_cons ?_ (forall_cons ?_ forall_nil) <;> simp only [textSize, SurfaceExpr.size] <;> omega
      · cases h
    · have ⟨s, h1, h2⟩ := projs_parts h
      subst h1
      refine .inl ⟨h2, forall_cons ?_ forall_nil⟩
      simp only [textSize, SurfaceExpr.size]; omega
    · have h := mem_if h
      subst h
      refine .inr ⟨_, rfl, Nat.le_refl _, ?_⟩
      rename_i T? e b
      cases T? <;>
        simp only [textSize, Ctx.add, valSize, letRhsExpr, SurfaceExpr.size, SurfaceExpr.sizeOpt] <;> omega
    · split at h
      · rename_i hf
        cases List.mem_singleton.mp h
        have := find_val hf
        refine .inr ⟨_, rfl, Nat.le_refl _, ?_⟩
        simp only [textSize, Ctx.back, SurfaceExpr.size]; omega
      · cases mem_if h
        exact .inl ⟨hpos, forall_nil⟩
      · cases h
    · cases h
  · split at h <;> first
      | (cases h; done)
      | (cases List.mem_singleton.mp h
         refine .inl ⟨?_, forall_cons (Nat.le_refl _) forall_nil⟩
         simp only [coreSize, ETm.size]; omega)

/-- A question of the matcher: does this core say this text? -/
inductive Ask where
  | expr (g : Goal)
  | body (a : At) (e : SurfaceExpr) (t : ETm)

def Ask.core : Ask → ETm
  | .expr g => g.2.2
  | .body _ _ t => t

def paramSize : List SurfaceParam → Nat
  | [] => 0
  | p :: ps => p.ty.size + paramSize ps

def Ask.text : Ask → Nat
  | .expr g => textSize g.1 g.2.1
  | .body a e _ => textSize a.c e + paramSize a.left + 1

/-- The smaller questions of which one row must hold. -/
def Ask.ways (G : Globals) : Ask → List (List Ask)
  | .expr g => (Numbered.ways G g.1 g.2.1 g.2.2).map (·.map .expr)
  | .body a e t => (bodyWays a e t).map fun w => w.1.map .expr ++ w.2.toList.map fun b => .body b.1 b.2.1 b.2.2

theorem under_size {n : Nat} {ty t t'} (h : under ty n t = some t') : t'.size ≤ t.size := by
  fun_induction under ty n t with
  | case1 => cases h; exact Nat.le_refl _
  | case2 _ _ _ _ _ _ ih | case5 _ _ _ _ _ ih => have := ih h; simp only [ETm.size]; omega
  | _ => cases h

theorem valSize_append : ∀ (s s' : List Entry), valSize (s ++ s') = valSize s + valSize s'
  | [], _ => (Nat.zero_add _).symm
  | k :: s, s' => by
      have := valSize_append s s'
      cases k <;> simp only [List.cons_append, valSize, this, Nat.add_assoc]

theorem valSize_tele : ∀ (v : Nat) (ps : List SurfaceParam), valSize (tele v ps) = 0
  | _, [] => rfl
  | v, _ :: ps => by unfold tele; rw [valSize_append, valSize_tele]; rfl

theorem sufMot_parts {c : Ctx} {ps m? C' gs} (h : sufMot c ps m? C' = some gs) :
    coreSize gs ≤ C'.size ∧
      ∀ g ∈ gs, valSize g.1.scope = valSize c.scope ∧ g.2.1.size ≤ SurfaceExpr.sizeMotive m? := by
  unfold sufMot at h
  split at h
  · cases h; exact ⟨Nat.zero_le _, forall_nil⟩
  · have ⟨C, hC, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    refine ⟨under_size hC, forall_cons ⟨?_, Nat.le_refl _⟩ forall_nil⟩
    simp only [valSize, valSize_append, valSize_tele, Nat.zero_add]

theorem branch_parts {c : Ctx} {ps x k t v es b b' g} (h : branch c ps x k t v es b b' = some g)
    (he : valSize es = 0) :
    g.2.2.size ≤ b'.size ∧ valSize g.1.scope = valSize c.scope ∧ g.2.1.size = b.size := by
  have ⟨C, hC, h⟩ := Option.map_eq_some_iff.mp h
  subst h
  refine ⟨under_size hC, ?_, rfl⟩
  simp only [valSize, valSize_append, valSize_tele, he, Nat.zero_add]

theorem recursion_parts {a : At} {e t gs} (h : recursion a e t = some gs) : Parts a.c e.size t.size gs := by
  unfold recursion at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l, _, h⟩ := h
    split at h
    · cases h
    · split at h <;> first
      | (cases h; done)
      | (split at h
         · cases h
         · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
           obtain ⟨ms, hm, z, hz, s, hs, h⟩ := h
           subst h
           have hm := sufMot_parts hm
           have hz := branch_parts hz rfl
           have hs := branch_parts hs rfl
           refine ⟨?_, forall_append (fun g hg => ⟨(hm.2 g hg).1, ?_⟩) (forall_cons ⟨rfl, ?_⟩
             (forall_cons ⟨hz.2.1, ?_⟩ (forall_cons ⟨hs.2.1, ?_⟩ forall_nil)))⟩
           · simp only [coreSize, coreSize_append, ETm.size]; omega
           · have := (hm.2 g hg).2
             simp only [SurfaceExpr.size]; omega
           all_goals simp only [SurfaceExpr.size, SurfaceExpr.sizeBranches]; omega)
  · cases h

def coreSizes : List Ask → Nat
  | [] => 0
  | q :: qs => q.core.size + coreSizes qs

/-- What a way leaves is smaller: parts of the core, or the same core and less text. -/
def Less (P n : Nat) (qs : List Ask) : Prop :=
  (coreSizes qs < n ∧ ∀ q ∈ qs, q.text ≤ P) ∨ ∃ q, qs = [q] ∧ q.core.size ≤ n ∧ q.text < P

theorem coreSizes_append : ∀ (gs : List Goal) (qs : List Ask),
    coreSizes (gs.map .expr ++ qs) = coreSize gs + coreSizes qs
  | [], _ => (Nat.zero_add _).symm
  | g :: gs, qs => by
      have := coreSizes_append gs qs
      simp only [List.map, List.cons_append, coreSizes, coreSize, this, Ask.core, Nat.add_assoc]

theorem parts_less {c : Ctx} {P m n : Nat} {gs : List Goal} {qs : List Ask}
    (h : ∀ g ∈ gs, valSize g.1.scope = valSize c.scope ∧ g.2.1.size ≤ m) (hP : m + valSize c.scope ≤ P)
    (hn : coreSize gs + coreSizes qs < n) (hq : ∀ q ∈ qs, q.text ≤ P) : Less P n (gs.map .expr ++ qs) :=
  .inl ⟨coreSizes_append gs qs ▸ hn, fun q hq' => (List.mem_append.mp hq').elim (fun h' => by
    have ⟨g, hg, e⟩ := List.mem_map.mp h'
    have := h g hg
    subst e
    simp only [Ask.text, textSize]; omega) (hq q)⟩

theorem Ask.ways_less (G : Globals) : ∀ (q : Ask), ∀ qs ∈ q.ways G, Less q.text q.core.size qs
  | .expr g, qs, h => by
      have ⟨gs, hg, e⟩ := List.mem_map.mp h
      subst e
      rcases ways_smaller gs hg with ⟨h1, h2⟩ | ⟨g, h1, h2⟩
      · refine .inl ⟨?_, fun q hq => ?_⟩
        · have := coreSizes_append gs []
          rw [List.append_nil] at this; rw [this]; exact h1
        · have ⟨g, hg, e⟩ := List.mem_map.mp hq
          subst e; exact h2 g hg
      · subst h1; exact .inr ⟨_, rfl, h2⟩
  | .body a e t, qs, h => by
      have ⟨w, hw, e'⟩ := List.mem_map.mp h
      subst e'
      unfold bodyWays at hw
      simp only [List.mem_append] at hw
      rcases hw with ((hw | hw) | hw) | hw
      · have ⟨gs, hg, e'⟩ := List.mem_map.mp hw
        subst e'
        have h := recursion_parts (Option.mem_toList.mp hg)
        exact parts_less (qs := []) (fun g hg => ⟨(h.2 g hg).1, Nat.le_of_lt (h.2 g hg).2⟩)
          (by simp only [Ask.text, textSize]; omega) h.1 (fun _ h => absurd h List.not_mem_nil)
      · split at hw
        · cases List.mem_singleton.mp hw
          rename_i p ps _ _ _ _ hl
          refine .inl ⟨?_, fun q hq => ?_⟩
          · simp only [List.map, Option.toList, List.cons_append, List.nil_append, coreSizes, Ask.core, ETm.size]; omega
          · simp only [List.map, Option.toList, List.cons_append, List.nil_append] at hq
            rcases List.mem_cons.mp hq with h | h
            · subst h; simp only [Ask.text, textSize, hl, paramSize]; omega
            · cases List.mem_singleton.mp h; simp only [Ask.text, textSize, Ctx.bind, valSize, hl, paramSize]; omega
        · rename_i T? e b hl
          rcases List.mem_append.mp hw with hw | hw
          · repeat' split at hw
            all_goals first
              | (cases hw; done)
              | (cases List.mem_singleton.mp hw
                 refine parts_less (m := SurfaceExpr.sizeOpt T? + e.size) (forall_append (fun g hg => ?_)
                   (forall_cons ⟨rfl, Nat.le_add_left ..⟩ forall_nil)) ?_ ?_ fun q hq => ?_
                 · have := opt_text (Nat.lt_succ_self _) g hg
                   exact ⟨this.1, by omega⟩
                 · simp only [Ask.text, textSize, SurfaceExpr.size]; omega
                 · simp only [coreSize, coreSize_append, opt_core, Option.toList, List.map, coreSizes, Ask.core, ETm.size]
                   split <;> omega
                 · cases List.mem_singleton.mp hq
                   simp only [Ask.text, textSize, Ctx.bind, valSize, SurfaceExpr.size]; omega)
          · split at hw
            · cases List.mem_singleton.mp hw
              refine .inr ⟨_, rfl, Nat.le_refl _, ?_⟩
              cases T? <;> simp only [Ask.text, textSize, Ctx.add, valSize, letRhsExpr, SurfaceExpr.size,
                SurfaceExpr.sizeOpt, hl, paramSize] <;> omega
            · cases hw
        · cases hw
      · split at hw
        · cases List.mem_singleton.mp hw
          refine .inr ⟨_, rfl, Nat.le_refl _, ?_⟩
          simp only [Ask.text]; omega
        · cases hw
      · split at hw <;> first
          | (cases hw; done)
          | (cases List.mem_singleton.mp hw
             refine .inl ⟨?_, fun q hq => ?_⟩
             · simp only [List.map, Option.toList, List.nil_append, coreSizes, Ask.core, ETm.size]; omega
             · cases List.mem_singleton.mp hq; exact Nat.le_refl _)


/-- More than the sum of the ranks of the questions in one way (`Ask.falls`). -/
def Ask.rank (q : Ask) : Nat := q.core.size * (q.text + 1)

theorem Ask.rank_pos (q : Ask) : 0 < q.rank := Nat.mul_pos q.core.size_pos (Nat.succ_pos _)

def rankSum : List Ask → Nat
  | [] => 0
  | q :: qs => q.rank + rankSum qs

theorem rankSum_le {P : Nat} : ∀ {qs : List Ask}, (∀ q ∈ qs, q.text ≤ P) → rankSum qs ≤ coreSizes qs * (P + 1)
  | [], _ => Nat.zero_le _
  | q :: qs, h => by
      rw [rankSum, coreSizes, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ (h q (List.mem_cons_self ..))))
        (rankSum_le fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Ask.falls {G : Globals} {q : Ask} {qs : List Ask} (h : qs ∈ q.ways G) : rankSum qs < q.rank := by
  rcases q.ways_less G qs h with ⟨h1, h2⟩ | ⟨r, h1, h2, h3⟩
  · exact Nat.lt_of_le_of_lt (rankSum_le h2) (Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos _))
  · subst h1
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h2)
      (Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h3) q.core.size_pos)

theorem rank_le_sum : ∀ {qs : List Ask} {q}, q ∈ qs → q.rank ≤ rankSum qs
  | _ :: _, _, .head _ => Nat.le_add_right ..
  | _ :: _, _, .tail _ h => Nat.le_trans (rank_le_sum h) (Nat.le_add_left ..)

/-! ## The checker, and its proof -/

deriving instance DecidableEq for SurfaceParam
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Ctx
deriving instance DecidableEq for At
deriving instance DecidableEq for Ask

/-- `h` with what the names in scope stand for. -/
def scopeKey : List Entry → Nat → Nat
  | [], h => h
  | .val _ e :: s, h => scopeKey s (e.key h)
  | .con _ t _ :: s, h => scopeKey s (t.key h)
  | .self .. :: s, h => scopeKey s (mix h 0)
  | .var _ l :: s, h | .dim _ l :: s, h => scopeKey s (mix h (l + 1))

/-- The number by which the answer to `q` is found again (`Validate/Key.lean`). Questions can differ in the scope,
    the text or the core alone, so all three count. -/
def Ask.key : Ask → Nat
  | .expr (c, e, t) => mix (t.key (e.key (scopeKey c.scope 0))) 0
  | .body a e t => mix (t.key (e.key (scopeKey a.c.scope 0))) 1

theorem Ask.key_lt : ∀ q : Ask, q.key < 2 ^ 32
  | .expr _ | .body .. => Nat.mod_lt _ (by decide)

/-- Whether the answer to `q` is yes. -/
def Ask.holds (G : Globals) (q : Ask) : Bool :=
  (search (Ask.ways G) Ask.key (fun q r => decide (q = r)) (q.rank + 1) q .none).1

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

theorem Ask.holds_iff {G : Globals} (q : Ask) : q.holds G = true ↔ q.Holds G :=
  (search_right (M := Ask.Holds G) (rank := Ask.rank) Ask.holds_iff_ways (fun _ _ => of_decide_eq_true)
    (fun _ _ hq _ hr => Nat.lt_of_le_of_lt (rank_le_sum hr) (Ask.falls hq)) (Nat.lt_succ_self _) Seen.none_right).1

/-- **`check` accepts exactly what the rules allow.** -/
theorem check_iff {G : Globals} {c e t} : check G c e t = true ↔ Matches G c e t := Ask.holds_iff _

theorem checkBody_iff {G : Globals} {a e t} : checkBody G a e t = true ↔ Body G a e t := Ask.holds_iff _

end Feijoa.Frontend.Surface.Numbered
