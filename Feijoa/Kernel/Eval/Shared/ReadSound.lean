import Feijoa.Kernel.Eval.Shared.TableSound
import Feijoa.Syntax.FastSubst.Sound

/-!
# Reading back gives the right term

`Table.read` gives the term that an argument stands for, or says that a source is missing
(`Table.Ok.read`). It has fuel for each cell of the table. That is enough, because each cell on the
way stands for a smaller term than the one before it (`below_lt`). So if no collection dropped a
source, none is ever missing.
-/

namespace Feijoa.Kernel.Shared

open Feijoa.Syntax

/-- How many of the numbers below `N` have an `f` below `s`. -/
def below (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => below f s N + if f N < s then 1 else 0

theorem below_le (f : Nat → Nat) (s : Nat) : ∀ N, below f s N ≤ N
  | 0 => Nat.le_refl _
  | N + 1 => by
      have := below_le f s N
      simp only [below]
      split <;> omega

theorem below_mono (f : Nat → Nat) {s s' : Nat} (h : s ≤ s') : ∀ N, below f s N ≤ below f s' N
  | 0 => Nat.le_refl _
  | N + 1 => by
      have := below_mono f h N
      simp only [below]
      split <;> split <;> omega

theorem below_lt (f : Nat → Nat) {a s : Nat} (hs : f a < s) : ∀ {N}, a < N →
    below f (f a) N < below f s N
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
      simp only [below]
      rcases Nat.lt_or_ge a N with h' | h'
      · have := below_lt f hs h'
        split <;> split <;> omega
      · have e : a = N := by omega
        subst e
        have := below_mono f (Nat.le_of_lt hs) a
        rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left hs]
        omega

variable [cmp : GlueCmp] {d n : Nat}

omit cmp in
/-- What reading back does not change of a cell. -/
def Cell.core : Cell d n → Option (Src d n × Option (Val d n) × Nat)
  | .free => none
  | .mk src val _ id => some (src, val, id)

omit cmp in
/-- The same table but for the terms that were read back, and for missing sources. -/
structure Same (h h' : Table d n) : Prop where
  size : h'.cells.size = h.cells.size
  core : ∀ a : Nat, (h'.cells[a]?).map Cell.core = (h.cells[a]?).map Cell.core
  defs : h'.defs = h.defs

section
omit cmp
variable {h h₁ h₂ : Table d n}

theorem Same.refl : Same h h := ⟨rfl, fun _ => rfl, rfl⟩
theorem Same.trans (s₁ : Same h h₁) (s₂ : Same h₁ h₂) : Same h h₂ :=
  ⟨s₂.size.trans s₁.size, fun a => (s₂.core a).trans (s₁.core a), s₂.defs.trans s₁.defs⟩

theorem live_iff {a : Nat} : h.Live a ↔ ∃ x, (h.cells[a]?).map Cell.core = some (some x) := by
  constructor
  · rintro ⟨_, _, _, _, e⟩; exact ⟨_, by rw [e]; rfl⟩
  · rintro ⟨x, e⟩
    cases hc : h.cells[a]? with
    | none => rw [hc] at e; cases e
    | some c =>
        cases c with
        | free => rw [hc] at e; cases e
        | mk => exact ⟨_, _, _, _, hc⟩

theorem Same.live (s : Same h h₁) (a : Nat) : h₁.Live a ↔ h.Live a := by
  rw [live_iff, live_iff, s.core]

theorem Table.Live.lt {a : Nat} (l : h.Live a) : a < h.cells.size := by
  obtain ⟨_, _, _, _, e⟩ := l
  rcases Nat.lt_or_ge a h.cells.size with h | h
  · exact h
  · rw [Array.getElem?_eq_none h] at e; cases e

theorem Same.setTm (a : Nat) (t : Tm d n) : Same h (h.setTm a t) := by
  unfold Table.setTm
  split
  · refine ⟨Array.size_modify, fun b => ?_, rfl⟩
    simp only [Array.getElem?_modify]
    split
    · cases (_ : Array (Cell d n))[b]? with
      | none => rfl
      | some c => cases c <;> rfl
    · rfl
  · exact .refl

theorem Same.miss (id : Nat) : Same h (h.miss id) := ⟨rfl, fun _ => rfl, rfl⟩
end

section
variable {S : Sig} {Φ : FaceCtx d} {Γ : Ctx d n} {full : Bool} {τ : Nat → Tm d n}

omit cmp in
theorem Same.ext {h h' : Table d n} (s : Same h h') : Ext h τ h' τ := fun a _ hl => ⟨(s.live a).2 hl, rfl⟩

/-- `r` is what reading gives: a result with the property `Q`, unless a source is missing. -/
structure Reads (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool) (τ : Nat → Tm d n) {α : Type}
    (h : Table d n) (r : α × Table d n) (Q : α → Prop) : Prop where
  ok : r.2.Ok S Φ Γ full τ
  same : Same h r.2
  right : r.2.missing = [] → h.missing = [] ∧ Q r.1
  full : full = true → h.missing = [] → r.2.missing = []

theorem Reads.pure {α : Type} {h : Table d n} (ok : h.Ok S Φ Γ full τ) {a : α} {Q : α → Prop} (q : Q a) :
    Reads S Φ Γ full τ h (a, h) Q := ⟨ok, .refl, fun h => ⟨h, q⟩, fun _ h => h⟩

theorem Reads.bind {α β : Type} {h : Table d n} {r : α × Table d n} {Q : α → Prop}
    (x : Reads S Φ Γ full τ h r Q) {f : α → Table d n → β × Table d n} {R : β → Prop}
    (y : ∀ a h', h'.Ok S Φ Γ full τ → Same h h' → Reads S Φ Γ full τ h' (f a h') fun b => Q a → R b) :
    Reads S Φ Γ full τ h (f r.1 r.2) R :=
  have y := y r.1 r.2 x.ok x.same
  { ok := y.ok
    same := x.same.trans y.same
    right := fun m => have ⟨m, q⟩ := y.right m; have ⟨m, q'⟩ := x.right m; ⟨m, q q'⟩
    full := fun hf m => y.full hf (x.full hf m) }

theorem Reads.imp {α : Type} {h : Table d n} {r : α × Table d n} {Q R : α → Prop}
    (x : Reads S Φ Γ full τ h r Q) (i : ∀ a, Q a → R a) : Reads S Φ Γ full τ h r R :=
  { x with right := fun m => ⟨(x.right m).1, i _ (x.right m).2⟩ }

/-- `rd` reads the arguments whose cells have the property `P`, in tables with `N` cells. -/
def Reader (S : Sig) (Φ : FaceCtx d) (Γ : Ctx d n) (full : Bool) (τ : Nat → Tm d n) (P : Nat → Prop)
    (N : Nat) (rd : Table d n → Arg d n → Tm d n × Table d n) : Prop :=
  ∀ h x, h.Ok S Φ Γ full τ → h.cells.size = N → (∀ a, x.Refs a → h.Live a ∧ P a) →
    Reads S Φ Γ full τ h (rd h x) (· = x.den τ)

section
variable {P : Nat → Prop} {N : Nat} {rd : Table d n → Arg d n → Tm d n × Table d n}
  (hrd : Reader S Φ Γ full τ P N rd)
include hrd

omit cmp hrd in
theorem spine_push {k : Nat} (a : Array (Tm d n)) (ha : a.size = k) (t : Tm d n)
    (ha' : (a.push t).size = k + 1) : TSub.spine (a.push t) ha' = consSub t (TSub.spine a ha) := by
  rw [consSub_eq, TSub.spine_push]

theorem Reader.env : ∀ {k : Nat} (ρ : Env d n k) (need : Nat) (h : Table d n), h.Ok S Φ Γ full τ →
    h.cells.size = N → (∀ a, ρ.Refs need a → h.Live a ∧ P a) →
    Reads S Φ Γ full τ h (readEnv rd h need ρ) fun a => (TSub.spine a.1 a.2).Agree (ρ.sub τ) 0 k need
  | _, .nil, _, h, ok, _, _ => .pure ok fun x _ => by rw [TSub.spine_empty]; rfl
  | k + 1, .cons ρ x, need, h, ok, hN, hl => by
      refine (Reader.env ρ (need / 2) h ok hN fun a ha => hl a (.inr ha)).bind
        (f := fun a h =>
          let p := if need % 2 = 1 then rd h x else (.tt, h)
          ((⟨a.1.push p.1, by rw [Array.size_push, a.2]⟩ : { a : Array (Tm d n) // a.size = k + 1 }), p.2))
        fun a h₁ ok₁ s₁ => ?_
      have hN₁ := s₁.size.trans hN
      -- The new entry, whatever it is, if it is right in case the term needs it.
      have key : ∀ t, (need % 2 = 1 → t = x.den τ) →
          (TSub.spine a.1 a.2).Agree (ρ.sub τ) 0 k (need / 2) → ∀ e,
          (TSub.spine (a.1.push t) e).Agree ((Env.cons ρ x).sub τ) 0 (k + 1) need := by
        intro t ht ha e
        rw [spine_push _ a.2]
        intro ⟨i, hi⟩ hb
        cases i with
        | zero =>
            refine ht ?_
            have := hb (Nat.zero_le _) (Nat.lt_of_lt_of_eq (Nat.succ_pos k) (Nat.zero_add _).symm)
            simpa only [Nat.sub_zero, Nat.testBit_zero, decide_eq_true_eq] using this
        | succ i =>
            refine ha ⟨i, Nat.lt_of_succ_lt_succ hi⟩ fun _ h2 => ?_
            have := hb (Nat.zero_le _) (by simp only [Nat.zero_add] at h2 ⊢; omega)
            simpa only [Nat.sub_zero, Nat.testBit_succ] using this
      by_cases hb : need % 2 = 1
      · simp only [hb, ↓reduceIte]
        have r := hrd h₁ x ok₁ hN₁ fun a ha =>
          have ⟨l, p⟩ := hl a (.inl ⟨hb, ha⟩); ⟨(s₁.live a).2 l, p⟩
        exact { ok := r.ok, same := r.same, full := r.full
                right := fun m => ⟨(r.right m).1, fun ha => key _ (fun _ => (r.right m).2) ha _⟩ }
      · simp only [hb, ↓reduceIte]
        exact .pure ok₁ fun ha => key _ (fun h => absurd h hb) ha _

theorem Reader.clo (c : Clo d n) (h : Table d n) (ok : h.Ok S Φ Γ full τ) (hN : h.cells.size = N)
    (hl : ∀ a, c.Refs a → h.Live a ∧ P a) : Reads S Φ Γ full τ h (readClo rd h c) (· = c.den τ) := by
  obtain ⟨t, ρ, need, hn⟩ := c
  unfold readClo
  split
  · rename_i e; cases e
    exact .pure ok (Tm.tsubst_id _).symm
  · rename_i t ρ x _ _ e; cases e
    refine (hrd.env (.cons ρ x) need.get h ok hN fun a ha => hl a ?_).bind
      (f := fun a h => (t.tsubstFast (.spine a.1 a.2), h)) fun a h₁ ok₁ s₁ => .pure ok₁ fun ha => ?_
    · rwa [hn] at ha
    · rw [Tm.tsubstFast_eq]
      exact Tm.tsubst_congr_used t 0 _ (by rwa [hn] at ha)

theorem Reader.args : ∀ (xs : List (Arg d n)) (h : Table d n), h.Ok S Φ Γ full τ → h.cells.size = N →
    (∀ x ∈ xs, ∀ a, x.Refs a → h.Live a ∧ P a) →
    Reads S Φ Γ full τ h (readArgs rd h xs) (· = xs.map (·.den τ))
  | [], _, ok, _, _ => .pure ok rfl
  | x :: xs, h, ok, hN, hl => by
      refine (hrd h x ok hN (hl x (List.mem_cons_self ..))).bind
        (f := fun t h => (t :: (readArgs rd h xs).1, (readArgs rd h xs).2)) fun t h₁ ok₁ s₁ => ?_
      have r := Reader.args xs h₁ ok₁ (s₁.size.trans hN) fun y hy a ha =>
        have ⟨l, p⟩ := hl y (List.mem_cons_of_mem x hy) a ha; ⟨(s₁.live a).2 l, p⟩
      exact { ok := r.ok, same := r.same, full := r.full
              right := fun m => ⟨(r.right m).1, fun ht => by rw [ht, (r.right m).2]; rfl⟩ }

theorem Reader.code (s : Code d n) (h : Table d n) (ok : h.Ok S Φ Γ full τ) (hN : h.cells.size = N)
    (hl : ∀ a, s.Refs a → h.Live a ∧ P a) : Reads S Φ Γ full τ h (readCode rd h s) (· = s.den τ) := by
  cases s with
  | clo c => exact hrd.clo c h ok hN hl
  | elim c p =>
      refine (hrd h p ok hN fun a ha => hl a (.inr ha)).bind
        (f := fun p h => (setScrut p (readClo rd h c).1, (readClo rd h c).2)) fun t h₁ ok₁ s₁ => ?_
      have r := hrd.clo c h₁ ok₁ (s₁.size.trans hN) fun a ha =>
        have ⟨l, p⟩ := hl a (.inl ha); ⟨(s₁.live a).2 l, p⟩
      exact { ok := r.ok, same := r.same, full := r.full
              right := fun m => ⟨(r.right m).1, fun ht => by rw [ht, (r.right m).2]; rfl⟩ }
  | app c xs =>
      refine (hrd.clo c h ok hN fun a ha => hl a (.inl ha)).bind
        (f := fun t h => (mkApps t (readArgs rd h xs).1, (readArgs rd h xs).2)) fun t h₁ ok₁ s₁ => ?_
      have r := hrd.args xs h₁ ok₁ (s₁.size.trans hN) fun x hx a ha =>
        have ⟨l, p⟩ := hl a (.inr ⟨x, hx, ha⟩); ⟨(s₁.live a).2 l, p⟩
      exact { ok := r.ok, same := r.same, full := r.full
              right := fun m => ⟨(r.right m).1, fun ht => by rw [ht, (r.right m).2]; rfl⟩ }

theorem Reader.val (v : Val d n) (h : Table d n) (ok : h.Ok S Φ Γ full τ) (hN : h.cells.size = N)
    (hl : ∀ a, v.Refs a → h.Live a ∧ P a) : Reads S Φ Γ full τ h (readVal rd h v) (· = v.den τ) := by
  cases v with
  | clo c => exact hrd.clo c h ok hN hl
  | tm t => exact .pure ok rfl
  | con1 op x =>
      refine (hrd h x ok hN hl).bind (f := fun t h => (Tm.unOp op t, h)) fun t h₁ ok₁ _ => ?_
      exact .pure ok₁ fun ht => by rw [ht]; rfl
  | con2 op x y =>
      refine (hrd h x ok hN fun a ha => hl a (.inl ha)).bind
        (f := fun t h => (Tm.binOp op t (rd h y).1, (rd h y).2)) fun t h₁ ok₁ s₁ => ?_
      have r := hrd h₁ y ok₁ (s₁.size.trans hN) fun a ha =>
        have ⟨l, p⟩ := hl a (.inr ha); ⟨(s₁.live a).2 l, p⟩
      exact { ok := r.ok, same := r.same, full := r.full
              right := fun m => ⟨(r.right m).1, fun ht => by rw [ht, (r.right m).2]; rfl⟩ }
end

/-- Keeping the term that was read back. -/
theorem Reads.setTm {h : Table d n} {a : Nat} {r : Tm d n × Table d n}
    (x : Reads S Φ Γ full τ h r (· = τ a)) :
    Reads S Φ Γ full τ h (r.1, r.2.setTm a r.1) (· = τ a) := by
  have s := Same.setTm (h := r.2) a r.1
  have hm : (r.2.setTm a r.1).missing = r.2.missing := by
    unfold Table.setTm; split
    · rename_i e; rw [e]
    · rfl
  refine ⟨⟨fun b src val tm id e => ?_, ?_⟩, x.same.trans s, fun m => x.right (hm ▸ m), fun f m => ?_⟩
  · have old : ∀ tm', r.2.cells[b]? = some (.mk src val tm' id) →
        CellOk S Φ Γ full (r.2.setTm a r.1).Live τ (τ b) src val tm' := fun tm' e =>
      (x.ok.cells b _ _ _ _ e).mono fun c hc => ⟨(s.live c).2 hc, rfl⟩
    revert e old hm
    unfold Table.setTm
    split
    · rename_i cs ds fr l dr id wa he
      intro hm e old
      simp only [Array.getElem?_modify] at e
      rw [he] at old
      split at e
      · rename_i hab
        subst hab
        cases hc : cs[a]? with
        | none => rw [hc] at e; cases e
        | some c =>
            cases c with
            | free => rw [hc] at e; cases e
            | mk src' val' tm' id' =>
                rw [hc] at e
                cases e
                exact { old tm' hc with
                  tm := fun t ht => by cases ht; exact (x.right (by rw [he])).2 }
      · exact old _ e
    · intro _ e old
      exact old _ e
  · rw [s.defs]
    exact x.ok.defs_mono s.ext
  · rw [hm]; exact x.full f m

theorem Reads.miss {h : Table d n} (ok : h.Ok S Φ Γ full τ) (id : Nat) {t : Tm d n} {Q : Tm d n → Prop}
    (hf : full = true → False) : Reads S Φ Γ full τ h (t, h.miss id) Q :=
  ⟨⟨ok.cells, ok.defs⟩, .miss id, nofun, fun f => (hf f).elim⟩

theorem reader_read {N : Nat} : ∀ fuel, Reader S Φ Γ full τ
    (fun a => full = true → below (fun b => (τ b).size) (τ a).size N < fuel) N (Table.read fuel)
  | 0, h, .ref a, ok, _, hl => .miss ok 0 fun f => absurd ((hl a rfl).2 f) (Nat.not_lt_zero _)
  | 0, h, .atom t _, ok, _, _ => .pure ok rfl
  | _ + 1, h, .atom t _, ok, _, _ => .pure ok rfl
  | fuel + 1, h, .ref a, ok, hN, hl => by
      have ⟨live, hb⟩ := hl a rfl
      have := live
      obtain ⟨src, val, tm, id, e⟩ := this
      have hc := ok.cells a _ _ _ _ e
      -- What the cell refers to stands for smaller terms, so the fuel that is left is enough.
      have small : ∀ b, h.Live b → (τ b).size < (τ a).size →
          full = true → below (fun b => (τ b).size) (τ b).size N < fuel := fun b l hs f =>
        Nat.lt_of_lt_of_le (below_lt (fun b => (τ b).size) hs (hN ▸ l.lt)) (Nat.le_of_lt_succ (hb f))
      have miss := fun (hf : full = true → False) =>
        Reads.miss (S := S) (Φ := Φ) (Γ := Γ) (t := .tt) (Q := (· = τ a)) ok id hf
      cases tm with
      | some t =>
          have : Table.read (fuel + 1) h (.ref a) = (t, h) := by unfold Table.read; rw [e]
          rw [this]
          exact .pure ok (hc.tm _ rfl)
      | none =>
          cases src with
          | code s =>
              have : Table.read (fuel + 1) h (.ref a) = ((readCode (Table.read fuel) h s).1,
                  (readCode (Table.read fuel) h s).2.setTm a (readCode (Table.read fuel) h s).1) := by
                rw [Table.read, e]
              rw [this]
              have ⟨st, hd, l⟩ := hc.code _ rfl
              refine Reads.setTm (((reader_read fuel).code s h ok hN fun b hb =>
                ⟨l b hb, small b (l b hb) ?_⟩).imp fun t ht => ht.trans hd)
              exact hd ▸ st.size_lt hb
          | same =>
              have ⟨v, hv, hd, _⟩ := hc.same rfl
              subst hv
              have : Table.read (fuel + 1) h (.ref a) = ((readVal (Table.read fuel) h v).1,
                  (readVal (Table.read fuel) h v).2.setTm a (readVal (Table.read fuel) h v).1) := by
                rw [Table.read, e]
              rw [this]
              have ⟨hv, _, l⟩ := hc.val _ rfl
              refine Reads.setTm (((reader_read fuel).val v h ok hN fun b hb =>
                ⟨l b hb, small b (l b hb) ?_⟩).imp fun t ht => ht.trans hd)
              exact hd ▸ hv.size_lt hb
          | gone =>
              have : Table.read (fuel + 1) h (.ref a) = (.tt, h.miss id) := by rw [Table.read, e]
              rw [this]
              exact miss fun f => by rw [(hc.gone rfl).1] at f; cases f

theorem reader_table (N : Nat) : Reader S Φ Γ full τ (fun _ => True) N (Table.read (N + 1)) :=
  fun h x ok hN hl => reader_read (N + 1) h x ok hN fun a ha =>
    ⟨(hl a ha).1, fun _ => Nat.lt_succ_of_le (below_le _ _ _)⟩

theorem Table.Ok.clo {h : Table d n} (ok : h.Ok S Φ Γ full τ) {c : Clo d n} (hl : ∀ a, c.Refs a → h.Live a) :
    Reads S Φ Γ full τ h (h.clo c) (· = c.den τ) :=
  (reader_table _).clo c h ok rfl fun a ha => ⟨hl a ha, trivial⟩
theorem Table.Ok.val {h : Table d n} (ok : h.Ok S Φ Γ full τ) {v : Val d n} (hl : ∀ a, v.Refs a → h.Live a) :
    Reads S Φ Γ full τ h (h.val v) (· = v.den τ) :=
  (reader_table _).val v h ok rfl fun a ha => ⟨hl a ha, trivial⟩
theorem Table.Ok.args {h : Table d n} (ok : h.Ok S Φ Γ full τ) {xs : List (Arg d n)}
    (hl : ∀ x ∈ xs, ∀ a, x.Refs a → h.Live a) :
    Reads S Φ Γ full τ h (h.args xs) (· = xs.map (·.den τ)) :=
  (reader_table _).args xs h ok rfl fun x hx a ha => ⟨hl x hx a ha, trivial⟩

end

end Feijoa.Kernel.Shared
