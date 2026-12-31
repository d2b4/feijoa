import Feijoa.Cost.FailedTerms
import Feijoa.Extract.Residualize.FailedSound

/-!
# How long the search for a translation takes (`Feijoa.Cost.ExtractSearch`)

The extractor tries more than one way to translate a term, and keeps a table of what failed. This is the bound on the
whole search, in three parts (`docs/design/extraction-search.md`):

- **How many terms it asks for** (`lowerTm_asked_le`): at most three for each part of the translated term, and at most
  `9 * largest + 3` for each failure, where `largest` is the most parts that one translated term had on the way.
- **How many failures there are** (`Search.Distinct`): no two in the table have the same problem. A failure that does not
  add to the table is counted too. There are at most `Search.maxMissed + 2 * fuel` of them, because the search gives up.
- **What one question to the table costs** (`Failed.why?_steps_le`, `Failed.add_steps_le` in `Feijoa.Cost.FailedTerms`):
  a number of steps that does not depend on the size of the term.

The work beside this, which is not counted here, is what the extractor does once for each term that it asks for:
evaluating types and calls, substituting, and comparing types. That is the evaluator's cost (ADR-41).
-/

namespace Feijoa.Extract
open Feijoa.Syntax

/-- How often an attempt failed, or was given up because the types did not fit. -/
def Search.failures (s : Search) : Nat := s.terms.count + s.misfits.count

/-- How many of the failures no table holds: the term was too large, or it was in the table already. -/
def Search.missed (s : Search) : Nat := s.terms.missed + s.misfits.missed

theorem Failed.missed_add_le (T : Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Expected n)) (why : ExtractErr) :
    (T.add Γ t A why).missed ≤ T.missed + 1 := by
  unfold add missed
  dsimp only
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

/-- The table holds exactly the problems of a list, all different. It is at most as high as the list is long. -/
def Failed.Distinct (T : Failed) : Prop := T.terms.height ≤ T.saved ∧ ∃ log, T.Holds log

/-- Both tables hold different problems. -/
def Search.Distinct (s : Search) : Prop := s.terms.Distinct ∧ s.misfits.Distinct

theorem Failed.distinct_add {T : Failed} (h : T.Distinct) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n)
    (A : Option (Expected n)) (why : ExtractErr) : (T.add Γ t A why).Distinct := by
  obtain ⟨hh, _, h⟩ := h
  have ⟨log, h, _⟩ := h.add Γ t A why
  refine ⟨?_, log, h⟩
  unfold add
  dsimp only
  split
  · exact hh
  · split
    · exact hh
    · exact Nat.le_trans (FailedTerms.height_add_le _ _ _) (Nat.succ_le_succ hh)

namespace LowerM
variable {α β : Type} {B : Nat}

/-- What happened between the states `s` and `s1`. At most `k` terms were translated and not thrown away, each with at most
    `M` parts. The terms that were asked for are paid for by two for each part of a translated term, `8 * M + 3` for each
    failure, and `r`. At most `i` failures were added that no table holds, once there are `B` of them. -/
def Paid (B i k r : Nat) (s s1 : Search) : Prop :=
  s.largest ≤ s1.largest ∧ (s.Distinct → s1.Distinct) ∧ (∀ b, B ≤ b → s.missed ≤ b → s1.missed ≤ b + i) ∧
    ∀ M, s1.largest ≤ M → s1.parts ≤ s.parts + k * M ∧
      s1.asked + 2 * s.parts + (8 * M + 3) * s.failures ≤ s.asked + 2 * s1.parts + (8 * M + 3) * s1.failures + r

theorem Paid.mono {i i' k k' r r' : Nat} {s s1 : Search} (h : Paid B i k r s s1) (hi : i ≤ i' := by omega)
    (hk : k ≤ k' := by omega) (hr : r ≤ r' := by omega) : Paid B i' k' r' s s1 :=
  ⟨h.1, h.2.1, fun b hb hs => Nat.le_trans (h.2.2.1 b hb hs) (Nat.add_le_add_left hi b), fun M hM => by
    have := h.2.2.2 M hM; have := Nat.mul_le_mul_right M hk; constructor <;> omega⟩

theorem Paid.refl {i k r : Nat} (s : Search) : Paid B i k r s s :=
  ⟨Nat.le_refl _, id, fun _ _ h => Nat.le_trans h (Nat.le_add_right _ _), fun _ _ => by constructor <;> omega⟩

theorem Paid.trans {i i' k k' r r' : Nat} {s s1 s2 : Search} (h : Paid B i k r s s1) (h' : Paid B i' k' r' s1 s2) :
    Paid B (i + i') (k + k') (r + r') s s2 := by
  obtain ⟨h1, h2, hm, h3⟩ := h
  obtain ⟨h4, h5, hm', h6⟩ := h'
  refine ⟨Nat.le_trans h1 h4, fun h => h5 (h2 h), fun b hb hs => ?_, fun M hM => ?_⟩
  · have := hm' (b + i) (Nat.le_trans hb (Nat.le_add_right _ _)) (hm b hb hs); omega
  · have := h3 M (Nat.le_trans h4 hM); have := h6 M hM
    rw [Nat.add_mul]; constructor <;> omega

/-- One, if there is no translation. The question can then have been answered from the table, so that nothing else pays. -/
def unpaid : Except ExtractErr α → Nat
  | .ok _ => 0
  | .error _ => 1

/-- `x` asks for at most `k` terms that are translated, and goes on after at most `r` that are not. With the terms that
    these ask for in turn, that is paid for as `Paid` says. -/
def Asks (B i k r : Nat) (x : LowerM α) : Prop := ∀ s, Paid B i k (r + unpaid (x s).1) s (x s).2

theorem Asks.const {i k r : Nat} (a : Except ExtractErr α) : Asks B i k r fun s => (a, s) := fun _ => .refl _
theorem Asks.ok {i k r : Nat} (a : α) : Asks B i k r (ok a) := .const _
theorem Asks.error {i k r : Nat} (e : ExtractErr) : Asks B i k r (error e : LowerM α) := .const _
theorem Asks.lift {i k r : Nat} (a : Except ExtractErr α) : Asks B i k r (liftM a : LowerM α) := .const _

/-- A question, and then what depends on its answer. To go on after a failure costs one. -/
theorem Asks.next {i k r : Nat} {x : LowerM α} {f : α → LowerM β} {g : ExtractErr → LowerM β}
    (hx : Asks B 0 1 0 x) (hf : ∀ a, Asks B i k (r + 1) (f a)) (hg : ∀ e, Asks B i k r (g e)) :
    Asks B i (k + 1) (r + 1) (x.next f g) := by
  intro s
  have h1 := hx s
  unfold LowerM.next
  split <;> rename_i heq <;> rw [heq] at h1
  · exact (h1.trans (hf _ _)).mono (hr := by simp only [unpaid]; omega)
  · exact (h1.trans (hg _ _)).mono (hr := by simp only [unpaid]; omega)

theorem Asks.bind {i k r : Nat} {x : LowerM α} {f : α → LowerM β} (hx : Asks B 0 1 0 x) (hf : ∀ a, Asks B i k r (f a)) :
    Asks B i (k + 1) r (x >>= f) := by
  intro s
  have h1 := hx s
  show Paid _ _ _ (_ + unpaid (x.next f _ s).1) _ (x.next f _ s).2
  unfold LowerM.next
  split <;> rename_i heq <;> rw [heq] at h1
  · exact (h1.trans (hf _ _)).mono (hr := by simp only [unpaid]; omega)
  · exact h1.mono (hr := by simp only [unpaid, LowerM.error]; omega)

theorem Asks.lift_bind {i k r : Nat} (a : Except ExtractErr α) {f : α → LowerM β} (hf : ∀ a, Asks B i k r (f a)) :
    Asks B i k r (liftM a >>= f) := by
  cases a with
  | ok a => exact hf a
  | error e => exact .const _

/-- Work on the answer that asks for no term. -/
theorem Asks.bind_lift {i k r : Nat} {x : LowerM α} (hx : Asks B i k r x) (f : α → Except ExtractErr β) :
    Asks B i k r (x >>= fun a => liftM (f a)) := by
  intro s
  have h1 := hx s
  show Paid _ _ _ (_ + unpaid (x.next _ _ s).1) _ (x.next _ _ s).2
  unfold LowerM.next
  split <;> rename_i heq <;> rw [heq] at h1
  · exact h1.mono (hr := by simp only [unpaid]; omega)
  · exact h1

theorem Asks.withSearch {i k r : Nat} {f : Search → LowerM α} (h : ∀ s, Asks B i k r (f s)) :
    Asks B i k r (withSearch f) := fun s => h s s

theorem Asks.inBody {i k r : Nat} (c : DeclId) (ls : List Lvl) {x : LowerM α} (h : Asks B i k r x) :
    Asks B i k r (x.inBody c ls) := by
  intro s
  have := h s
  unfold LowerM.inBody
  split
  next heq => rw [heq] at this; exact this
  next heq => rw [heq] at this; exact this

/-- A translated term pays two: one for itself and one for a failure on the way. A failure pays for the parts that it
    throws away. After `Search.maxMissed` failures that no table holds, no attempt starts. So those that come after are
    from attempts that had started, at most two for each. -/
theorem Asks.attempt (chain : List DeclId) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (e : Option (Expected n)) {x : LowerM α}
    (hB : Search.maxMissed ≤ B) (h : Asks B 1 4 1 x) : Asks (B + 2) 0 1 0 (x.attempt chain Γ t e) := by
  intro s
  unfold LowerM.attempt Paid
  dsimp only
  split
  · refine ⟨Nat.le_refl _, id, fun _ _ => id, fun M _ => ?_⟩
    simp only [Search.failures, unpaid]; constructor <;> omega
  split
  · refine ⟨Nat.le_refl _, id, fun _ _ => id, fun M _ => ?_⟩
    simp only [Search.failures, unpaid]; constructor <;> omega
  · have ⟨h1, h2, hm, h3⟩ := h ⟨s.consts, s.terms, s.misfits, s.asked + 1, 0, s.largest⟩
    simp only [Search.failures] at h3 ⊢
    simp only [Search.missed] at hm ⊢
    split <;> rename_i heq <;> rw [heq] at h1 h2 hm h3 <;> dsimp only [unpaid] at h1 h2 hm h3 ⊢
    · refine ⟨Nat.le_trans h1 (Nat.le_max_left _ _), h2, fun b hb hs => ?_, fun M hM => ?_⟩
      · have := hm (b - 2) (by omega) (by omega); omega
      have := h3 M (Nat.le_trans (Nat.le_max_left _ _) hM)
      have := Nat.le_trans (Nat.le_max_right _ _) hM
      constructor <;> omega
    · refine ⟨h1, fun hs => ⟨Failed.distinct_add (h2 hs).1 _ _ _ _, (h2 hs).2⟩, fun b hb hs => ?_, fun M hM => ?_⟩
      · have := hm (b - 2) (by omega) (by omega)
        rename_i terms _ _ _ _; have := Failed.missed_add_le terms Γ t e ‹_›; omega
      have := h3 M hM
      rw [Failed.count_add]
      simp only [Nat.mul_add, Nat.mul_one] at *
      constructor <;> omega

theorem Asks.orElse {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (e : Option (Expected n)) {x : LowerM (Except ExtractErr α)}
    {y : ExtractErr → LowerM α} (hx : Asks B 0 2 1 x) (hy : ∀ e, Asks B 0 1 0 (y e)) : Asks B 1 4 1 (x.orElse Γ t e y) := by
  intro s
  unfold LowerM.orElse
  dsimp only
  split
  · next why _ => show Paid B 1 4 (1 + unpaid (y why s).1) s (y why s).2; exact (hy why s).mono
  · have ⟨h1, h2, hm, h3⟩ := hx s
    unfold Paid
    split <;> rename_i heq <;> rw [heq] at h1 h2 hm h3 <;> dsimp only [unpaid] at h1 h2 hm h3 <;> try dsimp only
    · exact ⟨h1, h2, fun b hb hs => Nat.le_succ_of_le (hm b hb hs), fun M hM => by have := h3 M hM; constructor <;> omega⟩
    · rename_i r err consts terms misfits asked own largest
      have ⟨h4, h5, hm', h6⟩ := hy err ⟨consts, terms, misfits.add Γ t e err, asked, s.parts, largest⟩
      refine ⟨Nat.le_trans h1 h4, fun hs => h5 ⟨(h2 hs).1, Failed.distinct_add (h2 hs).2 _ _ _ _⟩, fun b hb hs => ?_, fun M hM => ?_⟩
      · refine hm' (b + 1) (by omega) ?_
        have := hm b hb hs; have := misfits.missed_add_le Γ t e err
        simp only [Search.missed] at *; omega
      have h3 := h3 M (Nat.le_trans h4 hM); have h6 := h6 M hM
      simp only [Search.failures, Failed.count_add] at h3 h6 ⊢
      simp only [Nat.mul_add, Nat.mul_one] at *
      constructor <;> omega
    · exact ⟨h1, h2, fun b hb hs => Nat.le_succ_of_le (hm b hb hs), fun M hM => by have := h3 M hM; constructor <;> (try dsimp only [unpaid]) <;> omega⟩

end LowerM

/-! ## The extractor -/

open LowerM

variable {B : Nat}

theorem lowerSumBranch_asks {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (X : Ty 0 n)
    (eX : Option IRTy) (hX : eraseTyOpt X = eX) (T : IRTy)
    {run : {irΓ' : List IRTy} → ECtx (n + 1) (.snoc Γ X) irΓ' → LowerM (LowerRes (n + 1) irΓ')}
    (h : ∀ {irΓ'} (ec' : ECtx (n + 1) (.snoc Γ X) irΓ'), Asks B 0 1 0 (run ec')) :
    Asks B 0 1 0 (lowerSumBranch ec X eX hX T run) := by
  unfold lowerSumBranch
  split
  · exact Asks.bind (k := 0) (h _) fun _ => .lift _
  · exact Asks.bind (k := 0) (h _) fun _ => .lift_bind _ fun _ => .ok _

theorem lowerListBranch_asks {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (A : Ty 0 n)
    (C' : Ty 0 (n + 1)) (eA : Option IRTy) (hA : eraseTyOpt A = eA) (T : IRTy) (hC : eraseTyOpt C' = some T)
    {run : {irΓ' : List IRTy} →
      ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive)) irΓ' →
      LowerM (LowerRes (n + 3) irΓ')}
    (h : ∀ {irΓ'} (ec' : ECtx (n + 3) (.snoc (.snoc (.snoc Γ A) (.list A.tshift)) (C'.tren TRen.listMotive)) irΓ'),
      Asks B 0 1 0 (run ec')) :
    Asks B 0 1 0 (lowerListBranch ec A C' eA hA T hC run) := by
  unfold lowerListBranch
  split
  · exact Asks.bind (k := 0) (h _) fun _ => .lift _
  · exact Asks.bind (k := 0) (h _) fun _ => .lift_bind _ fun _ => .ok _

/-- One step of going through a definition: the next question, a choice, or an answer. -/
local macro "ask_step" h:ident : tactic => `(tactic| first
  | with_reducible exact Asks.ok _
  | with_reducible exact Asks.error _
  | with_reducible exact Asks.lift _
  | with_reducible exact $h _ _ _ _
  | with_reducible refine Asks.lift_bind _ fun _ => ?_
  | with_reducible refine Asks.bind ($h _ _ _ _) fun _ => ?_
  | with_reducible refine Asks.next ($h _ _ _ _) (fun _ => ?_) fun _ => ?_
  | with_reducible refine Asks.bind (Asks.inBody _ _ ($h _ _ _ _)) fun _ => ?_
  | with_reducible refine Asks.bind (lowerSumBranch_asks _ _ _ _ _ fun {_} _ => $h _ _ _ _) fun _ => ?_
  | with_reducible refine Asks.bind (lowerListBranch_asks _ _ _ _ _ _ _ fun {_} _ => $h _ _ _ _) fun _ => ?_
  | with_reducible refine Asks.withSearch fun _ => ?_
  | split
  | dsimp only)

section
variable {fin : Bool} {normFuel : Nat}
  {lowerNext : Trail → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
    ECtx n Γ irΓ → Tm 0 n → Option (Expected n) → LowerM (LowerRes n irΓ)}
  (hnext : ∀ {i k r : Nat} (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (t : Tm 0 n)
    (e : Option (Expected n)), Asks B i (k + 1) r (lowerNext tr ec t e))
include hnext

theorem evaluateFn_asks (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ)
    (f u : Tm 0 n) (exp : Option (Ty 0 n)) (b : Bool) (err : ExtractErr) :
    Asks B 0 1 0 (evaluateFn fin normFuel lowerNext S tr ec f u exp b err) := by
  unfold evaluateFn
  repeat' ask_step hnext

theorem lowerApp_asks (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ)
    (f u : Tm 0 n) (exp : Option (Ty 0 n)) : Asks B 1 4 1 (lowerApp fin normFuel lowerNext S tr ec f u exp) := by
  have he := evaluateFn_asks (fin := fin) (normFuel := normFuel) hnext S tr ec f u exp
  unfold lowerApp
  dsimp only
  refine .orElse _ _ _ (.next (.withSearch fun _ => ?_) (fun _ => ?_) fun _ => ?_) fun _ => he _ _
  · repeat' ask_step hnext
  · repeat' ask_step hnext
  · exact .bind (k := 0) (he _ _) fun _ => .ok _

theorem lowerBody_asks (liftBool : Bool) (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Ty 0 n)) :
    Asks B 1 4 1 (lowerTmWith.lowerBody liftBool fin normFuel lowerNext S tr ec t exp) := by
  have ha := lowerApp_asks (fin := fin) (normFuel := normFuel) hnext S tr ec
  unfold lowerTmWith.lowerBody
  split
  all_goals repeat' first | with_reducible exact ha _ _ _ | ask_step hnext

theorem lowerTmWith_asks (liftBool : Bool) (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Expected n)) :
    Asks B 1 4 1 (lowerTmWith liftBool fin normFuel lowerNext S tr ec t exp) := by
  have hb := lowerBody_asks (fin := fin) (normFuel := normFuel) hnext liftBool S tr ec
  unfold lowerTmWith
  repeat' first
    | exact hb _ _
    | with_reducible exact (hb _ _).bind_lift _
    | ask_step hnext
end

/-- One term asks for one term, whatever it takes to translate it. -/
theorem lowerTm_asks (liftBool fin : Bool) (fuel : Nat) : ∀ {i k r : Nat} (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n}
    {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Expected n)),
    Asks (Search.maxMissed + 2 * fuel) i (k + 1) r (lowerTm liftBool fin fuel S tr ec t exp) := by
  induction fuel with
  | zero => intros; exact .error _
  | succ fuel ih =>
      intro i k r S tr n Γ irΓ ec t exp
      unfold lowerTm
      exact fun s => (((lowerTmWith_asks (fun _ _ _ _ _ _ _ => ih S _ _ _ _) liftBool S tr ec t exp).attempt tr.chain Γ t exp
        (Nat.le_add_right _ _)) s).mono

/-- **The search as a whole.** It asks for at most three terms for each part of the translated term, and for at most
    `9 * largest + 3` for each failure, where `largest` is the number of parts of the largest term that was translated on
    the way. -/
theorem lowerTm_asked_le (liftBool fin : Bool) (fuel : Nat) (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n}
    {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Expected n)) :
    let s := (lowerTm liftBool fin fuel S tr ec t exp {}).2
    s.asked ≤ 3 * s.parts + (9 * s.largest + 3) * s.failures + 1 ∧ s.Distinct ∧
      s.missed ≤ Search.maxMissed + 2 * fuel := by
  have ⟨_, h2, hm, h3⟩ := lowerTm_asks liftBool fin fuel (i := 0) (k := 0) (r := 0) S tr ec t exp {}
  have h3 := (h3 _ (Nat.le_refl _)).2
  refine ⟨?_, h2 ⟨⟨Nat.zero_le _, _, Failed.holds_nil⟩, ⟨Nat.zero_le _, _, Failed.holds_nil⟩⟩, hm _ (Nat.le_refl _) (Nat.zero_le _)⟩
  simp only [show Search.failures {} = 0 from rfl] at h3
  have hu : unpaid (lowerTm liftBool fin fuel S tr ec t exp {}).1 ≤ 1 := by unfold unpaid; split <;> omega
  have := Nat.mul_le_mul_right (lowerTm liftBool fin fuel S tr ec t exp {}).2.failures
    (show 8 * (lowerTm liftBool fin fuel S tr ec t exp {}).2.largest + 3 ≤
      9 * (lowerTm liftBool fin fuel S tr ec t exp {}).2.largest + 3 by omega)
  omega

end Feijoa.Extract
