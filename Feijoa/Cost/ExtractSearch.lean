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

/-- `x` asks for at most `k` terms itself. With the terms that these ask for in turn, it asks for at most three for each part of
    a translated term, and `9 * M + 3` for each failure, where no translated term has more than `M` parts. And it adds at
    most `i` to the failures that no table holds, once there are `B` of them. -/
def Asks (B i k : Nat) (x : LowerM α) : Prop :=
  ∀ s, s.largest ≤ (x s).2.largest ∧ (s.Distinct → (x s).2.Distinct) ∧
    (∀ b, B ≤ b → s.missed ≤ b → (x s).2.missed ≤ b + i) ∧
    ∀ M, (x s).2.largest ≤ M → (x s).2.parts ≤ s.parts + k * M ∧
      (x s).2.asked + 3 * s.parts + (9 * M + 3) * s.failures ≤
        s.asked + 3 * (x s).2.parts + (9 * M + 3) * (x s).2.failures + k

theorem Asks.mono {i i' j k : Nat} {x : LowerM α} (h : Asks B i j x) (hjk : j ≤ k) (hi : i ≤ i' := by omega) :
    Asks B i' k x := fun s =>
  ⟨(h s).1, (h s).2.1, fun b hb hs => Nat.le_trans ((h s).2.2.1 b hb hs) (Nat.add_le_add_left hi b), fun M hM => by
    have := (h s).2.2.2 M hM; have := Nat.mul_le_mul_right M hjk; constructor <;> omega⟩

theorem Asks.const {i k : Nat} (r : Except ExtractErr α) : Asks B i k fun s => (r, s) := fun _ =>
  ⟨Nat.le_refl _, id, fun _ _ h => Nat.le_trans h (Nat.le_add_right _ _), fun _ _ => ⟨Nat.le_add_right _ _, by dsimp only; omega⟩⟩

theorem Asks.ok {i k : Nat} (a : α) : Asks B i k (ok a) := .const _
theorem Asks.error {i k : Nat} (e : ExtractErr) : Asks B i k (error e : LowerM α) := .const _
theorem Asks.lift {i k : Nat} (r : Except ExtractErr α) : Asks B i k (liftM r : LowerM α) := .const _

/-- `x`, and then what depends on its answer. -/
theorem Asks.next' {i i' j k : Nat} {x : LowerM α} {f : α → LowerM β} {g : ExtractErr → LowerM β}
    (hx : Asks B i j x) (hf : ∀ a, Asks B i' k (f a)) (hg : ∀ e, Asks B i' k (g e)) :
    Asks B (i + i') (j + k) (x.next f g) := by
  intro s
  have h1 := hx s
  unfold next
  have key : ∀ (y : LowerM β), Asks B i' k y → ∀ s1 : Search, s.largest ≤ s1.largest ∧ (s.Distinct → s1.Distinct) ∧
      (∀ b, B ≤ b → s.missed ≤ b → s1.missed ≤ b + i) ∧ (∀ M, s1.largest ≤ M → s1.parts ≤ s.parts + j * M ∧
        s1.asked + 3 * s.parts + (9 * M + 3) * s.failures ≤
          s.asked + 3 * s1.parts + (9 * M + 3) * s1.failures + j) →
      s.largest ≤ (y s1).2.largest ∧ (s.Distinct → (y s1).2.Distinct) ∧
        (∀ b, B ≤ b → s.missed ≤ b → (y s1).2.missed ≤ b + (i + i')) ∧ ∀ M, (y s1).2.largest ≤ M → (y s1).2.parts ≤ s.parts + (j + k) * M ∧
          (y s1).2.asked + 3 * s.parts + (9 * M + 3) * s.failures ≤
            s.asked + 3 * (y s1).2.parts + (9 * M + 3) * (y s1).2.failures + (j + k) := by
    intro y hy s1 ⟨h1, h2, hm, h3⟩
    have ⟨h4, h5, hm', h6⟩ := hy s1
    refine ⟨Nat.le_trans h1 h4, fun h => h5 (h2 h), fun b hb hs => ?_, fun M hM => ?_⟩
    · have := hm' (b + i) (Nat.le_trans hb (Nat.le_add_right _ _)) (hm b hb hs); omega
    · have := h3 M (Nat.le_trans h4 hM); have := h6 M hM
      rw [Nat.add_mul]; constructor <;> omega
  split <;> rename_i heq <;> rw [heq] at h1
  · exact key _ (hf _) _ h1
  · exact key _ (hg _) _ h1

theorem Asks.next {i k : Nat} {x : LowerM α} {f : α → LowerM β} {g : ExtractErr → LowerM β}
    (hx : Asks B 0 1 x) (hf : ∀ a, Asks B i k (f a)) (hg : ∀ e, Asks B i k (g e)) : Asks B i (k + 1) (x.next f g) :=
  (hx.next' hf hg).mono (Nat.le_of_eq (Nat.add_comm 1 k))

theorem Asks.bind {i k : Nat} {x : LowerM α} {f : α → LowerM β} (hx : Asks B 0 1 x) (hf : ∀ a, Asks B i k (f a)) :
    Asks B i (k + 1) (x >>= f) := hx.next hf fun _ => .error _

theorem Asks.lift_bind {i k : Nat} (r : Except ExtractErr α) {f : α → LowerM β} (hf : ∀ a, Asks B i k (f a)) :
    Asks B i k (liftM r >>= f) :=
  ((Asks.lift (i := 0) (k := 0) r).next' hf fun _ => .error _).mono (Nat.le_of_eq (Nat.zero_add k))

/-- Work on the answer that asks for no term. -/
theorem Asks.bind_lift {i k : Nat} {x : LowerM α} (hx : Asks B i k x) (f : α → Except ExtractErr β) :
    Asks B i k (x >>= fun a => liftM (f a)) := hx.next' (i' := 0) (k := 0) (fun _ => .lift _) fun _ => .error _

theorem Asks.withSearch {i k : Nat} {f : Search → LowerM α} (h : ∀ s, Asks B i k (f s)) : Asks B i k (withSearch f) :=
  fun s => h s s

theorem Asks.inBody {i k : Nat} (c : DeclId) (ls : List Lvl) {x : LowerM α} (h : Asks B i k x) : Asks B i k (x.inBody c ls) := by
  intro s
  have := h s
  unfold LowerM.inBody
  split
  next heq => rw [heq] at this; exact this
  next heq => rw [heq] at this; exact this

/-- Three questions, and the work of a failure, are paid for by the term itself. After `Search.maxMissed` failures that no
    table holds, no attempt starts. So those that come after are from attempts that had started, at most two for each. -/
theorem Asks.attempt (chain : List DeclId) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (e : Option (Expected n)) {x : LowerM α}
    (hB : Search.maxMissed ≤ B) (h : Asks B 1 3 x) : Asks (B + 2) 0 1 (x.attempt chain Γ t e) := by
  intro s
  unfold LowerM.attempt
  dsimp only
  split
  · refine ⟨Nat.le_refl _, id, fun _ _ => id, fun M _ => ?_⟩
    simp only [Search.failures]; constructor <;> omega
  split
  · refine ⟨Nat.le_refl _, id, fun _ _ => id, fun M _ => ?_⟩
    simp only [Search.failures]; constructor <;> omega
  · have ⟨h1, h2, hm, h3⟩ := h ⟨s.consts, s.terms, s.misfits, s.asked + 1, 0, s.largest⟩
    simp only [Search.failures] at h3 ⊢
    simp only [Search.missed] at hm ⊢
    split <;> rename_i heq <;> rw [heq] at h1 h2 hm h3 <;> dsimp only at h1 h2 hm h3 ⊢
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
    {y : ExtractErr → LowerM α} (hx : Asks B 0 2 x) (hy : ∀ e, Asks B 0 1 (y e)) : Asks B 1 3 (x.orElse Γ t e y) := by
  intro s
  unfold LowerM.orElse
  dsimp only
  split
  · exact (hy _).mono (by omega) (Nat.zero_le _) s
  · have ⟨h1, h2, hm, h3⟩ := hx s
    split <;> rename_i heq <;> rw [heq] at h1 h2 hm h3 <;> dsimp only at h1 h2 hm h3 ⊢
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
    · exact ⟨h1, h2, fun b hb hs => Nat.le_succ_of_le (hm b hb hs), fun M hM => by have := h3 M hM; constructor <;> omega⟩

end LowerM

/-! ## The extractor -/

open LowerM

variable {B : Nat}

theorem lowerSumBranch_asks {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (X : Ty 0 n)
    (eX : Option IRTy) (hX : eraseTyOpt X = eX) (T : IRTy)
    {run : {irΓ' : List IRTy} → ECtx (n + 1) (.snoc Γ X) irΓ' → LowerM (LowerRes (n + 1) irΓ')}
    (h : ∀ {irΓ'} (ec' : ECtx (n + 1) (.snoc Γ X) irΓ'), Asks B 0 1 (run ec')) :
    Asks B 0 1 (lowerSumBranch ec X eX hX T run) := by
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
      Asks B 0 1 (run ec')) :
    Asks B 0 1 (lowerListBranch ec A C' eA hA T hC run) := by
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
variable {normFuel : Nat}
  {lowerNext : Trail → {n : Nat} → {Γ : Ctx 0 n} → {irΓ : List IRTy} →
    ECtx n Γ irΓ → Tm 0 n → Option (Expected n) → LowerM (LowerRes n irΓ)}
  (hnext : ∀ {i k : Nat} (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (t : Tm 0 n)
    (e : Option (Expected n)), Asks B i (k + 1) (lowerNext tr ec t e))
include hnext

theorem evaluateFn_asks (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ)
    (f u : Tm 0 n) (exp : Option (Ty 0 n)) (b : Bool) (err : ExtractErr) :
    Asks B 0 1 (evaluateFn normFuel lowerNext S tr ec f u exp b err) := by
  unfold evaluateFn
  repeat' ask_step hnext

theorem lowerApp_asks (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy} (ec : ECtx n Γ irΓ)
    (f u : Tm 0 n) (exp : Option (Ty 0 n)) : Asks B 1 3 (lowerApp normFuel lowerNext S tr ec f u exp) := by
  have he := evaluateFn_asks (normFuel := normFuel) hnext S tr ec f u exp
  unfold lowerApp
  dsimp only
  refine .orElse _ _ _ (.next (.withSearch fun _ => ?_) (fun _ => ?_) fun _ => ?_) fun _ => he _ _
  · repeat' ask_step hnext
  · repeat' ask_step hnext
  · exact .next (k := 0) (he _ _) (fun _ => .ok _) fun _ => .error _

theorem lowerBody_asks (liftBool : Bool) (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Ty 0 n)) :
    Asks B 1 3 (lowerTmWith.lowerBody liftBool normFuel lowerNext S tr ec t exp) := by
  have ha := lowerApp_asks (normFuel := normFuel) hnext S tr ec
  unfold lowerTmWith.lowerBody
  split
  all_goals repeat' first | exact ha _ _ _ | ask_step hnext

theorem lowerTmWith_asks (liftBool : Bool) (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n} {irΓ : List IRTy}
    (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Expected n)) :
    Asks B 1 3 (lowerTmWith liftBool normFuel lowerNext S tr ec t exp) := by
  have hb := lowerBody_asks (normFuel := normFuel) hnext liftBool S tr ec
  unfold lowerTmWith
  repeat' first
    | exact hb _ _
    | with_reducible exact (hb _ _).bind_lift _
    | ask_step hnext
end

/-- One term asks for one term, whatever it takes to translate it. -/
theorem lowerTm_asks (liftBool : Bool) (fuel : Nat) : ∀ {i k : Nat} (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n}
    {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Expected n)),
    Asks (Search.maxMissed + 2 * fuel) i (k + 1) (lowerTm liftBool fuel S tr ec t exp) := by
  induction fuel with
  | zero => intros; exact .error _
  | succ fuel ih =>
      intro i k S tr n Γ irΓ ec t exp
      unfold lowerTm
      exact ((lowerTmWith_asks (fun _ _ _ _ _ _ _ => ih S _ _ _ _) liftBool S tr ec t exp).attempt tr.chain Γ t exp
        (Nat.le_add_right _ _)).mono
        (Nat.le_add_left 1 k) (Nat.zero_le _)

/-- **The search as a whole.** It asks for at most three terms for each part of the translated term, and for at most
    `9 * largest + 3` for each failure, where `largest` is the number of parts of the largest term that was translated on
    the way. -/
theorem lowerTm_asked_le (liftBool : Bool) (fuel : Nat) (S : Sig) (tr : Trail) {n : Nat} {Γ : Ctx 0 n}
    {irΓ : List IRTy} (ec : ECtx n Γ irΓ) (t : Tm 0 n) (exp : Option (Expected n)) :
    let s := (lowerTm liftBool fuel S tr ec t exp {}).2
    s.asked ≤ 3 * s.parts + (9 * s.largest + 3) * s.failures + 1 ∧ s.Distinct ∧
      s.missed ≤ Search.maxMissed + 2 * fuel := by
  have ⟨_, h2, hm, h3⟩ := lowerTm_asks liftBool fuel (i := 0) (k := 0) S tr ec t exp {}
  have h3 := (h3 _ (Nat.le_refl _)).2
  refine ⟨?_, h2 ⟨⟨Nat.zero_le _, _, Failed.holds_nil⟩, ⟨Nat.zero_le _, _, Failed.holds_nil⟩⟩, hm _ (Nat.le_refl _) (Nat.zero_le _)⟩
  simp only [show Search.failures {} = 0 from rfl] at h3
  omega

end Feijoa.Extract
