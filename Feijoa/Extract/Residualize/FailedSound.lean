import Feijoa.Extract.Residualize.LowerDefs

/-!
# A term that failed is found again (`Feijoa.Extract.Residualize.FailedSound`)

The extractor remembers the terms that it could not translate (`Failed`), and does not try a term that has the
same `Problem` as one of them. To be fast, `Failed.why?` compares two numbers before it compares the `Problem`s:
`shapeDigit` and `problemKey`. Here is the proof that these never hide a term:

- `Failed.Holds.why?_iff`: a term is found exactly if its `Problem` is in the table;
- `Failed.Holds.add`: after a term failed, its `Problem` is in the table, with all that were there, and never twice.

What `why?` answers cannot make a wrong program: it can only stop an attempt.
-/

namespace Feijoa.Syntax
open Feijoa

/-! ## The two numbers are the same for equal `Problem`s -/

theorem hash_var_renumber {ρ : Nat → Nat} {r : Nat} (hρ : ∀ x, ρ x ≤ r) (k m x : Nat) (hm : k + r ≤ m) :
    Extract.hash.var k (Fin.ofNat (m + 1) (if x < k then x else k + ρ (x - k))).val = Extract.hash.var k x := by
  have := hρ (x - k)
  simp only [Extract.hash, Fin.ofNat]
  by_cases h : x < k
  · simp only [h, ite_true]
    rw [Nat.mod_eq_of_lt (by omega)]; simp only [h, ite_true]
  · simp only [h, ite_false]
    rw [Nat.mod_eq_of_lt (by omega)]; simp only [show ¬ k + ρ (x - k) < k by omega, ite_false]

local macro "fold_renumber" hF:ident r:ident : tactic => `(tactic| (
  intros; rename_i k m h
  have h1 : k + 1 + $r ≤ m + 1 := by omega
  have h2 : k + 2 + $r ≤ m + 2 := by omega
  have h3 : k + 3 + $r ≤ m + 3 := by omega
  try simp only [Ty.renumber, Tm.renumber, Ty.fold, Tm.fold]
  first
    | done
    | exact $hF _ _ _ h
    | rfl
    | (simp only [h, h1, h2, h3, *]; done)
    | (cases ‹TmLeaf› <;> rfl)))

theorem Ty.fold_renumber {F : Extract.Fold} {ρ : Nat → Nat} {r : Nat}
    (hF : ∀ k m x : Nat, k + r ≤ m →
      F.var k (Fin.ofNat (m + 1) (if x < k then x else k + ρ (x - k))).val = F.var k x)
    {d n : Nat} (a : Ty d n) :
    ∀ k m : Nat, k + r ≤ m → (a.renumber ρ k (m := m)).fold F k = a.fold F k := by
  induction a using Ty.rec (motive_2 := fun {d n} b =>
    ∀ k m : Nat, k + r ≤ m → (b.renumber ρ k (m := m)).fold F k = b.fold F k) <;> fold_renumber hF r

theorem Tm.fold_renumber {F : Extract.Fold} {ρ : Nat → Nat} {r : Nat}
    (hF : ∀ k m x : Nat, k + r ≤ m →
      F.var k (Fin.ofNat (m + 1) (if x < k then x else k + ρ (x - k))).val = F.var k x)
    {d n : Nat} (a : Tm d n) :
    ∀ k m : Nat, k + r ≤ m → (a.renumber ρ k (m := m)).fold F k = a.fold F k := by
  induction a using Tm.rec (motive_1 := fun {d n} b =>
    ∀ k m : Nat, k + r ≤ m → (b.renumber ρ k (m := m)).fold F k = b.fold F k) <;> fold_renumber hF r

theorem Tm.shape_renumber (ρ : Nat → Nat) (j : Nat) : ∀ {d n : Nat} (t : Tm d n) (k m : Nat),
    (t.renumber ρ k (m := m)).shape j = t.shape j := by
  have hc : ∀ {d n : Nat} (t : Tm d n) (k m : Nat), (t.renumber ρ k (m := m)).ctorIdx = t.ctorIdx := by
    intro d n t k m; cases t <;> simp only [Tm.renumber] <;> rfl
  induction j with
  | zero => intro d n t k m; cases t <;> first | rfl | exact hc _ k m
  | succ j ih =>
      intro d n t k m
      cases t
      case binOp op a b =>
        cases op
        case app => simp only [Tm.renumber, Tm.shape, hc, ih]
        all_goals rfl
      all_goals
        simp only [Tm.renumber, Tm.shape, ih]
        try rfl
end Feijoa.Syntax

namespace Feijoa.Extract
open Feijoa.Syntax

theorem placeIn_le {n : Nat} (x : Nat) (l : List (Fin n)) : placeIn x l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih => unfold placeIn; split <;> simp only [List.length] <;> omega

/-! ## The tree -/

theorem FailedTerms.find?_add_self {p : FailedTerm → Bool} {f : FailedTerm} (hf : p f = true) (t : FailedTerms) :
    ∀ k, ((t.add f k).find? p k).isSome = true := by
  induction t with
  | none => intro k; simp only [add, find?, hf, ite_true, Option.isSome]
  | node g a b iha ihb =>
      intro k
      by_cases hk : k % 2 = 0 <;> by_cases hg : p g = true <;>
        simp only [add, find?, hk, hg, ite_true, ite_false, iha, ihb, Option.isSome_some, Bool.false_eq_true]

/-- After `f` was added, a term is found if one was found before, or if it is `f`. -/
theorem FailedTerms.find?_add {p : FailedTerm → Bool} (f : FailedTerm) (t : FailedTerms) :
    ∀ j k, ((t.find? p k).isSome = true → ((t.add f j).find? p k).isSome = true) ∧
      (((t.add f j).find? p k).isSome = true → (t.find? p k).isSome = true ∨ p f = true) := by
  induction t with
  | none =>
      intro j k
      by_cases hf : p f = true
      · exact ⟨nofun, fun _ => .inr hf⟩
      · refine ⟨nofun, fun h => ?_⟩
        simp only [add, find?, hf, Bool.false_eq_true, ite_false] at h
        split at h <;> cases h
  | node g a b iha ihb =>
      intro j k
      by_cases hg : p g = true
      · unfold add; split <;> simp only [find?, hg, ite_true, Option.isSome_some, true_or, implies_true, and_self]
      · by_cases hk : k % 2 = 0 <;> unfold add <;> split <;>
          simp only [find?, hk, hg, ite_true, ite_false, Bool.false_eq_true]
        all_goals first | exact iha _ _ | exact ihb _ _ | exact ⟨id, .inl⟩

theorem FailedTerms.find?_mono {p q : FailedTerm → Bool} (h : ∀ f, p f = true → q f = true) (t : FailedTerms) :
    ∀ k, (t.find? p k).isSome = true → (t.find? q k).isSome = true := by
  induction t with
  | none => exact fun _ h => h
  | node g a b iha ihb =>
      intro k
      by_cases hq : q g = true
      · simp only [find?, hq, ite_true, Option.isSome_some, implies_true]
      · have hp : ¬ p g = true := fun hp => hq (h g hp)
        simp only [find?, hp, hq, Bool.false_eq_true, ite_false]
        split
        · exact iha _
        · exact ihb _

/-! ## Looking up a term that failed -/

theorem listBeq_self {d n : Nat} (l : List (Ty d n)) : listBeq l l = true := by
  induction l with
  | nil => rfl
  | cons A As ih => simp only [listBeq, Ty.beqFast_eq, decide_true, ih]

theorem EShape.beqFast_self (s : EShape) : s.beqFast s = true := by
  induction s <;> simp only [EShape.beqFast, *]

theorem EShape.beqFast_eq : ∀ {s t : EShape}, s.beqFast t = true → s = t := by
  intro s
  induction s <;> intro t h <;> cases t <;> simp only [EShape.beqFast, Bool.false_eq_true] at h <;>
    first
    | rfl
    | (split at h
       · cases h
       next h1 => rename_i i1 i2 _ _ _; rw [i1 h1, i2 h])
    | (rename_i i1 _; rw [i1 h])

theorem optionBeq_self {n : Nat} (A : Option (Expected n)) : Expected.optionBeq A A = true := by
  cases A with
  | none => rfl
  | some A => simp only [Expected.optionBeq, Ty.beqFast_eq, decide_true, EShape.beqFast_self]

theorem Problem.beq_self (p : Problem) : p.beq p = true := by
  simp only [beq, dite_true, Tm.beqFast_eq, decide_true, optionBeq_self, listBeq_self]

theorem listBeq_eq {d n : Nat} : ∀ {l l' : List (Ty d n)}, listBeq l l' = true → l = l'
  | [], [], _ => rfl
  | A :: As, B :: Bs, h => by
      unfold listBeq at h
      dsimp only at h
      split at h
      · cases h
      next hA => rw [Ty.beqFast_eq] at hA; rw [of_decide_eq_true hA, listBeq_eq h]

theorem optionBeq_eq {n : Nat} : ∀ {A B : Option (Expected n)}, Expected.optionBeq A B = true → A = B
  | none, none, _ => rfl
  | some ⟨A, s⟩, some ⟨B, t⟩, h => by
      unfold Expected.optionBeq at h
      dsimp only at h
      split at h
      · cases h
      next hA => rw [Ty.beqFast_eq] at hA; cases of_decide_eq_true hA; rw [EShape.beqFast_eq h]

theorem Problem.eq_of_beq : ∀ {p q : Problem}, p.beq q = true → p = q
  | ⟨n, Γ, t, A⟩, ⟨m, Δ, u, B⟩, h => by
      unfold beq at h
      dsimp only at h
      split at h
      next he =>
        subst he
        dsimp only at h
        split at h
        · cases h
        next ht =>
          split at h
          · cases h
          next hA =>
            rw [Tm.beqFast_eq] at ht
            rw [of_decide_eq_true ht, optionBeq_eq hA, listBeq_eq h]
      · cases h

/-- Numbering the variables of a term again changes neither its key nor its shape. -/
theorem key_renumber {n r : Nat} {ρ : Nat → Nat} (hρ : ∀ x, ρ x ≤ r) (t : Tm 0 n) (A : Option (Expected n)) :
    problemKey t A = problemKey (t.renumber ρ 0 (m := r)) (A.map (·.renumber ρ 0 (m := r))) ∧
      shapeDigit t A = shapeDigit (t.renumber ρ 0 (m := r)) (A.map (·.renumber ρ 0 (m := r))) := by
  have hF := hash_var_renumber hρ
  have h0 := Nat.le_of_eq (Nat.zero_add r)
  constructor
  · unfold problemKey
    generalize hash = F at hF ⊢
    rw [Tm.fold_renumber hF t 0 _ h0]
    cases A with
    | none => rfl
    | some A => dsimp only [Option.map]; rw [Expected.renumber, Ty.fold_renumber hF A.ty 0 _ h0]
  · cases A <;> simp only [shapeDigit, Tm.shape_renumber, Option.map] <;> rfl

theorem problem?_later {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Expected n)) :
    problem? Γ t A = (problemLater? Γ t A).map (·.get) := by
  unfold problem?; split <;> simp only [*, Option.map]

/-- What a term and its problem have in common. -/
theorem problem?_some {n : Nat} {Γ : Ctx 0 n} {t : Tm 0 n} {A : Option (Expected n)} {p : Problem}
    (h : problem? Γ t A = some p) :
    roomAfter t A ≠ 0 ∧ problemKey t A = problemKey p.t p.expected ∧ shapeDigit t A = shapeDigit p.t p.expected := by
  rw [problem?_later] at h
  unfold problemLater? at h
  generalize roomAfter t A = r at h ⊢
  by_cases hr : r = 0
  · simp only [hr, ite_true] at h; cases h
  simp only [hr, ite_false] at h
  split at h
  · cases h
  next vars _ =>
    rw [← Option.some.inj h]
    exact ⟨hr, key_renumber (fun x => placeIn_le x vars) t A⟩

/-- The table has the problems of `log`, each once, and no others. -/
structure Failed.Holds (T : Failed) (log : List Problem) : Prop where
  nodup : log.Nodup
  length : log.length = T.saved
  mem (p : Problem) : (T.find? (.pure p)).isSome = true ↔ p ∈ log
  bit (p : Problem) : p ∈ log → T.shapes.testBit (shapeDigit p.t p.expected) = true

theorem Failed.holds_nil : Failed.Holds {} [] := by
  refine ⟨.nil, rfl, fun p => ⟨fun h => ?_, nofun⟩, nofun⟩
  simp only [find?, FailedTerms.find?, Option.map] at h; cases h

/-- A term is found exactly if its `Problem` is in the table. -/
theorem Failed.Holds.why?_iff {T : Failed} {log : List Problem} (h : T.Holds log) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n)
    (A : Option (Expected n)) : (T.why? Γ t A).isSome = true ↔ ∃ p ∈ log, problem? Γ t A = some p := by
  cases hp : problem? Γ t A with
  | none =>
      refine ⟨fun hw => ?_, fun ⟨_, _, h⟩ => nomatch h⟩
      unfold why? at hw; simp only [hp] at hw
      repeat (split at hw; · cases hw)
      cases hw
  | some p =>
      have ⟨hr, hk, hs⟩ := problem?_some hp
      constructor
      · intro hw
        refine ⟨p, (h.mem p).mp ?_, rfl⟩
        unfold why? at hw; simp only [hp, hk] at hw
        repeat (split at hw; · cases hw)
        exact hw
      · intro ⟨q, hq, he⟩
        cases he
        have hf := (h.mem p).mpr hq
        have hkey : (T.terms.find? (fun f => f.key == problemKey t A) (problemKey t A)).isNone = false := by
          have := FailedTerms.find?_mono (q := fun f => f.key == problemKey t A)
            (fun f hf => ((Bool.and_eq_true _ _).mp hf).1) T.terms (problemKey t A)
            (by simp only [find?, Option.isSome_map] at hf; rw [hk]; exact hf)
          cases hx : T.terms.find? (fun f => f.key == problemKey t A) (problemKey t A) with
          | none => rw [hx] at this; cases this
          | some _ => rfl
        unfold why?
        simp only [hs, h.bit p hq, Bool.not_true, Bool.false_eq_true, ite_false, hr, hkey, hp]
        rw [hk]; exact hf

/-- After a term failed, its `Problem` is in the table, unless it is too large. -/
theorem Failed.Holds.add {T : Failed} {log : List Problem} (h : T.Holds log) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n)
    (A : Option (Expected n)) (why : ExtractErr) :
    ∃ log', (T.add Γ t A why).Holds log' ∧ (∀ p ∈ log, p ∈ log') ∧ ∀ p, problem? Γ t A = some p → p ∈ log' := by
  unfold Failed.add
  rw [problem?_later]
  dsimp only
  cases hl : problemLater? Γ t A with
  | none => exact ⟨log, ⟨h.nodup, h.length, h.mem, h.bit⟩, fun _ => id, nofun⟩
  | some l =>
      have hp : problem? Γ t A = some l.get := by rw [problem?_later, hl]; rfl
      obtain ⟨p, hlp⟩ : ∃ p, l.get = p := ⟨_, rfl⟩
      rw [hlp] at hp
      simp only [Option.map, hlp]
      have hfl : T.find? l (problemKey t A) = T.find? (.pure p) (problemKey t A) := by rw [← hlp]; rfl
      have ⟨_, hk, hs⟩ := problem?_some hp
      rw [hfl, hk]
      split
      next hf =>
        refine ⟨log, ⟨h.nodup, h.length, h.mem, h.bit⟩, fun _ => id, fun q hq => ?_⟩
        cases hq; exact (h.mem p).mp hf
      next hf =>
        refine ⟨p :: log, ⟨List.nodup_cons.mpr ⟨fun hm => hf ((h.mem p).mpr hm), h.nodup⟩, ?_, fun q => ?_, ?_⟩,
          fun _ => .tail _, fun q hq => by cases hq; exact .head _⟩
        · simp only [List.length, h.length]
        · have ha := FailedTerms.find?_add
            (p := fun f => f.key == problemKey q.t q.expected && f.problem.get.beq q)
            ⟨problemKey p.t p.expected, l, why⟩ T.terms (problemKey p.t p.expected) (problemKey q.t q.expected)
          have hm := h.mem q
          simp only [find?, Option.isSome_map] at hm ⊢
          constructor
          · intro hq
            rcases ha.2 hq with hq | hq
            · exact .tail _ (hm.mp hq)
            · have := Problem.eq_of_beq ((Bool.and_eq_true _ _).mp hq).2
              dsimp only at this; rw [← this, hlp]; exact .head _
          · intro hq
            cases hq with
            | head =>
                exact FailedTerms.find?_add_self
                  ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true (rfl : problemKey p.t p.expected = _), by
                    dsimp only; rw [hlp]; exact p.beq_self⟩) _ _
            | tail _ hq => exact ha.1 (hm.mpr hq)
        · intro q hq
          simp only [Nat.testBit_or]
          cases hq with
          | head =>
              have : (1 <<< shapeDigit t A).testBit (shapeDigit t A) = true := by
                rw [Nat.testBit, Nat.shiftLeft_shiftRight]; rfl
              rw [← hs, this, Bool.or_true]
          | tail _ hq => rw [h.bit q hq, Bool.true_or]

theorem Failed.count_add (T : Failed) {n : Nat} (Γ : Ctx 0 n) (t : Tm 0 n) (A : Option (Expected n)) (why : ExtractErr) :
    (T.add Γ t A why).count = T.count + 1 := by
  unfold add count
  dsimp only
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

end Feijoa.Extract
