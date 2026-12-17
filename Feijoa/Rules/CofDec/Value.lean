import Feijoa.Rules.CofDec.Defs
import Feijoa.Syntax.TickValue

/-!
# The cofibration solver's counted sources compute their functions (`Feijoa.Rules.CofDec.Value`, issue #347)

Each theorem `fM_value` proves, once for every `MonadValue` monad, that the counted source `fM` of
`Defs.lean` returns the plain function's value. Production's `_id` theorems below are its
instance at `Id`, and the `_val` theorems of `Feijoa/Cost/CofDec.lean` are its instance at
`Feijoa.Cost`, so neither monad repeats the induction.
-/

namespace Feijoa.Rules

open Feijoa.Syntax MonadValue

theorem keepEqn0_eq {d : Nat} (e : DimEqn (d + 1)) : keepEqn0 e = (isRefl0 e || !mentions0 e) := by
  unfold keepEqn0 isRefl0 mentions0
  cases dimIsVar0 e.1 <;> cases dimIsVar0 e.2 <;> rfl

theorem edown0Flat_eq {d : Nat} (e : DimEqn (d + 1)) : edown0Flat e = edown0 e := by
  unfold edown0Flat edown0 isRefl0
  rcases e with ⟨r, s⟩
  cases r with
  | zero => cases s <;> simp [dimIsVar0, dimDown0]
  | one => cases s <;> simp [dimIsVar0, dimDown0]
  | var i =>
      rcases i with ⟨_ | k, hk⟩ <;> cases s <;> simp [dimIsVar0, dimDown0]
      all_goals (rename_i j; rcases j with ⟨_ | k', hk'⟩ <;> simp [dimIsVar0, dimDown0])

section
variable {m : Type → Type} [Monad m] [MonadTick m] [MonadValue m]

/-! ### Each source's value, in every monad -/

theorem listAppendM_value {α : Type} :
    ∀ (xs ys : List α), value (listAppendM (m := m) xs ys) = xs ++ ys
  | [], _ => by rw [listAppendM, value_bind, value_pure]; rfl
  | x :: xs, ys => by
      rw [listAppendM, value_bind, value_bind, value_pure, listAppendM_value xs ys]; rfl

theorem listAllM_value {α : Type} (f : α → m Bool) :
    ∀ (xs : List α), value (listAllM f xs) = xs.all fun x => value (f x)
  | [] => by rw [listAllM, value_bind, value_pure]; rfl
  | x :: xs => by
      rw [listAllM, value_bind, value_bind, List.all_cons]
      cases value (f x)
      · exact value_pure _
      · exact listAllM_value f xs

theorem listAnyM_value {α : Type} (f : α → m Bool) :
    ∀ (xs : List α), value (listAnyM f xs) = xs.any fun x => value (f x)
  | [] => by rw [listAnyM, value_bind, value_pure]; rfl
  | x :: xs => by
      rw [listAnyM, value_bind, value_bind, List.any_cons]
      cases value (f x)
      · exact listAnyM_value f xs
      · exact value_pure _

theorem keep0M_value {d : Nat} :
    ∀ (C : List (DimEqn (d + 1))), value (keep0M (m := m) C) = keep0 C
  | [] => by rw [keep0M, value_bind, value_pure]; rfl
  | e :: C => by
      rw [keep0, List.all_cons, ← keepEqn0_eq, keep0M, value_bind]
      cases keepEqn0 e
      · exact value_pure _
      · exact keep0M_value C

theorem down0M_value {d : Nat} :
    ∀ (C : List (DimEqn (d + 1))), value (down0M (m := m) C) = down0 C
  | [] => by rw [down0M, value_bind, value_pure]; rfl
  | e :: C => by
      rw [down0, List.filterMap_cons, ← edown0Flat_eq, down0M, value_bind, value_bind]
      cases edown0Flat e
      · exact (value_pure _).trans (down0M_value C)
      · exact (value_pure _).trans (congrArg _ (down0M_value C))

theorem keepDown0M_value {d : Nat} :
    ∀ (xs : List (List (DimEqn (d + 1)))),
      value (keepDown0M (m := m) xs) = (xs.filter keep0).map down0
  | [] => by rw [keepDown0M, value_bind, value_pure]; rfl
  | C :: xs => by
      rw [keepDown0M, value_bind, value_bind, keep0M_value, value_bind, List.filter_cons]
      cases keep0 C
      · exact (value_pure _).trans (keepDown0M_value xs)
      · rw [value_bind, value_pure, down0M_value, keepDown0M_value xs]; rfl

theorem prefixOntoM_value {α : Type} (C : List α) :
    ∀ (ys rest : List (List α)), value (prefixOntoM (m := m) C ys rest) = ys.map (C ++ ·) ++ rest
  | [], _ => by rw [prefixOntoM, value_bind, value_pure]; rfl
  | C' :: ys, rest => by
      rw [prefixOntoM, value_bind, value_bind, listAppendM_value, value_bind, value_pure,
        prefixOntoM_value C ys rest]; rfl

theorem productM_value {α : Type} :
    ∀ (xs ys : List (List α)), value (productM (m := m) xs ys) = xs.flatMap fun C => ys.map (C ++ ·)
  | [], _ => by rw [productM, value_bind, value_pure]; rfl
  | C :: xs, ys => by
      rw [productM, value_bind, value_bind, prefixOntoM_value, productM_value xs ys]; rfl

end

/-! ### Production's runs, and the normal form's equations -/

theorem listAppendM_id {α : Type} (xs ys : List α) : Id.run (listAppendM xs ys) = xs ++ ys :=
  listAppendM_value (m := Id) xs ys

theorem listAllM_id {α : Type} (f : α → Id Bool) (xs : List α) :
    Id.run (listAllM f xs) = xs.all fun x => Id.run (f x) :=
  listAllM_value f xs

theorem listAnyM_id {α : Type} (f : α → Id Bool) (xs : List α) :
    Id.run (listAnyM f xs) = xs.any fun x => Id.run (f x) :=
  listAnyM_value f xs

theorem keep0M_id {d : Nat} (C : List (DimEqn (d + 1))) : Id.run (keep0M C) = keep0 C :=
  keep0M_value (m := Id) C

theorem down0M_id {d : Nat} (C : List (DimEqn (d + 1))) : Id.run (down0M C) = down0 C :=
  down0M_value (m := Id) C

theorem keepDown0M_id {d : Nat} (xs : List (List (DimEqn (d + 1)))) :
    Id.run (keepDown0M xs) = (xs.filter keep0).map down0 :=
  keepDown0M_value (m := Id) xs

theorem prefixOntoM_id {α : Type} (C : List α) (ys rest : List (List α)) :
    Id.run (prefixOntoM C ys rest) = ys.map (C ++ ·) ++ rest :=
  prefixOntoM_value (m := Id) C ys rest

theorem productM_id {α : Type} (xs ys : List (List α)) :
    Id.run (productM xs ys) = xs.flatMap fun C => ys.map (C ++ ·) :=
  productM_value (m := Id) xs ys

theorem cofNf_ceq {d : Nat} (r s : Dim d) : cofNf (.ceq r s) = [[(r, s)]] := rfl

theorem cofNf_cor {d : Nat} (a b : Cof d) : cofNf (.cor a b) = cofNf a ++ cofNf b :=
  listAppendM_id (cofNf a) (cofNf b)

theorem cofNf_cand {d : Nat} (a b : Cof d) :
    cofNf (.cand a b) = (cofNf a).flatMap fun C => (cofNf b).map (C ++ ·) :=
  productM_id (cofNf a) (cofNf b)

theorem cofNf_call {d : Nat} (a : Cof (d + 1)) :
    cofNf (.call a) = ((cofNf a).filter keep0).map down0 :=
  keepDown0M_id (cofNf a)

section
variable {m : Type → Type} [Monad m] [MonadTick m] [MonadValue m]

theorem cofNfM_value {d : Nat} : ∀ (a : Cof d), value (cofNfM (m := m) a) = cofNf a
  | .ceq _ _ => by rw [cofNfM, value_bind, value_pure]; rfl
  | .cor a b => by
      rw [cofNfM, value_bind, value_bind, value_bind, listAppendM_value, cofNfM_value a,
        cofNfM_value b, cofNf_cor]
  | .cand a b => by
      rw [cofNfM, value_bind, value_bind, value_bind, productM_value, cofNfM_value a,
        cofNfM_value b, cofNf_cand]
  | .call a => by
      rw [cofNfM, value_bind, value_bind, keepDown0M_value, cofNfM_value a, cofNf_call]

theorem cofNfListM_value {d : Nat} :
    ∀ (Φ : FaceCtx d), value (cofNfListM (m := m) Φ) = Φ.map cofNf
  | [] => by rw [cofNfListM, value_bind, value_pure]; rfl
  | φ :: Φ => by
      rw [cofNfListM, value_bind, value_bind, value_bind, value_pure, cofNfM_value,
        cofNfListM_value Φ]; rfl

theorem mkUnifierIdLoopM_value (d : Nat) :
    ∀ (rem : Nat) (acc : Array (Dim d)) (h : acc.size + rem = d),
      value (mkUnifierIdLoopM (m := m) d rem acc h) = mkUnifierIdLoop d rem acc h
  | 0, _, _ => by rw [mkUnifierIdLoopM, value_bind, value_pure]; rfl
  | rem + 1, acc, _ => by
      rw [mkUnifierIdLoopM, value_bind]
      exact mkUnifierIdLoopM_value d rem (acc.push (.var ⟨acc.size, by omega⟩)) _

theorem assignUnifierLoopM_value {d : Nat} (n : Fin d) (t : Dim d) :
    ∀ (k : Nat) (vals : Array (Dim d)) (hsize : vals.size = d) (hk : k ≤ d),
      value (assignUnifierLoopM (m := m) n t k vals hsize hk) = assignUnifierLoop n t k vals hsize hk
  | 0, _, _, _ => by rw [assignUnifierLoopM, value_bind, value_pure]; rfl
  | k + 1, vals, hsize, hk => by
      have hlt : k < vals.size := by omega
      have e2 : assignUnifierLoop n t (k + 1) vals hsize hk =
          (match vals[k] with
            | .var mv =>
                if Nat.beq mv.val n.val then
                  assignUnifierLoop n t k (vals.set k t) (by simp [hsize]) (by omega)
                else assignUnifierLoop n t k vals hsize (by omega)
            | _ => assignUnifierLoop n t k vals hsize (by omega)) := rfl
      rw [e2]
      simp only [assignUnifierLoopM, value_bind]
      cases vals[k] with
      | zero => exact assignUnifierLoopM_value n t k vals hsize _
      | one => exact assignUnifierLoopM_value n t k vals hsize _
      | var mv =>
          by_cases h : mv.val = n.val
          · have hb : Nat.beq mv.val n.val = true := Nat.beq_eq.mpr h
            dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true hb)]
            exact assignUnifierLoopM_value n t k _ _ _
          · have hb : Nat.beq mv.val n.val = false := by
              cases hb' : Nat.beq mv.val n.val
              · rfl
              · exact absurd (Nat.beq_eq.mp hb') h
            dsimp only
            rw [ite_eq_right_of_eq_false _ _ (eq_false h),
              ite_eq_right_of_eq_false _ _ (by rw [hb]; decide)]
            exact assignUnifierLoopM_value n t k vals hsize _

theorem listFoldrM_value {α β : Type} (f : α → β → m β) (init : β) :
    ∀ (xs : List α), value (listFoldrM f init xs) = xs.foldr (fun x acc => value (f x acc)) init
  | [] => by rw [listFoldrM, value_bind, value_pure]; rfl
  | x :: xs => by
      rw [listFoldrM, value_bind, value_bind, listFoldrM_value f init xs]; rfl

end

theorem cofNfListM_id {d : Nat} (Φ : FaceCtx d) : Id.run (cofNfListM Φ) = Φ.map cofNf :=
  cofNfListM_value (m := Id) Φ

theorem mkUnifierIdLoopM_id (d : Nat) (rem : Nat) (acc : Array (Dim d)) (h : acc.size + rem = d) :
    Id.run (mkUnifierIdLoopM d rem acc h) = mkUnifierIdLoop d rem acc h :=
  mkUnifierIdLoopM_value (m := Id) d rem acc h

theorem assignUnifierLoopM_id {d : Nat} (n : Fin d) (t : Dim d) (k : Nat) (vals : Array (Dim d))
    (hsize : vals.size = d) (hk : k ≤ d) :
    Id.run (assignUnifierLoopM n t k vals hsize hk) = assignUnifierLoop n t k vals hsize hk :=
  assignUnifierLoopM_value (m := Id) n t k vals hsize hk

theorem listFoldrM_id {α β : Type} (f : α → β → Id β) (init : β) (xs : List α) :
    Id.run (listFoldrM f init xs) = xs.foldr (fun x acc => Id.run (f x acc)) init :=
  listFoldrM_value f init xs

end Feijoa.Rules
