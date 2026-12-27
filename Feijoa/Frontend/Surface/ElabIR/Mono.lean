import Feijoa.Frontend.Surface.ElabIR.Sound
import Feijoa.Frontend.Surface.Unify

/-!
# Surface Elaboration Fresh-Binder & Fuel-Monotonicity Proofs (`Feijoa.Frontend.Surface.ElabIR.Mono`)

Constructive (`[propext, Quot.sound]` max) proofs for `pickFreshGenName_fresh`,
`pickFreshWildName_fresh`, `zonkLvl_mono`, `zonk_mono`, and `eWhnf_mono`.
Kept out of `Unify.lean` so runtime elaboration, tactics, CLI, and LSP do not wait on proof
elaboration.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Syntax
open Feijoa.Kernel
open Feijoa.Frontend

/-- `pickFreshGenName` never collides with any local, global, or extra-avoided name for any
    injective generator `mk` (strictly `[propext, Quot.sound]`, Issues #21 & #29 item 4). -/
theorem pickFreshGenName_fresh (mk : Nat → Name) (hInj : ∀ a b, mk a = mk b → a = b)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (extraAvoid : List Name) :
    let nm := pickFreshGenName mk lctx globals extraAvoid
    (∀ le ∈ lctx, le.name ≠ nm) ∧
    (∀ g ∈ globals, g.name ≠ nm) ∧
    nm ∉ extraAvoid := by
  have hNot := pickFreshAvoiding_not_mem mk hInj
    (lctx.map (·.name) ++ globals.map (·.name) ++ extraAvoid) lctx.length
  refine ⟨?_, ?_, ?_⟩
  · intro le hle heq
    apply hNot
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨le, hle, heq⟩))
  · intro g hg heq
    apply hNot
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, heq⟩))
  · intro hmem
    apply hNot
    exact List.mem_append_right _ hmem

/-- `pickFreshWildName` never collides with any local, global, or extra-avoided name, and is
    never `wildcardName` (strictly `[propext, Quot.sound]`, Issues #21 & #29 item 4). -/
theorem pickFreshWildName_fresh (lctx : List LocalEntry) (globals : List GlobalInfo)
    (extraAvoid : List Name) :
    let nm := pickFreshWildName lctx globals extraAvoid
    (∀ le ∈ lctx, le.name ≠ nm) ∧
    (∀ g ∈ globals, g.name ≠ nm) ∧
    nm ∉ extraAvoid ∧
    nm ≠ wildcardName := by
  have hG := pickFreshGenName_fresh freshWildName (fun _ _ => freshWildName_injective) lctx globals extraAvoid
  refine ⟨hG.1, hG.2.1, hG.2.2, ?_⟩
  exact pickFreshAvoiding_ne_wildcard freshWildName freshWildName_ne_wildcard _ _


/-! ## Fuel Monotonicity Proofs (`Issue #21` — Exhaustion Cannot Return a Fallback Value) -/

private theorem BudgetRes.seqList_mono {α : Type} {f₁ f₂ : α → BudgetRes α}
    (hf : ∀ x v, f₁ x = .ok v → f₂ x = .ok v) :
    ∀ (xs ys : List α),
      BudgetRes.seqList (xs.map f₁) = .ok ys →
      BudgetRes.seqList (xs.map f₂) = .ok ys
  | [], ys, h => h
  | x :: xs, ys, h => by
      simp only [List.map, BudgetRes.seqList] at h ⊢
      obtain ⟨y, hy, hrest⟩ := BudgetRes.bind_ok h
      obtain ⟨yt, hyt, rfl⟩ := BudgetRes.map_ok hrest
      rw [hf x y hy, BudgetRes.seqList_mono hf xs yt hyt]
      rfl

private theorem zonkLvlStep_mono {e₁ e₂ : ELvl → BudgetRes ELvl}
    (he : ∀ x v, e₁ x = .ok v → e₂ x = .ok v) (st : ElabState) :
    ∀ (l v : ELvl), zonkLvlStep e₁ st l = .ok v → zonkLvlStep e₂ st l = .ok v
  | .zero, _, h => h
  | .lparam _, _, h => h
  | .succ a, v, h => by
      simp only [zonkLvlStep] at h ⊢
      obtain ⟨a', ha, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvlStep_mono he st a a' ha]; rfl
  | .lmax a b, v, h => by
      simp only [zonkLvlStep] at h ⊢
      obtain ⟨a', ha, hrest⟩ := BudgetRes.bind_ok h
      obtain ⟨b', hb, rfl⟩ := BudgetRes.map_ok hrest
      rw [zonkLvlStep_mono he st a a' ha, zonkLvlStep_mono he st b b' hb]; rfl
  | .lmeta id, v, h => by
      simp only [zonkLvlStep] at h ⊢
      cases hlook : lookupLvlMeta st id with
      | none => rw [hlook] at h; exact h
      | some m =>
          cases m with
          | none => rw [hlook] at h; exact h
          | some sol => rw [hlook] at h; exact he sol v h

/-- Fuel monotonicity of `zonkLvl`: once `zonkLvl` succeeds with `v`, any larger budget
    returns the exact same `v` (proving fuel exhaustion never returns an unzonked fallback). -/
theorem zonkLvl_mono :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → ∀ (st : ElabState) (l v : ELvl),
      zonkLvl f₁ st l = .ok v → zonkLvl f₂ st l = .ok v
  | 0, 0, _, _, _, _, h => h
  | 0, f₂ + 1, _, st, l, v, h => by
      simp only [zonkLvl] at h ⊢
      obtain ⟨w, hw, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvlStep_mono (fun _ _ hc => by cases hc) st l w hw]; rfl
  | f₁ + 1, f₂ + 1, hle, st, l, v, h => by
      simp only [zonkLvl] at h ⊢
      obtain ⟨w, hw, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvlStep_mono (zonkLvl_mono (Nat.le_of_succ_le_succ hle) st) st l w hw]; rfl

private theorem eleaf_zonk_mono {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) (st : ElabState) :
    ∀ (l v : ELeaf), l.zonk f₁ st = .ok v → l.zonk f₂ st = .ok v := by
  intro l v h
  cases l with
  | u a | cEmpty a | cUnit a | cBool a | cNat a | cS1 a =>
      simp only [ELeaf.zonk] at h ⊢
      obtain ⟨a', ha, rfl⟩ := BudgetRes.map_ok h
      rw [zonkLvl_mono hle st a a' ha]; rfl
  | cU a b =>
      simp only [ELeaf.zonk] at h ⊢
      obtain ⟨a', ha, hrest⟩ := BudgetRes.bind_ok h
      obtain ⟨b', hb, rfl⟩ := BudgetRes.map_ok hrest
      rw [zonkLvl_mono hle st a a' ha, zonkLvl_mono hle st b b' hb]; rfl
  | gvar m? nm ls =>
      simp only [ELeaf.zonk] at h ⊢
      obtain ⟨ls', hls, rfl⟩ := BudgetRes.map_ok h
      rw [BudgetRes.seqList_mono (zonkLvl_mono hle st) ls ls' hls]; rfl
  | empty | unit | bool | nat | s1 | tt | true | false | zero | natLit _ | nil | base | north | south | abort =>
      exact h

private theorem stepBind_mono {α β : Type} {r₁ r₂ : BudgetRes α} {g₁ g₂ : α → BudgetRes β} {b : β}
    (hr : ∀ a, r₁ = .ok a → r₂ = .ok a) (hg : ∀ a, g₁ a = .ok b → g₂ a = .ok b)
    (h : r₁.bind g₁ = .ok b) : r₂.bind g₂ = .ok b := by
  obtain ⟨a, ha, hgb⟩ := BudgetRes.bind_ok h
  rw [hr a ha]; exact hg a hgb

mutual
private theorem zonkStep_mono {e₁ e₂ : ETm → BudgetRes ETm} {lf₁ lf₂ : Nat}
    (he : ∀ x v, e₁ x = .ok v → e₂ x = .ok v) (hlf : lf₁ ≤ lf₂) (st : ElabState) :
    ∀ (t v : ETm), zonkStep e₁ lf₁ st t = .ok v → zonkStep e₂ lf₂ st t = .ok v
  | .leaf l, _, h => by
      simp only [zonkStep] at h ⊢
      obtain ⟨l', hl, rfl⟩ := BudgetRes.map_ok h
      rw [eleaf_zonk_mono hlf st l l' hl]; rfl
  | .lvar _, _, h | .loop _, _, h => by simp only [zonkStep] at h ⊢; exact h
  | .merid a _, _, h | .unOp _ a, _, h | .idIn _ a, _, h | .plam _ a, _, h | .papp a _, _, h => by
      simp only [zonkStep] at h ⊢
      obtain ⟨a', ha, rfl⟩ := BudgetRes.map_ok h
      rw [zonkStep_mono he hlf st a a' ha]; rfl
  | .squash x y _, _, h | .binOp _ x y, _, h | .pi _ _ x y, _, h | .sigma _ x y, _, h
  | .cPi _ x y, _, h | .cSigma _ x y, _, h | .lam _ x y, _, h | .split _ x _ y, _, h
  | .coe _ x _ _ y, _, h | .coeSusp _ x _ _ y, _, h | .coeTrunc _ x _ _ y, _, h
  | .quot x _ _ y, _, h | .cQuot x _ _ y, _, h
  | .emptyRec _ x y, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st x) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st y) (fun _ h3 => h3) h2) h
  | .pathP _ x y z, _, h | .cPathP _ x y z, _, h | .id x y z, _, h
  | .cId x y z, _, h | .quotEq x y z _, _, h | .glueP x y z _, _, h | .coeQuot _ x _ _ y _ _ z, _, h
  | .glue _ x y z, _, h | .cGlue _ x y z, _, h
  | .unglue _ x y z, _, h | .com _ x _ _ _ _ y z, _, h
  | .fhcom x _ _ _ _ y z, _, h | .hcom x _ _ _ _ y z, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st x) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st y) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st z) (fun _ h4 => h4) h3) h2) h
  | .coeId _ w x y _ _ z, _, h | .boolRec _ w x y z, _, h | .quotTrunc w x y z _ _, _, h
  | .natRec _ w x _ _ y z, _, h | .sumRec _ w _ x _ y z, _, h
  | .listRec _ w x _ _ _ y z, _, h | .s1Rec _ w x _ y z, _, h
  | .truncRec _ w _ x y z, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st w) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st x) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st y) (fun _ h4 =>
            stepBind_mono (zonkStep_mono he hlf st z) (fun _ h5 => h5) h4) h3) h2) h
  | .glueTm _ u w x y z, _, h
  | .pushout u w x y z, _, h
  | .cPushout u w x y z, _, h
  | .suspRec _ u w x _ _ y z, _, h
  | .idRec _ _ u w x y z, _, h
  | .quotRec _ u _ w x y z, _, h
  | .pushoutRec _ u _ w _ x _ _ y z, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st u) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st w) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st x) (fun _ h4 =>
            stepBind_mono (zonkStep_mono he hlf st y) (fun _ h5 =>
              stepBind_mono (zonkStep_mono he hlf st z) (fun _ h6 => h6) h5) h4) h3) h2) h
  | .coePushout _ t1 t2 t3 t4 t5 _ _ t6, _, h => by
      simp only [zonkStep, bind, pure] at h ⊢
      exact stepBind_mono (zonkStep_mono he hlf st t1) (fun _ h2 =>
        stepBind_mono (zonkStep_mono he hlf st t2) (fun _ h3 =>
          stepBind_mono (zonkStep_mono he hlf st t3) (fun _ h4 =>
            stepBind_mono (zonkStep_mono he hlf st t4) (fun _ h5 =>
              stepBind_mono (zonkStep_mono he hlf st t5) (fun _ h6 =>
                stepBind_mono (zonkStep_mono he hlf st t6) (fun _ h7 => h7) h6) h5) h4) h3) h2) h
  | .emeta id ds ts, v, h => by
      simp only [zonkStep, bind] at h ⊢
      obtain ⟨ts', hts, hrest⟩ := BudgetRes.bind_ok h
      rw [zonkStepList_mono he hlf st ts ts' hts]; dsimp only [BudgetRes.bind]
      cases hlook : lookupMeta st id with
      | none => rw [hlook] at hrest; exact hrest
      | some m =>
          rw [hlook] at hrest; dsimp only at hrest ⊢
          cases hsol : m.sol with
          | none => rw [hsol] at hrest; exact hrest
          | some sol => rw [hsol] at hrest; exact he _ v hrest

private theorem zonkStepList_mono {e₁ e₂ : ETm → BudgetRes ETm} {lf₁ lf₂ : Nat}
    (he : ∀ x v, e₁ x = .ok v → e₂ x = .ok v) (hlf : lf₁ ≤ lf₂) (st : ElabState) :
    ∀ (ts ts' : List ETm),
      zonkStepList e₁ lf₁ st ts = .ok ts' →
      zonkStepList e₂ lf₂ st ts = .ok ts'
  | [], _, h => h
  | x :: xs, _, h => by
      simp only [zonkStepList] at h ⊢
      obtain ⟨y, hy, htail⟩ := BudgetRes.bind_ok h
      obtain ⟨ys, hys, rfl⟩ := BudgetRes.map_ok htail
      rw [zonkStep_mono he hlf st x y hy, zonkStepList_mono he hlf st xs ys hys]; rfl
end

/-- Fuel monotonicity of `zonk`: once `zonk` returns `.ok v`, any larger budget returns
    the exact same `.ok v` (proving exhaustion never returns an unzonked fallback, Issue #21). -/
theorem zonk_mono :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ → ∀ (st : ElabState) (t v : ETm),
      zonk f₁ st t = .ok v → zonk f₂ st t = .ok v
  | 0, 0, _, _, _, _, h => h
  | 0, f₂ + 1, _, st, t, v, h => by
      simp only [zonk] at h ⊢
      exact zonkStep_mono (fun _ _ hc => by cases hc) (Nat.zero_le _) st t v h
  | f₁ + 1, f₂ + 1, hle, st, t, v, h => by
      simp only [zonk] at h ⊢
      exact zonkStep_mono (zonk_mono (Nat.le_of_succ_le_succ hle) st) hle st t v h

/-- Fuel monotonicity of `eWhnf`: once `eWhnf` returns `.ok v`, any larger budget returns
    the exact same `.ok v` (proving `eWhnf` can never return an unreduced fallback on budget
    exhaustion, statically preventing Issue #21). -/
theorem eWhnf_mono :
    ∀ {f₁ f₂ : Nat}, f₁ ≤ f₂ →
      ∀ (globals : List GlobalInfo) (curMod : ModName) (impMods : List ModName)
        (st : ElabState) (lctx : List LocalEntry) (t v : ETm),
        eWhnf f₁ globals curMod impMods st lctx t = .ok v →
        eWhnf f₂ globals curMod impMods st lctx t = .ok v
  | 0, _, _, _, _, _, _, _, _, _, h => by cases h
  | f₁ + 1, 0, hle, _, _, _, _, _, _, _, _ => by cases hle
  | f₁ + 1, f₂ + 1, hle, globals, curMod, impMods, st, lctx, t, v, h => by
      have ih := eWhnf_mono (Nat.le_of_succ_le_succ hle) globals curMod impMods st lctx
      simp only [eWhnf] at h ⊢
      obtain ⟨t', ht', h⟩ := BudgetRes.bind_ok h
      rw [zonk_mono hle st t t' ht']; dsimp only [BudgetRes.bind]
      cases t' with
      | binOp op a b =>
          cases op with
          | ann =>
              dsimp only at h ⊢
              split at h
              · obtain ⟨w, hw, h2⟩ := BudgetRes.bind_ok h
                rw [ih a w hw]; dsimp only [BudgetRes.bind]
                split at h2
                · rename_i hAnn hU
                  obtain ⟨T, hT, h3⟩ := BudgetRes.map_ok h2
                  rw [ite_eq_left hAnn, ite_eq_left hU, ih b T hT, ← h3]; rfl
                · rename_i hAnn hU
                  rw [ite_eq_left hAnn, ite_eq_right hU]; exact h2
              · rename_i hAnn
                rw [ite_eq_right hAnn]; exact ih a v h
          | app =>
              dsimp only at h ⊢
              obtain ⟨f', hf', h2⟩ := BudgetRes.bind_ok h
              rw [ih a f' hf']; dsimp only [BudgetRes.bind]
              cases f' with
              | lam _ _ body => exact ih _ v h2
              | _ => exact h2
          | _ => exact h
      | lvar idx =>
          dsimp only at h ⊢
          cases hlk : lctx[idx]? with
          | none => rw [hlk] at h; exact h
          | some le =>
              rw [hlk] at h; dsimp only at h ⊢
              cases hval : le.val? with
              | none => rw [hval] at h; exact h
              | some u => rw [hval] at h; exact ih _ v h
      | leaf lf =>
          cases lf with
          | gvar m? nm ls =>
              dsimp only at h ⊢
              cases hlk : lookupGlobalInfo globals curMod impMods m? nm with
              | none => rw [hlk] at h; exact h
              | some g =>
                  rw [hlk] at h; dsimp only at h ⊢
                  cases hb : g.body? with
                  | none => rw [hb] at h; exact h
                  | some b =>
                      rw [hb] at h; dsimp only at h ⊢
                      cases hlen : (ls.length == g.levelParams.length)
                      · rw [hlen] at h; exact h
                      · rw [hlen] at h; exact ih _ v h
          | _ => exact h
      | unOp op a =>
          cases op with
          | el =>
              dsimp only at h ⊢
              obtain ⟨a', ha', h2⟩ := BudgetRes.bind_ok h
              rw [ih a a' ha']; dsimp only [BudgetRes.bind]
              cases a' with
              | unOp op' inner =>
                  cases op' with
                  | lift => exact ih _ v h2
                  | _ => exact h2
              | leaf lf => cases lf <;> exact h2
              | binOp op' _ _ => cases op' <;> exact h2
              | _ => exact h2
          | fst =>
              dsimp only at h ⊢
              obtain ⟨p', hp', h2⟩ := BudgetRes.bind_ok h
              rw [ih a p' hp']; dsimp only [BudgetRes.bind]
              cases p' with
              | binOp op' x y =>
                  cases op' with
                  | pair => exact ih x v h2
                  | _ => exact h2
              | _ => exact h2
          | snd =>
              dsimp only at h ⊢
              obtain ⟨p', hp', h2⟩ := BudgetRes.bind_ok h
              rw [ih a p' hp']; dsimp only [BudgetRes.bind]
              cases p' with
              | binOp op' x y =>
                  cases op' with
                  | pair => exact ih y v h2
                  | _ => exact h2
              | _ => exact h2
          | _ => exact h
      | papp p r =>
          dsimp only at h ⊢
          obtain ⟨p', hp', h2⟩ := BudgetRes.bind_ok h
          rw [ih p p' hp']; dsimp only [BudgetRes.bind]
          cases p' with
          | plam _ body => exact ih _ v h2
          | _ => exact h2
      | boolRec x C sc u0 u1 =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | true => exact ih u0 v h2
              | false => exact ih u1 v h2
              | _ => exact h2
          | _ => exact h2
      | natRec x C z k r s sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | zero => exact ih z v h2
              | natLit m =>
                  cases m with
                  | zero => exact ih z v h2
                  | succ m' => exact ih _ v h2
              | _ => exact h2
          | unOp op' n =>
              cases op' with
              | succ => exact ih _ v h2
              | _ => exact h2
          | _ => exact h2
      | sumRec x C a u0 b v' sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' w =>
              cases op' with
              | inl => exact ih _ v h2
              | inr => exact ih _ v h2
              | _ => exact h2
          | _ => exact h2
      | listRec x C z h' t'' r col sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | nil => exact ih z v h2
              | _ => exact h2
          | binOp op' hd tl =>
              cases op' with
              | cons => exact ih _ v h2
              | _ => exact h2
          | _ => exact h2
      | s1Rec x C b i l sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | base => exact ih b v h2
              | _ => exact h2
          | loop r => exact ih _ v h2
          | _ => exact h2
      | merid a r => exact h
      | suspRec x C nT sT a i m sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | leaf lf =>
              cases lf with
              | north => exact ih nT v h2
              | south => exact ih sT v h2
              | _ => exact h2
          | merid u r => exact ih _ v h2
          | _ => exact h2
      | coeSusp i A r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | merid a s => exact ih _ v h2
            | leaf lf => cases lf <;> exact h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | squash x y r =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih x v h
          | one => exact ih y v h
          | var _ => exact h
      | truncRec x C a f sq sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' u =>
              cases op' with
              | inTrunc => exact ih _ v h2
              | _ => exact h2
          | squash x0 y0 r => exact ih _ v h2
          | _ => exact h2
      | coeTrunc i A r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | unOp op' a =>
                cases op' with
                | inTrunc => exact ih _ v h2
                | _ => exact h2
            | squash x y s => exact ih _ v h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | idRec y p C A a0 d e =>
          dsimp only at h ⊢
          obtain ⟨e', he', h2⟩ := BudgetRes.bind_ok h
          rw [ih e e' he']; dsimp only [BudgetRes.bind]
          cases e' with
          | idIn φ _ =>
              cases φ with
              | eq r s =>
                  dsimp only at h2 ⊢
                  cases heq : (r == s)
                  · rw [heq] at h2; exact h2
                  · rw [heq] at h2; exact ih d v h2
              | _ => exact h2
          | _ => exact h2
      | coeId i A a0 a1 r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; exact h
          · rw [heq] at h; exact ih b v h
      | quotEq a0 a1 rel r =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih _ v h
          | one => exact ih _ v h
          | var _ => exact h
      | quotTrunc x y p q r s =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih _ v h
          | one => exact ih _ v h
          | var _ =>
              cases s with
              | zero => exact ih x v h
              | one => exact ih y v h
              | var _ => exact h
      | quotRec x C a f eq tr sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' u =>
              cases op' with
              | quotIn => exact ih _ v h2
              | _ => exact h2
          | quotEq a0 a1 rel r => exact ih _ v h2
          | quotTrunc x0 y0 p0 q0 r s => exact ih _ v h2
          | _ => exact h2
      | coeQuot i A x y R r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | unOp op' a =>
                cases op' with
                | quotIn => exact ih _ v h2
                | _ => exact h2
            | quotEq a0 a1 rel s => exact ih _ v h2
            | quotTrunc x0 y0 p0 q0 s1 s2 => exact ih _ v h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | glueP f g c r =>
          dsimp only at h ⊢
          cases r with
          | zero => exact ih _ v h
          | one => exact ih _ v h
          | var _ => exact h
      | pushoutRec x M a fl b fr cp i fg sc =>
          dsimp only at h ⊢
          obtain ⟨sc', hsc', h2⟩ := BudgetRes.bind_ok h
          rw [ih sc sc' hsc']; dsimp only [BudgetRes.bind]
          cases sc' with
          | unOp op' u =>
              cases op' with
              | inlP => exact ih _ v h2
              | inrP => exact ih _ v h2
              | _ => exact h2
          | glueP _ _ w r => exact ih _ v h2
          | _ => exact h2
      | coePushout i A B C f g r r' b =>
          dsimp only at h ⊢
          cases heq : (r == r')
          · rw [heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨b', hb', h2⟩ := BudgetRes.bind_ok h
            rw [ih b b' hb']; dsimp only [BudgetRes.bind]
            cases b' with
            | unOp op' a =>
                cases op' with
                | inlP => exact ih _ v h2
                | inrP => exact ih _ v h2
                | _ => exact h2
            | _ => exact h2
          · rw [heq] at h; simp only [↓reduceIte] at h ⊢; exact ih b v h
      | _ => exact h

end Feijoa.Frontend.Surface
