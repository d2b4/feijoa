import Feijoa.Frontend.V2.ElabIR

/-!
# Zonking leaves no solved metavariable (`Feijoa.Cost.ElabLet`, issue #100)

Proved about the production `zonk` and `ETm.occursMeta` of `Feijoa.Frontend.V2.ElabIR`:
- `zonk_ok_zonked`: when `zonk fuel st t` returns `.ok z`, no term metavariable that `st` has
  solved occurs in `z`. This is the invariant `.letIn` relies on when it zonks before substituting
  (issue #97): only unsolved metavariables are left to receive the value.

It covers term metavariables only. `zonk` also expands solved level metavariables, which this
statement does not inspect. On `.outOfFuel` it says nothing.

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Frontend.V2

/-- No metavariable that `st` has solved occurs in `t`. Only term metavariables are tracked:
    `zonk` also expands solved level metavariables, which this predicate does not inspect. -/
private def ETm.NoSolvedMeta (st : ElabState) (t : ETm) : Prop :=
  ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
    lookupMeta st id = some m → m.sol = some sol → t.occursMeta id = false

private theorem BudgetRes.bind_ok' {α β : Type} {r : BudgetRes α} {f : α → BudgetRes β} {b : β}
    (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | outOfFuel => cases h

private theorem BudgetRes.map_ok' {α β : Type} {r : BudgetRes α} {f : α → β} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => cases h; exact ⟨a, rfl, rfl⟩
  | outOfFuel => cases h

mutual
private theorem zonkStep_noSolved {e : ETm → BudgetRes ETm} {lf : Nat} {st : ElabState}
    (he : ∀ x v, e x = .ok v → ETm.NoSolvedMeta st v) :
    ∀ (t v : ETm), zonkStep e lf st t = .ok v → ETm.NoSolvedMeta st v
  | .leaf _, _, h => by
      simp only [zonkStep] at h
      obtain ⟨l', _, h⟩ := BudgetRes.map_ok' h
      cases h
      intro id m sol _ _
      simp only [ETm.occursMeta]
  | .lvar _, _, h => by
      simp only [zonkStep] at h
      cases h
      intro id m sol _ _
      simp only [ETm.occursMeta]
  | .loop _, _, h => by
      simp only [zonkStep] at h
      cases h
      intro id m sol _ _
      simp only [ETm.occursMeta]
  | .merid a _, _, h => by
      simp only [zonkStep] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.map_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs]
  | .squash x y _, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨x', hc_x, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨y', hc_y, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he x x' hc_x qid qm qsol hl hs, zonkStep_noSolved he y y' hc_y qid qm qsol hl hs, Bool.or_false]
  | .unOp _ a, _, h => by
      simp only [zonkStep] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.map_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs]
  | .binOp _ a b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .pi _ _ A B, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨B', hc_B, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he B B' hc_B qid qm qsol hl hs, Bool.or_false]
  | .sigma _ A B, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨B', hc_B, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he B B' hc_B qid qm qsol hl hs, Bool.or_false]
  | .pathP _ A a0 a1, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a0', hc_a0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a1', hc_a1, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he a0 a0' hc_a0 qid qm qsol hl hs, zonkStep_noSolved he a1 a1' hc_a1 qid qm qsol hl hs, Bool.or_false]
  | .cPi _ a b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .cSigma _ a b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .cPathP _ a a0 a1, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a0', hc_a0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a1', hc_a1, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he a0 a0' hc_a0 qid qm qsol hl hs, zonkStep_noSolved he a1 a1' hc_a1 qid qm qsol hl hs, Bool.or_false]
  | .id A a0 a1, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a0', hc_a0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a1', hc_a1, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he a0 a0' hc_a0 qid qm qsol hl hs, zonkStep_noSolved he a1 a1' hc_a1 qid qm qsol hl hs, Bool.or_false]
  | .cId a a0 a1, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a0', hc_a0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a1', hc_a1, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he a0 a0' hc_a0 qid qm qsol hl hs, zonkStep_noSolved he a1 a1' hc_a1 qid qm qsol hl hs, Bool.or_false]
  | .idIn _ p, _, h => by
      simp only [zonkStep] at h
      obtain ⟨p', hc_p, h⟩ := BudgetRes.map_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he p p' hc_p qid qm qsol hl hs]
  | .quot A _ _ R, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨R', hc_R, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he R R' hc_R qid qm qsol hl hs, Bool.or_false]
  | .cQuot a _ _ r, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨r', hc_r, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he r r' hc_r qid qm qsol hl hs, Bool.or_false]
  | .quotEq a0 a1 rel _, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a0', hc_a0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a1', hc_a1, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨rel', hc_rel, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a0 a0' hc_a0 qid qm qsol hl hs, zonkStep_noSolved he a1 a1' hc_a1 qid qm qsol hl hs, zonkStep_noSolved he rel rel' hc_rel qid qm qsol hl hs, Bool.or_false]
  | .quotTrunc x y p q _ _, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨x', hc_x, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨y', hc_y, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨p', hc_p, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨q', hc_q, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he x x' hc_x qid qm qsol hl hs, zonkStep_noSolved he y y' hc_y qid qm qsol hl hs, zonkStep_noSolved he p p' hc_p qid qm qsol hl hs, zonkStep_noSolved he q q' hc_q qid qm qsol hl hs, Bool.or_false]
  | .pushout A B C f g, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨B', hc_B, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨f', hc_f, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨g', hc_g, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he B B' hc_B qid qm qsol hl hs, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he f f' hc_f qid qm qsol hl hs, zonkStep_noSolved he g g' hc_g qid qm qsol hl hs, Bool.or_false]
  | .cPushout a b c f g, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨c', hc_c, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨f', hc_f, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨g', hc_g, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, zonkStep_noSolved he c c' hc_c qid qm qsol hl hs, zonkStep_noSolved he f f' hc_f qid qm qsol hl hs, zonkStep_noSolved he g g' hc_g qid qm qsol hl hs, Bool.or_false]
  | .glueP f g c _, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨f', hc_f, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨g', hc_g, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨c', hc_c, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he f f' hc_f qid qm qsol hl hs, zonkStep_noSolved he g g' hc_g qid qm qsol hl hs, zonkStep_noSolved he c c' hc_c qid qm qsol hl hs, Bool.or_false]
  | .lam _ A b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .plam _ b, _, h => by
      simp only [zonkStep] at h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.map_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs]
  | .papp p _, _, h => by
      simp only [zonkStep] at h
      obtain ⟨p', hc_p, h⟩ := BudgetRes.map_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he p p' hc_p qid qm qsol hl hs]
  | .split _ a _ b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .glue _ T e B, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨T', hc_T, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨e', hc_e, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨B', hc_B, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he T T' hc_T qid qm qsol hl hs, zonkStep_noSolved he e e' hc_e qid qm qsol hl hs, zonkStep_noSolved he B B' hc_B qid qm qsol hl hs, Bool.or_false]
  | .cGlue _ a e b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨e', hc_e, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, zonkStep_noSolved he e e' hc_e qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .glueTm _ T e u B a, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨T', hc_T, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨e', hc_e, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨B', hc_B, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a', hc_a, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he T T' hc_T qid qm qsol hl hs, zonkStep_noSolved he e e' hc_e qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, zonkStep_noSolved he B B' hc_B qid qm qsol hl hs, zonkStep_noSolved he a a' hc_a qid qm qsol hl hs, Bool.or_false]
  | .unglue _ e B g, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨e', hc_e, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨B', hc_B, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨g', hc_g, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he e e' hc_e qid qm qsol hl hs, zonkStep_noSolved he B B' hc_B qid qm qsol hl hs, zonkStep_noSolved he g g' hc_g qid qm qsol hl hs, Bool.or_false]
  | .com _ A _ _ _ _ u b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .fhcom A _ _ _ _ u b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .coe _ A _ _ b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .coeSusp _ A _ _ b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .coeTrunc _ A _ _ b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .coeId _ A a0 a1 _ _ b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a0', hc_a0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a1', hc_a1, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he a0 a0' hc_a0 qid qm qsol hl hs, zonkStep_noSolved he a1 a1' hc_a1 qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .coeQuot _ A _ _ R _ _ b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨R', hc_R, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he R R' hc_R qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .coePushout _ A B C f g _ _ b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨B', hc_B, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨f', hc_f, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨g', hc_g, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he B B' hc_B qid qm qsol hl hs, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he f f' hc_f qid qm qsol hl hs, zonkStep_noSolved he g g' hc_g qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .hcom A _ _ _ _ u b, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, Bool.or_false]
  | .emptyRec _ C u, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, Bool.or_false]
  | .boolRec _ C u u0 u1, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u0', hc_u0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u1', hc_u1, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, zonkStep_noSolved he u0 u0' hc_u0 qid qm qsol hl hs, zonkStep_noSolved he u1 u1' hc_u1 qid qm qsol hl hs, Bool.or_false]
  | .natRec _ C z0 _ _ s u, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨z0', hc_z0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨s', hc_s, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he z0 z0' hc_z0 qid qm qsol hl hs, zonkStep_noSolved he s s' hc_s qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, Bool.or_false]
  | .sumRec _ C _ u0 _ v u, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u0', hc_u0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨v', hc_v, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨u', hc_u, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he u0 u0' hc_u0 qid qm qsol hl hs, zonkStep_noSolved he v v' hc_v qid qm qsol hl hs, zonkStep_noSolved he u u' hc_u qid qm qsol hl hs, Bool.or_false]
  | .listRec _ C z0 _ _ _ col xs, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨z0', hc_z0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨col', hc_col, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨xs', hc_xs, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he z0 z0' hc_z0 qid qm qsol hl hs, zonkStep_noSolved he col col' hc_col qid qm qsol hl hs, zonkStep_noSolved he xs xs' hc_xs qid qm qsol hl hs, Bool.or_false]
  | .s1Rec _ C b _ l sc, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨b', hc_b, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨l', hc_l, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨sc', hc_sc, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he b b' hc_b qid qm qsol hl hs, zonkStep_noSolved he l l' hc_l qid qm qsol hl hs, zonkStep_noSolved he sc sc' hc_sc qid qm qsol hl hs, Bool.or_false]
  | .suspRec _ C nT sT _ _ m sc, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨nT', hc_nT, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨sT', hc_sT, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨m', hc_m, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨sc', hc_sc, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he nT nT' hc_nT qid qm qsol hl hs, zonkStep_noSolved he sT sT' hc_sT qid qm qsol hl hs, zonkStep_noSolved he m m' hc_m qid qm qsol hl hs, zonkStep_noSolved he sc sc' hc_sc qid qm qsol hl hs, Bool.or_false]
  | .truncRec _ C _ f sq sc, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨f', hc_f, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨sq', hc_sq, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨sc', hc_sc, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he f f' hc_f qid qm qsol hl hs, zonkStep_noSolved he sq sq' hc_sq qid qm qsol hl hs, zonkStep_noSolved he sc sc' hc_sc qid qm qsol hl hs, Bool.or_false]
  | .idRec _ _ C A a0 d e, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨A', hc_A, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨a0', hc_a0, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨d', hc_d, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨e', hc_e, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he A A' hc_A qid qm qsol hl hs, zonkStep_noSolved he a0 a0' hc_a0 qid qm qsol hl hs, zonkStep_noSolved he d d' hc_d qid qm qsol hl hs, zonkStep_noSolved he e e' hc_e qid qm qsol hl hs, Bool.or_false]
  | .quotRec _ C _ f eq tr sc, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨C', hc_C, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨f', hc_f, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨eq', hc_eq, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨tr', hc_tr, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨sc', hc_sc, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he C C' hc_C qid qm qsol hl hs, zonkStep_noSolved he f f' hc_f qid qm qsol hl hs, zonkStep_noSolved he eq eq' hc_eq qid qm qsol hl hs, zonkStep_noSolved he tr tr' hc_tr qid qm qsol hl hs, zonkStep_noSolved he sc sc' hc_sc qid qm qsol hl hs, Bool.or_false]
  | .pushoutRec _ M _ fl _ fr _ _ fg sc, _, h => by
      simp only [zonkStep, bind, pure] at h
      obtain ⟨M', hc_M, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨fl', hc_fl, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨fr', hc_fr, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨fg', hc_fg, h⟩ := BudgetRes.bind_ok' h
      obtain ⟨sc', hc_sc, h⟩ := BudgetRes.bind_ok' h
      cases h
      intro qid qm qsol hl hs
      simp only [ETm.occursMeta, zonkStep_noSolved he M M' hc_M qid qm qsol hl hs, zonkStep_noSolved he fl fl' hc_fl qid qm qsol hl hs, zonkStep_noSolved he fr fr' hc_fr qid qm qsol hl hs, zonkStep_noSolved he fg fg' hc_fg qid qm qsol hl hs, zonkStep_noSolved he sc sc' hc_sc qid qm qsol hl hs, Bool.or_false]
  | .emeta i ds ts, v, h => by
      simp only [zonkStep, bind] at h
      obtain ⟨ts', hts, hrest⟩ := BudgetRes.bind_ok' h
      have hlist := zonkStepList_noSolved he ts ts' hts
      cases hlook : lookupMeta st i with
      | none =>
          rw [hlook] at hrest
          cases hrest
          intro id m sol hl hs
          have hne : (i == id) = false := by
            by_cases heq : i = id
            · subst heq; rw [hlook] at hl; cases hl
            · cases hb : (i == id) with
              | false => rfl
              | true => exact absurd (Nat.eq_of_beq_eq_true hb) heq
          simp only [ETm.occursMeta, hne, Bool.false_or, List.any_eq_false, Bool.not_eq_true]
          exact fun x hx => hlist x hx id m sol hl hs
      | some m0 =>
          rw [hlook] at hrest
          dsimp only at hrest
          cases hsol : m0.sol with
          | some sol0 => rw [hsol] at hrest; exact he _ v hrest
          | none =>
              rw [hsol] at hrest
              cases hrest
              intro id m sol hl hs
              have hne : (i == id) = false := by
                by_cases heq : i = id
                · subst heq; rw [hlook] at hl; cases hl; rw [hsol] at hs; cases hs
                · cases hb : (i == id) with
                  | false => rfl
                  | true => exact absurd (Nat.eq_of_beq_eq_true hb) heq
              simp only [ETm.occursMeta, hne, Bool.false_or, List.any_eq_false, Bool.not_eq_true]
              exact fun x hx => hlist x hx id m sol hl hs

private theorem zonkStepList_noSolved {e : ETm → BudgetRes ETm} {lf : Nat} {st : ElabState}
    (he : ∀ x v, e x = .ok v → ETm.NoSolvedMeta st v) :
    ∀ (ts ts' : List ETm), BudgetRes.seqList (ts.map (zonkStep e lf st)) = .ok ts' →
      ∀ x ∈ ts', ETm.NoSolvedMeta st x
  | [], _, h => by
      simp only [List.map, BudgetRes.seqList] at h
      cases h
      intro x hx; cases hx
  | t :: ts, _, h => by
      simp only [List.map, BudgetRes.seqList] at h
      obtain ⟨y, hy, htail⟩ := BudgetRes.bind_ok' h
      obtain ⟨ys, hys, hcons⟩ := BudgetRes.map_ok' htail
      cases hcons
      intro x hx
      cases hx with
      | head => exact zonkStep_noSolved he t y hy
      | tail _ hx => exact zonkStepList_noSolved he ts ys hys x hx
end

/-- After a successful `zonk`, no metavariable that `st` has solved occurs in the result: zonking
    expands every solved term metavariable it reaches, so only unsolved ones remain. -/
theorem zonk_ok_zonked :
    ∀ (fuel : Nat) (st : ElabState) (t z : ETm), zonk fuel st t = .ok z →
      ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
        lookupMeta st id = some m → m.sol = some sol → z.occursMeta id = false
  | 0, st, t, z, h => by
      simp only [zonk] at h
      exact zonkStep_noSolved (fun _ _ hc => by cases hc) t z h
  | fuel + 1, st, t, z, h => by
      simp only [zonk] at h
      exact zonkStep_noSolved (fun x v hx => zonk_ok_zonked fuel st x v hx) t z h

end Feijoa.Frontend.V2
