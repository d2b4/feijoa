import Feijoa.Frontend.V2.Elab

/-!
# Zonking, and the tail of `.letIn` (`Feijoa.Cost.ElabLet`, issue #100)

Proved about the production `zonk`, `ETm.occursMeta`, `ETm.tsubst1` and `finishLetIn` of
`Feijoa.Frontend.V2`:
- `zonk_ok_zonked`: when `zonk fuel st t` returns `.ok z`, no term metavariable that `st` has
  solved occurs in `z`. This is the invariant `.letIn` relies on when it zonks before substituting
  (issue #97): only unsolved metavariables are left to receive the value.
- `finishLetIn_body_zonked`: `.letIn`'s tail either keeps the binding as a β-redex over its
  unzonked inputs, or returns a term with no solved term metavariable, when `zonk` succeeds on the
  body, the value and, for an annotated `let`, its type.
- `finishLetIn_retTy_zonked`: with no expected type, the returned type has no solved term
  metavariable, when `zonk` succeeds on the body's type and the value.
- `finishLetIn_size_le`: `.letIn`'s tail either keeps the β-redex, or returns at most the zonked
  body's node count plus one copy of the substituted value (`(v : A)` for an annotated `let`) per
  occurrence of the bound variable in the zonked body, through `size_tsubst1_le`: `(t.tsubst1 c v).size ≤ t.size + t.countVar c * v.size`.
  The count is the zonked body's: zonking can raise it above `.letIn`'s `uses`.

`finishLetIn_body_zonked` and `finishLetIn_retTy_zonked` rest on `tsubst1` introducing no metavariable the value and the term lack, and on
`tshift`/`dshift` preserving `occursMeta`. All of it covers term metavariables only: `zonk` also
expands solved level metavariables, which these statements do not inspect. On `.outOfFuel` they say
nothing, and `.letIn` then keeps the unzonked term.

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

mutual
private theorem occursMeta_tshift (id : Nat) :
    ∀ (t : ETm) (c k : Nat), (t.tshift c k).occursMeta id = t.occursMeta id
  | .leaf _, _, _ => by simp only [ETm.tshift, ETm.occursMeta]
  | .unOp _ a, _, _ => by
      have h_a := occursMeta_tshift id a
      simp only [ETm.tshift, ETm.occursMeta, h_a]
  | .binOp _ a b, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_b]
  | .lvar _, _, _ => by simp only [ETm.tshift, ETm.occursMeta]
  | .loop _, _, _ => by simp only [ETm.tshift, ETm.occursMeta]
  | .merid a _, _, _ => by
      have h_a := occursMeta_tshift id a
      simp only [ETm.tshift, ETm.occursMeta, h_a]
  | .squash x y _, _, _ => by
      have h_x := occursMeta_tshift id x
      have h_y := occursMeta_tshift id y
      simp only [ETm.tshift, ETm.occursMeta, h_x, h_y]
  | .pi _ _ A B, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_B := occursMeta_tshift id B
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_B]
  | .sigma _ A B, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_B := occursMeta_tshift id B
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_B]
  | .pathP _ A a0 a1, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_a0 := occursMeta_tshift id a0
      have h_a1 := occursMeta_tshift id a1
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_a0, h_a1]
  | .cPi _ a b, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_b]
  | .cSigma _ a b, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_b]
  | .cPathP _ a a0 a1, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_a0 := occursMeta_tshift id a0
      have h_a1 := occursMeta_tshift id a1
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_a0, h_a1]
  | .id A a0 a1, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_a0 := occursMeta_tshift id a0
      have h_a1 := occursMeta_tshift id a1
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_a0, h_a1]
  | .cId a a0 a1, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_a0 := occursMeta_tshift id a0
      have h_a1 := occursMeta_tshift id a1
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_a0, h_a1]
  | .idIn _ p, _, _ => by
      have h_p := occursMeta_tshift id p
      simp only [ETm.tshift, ETm.occursMeta, h_p]
  | .quot A _ _ R, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_R := occursMeta_tshift id R
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_R]
  | .cQuot a _ _ r, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_r := occursMeta_tshift id r
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_r]
  | .quotEq a0 a1 rel _, _, _ => by
      have h_a0 := occursMeta_tshift id a0
      have h_a1 := occursMeta_tshift id a1
      have h_rel := occursMeta_tshift id rel
      simp only [ETm.tshift, ETm.occursMeta, h_a0, h_a1, h_rel]
  | .quotTrunc x y p q _ _, _, _ => by
      have h_x := occursMeta_tshift id x
      have h_y := occursMeta_tshift id y
      have h_p := occursMeta_tshift id p
      have h_q := occursMeta_tshift id q
      simp only [ETm.tshift, ETm.occursMeta, h_x, h_y, h_p, h_q]
  | .pushout A B C f g, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_B := occursMeta_tshift id B
      have h_C := occursMeta_tshift id C
      have h_f := occursMeta_tshift id f
      have h_g := occursMeta_tshift id g
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_B, h_C, h_f, h_g]
  | .cPushout a b cp f g, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_b := occursMeta_tshift id b
      have h_cp := occursMeta_tshift id cp
      have h_f := occursMeta_tshift id f
      have h_g := occursMeta_tshift id g
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_b, h_cp, h_f, h_g]
  | .glueP f g cp _, _, _ => by
      have h_f := occursMeta_tshift id f
      have h_g := occursMeta_tshift id g
      have h_cp := occursMeta_tshift id cp
      simp only [ETm.tshift, ETm.occursMeta, h_f, h_g, h_cp]
  | .lam _ A b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_b]
  | .plam _ b, _, _ => by
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_b]
  | .papp p _, _, _ => by
      have h_p := occursMeta_tshift id p
      simp only [ETm.tshift, ETm.occursMeta, h_p]
  | .split _ a _ b, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_b]
  | .glue _ T e B, _, _ => by
      have h_T := occursMeta_tshift id T
      have h_e := occursMeta_tshift id e
      have h_B := occursMeta_tshift id B
      simp only [ETm.tshift, ETm.occursMeta, h_T, h_e, h_B]
  | .cGlue _ a e b, _, _ => by
      have h_a := occursMeta_tshift id a
      have h_e := occursMeta_tshift id e
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_a, h_e, h_b]
  | .glueTm _ T e u B a, _, _ => by
      have h_T := occursMeta_tshift id T
      have h_e := occursMeta_tshift id e
      have h_u := occursMeta_tshift id u
      have h_B := occursMeta_tshift id B
      have h_a := occursMeta_tshift id a
      simp only [ETm.tshift, ETm.occursMeta, h_T, h_e, h_u, h_B, h_a]
  | .unglue _ e B g, _, _ => by
      have h_e := occursMeta_tshift id e
      have h_B := occursMeta_tshift id B
      have h_g := occursMeta_tshift id g
      simp only [ETm.tshift, ETm.occursMeta, h_e, h_B, h_g]
  | .com _ A _ _ _ _ u b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_u := occursMeta_tshift id u
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_u, h_b]
  | .fhcom A _ _ _ _ u b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_u := occursMeta_tshift id u
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_u, h_b]
  | .coe _ A _ _ b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_b]
  | .coeSusp _ A _ _ b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_b]
  | .coeTrunc _ A _ _ b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_b]
  | .coeId _ A a0 a1 _ _ b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_a0 := occursMeta_tshift id a0
      have h_a1 := occursMeta_tshift id a1
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_a0, h_a1, h_b]
  | .coeQuot _ A _ _ R _ _ b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_R := occursMeta_tshift id R
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_R, h_b]
  | .coePushout _ A B C f g _ _ b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_B := occursMeta_tshift id B
      have h_C := occursMeta_tshift id C
      have h_f := occursMeta_tshift id f
      have h_g := occursMeta_tshift id g
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_B, h_C, h_f, h_g, h_b]
  | .hcom A _ _ _ _ u b, _, _ => by
      have h_A := occursMeta_tshift id A
      have h_u := occursMeta_tshift id u
      have h_b := occursMeta_tshift id b
      simp only [ETm.tshift, ETm.occursMeta, h_A, h_u, h_b]
  | .emptyRec _ C u, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_u := occursMeta_tshift id u
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_u]
  | .boolRec _ C u u0 u1, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_u := occursMeta_tshift id u
      have h_u0 := occursMeta_tshift id u0
      have h_u1 := occursMeta_tshift id u1
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_u, h_u0, h_u1]
  | .natRec _ C z _ _ s u, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_z := occursMeta_tshift id z
      have h_s := occursMeta_tshift id s
      have h_u := occursMeta_tshift id u
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_z, h_s, h_u]
  | .sumRec _ C _ u0 _ v u, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_u0 := occursMeta_tshift id u0
      have h_v := occursMeta_tshift id v
      have h_u := occursMeta_tshift id u
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_u0, h_v, h_u]
  | .listRec _ C z _ _ _ col xs, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_z := occursMeta_tshift id z
      have h_col := occursMeta_tshift id col
      have h_xs := occursMeta_tshift id xs
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_z, h_col, h_xs]
  | .s1Rec _ C b _ l sc, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_b := occursMeta_tshift id b
      have h_l := occursMeta_tshift id l
      have h_sc := occursMeta_tshift id sc
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_b, h_l, h_sc]
  | .suspRec _ C nT sT _ _ m sc, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_nT := occursMeta_tshift id nT
      have h_sT := occursMeta_tshift id sT
      have h_m := occursMeta_tshift id m
      have h_sc := occursMeta_tshift id sc
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_nT, h_sT, h_m, h_sc]
  | .truncRec _ C _ f sq sc, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_f := occursMeta_tshift id f
      have h_sq := occursMeta_tshift id sq
      have h_sc := occursMeta_tshift id sc
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_f, h_sq, h_sc]
  | .idRec _ _ C A a0 d e, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_A := occursMeta_tshift id A
      have h_a0 := occursMeta_tshift id a0
      have h_d := occursMeta_tshift id d
      have h_e := occursMeta_tshift id e
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_A, h_a0, h_d, h_e]
  | .quotRec _ C _ f eq tr sc, _, _ => by
      have h_C := occursMeta_tshift id C
      have h_f := occursMeta_tshift id f
      have h_eq := occursMeta_tshift id eq
      have h_tr := occursMeta_tshift id tr
      have h_sc := occursMeta_tshift id sc
      simp only [ETm.tshift, ETm.occursMeta, h_C, h_f, h_eq, h_tr, h_sc]
  | .pushoutRec _ M _ fl _ fr _ _ fg sc, _, _ => by
      have h_M := occursMeta_tshift id M
      have h_fl := occursMeta_tshift id fl
      have h_fr := occursMeta_tshift id fr
      have h_fg := occursMeta_tshift id fg
      have h_sc := occursMeta_tshift id sc
      simp only [ETm.tshift, ETm.occursMeta, h_M, h_fl, h_fr, h_fg, h_sc]
  | .emeta _ _ ts, c, k => by
      simp only [ETm.tshift, ETm.occursMeta, occursMetaList_tshift id ts c k]

private theorem occursMetaList_tshift (id : Nat) : ∀ (ts : List ETm) (c k : Nat),
    (ts.map (·.tshift c k)).any (·.occursMeta id) = ts.any (·.occursMeta id)
  | [], _, _ => rfl
  | t :: ts, c, k => by
      simp only [List.map, List.any, occursMeta_tshift id t c k, occursMetaList_tshift id ts c k]
end

mutual
private theorem occursMeta_dshift (id : Nat) :
    ∀ (t : ETm) (c k : Nat), (t.dshift c k).occursMeta id = t.occursMeta id
  | .leaf _, _, _ => by simp only [ETm.dshift, ETm.occursMeta]
  | .unOp _ a, _, _ => by
      have h_a := occursMeta_dshift id a
      simp only [ETm.dshift, ETm.occursMeta, h_a]
  | .binOp _ a b, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_b]
  | .lvar _, _, _ => by simp only [ETm.dshift, ETm.occursMeta]
  | .loop _, _, _ => by simp only [ETm.dshift, ETm.occursMeta]
  | .merid a _, _, _ => by
      have h_a := occursMeta_dshift id a
      simp only [ETm.dshift, ETm.occursMeta, h_a]
  | .squash x y _, _, _ => by
      have h_x := occursMeta_dshift id x
      have h_y := occursMeta_dshift id y
      simp only [ETm.dshift, ETm.occursMeta, h_x, h_y]
  | .pi _ _ A B, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_B := occursMeta_dshift id B
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_B]
  | .sigma _ A B, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_B := occursMeta_dshift id B
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_B]
  | .pathP _ A a0 a1, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_a0 := occursMeta_dshift id a0
      have h_a1 := occursMeta_dshift id a1
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_a0, h_a1]
  | .cPi _ a b, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_b]
  | .cSigma _ a b, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_b]
  | .cPathP _ a a0 a1, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_a0 := occursMeta_dshift id a0
      have h_a1 := occursMeta_dshift id a1
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_a0, h_a1]
  | .id A a0 a1, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_a0 := occursMeta_dshift id a0
      have h_a1 := occursMeta_dshift id a1
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_a0, h_a1]
  | .cId a a0 a1, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_a0 := occursMeta_dshift id a0
      have h_a1 := occursMeta_dshift id a1
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_a0, h_a1]
  | .idIn _ p, _, _ => by
      have h_p := occursMeta_dshift id p
      simp only [ETm.dshift, ETm.occursMeta, h_p]
  | .quot A _ _ R, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_R := occursMeta_dshift id R
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_R]
  | .cQuot a _ _ r, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_r := occursMeta_dshift id r
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_r]
  | .quotEq a0 a1 rel _, _, _ => by
      have h_a0 := occursMeta_dshift id a0
      have h_a1 := occursMeta_dshift id a1
      have h_rel := occursMeta_dshift id rel
      simp only [ETm.dshift, ETm.occursMeta, h_a0, h_a1, h_rel]
  | .quotTrunc x y p q _ _, _, _ => by
      have h_x := occursMeta_dshift id x
      have h_y := occursMeta_dshift id y
      have h_p := occursMeta_dshift id p
      have h_q := occursMeta_dshift id q
      simp only [ETm.dshift, ETm.occursMeta, h_x, h_y, h_p, h_q]
  | .pushout A B C f g, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_B := occursMeta_dshift id B
      have h_C := occursMeta_dshift id C
      have h_f := occursMeta_dshift id f
      have h_g := occursMeta_dshift id g
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_B, h_C, h_f, h_g]
  | .cPushout a b cp f g, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_b := occursMeta_dshift id b
      have h_cp := occursMeta_dshift id cp
      have h_f := occursMeta_dshift id f
      have h_g := occursMeta_dshift id g
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_b, h_cp, h_f, h_g]
  | .glueP f g cp _, _, _ => by
      have h_f := occursMeta_dshift id f
      have h_g := occursMeta_dshift id g
      have h_cp := occursMeta_dshift id cp
      simp only [ETm.dshift, ETm.occursMeta, h_f, h_g, h_cp]
  | .lam _ A b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_b]
  | .plam _ b, _, _ => by
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_b]
  | .papp p _, _, _ => by
      have h_p := occursMeta_dshift id p
      simp only [ETm.dshift, ETm.occursMeta, h_p]
  | .split _ a _ b, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_b]
  | .glue _ T e B, _, _ => by
      have h_T := occursMeta_dshift id T
      have h_e := occursMeta_dshift id e
      have h_B := occursMeta_dshift id B
      simp only [ETm.dshift, ETm.occursMeta, h_T, h_e, h_B]
  | .cGlue _ a e b, _, _ => by
      have h_a := occursMeta_dshift id a
      have h_e := occursMeta_dshift id e
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_a, h_e, h_b]
  | .glueTm _ T e u B a, _, _ => by
      have h_T := occursMeta_dshift id T
      have h_e := occursMeta_dshift id e
      have h_u := occursMeta_dshift id u
      have h_B := occursMeta_dshift id B
      have h_a := occursMeta_dshift id a
      simp only [ETm.dshift, ETm.occursMeta, h_T, h_e, h_u, h_B, h_a]
  | .unglue _ e B g, _, _ => by
      have h_e := occursMeta_dshift id e
      have h_B := occursMeta_dshift id B
      have h_g := occursMeta_dshift id g
      simp only [ETm.dshift, ETm.occursMeta, h_e, h_B, h_g]
  | .com _ A _ _ _ _ u b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_u := occursMeta_dshift id u
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_u, h_b]
  | .fhcom A _ _ _ _ u b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_u := occursMeta_dshift id u
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_u, h_b]
  | .coe _ A _ _ b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_b]
  | .coeSusp _ A _ _ b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_b]
  | .coeTrunc _ A _ _ b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_b]
  | .coeId _ A a0 a1 _ _ b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_a0 := occursMeta_dshift id a0
      have h_a1 := occursMeta_dshift id a1
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_a0, h_a1, h_b]
  | .coeQuot _ A _ _ R _ _ b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_R := occursMeta_dshift id R
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_R, h_b]
  | .coePushout _ A B C f g _ _ b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_B := occursMeta_dshift id B
      have h_C := occursMeta_dshift id C
      have h_f := occursMeta_dshift id f
      have h_g := occursMeta_dshift id g
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_B, h_C, h_f, h_g, h_b]
  | .hcom A _ _ _ _ u b, _, _ => by
      have h_A := occursMeta_dshift id A
      have h_u := occursMeta_dshift id u
      have h_b := occursMeta_dshift id b
      simp only [ETm.dshift, ETm.occursMeta, h_A, h_u, h_b]
  | .emptyRec _ C u, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_u := occursMeta_dshift id u
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_u]
  | .boolRec _ C u u0 u1, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_u := occursMeta_dshift id u
      have h_u0 := occursMeta_dshift id u0
      have h_u1 := occursMeta_dshift id u1
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_u, h_u0, h_u1]
  | .natRec _ C z _ _ s u, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_z := occursMeta_dshift id z
      have h_s := occursMeta_dshift id s
      have h_u := occursMeta_dshift id u
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_z, h_s, h_u]
  | .sumRec _ C _ u0 _ v u, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_u0 := occursMeta_dshift id u0
      have h_v := occursMeta_dshift id v
      have h_u := occursMeta_dshift id u
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_u0, h_v, h_u]
  | .listRec _ C z _ _ _ col xs, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_z := occursMeta_dshift id z
      have h_col := occursMeta_dshift id col
      have h_xs := occursMeta_dshift id xs
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_z, h_col, h_xs]
  | .s1Rec _ C b _ l sc, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_b := occursMeta_dshift id b
      have h_l := occursMeta_dshift id l
      have h_sc := occursMeta_dshift id sc
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_b, h_l, h_sc]
  | .suspRec _ C nT sT _ _ m sc, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_nT := occursMeta_dshift id nT
      have h_sT := occursMeta_dshift id sT
      have h_m := occursMeta_dshift id m
      have h_sc := occursMeta_dshift id sc
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_nT, h_sT, h_m, h_sc]
  | .truncRec _ C _ f sq sc, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_f := occursMeta_dshift id f
      have h_sq := occursMeta_dshift id sq
      have h_sc := occursMeta_dshift id sc
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_f, h_sq, h_sc]
  | .idRec _ _ C A a0 d e, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_A := occursMeta_dshift id A
      have h_a0 := occursMeta_dshift id a0
      have h_d := occursMeta_dshift id d
      have h_e := occursMeta_dshift id e
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_A, h_a0, h_d, h_e]
  | .quotRec _ C _ f eq tr sc, _, _ => by
      have h_C := occursMeta_dshift id C
      have h_f := occursMeta_dshift id f
      have h_eq := occursMeta_dshift id eq
      have h_tr := occursMeta_dshift id tr
      have h_sc := occursMeta_dshift id sc
      simp only [ETm.dshift, ETm.occursMeta, h_C, h_f, h_eq, h_tr, h_sc]
  | .pushoutRec _ M _ fl _ fr _ _ fg sc, _, _ => by
      have h_M := occursMeta_dshift id M
      have h_fl := occursMeta_dshift id fl
      have h_fr := occursMeta_dshift id fr
      have h_fg := occursMeta_dshift id fg
      have h_sc := occursMeta_dshift id sc
      simp only [ETm.dshift, ETm.occursMeta, h_M, h_fl, h_fr, h_fg, h_sc]
  | .emeta _ _ ts, c, k => by
      simp only [ETm.dshift, ETm.occursMeta, occursMetaList_dshift id ts c k]

private theorem occursMetaList_dshift (id : Nat) : ∀ (ts : List ETm) (c k : Nat),
    (ts.map (·.dshift c k)).any (·.occursMeta id) = ts.any (·.occursMeta id)
  | [], _, _ => rfl
  | t :: ts, c, k => by
      simp only [List.map, List.any, occursMeta_dshift id t c k, occursMetaList_dshift id ts c k]
end

mutual
private theorem occursMeta_tsubst1 (id : Nat) :
    ∀ (t : ETm) (c : Nat) (val : ETm), t.occursMeta id = false → val.occursMeta id = false →
      (t.tsubst1 c val).occursMeta id = false
  | .leaf _, _, _, _, _ => by simp only [ETm.tsubst1, ETm.occursMeta]
  | .unOp _ a, _, _, ht, hv => by
      simp only [ETm.occursMeta] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, hv]
  | .binOp _ a b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_b, hv, Bool.or_false]
  | .lvar _, _, _, _, hv => by
      simp only [ETm.tsubst1]
      split
      · exact hv
      · split <;> simp only [ETm.occursMeta]
  | .loop _, _, _, _, _ => by simp only [ETm.tsubst1, ETm.occursMeta]
  | .merid a _, _, _, ht, hv => by
      simp only [ETm.occursMeta] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, hv]
  | .squash x y _, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_x : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 x c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id x c₀ v₀ (by simp only [ht]) h₀
      have h_y : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 y c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id y c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_x, h_y, hv, Bool.or_false]
  | .pi _ _ A B, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_B : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 B c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id B c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_B, occursMeta_tshift, hv, Bool.or_false]
  | .sigma _ A B, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_B : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 B c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id B c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_B, occursMeta_tshift, hv, Bool.or_false]
  | .pathP _ A a0 a1, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_a0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a0 c₀ v₀ (by simp only [ht]) h₀
      have h_a1 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a1 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a1 c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_a0, h_a1, occursMeta_dshift, hv, Bool.or_false]
  | .cPi _ a b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_b, occursMeta_tshift, hv, Bool.or_false]
  | .cSigma _ a b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_b, occursMeta_tshift, hv, Bool.or_false]
  | .cPathP _ a a0 a1, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_a0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a0 c₀ v₀ (by simp only [ht]) h₀
      have h_a1 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a1 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a1 c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_a0, h_a1, occursMeta_dshift, hv, Bool.or_false]
  | .id A a0 a1, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_a0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a0 c₀ v₀ (by simp only [ht]) h₀
      have h_a1 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a1 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a1 c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_a0, h_a1, hv, Bool.or_false]
  | .cId a a0 a1, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_a0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a0 c₀ v₀ (by simp only [ht]) h₀
      have h_a1 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a1 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a1 c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_a0, h_a1, hv, Bool.or_false]
  | .idIn _ p, _, _, ht, hv => by
      simp only [ETm.occursMeta] at ht
      have h_p : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 p c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id p c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_p, hv]
  | .quot A _ _ R, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_R : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 R c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id R c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_R, occursMeta_tshift, hv, Bool.or_false]
  | .cQuot a _ _ r, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_r : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 r c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id r c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_r, occursMeta_tshift, hv, Bool.or_false]
  | .quotEq a0 a1 rel _, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a0 c₀ v₀ (by simp only [ht]) h₀
      have h_a1 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a1 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a1 c₀ v₀ (by simp only [ht]) h₀
      have h_rel : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 rel c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id rel c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a0, h_a1, h_rel, hv, Bool.or_false]
  | .quotTrunc x y p q _ _, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_x : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 x c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id x c₀ v₀ (by simp only [ht]) h₀
      have h_y : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 y c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id y c₀ v₀ (by simp only [ht]) h₀
      have h_p : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 p c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id p c₀ v₀ (by simp only [ht]) h₀
      have h_q : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 q c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id q c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_x, h_y, h_p, h_q, hv, Bool.or_false]
  | .pushout A B C f g, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_B : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 B c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id B c₀ v₀ (by simp only [ht]) h₀
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_f : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 f c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id f c₀ v₀ (by simp only [ht]) h₀
      have h_g : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 g c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id g c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_B, h_C, h_f, h_g, hv, Bool.or_false]
  | .cPushout a b cp f g, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      have h_cp : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 cp c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id cp c₀ v₀ (by simp only [ht]) h₀
      have h_f : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 f c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id f c₀ v₀ (by simp only [ht]) h₀
      have h_g : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 g c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id g c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_b, h_cp, h_f, h_g, hv, Bool.or_false]
  | .glueP f g cp _, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_f : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 f c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id f c₀ v₀ (by simp only [ht]) h₀
      have h_g : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 g c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id g c₀ v₀ (by simp only [ht]) h₀
      have h_cp : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 cp c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id cp c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_f, h_g, h_cp, hv, Bool.or_false]
  | .lam _ A b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_b, occursMeta_tshift, hv, Bool.or_false]
  | .plam _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta] at ht
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_b, occursMeta_dshift, hv]
  | .papp p _, _, _, ht, hv => by
      simp only [ETm.occursMeta] at ht
      have h_p : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 p c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id p c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_p, hv]
  | .split _ a _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_b, hv, Bool.or_false]
  | .glue _ T e B, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_T : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 T c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id T c₀ v₀ (by simp only [ht]) h₀
      have h_e : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 e c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id e c₀ v₀ (by simp only [ht]) h₀
      have h_B : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 B c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id B c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_T, h_e, h_B, hv, Bool.or_false]
  | .cGlue _ a e b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      have h_e : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 e c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id e c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_a, h_e, h_b, hv, Bool.or_false]
  | .glueTm _ T e u B a, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_T : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 T c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id T c₀ v₀ (by simp only [ht]) h₀
      have h_e : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 e c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id e c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      have h_B : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 B c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id B c₀ v₀ (by simp only [ht]) h₀
      have h_a : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_T, h_e, h_u, h_B, h_a, hv, Bool.or_false]
  | .unglue _ e B g, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_e : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 e c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id e c₀ v₀ (by simp only [ht]) h₀
      have h_B : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 B c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id B c₀ v₀ (by simp only [ht]) h₀
      have h_g : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 g c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id g c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_e, h_B, h_g, hv, Bool.or_false]
  | .com _ A _ _ _ _ u b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_u, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .fhcom A _ _ _ _ u b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_u, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .coe _ A _ _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .coeSusp _ A _ _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .coeTrunc _ A _ _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .coeId _ A a0 a1 _ _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_a0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a0 c₀ v₀ (by simp only [ht]) h₀
      have h_a1 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a1 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a1 c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_a0, h_a1, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .coeQuot _ A _ _ R _ _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_R : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 R c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id R c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_R, h_b, occursMeta_tshift, occursMeta_dshift, hv, Bool.or_false]
  | .coePushout _ A B C f g _ _ b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_B : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 B c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id B c₀ v₀ (by simp only [ht]) h₀
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_f : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 f c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id f c₀ v₀ (by simp only [ht]) h₀
      have h_g : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 g c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id g c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_B, h_C, h_f, h_g, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .hcom A _ _ _ _ u b, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_A, h_u, h_b, occursMeta_dshift, hv, Bool.or_false]
  | .emptyRec _ C u, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_u, occursMeta_tshift, hv, Bool.or_false]
  | .boolRec _ C u u0 u1, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      have h_u0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u0 c₀ v₀ (by simp only [ht]) h₀
      have h_u1 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u1 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u1 c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_u, h_u0, h_u1, occursMeta_tshift, hv, Bool.or_false]
  | .natRec _ C z _ _ s u, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_z : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 z c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id z c₀ v₀ (by simp only [ht]) h₀
      have h_s : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 s c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id s c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_z, h_s, h_u, occursMeta_tshift, hv, Bool.or_false]
  | .sumRec _ C _ u0 _ v u, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_u0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u0 c₀ v₀ (by simp only [ht]) h₀
      have h_v : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 v c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id v c₀ v₀ (by simp only [ht]) h₀
      have h_u : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 u c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id u c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_u0, h_v, h_u, occursMeta_tshift, hv, Bool.or_false]
  | .listRec _ C z _ _ _ col xs, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_z : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 z c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id z c₀ v₀ (by simp only [ht]) h₀
      have h_col : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 col c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id col c₀ v₀ (by simp only [ht]) h₀
      have h_xs : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 xs c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id xs c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_z, h_col, h_xs, occursMeta_tshift, hv, Bool.or_false]
  | .s1Rec _ C b _ l sc, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_b : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 b c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id b c₀ v₀ (by simp only [ht]) h₀
      have h_l : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 l c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id l c₀ v₀ (by simp only [ht]) h₀
      have h_sc : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 sc c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id sc c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_b, h_l, h_sc, occursMeta_tshift, occursMeta_dshift, hv, Bool.or_false]
  | .suspRec _ C nT sT _ _ m sc, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_nT : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 nT c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id nT c₀ v₀ (by simp only [ht]) h₀
      have h_sT : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 sT c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id sT c₀ v₀ (by simp only [ht]) h₀
      have h_m : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 m c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id m c₀ v₀ (by simp only [ht]) h₀
      have h_sc : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 sc c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id sc c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_nT, h_sT, h_m, h_sc, occursMeta_tshift, occursMeta_dshift, hv, Bool.or_false]
  | .truncRec _ C _ f sq sc, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_f : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 f c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id f c₀ v₀ (by simp only [ht]) h₀
      have h_sq : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 sq c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id sq c₀ v₀ (by simp only [ht]) h₀
      have h_sc : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 sc c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id sc c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_f, h_sq, h_sc, occursMeta_tshift, hv, Bool.or_false]
  | .idRec _ _ C A a0 d e, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_A : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 A c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id A c₀ v₀ (by simp only [ht]) h₀
      have h_a0 : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 a0 c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id a0 c₀ v₀ (by simp only [ht]) h₀
      have h_d : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 d c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id d c₀ v₀ (by simp only [ht]) h₀
      have h_e : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 e c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id e c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_A, h_a0, h_d, h_e, occursMeta_tshift, hv, Bool.or_false]
  | .quotRec _ C _ f eq tr sc, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_C : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 C c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id C c₀ v₀ (by simp only [ht]) h₀
      have h_f : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 f c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id f c₀ v₀ (by simp only [ht]) h₀
      have h_eq : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 eq c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id eq c₀ v₀ (by simp only [ht]) h₀
      have h_tr : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 tr c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id tr c₀ v₀ (by simp only [ht]) h₀
      have h_sc : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 sc c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id sc c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_C, h_f, h_eq, h_tr, h_sc, occursMeta_tshift, hv, Bool.or_false]
  | .pushoutRec _ M _ fl _ fr _ _ fg sc, _, _, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      have h_M : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 M c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id M c₀ v₀ (by simp only [ht]) h₀
      have h_fl : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 fl c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id fl c₀ v₀ (by simp only [ht]) h₀
      have h_fr : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 fr c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id fr c₀ v₀ (by simp only [ht]) h₀
      have h_fg : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 fg c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id fg c₀ v₀ (by simp only [ht]) h₀
      have h_sc : ∀ c₀ v₀, ETm.occursMeta v₀ id = false → (ETm.tsubst1 sc c₀ v₀).occursMeta id = false :=
        fun c₀ v₀ h₀ => occursMeta_tsubst1 id sc c₀ v₀ (by simp only [ht]) h₀
      simp only [ETm.tsubst1, ETm.occursMeta, h_M, h_fl, h_fr, h_fg, h_sc, occursMeta_tshift, occursMeta_dshift, hv, Bool.or_false]
  | .emeta _ _ ts, c, val, ht, hv => by
      simp only [ETm.occursMeta, Bool.or_eq_false_iff] at ht
      simp only [ETm.tsubst1, ETm.occursMeta, ht.1, occursMetaList_tsubst1 id ts c val ht.2 hv, Bool.false_or]

private theorem occursMetaList_tsubst1 (id : Nat) : ∀ (ts : List ETm) (c : Nat) (val : ETm),
    ts.any (·.occursMeta id) = false → val.occursMeta id = false →
      (ts.map (·.tsubst1 c val)).any (·.occursMeta id) = false
  | [], _, _, _, _ => rfl
  | t :: ts, c, val, ht, hv => by
      simp only [List.any, Bool.or_eq_false_iff] at ht
      simp only [List.map, List.any, occursMeta_tsubst1 id t c val ht.1 hv, occursMetaList_tsubst1 id ts c val ht.2 hv, Bool.false_or]
end

private theorem ite_fst_elim {α β : Type} {c : Prop} [Decidable c] {a b : α × β} {P : α → Prop}
    (ha : c → P a.1) (hb : ¬ c → P b.1) : P (if c then a else b).1 := by
  split
  next h => exact ha h
  next h => exact hb h

private theorem ite_snd_elim {α β : Type} {c : Prop} [Decidable c] {a b : α × β} {P : β → Prop}
    (ha : c → P a.2) (hb : ¬ c → P b.2) : P (if c then a else b).2 := by
  split
  next h => exact ha h
  next h => exact hb h

/-- `.letIn`'s tail either keeps the binding as a β-redex over its unzonked inputs, or returns a
    term in which no term metavariable that `st2` has solved occurs. It needs `zonk` to succeed on
    the body, on the value and, for an annotated `let`, on its type: on `.outOfFuel` the tail keeps
    the unzonked term. -/
theorem finishLetIn_body_zonked (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) (bZ vZ : ETm)
    (hb : zonk fuel st2 body' = .ok bZ) (hv : zonk fuel st2 eVal' = .ok vZ)
    (hA : annotated = true → ∃ AZ, zonk fuel st2 A' = .ok AZ) :
    (∃ nm, (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body' bodyTy
        expected?).1 = .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
    ∀ (id : Nat) (m : MetaEntry) (sol : ETm), lookupMeta st2 id = some m → m.sol = some sol →
      (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body' bodyTy
        expected?).1.occursMeta id = false := by
  unfold finishLetIn
  refine ite_fst_elim (P := fun (t : ETm) => (∃ nm, t = .binOp .app (.binOp .ann (.lam x A' body')
      (.pi .explicit nm A' bodyTy)) eVal') ∨ ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
      lookupMeta st2 id = some m → m.sol = some sol → t.occursMeta id = false)
    (fun _ => .inl ⟨_, rfl⟩) (fun _ => .inr ?_)
  intro id m sol hl hs
  have hbz := zonk_ok_zonked fuel st2 body' bZ hb id m sol hl hs
  have hvz := zonk_ok_zonked fuel st2 eVal' vZ hv id m sol hl hs
  cases annotated with
  | false =>
      simp only [hb, hv]
      exact occursMeta_tsubst1 id bZ 0 vZ hbz hvz
  | true =>
      obtain ⟨AZ, hAZ⟩ := hA rfl
      have haz := zonk_ok_zonked fuel st2 A' AZ hAZ id m sol hl hs
      simp only [hb, hv, hAZ, ↓reduceIte]
      exact occursMeta_tsubst1 id bZ 0 _ hbz (by simp only [ETm.occursMeta, hvz, haz, Bool.or_false])

/-- With no expected type, the type `.letIn`'s tail returns has no term metavariable that `st2`
    has solved, when `zonk` succeeds on the body's type and on the value. With an expected type
    the tail returns that type unchanged. -/
theorem finishLetIn_retTy_zonked (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool)
    (A' eVal' body' bodyTy : ETm) (tZ vZ : ETm)
    (hT : zonk fuel st2 bodyTy = .ok tZ) (hv : zonk fuel st2 eVal' = .ok vZ) :
    ∀ (id : Nat) (m : MetaEntry) (sol : ETm), lookupMeta st2 id = some m → m.sol = some sol →
      (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body' bodyTy
        none).2.occursMeta id = false := by
  intro id m sol hl hs
  have htz := zonk_ok_zonked fuel st2 bodyTy tZ hT id m sol hl hs
  have hvz := zonk_ok_zonked fuel st2 eVal' vZ hv id m sol hl hs
  unfold finishLetIn
  refine ite_snd_elim (P := fun (t : ETm) => t.occursMeta id = false) (fun _ => ?_) (fun _ => ?_) <;>
    (simp only [Option.getD, hT, hv]; exact occursMeta_tsubst1 id tZ 0 vZ htz hvz)

/-! ## Size of `.letIn`'s result -/

mutual
/-- The number of `ETm` nodes in a term. Levels, dimensions, cofibrations and names count
    nothing; a variable is one node. -/
def ETm.size : ETm → Nat
  | .leaf _ => 1
  | .unOp _ a => a.size + 1
  | .binOp _ a b => a.size + b.size + 1
  | .lvar _ => 1
  | .loop _ => 1
  | .merid a _ => a.size + 1
  | .squash x y _ => x.size + y.size + 1
  | .pi _ _ A B => A.size + B.size + 1
  | .sigma _ A B => A.size + B.size + 1
  | .pathP _ A a0 a1 => A.size + a0.size + a1.size + 1
  | .cPi _ a b => a.size + b.size + 1
  | .cSigma _ a b => a.size + b.size + 1
  | .cPathP _ a a0 a1 => a.size + a0.size + a1.size + 1
  | .id A a0 a1 => A.size + a0.size + a1.size + 1
  | .cId a a0 a1 => a.size + a0.size + a1.size + 1
  | .idIn _ p => p.size + 1
  | .quot A _ _ R => A.size + R.size + 1
  | .cQuot a _ _ r => a.size + r.size + 1
  | .quotEq a0 a1 rel _ => a0.size + a1.size + rel.size + 1
  | .quotTrunc x y p q _ _ => x.size + y.size + p.size + q.size + 1
  | .pushout A B C f g => A.size + B.size + C.size + f.size + g.size + 1
  | .cPushout a b c f g => a.size + b.size + c.size + f.size + g.size + 1
  | .glueP f g c _ => f.size + g.size + c.size + 1
  | .lam _ A body => A.size + body.size + 1
  | .plam _ body => body.size + 1
  | .papp p _ => p.size + 1
  | .split _ t _ u => t.size + u.size + 1
  | .glue _ T e B => T.size + e.size + B.size + 1
  | .cGlue _ t e b => t.size + e.size + b.size + 1
  | .glueTm _ T e t B a => T.size + e.size + t.size + B.size + a.size + 1
  | .unglue _ e B g => e.size + B.size + g.size + 1
  | .com _ A _ _ _ _ t b => A.size + t.size + b.size + 1
  | .fhcom A _ _ _ _ t b => A.size + t.size + b.size + 1
  | .coe _ A _ _ b => A.size + b.size + 1
  | .coeSusp _ A _ _ b => A.size + b.size + 1
  | .coeTrunc _ A _ _ b => A.size + b.size + 1
  | .coeId _ A a0 a1 _ _ b => A.size + a0.size + a1.size + b.size + 1
  | .coeQuot _ A _ _ R _ _ b => A.size + R.size + b.size + 1
  | .coePushout _ A B C f g _ _ b => A.size + B.size + C.size + f.size + g.size + b.size + 1
  | .hcom A _ _ _ _ t b => A.size + t.size + b.size + 1
  | .emptyRec _ C t => C.size + t.size + 1
  | .boolRec _ C t u0 u1 => C.size + t.size + u0.size + u1.size + 1
  | .natRec _ C z _ _ s t => C.size + z.size + s.size + t.size + 1
  | .sumRec _ C _ u _ v t => C.size + u.size + v.size + t.size + 1
  | .listRec _ C z _ _ _ c xs => C.size + z.size + c.size + xs.size + 1
  | .s1Rec _ C b _ l sc => C.size + b.size + l.size + sc.size + 1
  | .suspRec _ C nT sT _ _ m sc => C.size + nT.size + sT.size + m.size + sc.size + 1
  | .truncRec _ C _ f sq sc => C.size + f.size + sq.size + sc.size + 1
  | .idRec _ _ C A a0 d e => C.size + A.size + a0.size + d.size + e.size + 1
  | .quotRec _ C _ f eq tr sc => C.size + f.size + eq.size + tr.size + sc.size + 1
  | .pushoutRec _ M _ fl _ fr _ _ fg sc => M.size + fl.size + fr.size + fg.size + sc.size + 1
  | .emeta _ _ ts => ETm.sizeList ts + 1

/-- The total node count of a list of terms. -/
def ETm.sizeList : List ETm → Nat
  | [] => 0
  | t :: ts => t.size + ETm.sizeList ts
end

mutual
private theorem size_tshift : ∀ (t : ETm) (c k : Nat), (t.tshift c k).size = t.size
  | .leaf _, _, _ => by simp only [ETm.tshift, ETm.size]
  | .unOp _ a, _, _ => by
      have h_a := size_tshift a
      simp only [ETm.tshift, ETm.size, h_a]
  | .binOp _ a b, _, _ => by
      have h_a := size_tshift a
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_a, h_b]
  | .lvar _, _, _ => by simp only [ETm.tshift, ETm.size]
  | .loop _, _, _ => by simp only [ETm.tshift, ETm.size]
  | .merid a _, _, _ => by
      have h_a := size_tshift a
      simp only [ETm.tshift, ETm.size, h_a]
  | .squash x y _, _, _ => by
      have h_x := size_tshift x
      have h_y := size_tshift y
      simp only [ETm.tshift, ETm.size, h_x, h_y]
  | .pi _ _ A B, _, _ => by
      have h_A := size_tshift A
      have h_B := size_tshift B
      simp only [ETm.tshift, ETm.size, h_A, h_B]
  | .sigma _ A B, _, _ => by
      have h_A := size_tshift A
      have h_B := size_tshift B
      simp only [ETm.tshift, ETm.size, h_A, h_B]
  | .pathP _ A a0 a1, _, _ => by
      have h_A := size_tshift A
      have h_a0 := size_tshift a0
      have h_a1 := size_tshift a1
      simp only [ETm.tshift, ETm.size, h_A, h_a0, h_a1]
  | .cPi _ a b, _, _ => by
      have h_a := size_tshift a
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_a, h_b]
  | .cSigma _ a b, _, _ => by
      have h_a := size_tshift a
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_a, h_b]
  | .cPathP _ a a0 a1, _, _ => by
      have h_a := size_tshift a
      have h_a0 := size_tshift a0
      have h_a1 := size_tshift a1
      simp only [ETm.tshift, ETm.size, h_a, h_a0, h_a1]
  | .id A a0 a1, _, _ => by
      have h_A := size_tshift A
      have h_a0 := size_tshift a0
      have h_a1 := size_tshift a1
      simp only [ETm.tshift, ETm.size, h_A, h_a0, h_a1]
  | .cId a a0 a1, _, _ => by
      have h_a := size_tshift a
      have h_a0 := size_tshift a0
      have h_a1 := size_tshift a1
      simp only [ETm.tshift, ETm.size, h_a, h_a0, h_a1]
  | .idIn _ p, _, _ => by
      have h_p := size_tshift p
      simp only [ETm.tshift, ETm.size, h_p]
  | .quot A _ _ R, _, _ => by
      have h_A := size_tshift A
      have h_R := size_tshift R
      simp only [ETm.tshift, ETm.size, h_A, h_R]
  | .cQuot a _ _ r, _, _ => by
      have h_a := size_tshift a
      have h_r := size_tshift r
      simp only [ETm.tshift, ETm.size, h_a, h_r]
  | .quotEq a0 a1 rel _, _, _ => by
      have h_a0 := size_tshift a0
      have h_a1 := size_tshift a1
      have h_rel := size_tshift rel
      simp only [ETm.tshift, ETm.size, h_a0, h_a1, h_rel]
  | .quotTrunc x y p q _ _, _, _ => by
      have h_x := size_tshift x
      have h_y := size_tshift y
      have h_p := size_tshift p
      have h_q := size_tshift q
      simp only [ETm.tshift, ETm.size, h_x, h_y, h_p, h_q]
  | .pushout A B C f g, _, _ => by
      have h_A := size_tshift A
      have h_B := size_tshift B
      have h_C := size_tshift C
      have h_f := size_tshift f
      have h_g := size_tshift g
      simp only [ETm.tshift, ETm.size, h_A, h_B, h_C, h_f, h_g]
  | .cPushout a b cp f g, _, _ => by
      have h_a := size_tshift a
      have h_b := size_tshift b
      have h_cp := size_tshift cp
      have h_f := size_tshift f
      have h_g := size_tshift g
      simp only [ETm.tshift, ETm.size, h_a, h_b, h_cp, h_f, h_g]
  | .glueP f g cp _, _, _ => by
      have h_f := size_tshift f
      have h_g := size_tshift g
      have h_cp := size_tshift cp
      simp only [ETm.tshift, ETm.size, h_f, h_g, h_cp]
  | .lam _ A b, _, _ => by
      have h_A := size_tshift A
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_b]
  | .plam _ b, _, _ => by
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_b]
  | .papp p _, _, _ => by
      have h_p := size_tshift p
      simp only [ETm.tshift, ETm.size, h_p]
  | .split _ a _ b, _, _ => by
      have h_a := size_tshift a
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_a, h_b]
  | .glue _ T e B, _, _ => by
      have h_T := size_tshift T
      have h_e := size_tshift e
      have h_B := size_tshift B
      simp only [ETm.tshift, ETm.size, h_T, h_e, h_B]
  | .cGlue _ a e b, _, _ => by
      have h_a := size_tshift a
      have h_e := size_tshift e
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_a, h_e, h_b]
  | .glueTm _ T e u B a, _, _ => by
      have h_T := size_tshift T
      have h_e := size_tshift e
      have h_u := size_tshift u
      have h_B := size_tshift B
      have h_a := size_tshift a
      simp only [ETm.tshift, ETm.size, h_T, h_e, h_u, h_B, h_a]
  | .unglue _ e B g, _, _ => by
      have h_e := size_tshift e
      have h_B := size_tshift B
      have h_g := size_tshift g
      simp only [ETm.tshift, ETm.size, h_e, h_B, h_g]
  | .com _ A _ _ _ _ u b, _, _ => by
      have h_A := size_tshift A
      have h_u := size_tshift u
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_u, h_b]
  | .fhcom A _ _ _ _ u b, _, _ => by
      have h_A := size_tshift A
      have h_u := size_tshift u
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_u, h_b]
  | .coe _ A _ _ b, _, _ => by
      have h_A := size_tshift A
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_b]
  | .coeSusp _ A _ _ b, _, _ => by
      have h_A := size_tshift A
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_b]
  | .coeTrunc _ A _ _ b, _, _ => by
      have h_A := size_tshift A
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_b]
  | .coeId _ A a0 a1 _ _ b, _, _ => by
      have h_A := size_tshift A
      have h_a0 := size_tshift a0
      have h_a1 := size_tshift a1
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_a0, h_a1, h_b]
  | .coeQuot _ A _ _ R _ _ b, _, _ => by
      have h_A := size_tshift A
      have h_R := size_tshift R
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_R, h_b]
  | .coePushout _ A B C f g _ _ b, _, _ => by
      have h_A := size_tshift A
      have h_B := size_tshift B
      have h_C := size_tshift C
      have h_f := size_tshift f
      have h_g := size_tshift g
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_B, h_C, h_f, h_g, h_b]
  | .hcom A _ _ _ _ u b, _, _ => by
      have h_A := size_tshift A
      have h_u := size_tshift u
      have h_b := size_tshift b
      simp only [ETm.tshift, ETm.size, h_A, h_u, h_b]
  | .emptyRec _ C u, _, _ => by
      have h_C := size_tshift C
      have h_u := size_tshift u
      simp only [ETm.tshift, ETm.size, h_C, h_u]
  | .boolRec _ C u u0 u1, _, _ => by
      have h_C := size_tshift C
      have h_u := size_tshift u
      have h_u0 := size_tshift u0
      have h_u1 := size_tshift u1
      simp only [ETm.tshift, ETm.size, h_C, h_u, h_u0, h_u1]
  | .natRec _ C z _ _ s u, _, _ => by
      have h_C := size_tshift C
      have h_z := size_tshift z
      have h_s := size_tshift s
      have h_u := size_tshift u
      simp only [ETm.tshift, ETm.size, h_C, h_z, h_s, h_u]
  | .sumRec _ C _ u0 _ v u, _, _ => by
      have h_C := size_tshift C
      have h_u0 := size_tshift u0
      have h_v := size_tshift v
      have h_u := size_tshift u
      simp only [ETm.tshift, ETm.size, h_C, h_u0, h_v, h_u]
  | .listRec _ C z _ _ _ col xs, _, _ => by
      have h_C := size_tshift C
      have h_z := size_tshift z
      have h_col := size_tshift col
      have h_xs := size_tshift xs
      simp only [ETm.tshift, ETm.size, h_C, h_z, h_col, h_xs]
  | .s1Rec _ C b _ l sc, _, _ => by
      have h_C := size_tshift C
      have h_b := size_tshift b
      have h_l := size_tshift l
      have h_sc := size_tshift sc
      simp only [ETm.tshift, ETm.size, h_C, h_b, h_l, h_sc]
  | .suspRec _ C nT sT _ _ m sc, _, _ => by
      have h_C := size_tshift C
      have h_nT := size_tshift nT
      have h_sT := size_tshift sT
      have h_m := size_tshift m
      have h_sc := size_tshift sc
      simp only [ETm.tshift, ETm.size, h_C, h_nT, h_sT, h_m, h_sc]
  | .truncRec _ C _ f sq sc, _, _ => by
      have h_C := size_tshift C
      have h_f := size_tshift f
      have h_sq := size_tshift sq
      have h_sc := size_tshift sc
      simp only [ETm.tshift, ETm.size, h_C, h_f, h_sq, h_sc]
  | .idRec _ _ C A a0 d e, _, _ => by
      have h_C := size_tshift C
      have h_A := size_tshift A
      have h_a0 := size_tshift a0
      have h_d := size_tshift d
      have h_e := size_tshift e
      simp only [ETm.tshift, ETm.size, h_C, h_A, h_a0, h_d, h_e]
  | .quotRec _ C _ f eq tr sc, _, _ => by
      have h_C := size_tshift C
      have h_f := size_tshift f
      have h_eq := size_tshift eq
      have h_tr := size_tshift tr
      have h_sc := size_tshift sc
      simp only [ETm.tshift, ETm.size, h_C, h_f, h_eq, h_tr, h_sc]
  | .pushoutRec _ M _ fl _ fr _ _ fg sc, _, _ => by
      have h_M := size_tshift M
      have h_fl := size_tshift fl
      have h_fr := size_tshift fr
      have h_fg := size_tshift fg
      have h_sc := size_tshift sc
      simp only [ETm.tshift, ETm.size, h_M, h_fl, h_fr, h_fg, h_sc]
  | .emeta _ _ ts, c, k => by simp only [ETm.tshift, ETm.size, sizeList_tshift ts c k]

private theorem sizeList_tshift : ∀ (ts : List ETm) (c k : Nat),
    ETm.sizeList (ts.map (·.tshift c k)) = ETm.sizeList ts
  | [], _, _ => rfl
  | t :: ts, c, k => by simp only [List.map, ETm.sizeList, size_tshift t c k, sizeList_tshift ts c k]
end

mutual
private theorem size_dshift : ∀ (t : ETm) (c k : Nat), (t.dshift c k).size = t.size
  | .leaf _, _, _ => by simp only [ETm.dshift, ETm.size]
  | .unOp _ a, _, _ => by
      have h_a := size_dshift a
      simp only [ETm.dshift, ETm.size, h_a]
  | .binOp _ a b, _, _ => by
      have h_a := size_dshift a
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_a, h_b]
  | .lvar _, _, _ => by simp only [ETm.dshift, ETm.size]
  | .loop _, _, _ => by simp only [ETm.dshift, ETm.size]
  | .merid a _, _, _ => by
      have h_a := size_dshift a
      simp only [ETm.dshift, ETm.size, h_a]
  | .squash x y _, _, _ => by
      have h_x := size_dshift x
      have h_y := size_dshift y
      simp only [ETm.dshift, ETm.size, h_x, h_y]
  | .pi _ _ A B, _, _ => by
      have h_A := size_dshift A
      have h_B := size_dshift B
      simp only [ETm.dshift, ETm.size, h_A, h_B]
  | .sigma _ A B, _, _ => by
      have h_A := size_dshift A
      have h_B := size_dshift B
      simp only [ETm.dshift, ETm.size, h_A, h_B]
  | .pathP _ A a0 a1, _, _ => by
      have h_A := size_dshift A
      have h_a0 := size_dshift a0
      have h_a1 := size_dshift a1
      simp only [ETm.dshift, ETm.size, h_A, h_a0, h_a1]
  | .cPi _ a b, _, _ => by
      have h_a := size_dshift a
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_a, h_b]
  | .cSigma _ a b, _, _ => by
      have h_a := size_dshift a
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_a, h_b]
  | .cPathP _ a a0 a1, _, _ => by
      have h_a := size_dshift a
      have h_a0 := size_dshift a0
      have h_a1 := size_dshift a1
      simp only [ETm.dshift, ETm.size, h_a, h_a0, h_a1]
  | .id A a0 a1, _, _ => by
      have h_A := size_dshift A
      have h_a0 := size_dshift a0
      have h_a1 := size_dshift a1
      simp only [ETm.dshift, ETm.size, h_A, h_a0, h_a1]
  | .cId a a0 a1, _, _ => by
      have h_a := size_dshift a
      have h_a0 := size_dshift a0
      have h_a1 := size_dshift a1
      simp only [ETm.dshift, ETm.size, h_a, h_a0, h_a1]
  | .idIn _ p, _, _ => by
      have h_p := size_dshift p
      simp only [ETm.dshift, ETm.size, h_p]
  | .quot A _ _ R, _, _ => by
      have h_A := size_dshift A
      have h_R := size_dshift R
      simp only [ETm.dshift, ETm.size, h_A, h_R]
  | .cQuot a _ _ r, _, _ => by
      have h_a := size_dshift a
      have h_r := size_dshift r
      simp only [ETm.dshift, ETm.size, h_a, h_r]
  | .quotEq a0 a1 rel _, _, _ => by
      have h_a0 := size_dshift a0
      have h_a1 := size_dshift a1
      have h_rel := size_dshift rel
      simp only [ETm.dshift, ETm.size, h_a0, h_a1, h_rel]
  | .quotTrunc x y p q _ _, _, _ => by
      have h_x := size_dshift x
      have h_y := size_dshift y
      have h_p := size_dshift p
      have h_q := size_dshift q
      simp only [ETm.dshift, ETm.size, h_x, h_y, h_p, h_q]
  | .pushout A B C f g, _, _ => by
      have h_A := size_dshift A
      have h_B := size_dshift B
      have h_C := size_dshift C
      have h_f := size_dshift f
      have h_g := size_dshift g
      simp only [ETm.dshift, ETm.size, h_A, h_B, h_C, h_f, h_g]
  | .cPushout a b cp f g, _, _ => by
      have h_a := size_dshift a
      have h_b := size_dshift b
      have h_cp := size_dshift cp
      have h_f := size_dshift f
      have h_g := size_dshift g
      simp only [ETm.dshift, ETm.size, h_a, h_b, h_cp, h_f, h_g]
  | .glueP f g cp _, _, _ => by
      have h_f := size_dshift f
      have h_g := size_dshift g
      have h_cp := size_dshift cp
      simp only [ETm.dshift, ETm.size, h_f, h_g, h_cp]
  | .lam _ A b, _, _ => by
      have h_A := size_dshift A
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_b]
  | .plam _ b, _, _ => by
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_b]
  | .papp p _, _, _ => by
      have h_p := size_dshift p
      simp only [ETm.dshift, ETm.size, h_p]
  | .split _ a _ b, _, _ => by
      have h_a := size_dshift a
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_a, h_b]
  | .glue _ T e B, _, _ => by
      have h_T := size_dshift T
      have h_e := size_dshift e
      have h_B := size_dshift B
      simp only [ETm.dshift, ETm.size, h_T, h_e, h_B]
  | .cGlue _ a e b, _, _ => by
      have h_a := size_dshift a
      have h_e := size_dshift e
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_a, h_e, h_b]
  | .glueTm _ T e u B a, _, _ => by
      have h_T := size_dshift T
      have h_e := size_dshift e
      have h_u := size_dshift u
      have h_B := size_dshift B
      have h_a := size_dshift a
      simp only [ETm.dshift, ETm.size, h_T, h_e, h_u, h_B, h_a]
  | .unglue _ e B g, _, _ => by
      have h_e := size_dshift e
      have h_B := size_dshift B
      have h_g := size_dshift g
      simp only [ETm.dshift, ETm.size, h_e, h_B, h_g]
  | .com _ A _ _ _ _ u b, _, _ => by
      have h_A := size_dshift A
      have h_u := size_dshift u
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_u, h_b]
  | .fhcom A _ _ _ _ u b, _, _ => by
      have h_A := size_dshift A
      have h_u := size_dshift u
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_u, h_b]
  | .coe _ A _ _ b, _, _ => by
      have h_A := size_dshift A
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_b]
  | .coeSusp _ A _ _ b, _, _ => by
      have h_A := size_dshift A
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_b]
  | .coeTrunc _ A _ _ b, _, _ => by
      have h_A := size_dshift A
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_b]
  | .coeId _ A a0 a1 _ _ b, _, _ => by
      have h_A := size_dshift A
      have h_a0 := size_dshift a0
      have h_a1 := size_dshift a1
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_a0, h_a1, h_b]
  | .coeQuot _ A _ _ R _ _ b, _, _ => by
      have h_A := size_dshift A
      have h_R := size_dshift R
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_R, h_b]
  | .coePushout _ A B C f g _ _ b, _, _ => by
      have h_A := size_dshift A
      have h_B := size_dshift B
      have h_C := size_dshift C
      have h_f := size_dshift f
      have h_g := size_dshift g
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_B, h_C, h_f, h_g, h_b]
  | .hcom A _ _ _ _ u b, _, _ => by
      have h_A := size_dshift A
      have h_u := size_dshift u
      have h_b := size_dshift b
      simp only [ETm.dshift, ETm.size, h_A, h_u, h_b]
  | .emptyRec _ C u, _, _ => by
      have h_C := size_dshift C
      have h_u := size_dshift u
      simp only [ETm.dshift, ETm.size, h_C, h_u]
  | .boolRec _ C u u0 u1, _, _ => by
      have h_C := size_dshift C
      have h_u := size_dshift u
      have h_u0 := size_dshift u0
      have h_u1 := size_dshift u1
      simp only [ETm.dshift, ETm.size, h_C, h_u, h_u0, h_u1]
  | .natRec _ C z _ _ s u, _, _ => by
      have h_C := size_dshift C
      have h_z := size_dshift z
      have h_s := size_dshift s
      have h_u := size_dshift u
      simp only [ETm.dshift, ETm.size, h_C, h_z, h_s, h_u]
  | .sumRec _ C _ u0 _ v u, _, _ => by
      have h_C := size_dshift C
      have h_u0 := size_dshift u0
      have h_v := size_dshift v
      have h_u := size_dshift u
      simp only [ETm.dshift, ETm.size, h_C, h_u0, h_v, h_u]
  | .listRec _ C z _ _ _ col xs, _, _ => by
      have h_C := size_dshift C
      have h_z := size_dshift z
      have h_col := size_dshift col
      have h_xs := size_dshift xs
      simp only [ETm.dshift, ETm.size, h_C, h_z, h_col, h_xs]
  | .s1Rec _ C b _ l sc, _, _ => by
      have h_C := size_dshift C
      have h_b := size_dshift b
      have h_l := size_dshift l
      have h_sc := size_dshift sc
      simp only [ETm.dshift, ETm.size, h_C, h_b, h_l, h_sc]
  | .suspRec _ C nT sT _ _ m sc, _, _ => by
      have h_C := size_dshift C
      have h_nT := size_dshift nT
      have h_sT := size_dshift sT
      have h_m := size_dshift m
      have h_sc := size_dshift sc
      simp only [ETm.dshift, ETm.size, h_C, h_nT, h_sT, h_m, h_sc]
  | .truncRec _ C _ f sq sc, _, _ => by
      have h_C := size_dshift C
      have h_f := size_dshift f
      have h_sq := size_dshift sq
      have h_sc := size_dshift sc
      simp only [ETm.dshift, ETm.size, h_C, h_f, h_sq, h_sc]
  | .idRec _ _ C A a0 d e, _, _ => by
      have h_C := size_dshift C
      have h_A := size_dshift A
      have h_a0 := size_dshift a0
      have h_d := size_dshift d
      have h_e := size_dshift e
      simp only [ETm.dshift, ETm.size, h_C, h_A, h_a0, h_d, h_e]
  | .quotRec _ C _ f eq tr sc, _, _ => by
      have h_C := size_dshift C
      have h_f := size_dshift f
      have h_eq := size_dshift eq
      have h_tr := size_dshift tr
      have h_sc := size_dshift sc
      simp only [ETm.dshift, ETm.size, h_C, h_f, h_eq, h_tr, h_sc]
  | .pushoutRec _ M _ fl _ fr _ _ fg sc, _, _ => by
      have h_M := size_dshift M
      have h_fl := size_dshift fl
      have h_fr := size_dshift fr
      have h_fg := size_dshift fg
      have h_sc := size_dshift sc
      simp only [ETm.dshift, ETm.size, h_M, h_fl, h_fr, h_fg, h_sc]
  | .emeta _ _ ts, c, k => by simp only [ETm.dshift, ETm.size, sizeList_dshift ts c k]

private theorem sizeList_dshift : ∀ (ts : List ETm) (c k : Nat),
    ETm.sizeList (ts.map (·.dshift c k)) = ETm.sizeList ts
  | [], _, _ => rfl
  | t :: ts, c, k => by simp only [List.map, ETm.sizeList, size_dshift t c k, sizeList_dshift ts c k]
end

private theorem foldl_countVar : ∀ (ts : List ETm) (c a : Nat),
    ts.foldl (fun acc x => acc + x.countVar c) a = a + ts.foldl (fun acc x => acc + x.countVar c) 0
  | [], _, _ => by simp only [List.foldl, Nat.add_zero]
  | t :: ts, c, a => by
      simp only [List.foldl]
      rw [foldl_countVar ts c (a + t.countVar c), foldl_countVar ts c (0 + t.countVar c)]
      omega

mutual
private theorem size_tsubst1_le : ∀ (t : ETm) (c : Nat) (val : ETm),
    (t.tsubst1 c val).size ≤ t.size + t.countVar c * val.size
  | .leaf _, _, _ => by simp only [ETm.tsubst1, ETm.size, ETm.countVar]; omega
  | .unOp _ a, c, val => by
      have h_a := size_tsubst1_le a c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar]
      omega
  | .binOp _ a b, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .lvar idx, c, _ => by
      simp only [ETm.tsubst1, ETm.countVar]
      cases (idx == c) with
      | true => simp only [↓reduceIte, ETm.size, Nat.one_mul]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
          split <;> simp only [ETm.size, Nat.le_refl]
  | .loop _, _, _ => by simp only [ETm.tsubst1, ETm.size, ETm.countVar]; omega
  | .merid a _, c, val => by
      have h_a := size_tsubst1_le a c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar]
      omega
  | .squash x y _, c, val => by
      have h_x := size_tsubst1_le x c val
      have h_y := size_tsubst1_le y c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .pi _ _ A B, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_B := size_tsubst1_le B (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_B
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .sigma _ A B, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_B := size_tsubst1_le B (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_B
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .pathP _ A a0 a1, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_a0 := size_tsubst1_le a0 c val
      have h_a1 := size_tsubst1_le a1 c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .cPi _ a b, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_b := size_tsubst1_le b (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_b
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .cSigma _ a b, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_b := size_tsubst1_le b (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_b
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .cPathP _ a a0 a1, c, val => by
      have h_a := size_tsubst1_le a c (val.dshift 0 1)
      simp only [size_dshift] at h_a
      have h_a0 := size_tsubst1_le a0 c val
      have h_a1 := size_tsubst1_le a1 c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .id A a0 a1, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_a0 := size_tsubst1_le a0 c val
      have h_a1 := size_tsubst1_le a1 c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .cId a a0 a1, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_a0 := size_tsubst1_le a0 c val
      have h_a1 := size_tsubst1_le a1 c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .idIn _ p, c, val => by
      have h_p := size_tsubst1_le p c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar]
      omega
  | .quot A _ _ R, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_R := size_tsubst1_le R (c + 2) (val.tshift 0 2)
      simp only [size_tshift] at h_R
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .cQuot a _ _ r, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_r := size_tsubst1_le r (c + 2) (val.tshift 0 2)
      simp only [size_tshift] at h_r
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .quotEq a0 a1 rel _, c, val => by
      have h_a0 := size_tsubst1_le a0 c val
      have h_a1 := size_tsubst1_le a1 c val
      have h_rel := size_tsubst1_le rel c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .quotTrunc x y p q _ _, c, val => by
      have h_x := size_tsubst1_le x c val
      have h_y := size_tsubst1_le y c val
      have h_p := size_tsubst1_le p c val
      have h_q := size_tsubst1_le q c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .pushout A B C f g, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_B := size_tsubst1_le B c val
      have h_C := size_tsubst1_le C c val
      have h_f := size_tsubst1_le f c val
      have h_g := size_tsubst1_le g c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .cPushout a b cp f g, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_b := size_tsubst1_le b c val
      have h_cp := size_tsubst1_le cp c val
      have h_f := size_tsubst1_le f c val
      have h_g := size_tsubst1_le g c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .glueP f g cp _, c, val => by
      have h_f := size_tsubst1_le f c val
      have h_g := size_tsubst1_le g c val
      have h_cp := size_tsubst1_le cp c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .lam _ A b, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_b := size_tsubst1_le b (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_b
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .plam _ b, c, val => by
      have h_b := size_tsubst1_le b c (val.dshift 0 1)
      simp only [size_dshift] at h_b
      simp only [ETm.tsubst1, ETm.size, ETm.countVar]
      omega
  | .papp p _, c, val => by
      have h_p := size_tsubst1_le p c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar]
      omega
  | .split _ a _ b, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .glue _ T e B, c, val => by
      have h_T := size_tsubst1_le T c val
      have h_e := size_tsubst1_le e c val
      have h_B := size_tsubst1_le B c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .cGlue _ a e b, c, val => by
      have h_a := size_tsubst1_le a c val
      have h_e := size_tsubst1_le e c val
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .glueTm _ T e u B a, c, val => by
      have h_T := size_tsubst1_le T c val
      have h_e := size_tsubst1_le e c val
      have h_u := size_tsubst1_le u c val
      have h_B := size_tsubst1_le B c val
      have h_a := size_tsubst1_le a c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .unglue _ e B g, c, val => by
      have h_e := size_tsubst1_le e c val
      have h_B := size_tsubst1_le B c val
      have h_g := size_tsubst1_le g c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .com _ A _ _ _ _ u b, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_u := size_tsubst1_le u c (val.dshift 0 1)
      simp only [size_dshift] at h_u
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .fhcom A _ _ _ _ u b, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_u := size_tsubst1_le u c (val.dshift 0 1)
      simp only [size_dshift] at h_u
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .coe _ A _ _ b, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .coeSusp _ A _ _ b, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .coeTrunc _ A _ _ b, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .coeId _ A a0 a1 _ _ b, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_a0 := size_tsubst1_le a0 c (val.dshift 0 1)
      simp only [size_dshift] at h_a0
      have h_a1 := size_tsubst1_le a1 c (val.dshift 0 1)
      simp only [size_dshift] at h_a1
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .coeQuot _ A _ _ R _ _ b, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_R := size_tsubst1_le R (c + 2) ((val.dshift 0 1).tshift 0 2)
      simp only [size_tshift, size_dshift] at h_R
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .coePushout _ A B C f g _ _ b, c, val => by
      have h_A := size_tsubst1_le A c (val.dshift 0 1)
      simp only [size_dshift] at h_A
      have h_B := size_tsubst1_le B c (val.dshift 0 1)
      simp only [size_dshift] at h_B
      have h_C := size_tsubst1_le C c (val.dshift 0 1)
      simp only [size_dshift] at h_C
      have h_f := size_tsubst1_le f c (val.dshift 0 1)
      simp only [size_dshift] at h_f
      have h_g := size_tsubst1_le g c (val.dshift 0 1)
      simp only [size_dshift] at h_g
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .hcom A _ _ _ _ u b, c, val => by
      have h_A := size_tsubst1_le A c val
      have h_u := size_tsubst1_le u c (val.dshift 0 1)
      simp only [size_dshift] at h_u
      have h_b := size_tsubst1_le b c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .emptyRec _ C u, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_u := size_tsubst1_le u c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .boolRec _ C u u0 u1, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_u := size_tsubst1_le u c val
      have h_u0 := size_tsubst1_le u0 c val
      have h_u1 := size_tsubst1_le u1 c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .natRec _ C z _ _ s u, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_z := size_tsubst1_le z c val
      have h_s := size_tsubst1_le s (c + 2) (val.tshift 0 2)
      simp only [size_tshift] at h_s
      have h_u := size_tsubst1_le u c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .sumRec _ C _ u0 _ v u, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_u0 := size_tsubst1_le u0 (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_u0
      have h_v := size_tsubst1_le v (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_v
      have h_u := size_tsubst1_le u c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .listRec _ C z _ _ _ col xs, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_z := size_tsubst1_le z c val
      have h_col := size_tsubst1_le col (c + 3) (val.tshift 0 3)
      simp only [size_tshift] at h_col
      have h_xs := size_tsubst1_le xs c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .s1Rec _ C b _ l sc, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_b := size_tsubst1_le b c val
      have h_l := size_tsubst1_le l c (val.dshift 0 1)
      simp only [size_dshift] at h_l
      have h_sc := size_tsubst1_le sc c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .suspRec _ C nT sT _ _ m sc, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_nT := size_tsubst1_le nT c val
      have h_sT := size_tsubst1_le sT c val
      have h_m := size_tsubst1_le m (c + 1) ((val.dshift 0 1).tshift 0 1)
      simp only [size_tshift, size_dshift] at h_m
      have h_sc := size_tsubst1_le sc c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .truncRec _ C _ f sq sc, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_f := size_tsubst1_le f (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_f
      have h_sq := size_tsubst1_le sq c val
      have h_sc := size_tsubst1_le sc c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .idRec _ _ C A a0 d e, c, val => by
      have h_C := size_tsubst1_le C (c + 2) (val.tshift 0 2)
      simp only [size_tshift] at h_C
      have h_A := size_tsubst1_le A c val
      have h_a0 := size_tsubst1_le a0 c val
      have h_d := size_tsubst1_le d c val
      have h_e := size_tsubst1_le e c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .quotRec _ C _ f eq tr sc, c, val => by
      have h_C := size_tsubst1_le C (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_C
      have h_f := size_tsubst1_le f (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_f
      have h_eq := size_tsubst1_le eq c val
      have h_tr := size_tsubst1_le tr c val
      have h_sc := size_tsubst1_le sc c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .pushoutRec _ M _ fl _ fr _ _ fg sc, c, val => by
      have h_M := size_tsubst1_le M (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_M
      have h_fl := size_tsubst1_le fl (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_fl
      have h_fr := size_tsubst1_le fr (c + 1) (val.tshift 0 1)
      simp only [size_tshift] at h_fr
      have h_fg := size_tsubst1_le fg (c + 1) ((val.dshift 0 1).tshift 0 1)
      simp only [size_tshift, size_dshift] at h_fg
      have h_sc := size_tsubst1_le sc c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar, Nat.add_mul]
      omega
  | .emeta _ _ ts, c, val => by
      have h := sizeList_tsubst1_le ts c val
      simp only [ETm.tsubst1, ETm.size, ETm.countVar]
      omega

private theorem sizeList_tsubst1_le : ∀ (ts : List ETm) (c : Nat) (val : ETm),
    ETm.sizeList (ts.map (·.tsubst1 c val)) ≤
      ETm.sizeList ts + ts.foldl (fun acc x => acc + x.countVar c) 0 * val.size
  | [], _, _ => by simp only [List.map, ETm.sizeList, List.foldl, Nat.zero_mul, Nat.le_refl]
  | t :: ts, c, val => by
      have h1 := size_tsubst1_le t c val
      have h2 := sizeList_tsubst1_le ts c val
      have h3 := foldl_countVar ts c (0 + t.countVar c)
      simp only [List.map, ETm.sizeList, List.foldl]
      rw [h3]
      simp only [Nat.add_mul, Nat.zero_add]
      omega
end

/-- `.letIn`'s tail either keeps the binding as a β-redex over its unzonked inputs, or returns a
    term with at most the zonked body's node count plus one copy of the substituted value for each
    occurrence of the bound variable in the zonked body. So when the zonked body uses the variable
    at most once, the result is no larger than the zonked body and the substituted value together
    (the value, or `(value : type)` for an annotated `let`). The count is taken on the
    zonked body: zonking can raise it above `.letIn`'s own `uses`, which counts the unzonked body.
    It needs `zonk` to succeed on the body, the value and, for an annotated `let`, its type. -/
theorem finishLetIn_size_le (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) (bZ vZ AZ : ETm)
    (hb : zonk fuel st2 body' = .ok bZ) (hv : zonk fuel st2 eVal' = .ok vZ)
    (hA : annotated = true → zonk fuel st2 A' = .ok AZ) :
    (∃ nm, (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body' bodyTy
        expected?).1 = .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
    (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated A' eVal' body' bodyTy
        expected?).1.size ≤
      bZ.size + bZ.countVar 0 * (if annotated then vZ.size + AZ.size + 1 else vZ.size) := by
  unfold finishLetIn
  refine ite_fst_elim (P := fun (t : ETm) => (∃ nm, t = .binOp .app (.binOp .ann (.lam x A' body')
      (.pi .explicit nm A' bodyTy)) eVal') ∨
      t.size ≤ bZ.size + bZ.countVar 0 * (if annotated then vZ.size + AZ.size + 1 else vZ.size))
    (fun _ => .inl ⟨_, rfl⟩) (fun _ => .inr ?_)
  cases annotated with
  | false =>
      simp only [hb, hv, Bool.false_eq_true, ↓reduceIte]
      exact size_tsubst1_le bZ 0 vZ
  | true =>
      simp only [hb, hv, hA rfl, ↓reduceIte]
      have h := size_tsubst1_le bZ 0 (.binOp .ann vZ AZ)
      simp only [ETm.size] at h
      exact h

end Feijoa.Frontend.V2
