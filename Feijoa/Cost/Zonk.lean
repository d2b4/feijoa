import Feijoa.Frontend.Surface.ElabIR.Zonk
import Feijoa.Cost.ETmMeasure

/-!
# Post-Zonk Solved-Metavariable Absence (`Feijoa.Cost.Zonk`)

Proves `zonk_ok_zonked` (issues #100, #141): when `zonk fuel st t` returns `.ok z`, no term
metavariable that `st` has solved occurs in `z`. Uses `@ETm.rec` with `zonkMap_ok` and `zonkBind_ok`
to discharge all 52 constructors without per-constructor boilerplate.
-/

namespace Feijoa.Frontend.Surface

/-- No metavariable that `st` has solved occurs in `t`. Only term metavariables are tracked:
    `zonk` also expands solved level metavariables, which this predicate does not inspect. -/
def ETm.NoSolvedMeta (st : ElabState) (t : ETm) : Prop :=
  ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
    lookupMeta st id = some m → m.sol = some sol → t.occursMeta id = false

private def ETm.NoSolvedMetaList (st : ElabState) (ts : List ETm) : Prop :=
  ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
    lookupMeta st id = some m → m.sol = some sol → ETm.occursMetaList ts id = false

private def ZonkStepOk (e : ETm → BudgetRes ETm) (lf : Nat) (st : ElabState) (t : ETm) : Prop :=
  ∀ (v : ETm), zonkStep e lf st t = .ok v → ETm.NoSolvedMeta st v

private def ZonkStepListOk (e : ETm → BudgetRes ETm) (lf : Nat) (st : ElabState) (ts : List ETm) : Prop :=
  ∀ (vs : List ETm), zonkStepList e lf st ts = .ok vs → ETm.NoSolvedMetaList st vs

private theorem zonkMap_ok {e : ETm → BudgetRes ETm} {lf : Nat} {st : ElabState}
    {u : ETm} {f : ETm → ETm} (hu : ZonkStepOk e lf st u)
    (hf : ∀ x, ETm.NoSolvedMeta st x → ETm.NoSolvedMeta st (f x)) :
    ∀ v, (zonkStep e lf st u).map f = .ok v → ETm.NoSolvedMeta st v := by
  intro v h
  obtain ⟨x, hx, rfl⟩ := BudgetRes.map_ok h
  exact hf x (hu x hx)

private theorem zonkBind_ok {e : ETm → BudgetRes ETm} {lf : Nat} {st : ElabState}
    {u : ETm} {g : ETm → BudgetRes ETm} (hu : ZonkStepOk e lf st u)
    (hg : ∀ x, ETm.NoSolvedMeta st x → ∀ v, g x = .ok v → ETm.NoSolvedMeta st v) :
    ∀ v, Bind.bind (zonkStep e lf st u) g = .ok v → ETm.NoSolvedMeta st v := by
  intro v h
  obtain ⟨x, hx, hgx⟩ := BudgetRes.bind_ok h
  exact hg x (hu x hx) v hgx

private theorem noSolved_step {st : ElabState} {x : ETm} {id : Nat} {m : MetaEntry} {sol : ETm}
    (hx : ETm.NoSolvedMeta st x) (hl : lookupMeta st id = some m) (hs : m.sol = some sol) :
    x.occursMeta id = false :=
  hx id m sol hl hs

private theorem zonkStep_noSolved {e : ETm → BudgetRes ETm} {lf : Nat} {st : ElabState}
    (he : ∀ x v, e x = .ok v → ETm.NoSolvedMeta st v) (t : ETm) :
    ZonkStepOk e lf st t := by
  apply @ETm.rec (motive_1 := ZonkStepOk e lf st) (motive_2 := ZonkStepListOk e lf st)
  case leaf =>
    intro l v h; dsimp only [zonkStep] at h; obtain ⟨_, _, rfl⟩ := BudgetRes.map_ok h
    intro _ _ _ _ _; rfl
  case lvar =>
    intro _ v h; dsimp only [zonkStep] at h; cases h; intro _ _ _ _ _; rfl
  case loop =>
    intro _ v h; dsimp only [zonkStep] at h; cases h; intro _ _ _ _ _; rfl
  case nil =>
    intro vs h; dsimp only [zonkStepList] at h; cases h; intro _ _ _ _ _; rfl
  case cons =>
    intro u us ihu ihus vs h
    dsimp only [zonkStepList] at h
    obtain ⟨y, hy, htail⟩ := BudgetRes.bind_ok h
    obtain ⟨ys, hys, rfl⟩ := BudgetRes.map_ok htail
    intro id m sol hl hs
    dsimp only [ETm.occursMetaList]
    rw [ihu y hy id m sol hl hs, ihus ys hys id m sol hl hs]
    rfl
  case emeta =>
    intro mid ds ts ihts v h
    dsimp only [zonkStep] at h
    obtain ⟨ts', hts, hrest⟩ := BudgetRes.bind_ok h
    have hlist := ihts ts' hts
    cases hlook : lookupMeta st mid with
    | none =>
        rw [hlook] at hrest; cases hrest
        intro id m sol hl hs
        have hne : (mid == id) = false := by
          cases hb : (mid == id) with
          | false => rfl
          | true => rw [Nat.eq_of_beq_eq_true hb] at hlook; rw [hlook] at hl; cases hl
        dsimp only [ETm.occursMeta]
        rw [hne, hlist id m sol hl hs]; rfl
    | some entry =>
        rw [hlook] at hrest; dsimp only at hrest
        cases hsol : entry.sol with
        | some _ =>
            rw [hsol] at hrest
            exact he _ v hrest
        | none =>
            rw [hsol] at hrest; cases hrest
            intro id m sol hl hs
            have hne : (mid == id) = false := by
              cases hb : (mid == id) with
              | false => rfl
              | true =>
                  rw [Nat.eq_of_beq_eq_true hb] at hlook
                  rw [hlook] at hl; injection hl with hm
                  rw [← hm, hsol] at hs; cases hs
            dsimp only [ETm.occursMeta]
            rw [hne, hlist id m sol hl hs]; rfl
  all_goals
    intros
    unfold ZonkStepOk
    dsimp only [zonkStep]
    first
    | (apply zonkMap_ok (by assumption);
       intro _ hx id m sol hl hs;
       dsimp only [ETm.occursMeta];
       exact hx id m sol hl hs)
    | (repeat (apply zonkBind_ok (by assumption); intro _ _);
       intro v h; cases h;
       intro id m sol hl hs;
       dsimp only [ETm.occursMeta];
       repeat (rw [noSolved_step (by assumption) hl hs]);
       rfl)

/-- After a successful `zonk`, no metavariable that `st` has solved occurs in the result: zonking
    expands every solved term metavariable it reaches, so only unsolved ones remain. -/
theorem zonk_ok_zonked :
    ∀ (fuel : Nat) (st : ElabState) (t z : ETm), zonk fuel st t = .ok z →
      ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
        lookupMeta st id = some m → m.sol = some sol → z.occursMeta id = false
  | 0, st, t, z, h => by
      dsimp only [zonk] at h
      exact zonkStep_noSolved (fun _ _ hc => by cases hc) t z h
  | fuel + 1, st, t, z, h => by
      dsimp only [zonk] at h
      exact zonkStep_noSolved (fun x v hx => zonk_ok_zonked fuel st x v hx) t z h

end Feijoa.Frontend.Surface
