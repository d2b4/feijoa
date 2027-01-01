import Feijoa.Frontend.Surface.Elab
import Feijoa.Cost.Zonk

/-!
# The Tail of `.letIn` (`Feijoa.Cost.ElabLet`, issues #98, #100, #141)

Proved about the production `scanVarUsage` and `finishLetIn` of `Feijoa.Frontend.Surface`
(re-exporting `zonk_ok_zonked` and `ETm.size` from `Feijoa.Cost.{ETmMeasure,Zonk}`):
- `finishLetIn_body_zonked`: `.letIn`'s tail either keeps the binding as a β-redex over its
  unzonked inputs, or returns a term with no solved term metavariable, when `zonk` succeeds on the
  body, the value and, for an annotated `let`, its type.
- `finishLetIn_retTy_zonked`: with no expected type, the returned type has no solved term
  metavariable, when `zonk` succeeds on the body's type and the value.
- `finishLetIn_size_le`: `.letIn`'s tail either keeps the β-redex, or returns at most the zonked
  body's node count plus one copy of the substituted value (`(v : A)` for an annotated `let`) per
  occurrence of the bound variable in the zonked body, through `size_tsubst1_le`.
- `finishLetIn_open_size_eq` (#721): while the body has a metavariable, the term has the size of the parts of
  the `let`, its type once more, and four nodes.
- `scanVarUsage_count_eq_countVar` (#98): the single-pass `scanVarUsage` variable-usage summary
  counts `.lvar target` identically to `ETm.countVar`.
- `scanVarUsage_var_ty_zonked` (#711): the type that the scan reads for a variable has no solved
  term metavariable, when `zonk` succeeds on it.
- `finishLetIn_zonked_all` (#98): when `finishLetIn` receives `zonk`-produced `(A', eVal', body',
  bodyTy)` (as guaranteed by `elabSurfaceTerm`'s `.letIn` case), its returned term contains no solved
  term metavariable of `st2` on **both** the β-sharing branch and the zeta-expansion branch.
- `finishLetIn_shares_closed` (#721): a `let` is shared only if it would be with the kept `let`s of its body
  replaced.
- `finishLetIn_shares_size_eq` (#98): whenever the zonked body uses `.lvar 0` at least twice in
  non-dependent positions (`depUse = false`, clean return/synthesized type, meta-free domain and
  return type) once its kept `let`s are replaced, and no metavariable made in the body is open,
  `finishLetIn` takes the β-sharing branch and emits a term of strictly linear size `body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4`
  (representing `eVal'` once).

This module belongs to the `FeijoaCost` library. Only `Feijoa/Audit.lean` imports it, so it never
reaches `Feijoa` or the `feijoa` binary.
-/

namespace Feijoa.Frontend.Surface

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
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool) (size : Nat)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) (bZ vZ : ETm)
    (hb : zonk fuel st2 body' = .ok bZ) (hv : zonk fuel st2 eVal' = .ok vZ)
    (hA : annotated = true → ∃ AZ, zonk fuel st2 A' = .ok AZ) :
    (∃ nm, (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
        expected?).1 = .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
    ∀ (id : Nat) (m : MetaEntry) (sol : ETm), lookupMeta st2 id = some m → m.sol = some sol →
      (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
        expected?).1.occursMeta id = false := by
  unfold finishLetIn
  refine ite_fst_elim (P := fun (t : ETm) => (∃ nm, t = .binOp .app (.binOp .ann (.lam x A' body')
      (.pi .explicit nm A' bodyTy)) eVal') ∨ ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
      lookupMeta st2 id = some m → m.sol = some sol → t.occursMeta id = false)
    (fun _ => .inl ⟨_, rfl⟩) (fun _ => ite_fst_elim (P := fun (t : ETm) => (∃ nm, t = .binOp .app (.binOp .ann (.lam x A' body')
        (.pi .explicit nm A' bodyTy)) eVal') ∨ ∀ (id : Nat) (m : MetaEntry) (sol : ETm),
        lookupMeta st2 id = some m → m.sol = some sol → t.occursMeta id = false)
      (fun _ => .inl ⟨_, rfl⟩) (fun _ => .inr ?_))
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
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool) (size : Nat)
    (A' eVal' body' bodyTy : ETm) (tZ vZ : ETm)
    (hT : zonk fuel st2 bodyTy = .ok tZ) (hv : zonk fuel st2 eVal' = .ok vZ) :
    ∀ (id : Nat) (m : MetaEntry) (sol : ETm), lookupMeta st2 id = some m → m.sol = some sol →
      (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
        none).2.occursMeta id = false := by
  intro id m sol hl hs
  have htz := zonk_ok_zonked fuel st2 bodyTy tZ hT id m sol hl hs
  have hvz := zonk_ok_zonked fuel st2 eVal' vZ hv id m sol hl hs
  unfold finishLetIn
  refine ite_snd_elim (P := fun (t : ETm) => t.occursMeta id = false) (fun _ => ?_)
    (fun _ => ite_snd_elim (P := fun (t : ETm) => t.occursMeta id = false) (fun _ => ?_) (fun _ => ?_)) <;>
    (simp only [Option.getD, hT, hv]; exact occursMeta_tsubst1 id tZ 0 vZ htz hvz)

/-- `.letIn`'s tail either keeps the binding as a β-redex over its unzonked inputs, or returns a
    term with at most the zonked body's node count plus one copy of the substituted value for each
    occurrence of the bound variable in the zonked body. So when the zonked body uses the variable
    at most once, the result is no larger than the zonked body and the substituted value together
    (the value, or `(value : type)` for an annotated `let`). The count is taken on the
    zonked body: zonking can raise it above `.letIn`'s own `uses`, which counts the unzonked body.
    It needs `zonk` to succeed on the body, the value and, for an annotated `let`, its type. -/
theorem finishLetIn_size_le (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool) (size : Nat)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) (bZ vZ AZ : ETm)
    (hb : zonk fuel st2 body' = .ok bZ) (hv : zonk fuel st2 eVal' = .ok vZ)
    (hA : annotated = true → zonk fuel st2 A' = .ok AZ) :
    (∃ nm, (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
        expected?).1 = .binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal') ∨
    (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
        expected?).1.size ≤
      bZ.size + bZ.countVar 0 * (if annotated then vZ.size + AZ.size + 1 else vZ.size) := by
  unfold finishLetIn
  refine ite_fst_elim (P := fun (t : ETm) => (∃ nm, t = .binOp .app (.binOp .ann (.lam x A' body')
      (.pi .explicit nm A' bodyTy)) eVal') ∨
      t.size ≤ bZ.size + bZ.countVar 0 * (if annotated then vZ.size + AZ.size + 1 else vZ.size))
    (fun _ => .inl ⟨_, rfl⟩) (fun _ => ite_fst_elim (P := fun (t : ETm) => (∃ nm, t = .binOp .app (.binOp .ann (.lam x A' body')
        (.pi .explicit nm A' bodyTy)) eVal') ∨
        t.size ≤ bZ.size + bZ.countVar 0 * (if annotated then vZ.size + AZ.size + 1 else vZ.size))
      (fun _ => .inl ⟨_, rfl⟩) (fun _ => .inr ?_))
  cases annotated with
  | false =>
      simp only [hb, hv, Bool.false_eq_true, ↓reduceIte]
      exact size_tsubst1_le bZ 0 vZ
  | true =>
      simp only [hb, hv, hA rfl, ↓reduceIte]
      have h := size_tsubst1_le bZ 0 (.binOp .ann vZ AZ)
      dsimp only [ETm.size] at h
      exact h

theorem occursMeta_of_hasAnyMeta {t : ETm} (h : t.hasAnyMeta = false) (id : Nat) : t.occursMeta id = false := by
  revert h
  apply @ETm.rec (motive_1 := fun t => t.hasAnyMeta = false → t.occursMeta id = false) (motive_2 := fun _ => True)
  all_goals first | exact trivial | (intros; trivial) | skip
  all_goals
    intros
    simp_all [ETm.hasAnyMeta, ETm.occursMeta]

/-- If `zonk` ends within its fuel on the type of a variable, the scan reads that type without the metavariables that are
    solved by now. A solved metavariable there made the scan take arguments of a function for dependent uses (#711). -/
theorem scanVarUsage_var_ty_zonked (fuel : Nat) (globals : List GlobalInfo) (st : ElabState)
    (lctx : List LocalEntry) (target i : Nat) (exp? : Thunk (Option ETm)) (A : ETm)
    (hz : ∀ e, lctx[i]? = some e → ∃ Z, zonk fuel st e.ty = .ok Z)
    (hA : (scanVarUsage fuel globals st lctx target (.lvar i) exp?).ty? = some A) :
    ∀ (id : Nat) (m : MetaEntry) (sol : ETm), lookupMeta st id = some m → m.sol = some sol →
      A.occursMeta id = false := by
  intro id m sol hl hs
  dsimp only [scanVarUsage] at hA
  cases he : lctx[i]? with
  | none => rw [he] at hA; cases hA
  | some e =>
      rw [he] at hA
      cases hA
      rw [occursMeta_tshift]
      obtain ⟨Z, hZ⟩ := hz e he
      split
      · rw [hZ]; exact zonk_ok_zonked fuel st e.ty Z hZ id m sol hl hs
      · next h => exact occursMeta_of_hasAnyMeta (Bool.eq_false_iff.mpr h) id

/-- Single-pass `scanVarUsage` counts occurrences of `.lvar target` identically to `ETm.countVar`
    across all 52 `ETm` constructors (issue #98). -/
theorem scanVarUsage_count_eq_countVar (whnfFuel : Nat) (globals : List GlobalInfo)
    (st : ElabState) (lctx : List LocalEntry) (target : Nat) (t : ETm) (exp? : Thunk (Option ETm)) :
    (scanVarUsage whnfFuel globals st lctx target t exp?).count = t.countVar target := by
  revert lctx target exp?
  apply @ETm.rec
    (motive_1 := fun t => ∀ (lctx : List LocalEntry) (target : Nat) (exp? : Thunk (Option ETm)),
      (scanVarUsage whnfFuel globals st lctx target t exp?).count = t.countVar target)
    (motive_2 := fun _ => True)
  case unOp =>
    intro op a iha lctx target exp?
    cases op <;> dsimp only [scanVarUsage, ETm.countVar] <;> try exact iha lctx target _
  case binOp =>
    intro op f u ihf ihu lctx target exp?
    cases op
    case sum | cSum => rfl
    case cons | pair => dsimp only [scanVarUsage, ETm.countVar]; rw [ihf lctx target, ihu lctx target]
    case app => dsimp only [scanVarUsage, ETm.countVar]; rw [ihf lctx target, ihu lctx target]
    case ann => dsimp only [scanVarUsage, ETm.countVar]; rw [ihf lctx target]
  all_goals
    intros
    try trivial
    try (dsimp only [scanVarUsage, ETm.countVar]; try simp only [*])

/-- A term without the variable has no dependent use of it. So an application whose argument does not
    use the variable needs no type of its head, which is why `scanVarUsage` does not compute one
    (issue #660). The proof names its simp lemmas, because some of the default ones about `Nat` use
    `Classical.choice`, which ADR-05 keeps out of the front end. -/
theorem scanVarUsage_depUse_eq_false (whnfFuel : Nat) (globals : List GlobalInfo)
    (st : ElabState) (lctx : List LocalEntry) (target : Nat) (t : ETm) (exp? : Thunk (Option ETm))
    (h : (scanVarUsage whnfFuel globals st lctx target t exp?).count = 0) :
    (scanVarUsage whnfFuel globals st lctx target t exp?).depUse = false := by
  revert lctx target exp?
  apply @ETm.rec
    (motive_1 := fun t => ∀ (lctx : List LocalEntry) (target : Nat) (exp? : Thunk (Option ETm)),
      (scanVarUsage whnfFuel globals st lctx target t exp?).count = 0 →
      (scanVarUsage whnfFuel globals st lctx target t exp?).depUse = false)
    (motive_2 := fun _ => True)
  case unOp =>
    intro op a iha lctx target exp? h
    cases op <;> dsimp only [scanVarUsage] at h ⊢ <;> first
      | exact iha _ _ _ h
      | simp only [h, Nat.lt_irrefl, gt_iff_lt, decide_false, Bool.false_and]
  case binOp =>
    intro op f u ihf ihu lctx target exp? h
    cases op <;> dsimp only [scanVarUsage] at h ⊢ <;>
      simp_all only [Nat.add_eq_zero_iff, Nat.lt_irrefl, gt_iff_lt, decide_false, Bool.false_and,
        Bool.or_self, ite_self]
  all_goals
    intros
    try trivial
    try
      dsimp only [scanVarUsage] at *
      simp_all only [Nat.add_eq_zero_iff, Nat.lt_irrefl, gt_iff_lt, decide_false, Bool.or_self,
        Bool.and_false]

private theorem zk_occursMeta_false {fuel : Nat} {st : ElabState} {t0 t : ETm}
    (ht : zonk fuel st t0 = .ok t) {id : Nat} {m : MetaEntry} {sol : ETm}
    (hl : lookupMeta st id = some m) (hs : m.sol = some sol) :
    (match zonk fuel st t with | .ok z => z | .outOfFuel => t).occursMeta id = false := by
  cases hz : zonk fuel st t with
  | ok z => exact zonk_ok_zonked fuel st t z hz id m sol hl hs
  | outOfFuel => exact zonk_ok_zonked fuel st t0 t ht id m sol hl hs

/-- When `finishLetIn` is called on `zonk`-produced `(A', eVal', body', bodyTy)` (as in
    `elabSurfaceTerm`'s `.letIn` arm), its returned term contains no solved term metavariable of `st2`
    on **both** the β-sharing branch and the zeta-expansion branch (issue #98). -/
theorem finishLetIn_zonked_all (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool) (size : Nat)
    (A0 v0 b0 t0 A' eVal' body' bodyTy : ETm) (expected? : Option ETm)
    (hA : zonk fuel st2 A0 = .ok A') (hv : zonk fuel st2 v0 = .ok eVal')
    (hb : zonk fuel st2 b0 = .ok body') (hT : zonk fuel st2 t0 = .ok bodyTy) :
    ∀ (id : Nat) (m : MetaEntry) (sol : ETm), lookupMeta st2 id = some m → m.sol = some sol →
      (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
        expected?).1.occursMeta id = false := by
  intro id m sol hl hs
  have hA0 := zonk_ok_zonked fuel st2 A0 A' hA id m sol hl hs
  have hv0 := zonk_ok_zonked fuel st2 v0 eVal' hv id m sol hl hs
  have hb0 := zonk_ok_zonked fuel st2 b0 body' hb id m sol hl hs
  have hT0 := zonk_ok_zonked fuel st2 t0 bodyTy hT id m sol hl hs
  have hAZ := zk_occursMeta_false hA hl hs
  have hvZ := zk_occursMeta_false hv hl hs
  have hbZ := zk_occursMeta_false hb hl hs
  unfold finishLetIn
  refine ite_fst_elim (P := fun (t : ETm) => t.occursMeta id = false) (fun _ => ?_)
    (fun _ => ite_fst_elim (P := fun (t : ETm) => t.occursMeta id = false) (fun _ => ?_) (fun _ => ?_))
  · dsimp only [ETm.occursMeta]
    simp only [hA0, hv0, hb0, hT0, Bool.or_false]
  · dsimp only [openLet, ETm.occursMeta]
    simp only [hA0, hv0, hb0, hT0, Bool.or_false]
  · cases annotated with
    | false => exact occursMeta_tsubst1 id _ 0 _ hbZ hvZ
    | true =>
        refine occursMeta_tsubst1 id _ 0 _ hbZ ?_
        exact Bool.or_eq_false_iff.mpr ⟨hvZ, hAZ⟩

private theorem letBetaAnn_size_eq (A' eVal' body' bodyTy : ETm) (x nm : Name) :
    (ETm.binOp .app (.binOp .ann (.lam x A' body') (.pi .explicit nm A' bodyTy)) eVal').size =
      body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4 := by
  dsimp only [ETm.size]
  omega

/-- While the zonked body has a metavariable, the `let` takes its parts, its type once more, and four nodes: its
    value is not copied into the arguments of the metavariables. So the term of a chain of `let`s with
    arguments that are not known yet grows by what each `let` adds (issue #721). -/
theorem finishLetIn_open_size_eq (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool) (size : Nat)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) (bZ : ETm)
    (hb : zonk fuel st2 body' = .ok bZ) (hM : bZ.hasAnyMeta = true) :
    (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
      expected?).1.size = body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4 := by
  unfold finishLetIn
  let P := fun (t : ETm) => t.size = body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4
  refine ite_fst_elim (P := P) (fun _ => letBetaAnn_size_eq A' eVal' body' bodyTy x _)
    (fun _ => ite_fst_elim (P := P) (fun _ => letBetaAnn_size_eq A' eVal' body' bodyTy x _)
      (fun hNot => False.elim (hNot ?_)))
  dsimp only []
  rw [hb]
  exact hM

/-- A `let` is shared only if it would be with every kept `let` of its body replaced. So the binder of `x` never hides
    a place where the type checker has to see the value, also if `x` gets there through a kept `let`. -/
theorem finishLetIn_shares_closed (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool) (size : Nat)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) (AZ vZ bZ tZ : ETm)
    (hA : zonk fuel st2 A' = .ok AZ) (hv : zonk fuel st2 eVal' = .ok vZ)
    (hb : zonk fuel st2 body' = .ok bZ) (hT : zonk fuel st2 bodyTy = .ok tZ)
    (hS : sharesLet fuel globals st2 lctx x AZ vZ tZ bZ.closeLets = false) :
    (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy expected?).1 =
      if bZ.hasAnyMeta then openLet annotated x A' eVal' body' bodyTy
      else bZ.tsubst1 0 (if annotated then .binOp .ann vZ AZ else vZ) := by
  unfold finishLetIn
  simp only [hA, hv, hb, hT, hS, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- Whenever the zonked body, with its kept `let`s replaced, uses `.lvar 0` at least twice in non-dependent positions
    (`depUse = false`, clean return/synthesized type, meta-free domain and return type), and no metavariable made in the
    body is open, `finishLetIn` takes the β-sharing branch and emits a term of strictly linear size
    `body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4` (issue #98). -/
theorem finishLetIn_shares_size_eq (fuel : Nat) (st1 st2 : ElabState) (dctx : List Name)
    (lctx : List LocalEntry) (globals : List GlobalInfo) (decl x : Name) (annotated : Bool) (size : Nat)
    (A' eVal' body' bodyTy : ETm) (expected? : Option ETm) (AZ bZ tZ : ETm)
    (hA : zonk fuel st2 A' = .ok AZ)
    (hb : zonk fuel st2 body' = .ok bZ) (hT : zonk fuel st2 bodyTy = .ok tZ)
    (hCnt : 2 ≤ bZ.closeLets.countVar 0)
    (hAM : AZ.hasAnyMeta = false) (hTM : tZ.hasAnyMeta = false) (hTC : tZ.countVar 0 = 0)
    (hOpen : st2.isOpenSince st1 bZ = false)
    (hDep : (scanVarUsage fuel globals st2 ({ name := x, ty := AZ, val? := none } :: lctx)
      0 bZ.closeLets (some tZ)).depUse = false)
    (hSynth : (match (scanVarUsage fuel globals st2 ({ name := x, ty := AZ, val? := none } :: lctx)
       0 bZ.closeLets (some tZ)).ty? with | some tyS => tyS.countVar 0 == 0 | none => true) = true) :
    (finishLetIn fuel st1 st2 dctx lctx globals decl x annotated size A' eVal' body' bodyTy
      expected?).1.size = body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4 := by
  have hCountEq :
      (scanVarUsage fuel globals st2 ({ name := x, ty := AZ, val? := none } :: lctx) 0 bZ.closeLets
        (some tZ)).count = bZ.closeLets.countVar 0 :=
    scanVarUsage_count_eq_countVar fuel globals st2 _ 0 bZ.closeLets (some tZ)
  have hTCb : (tZ.countVar 0 == 0) = true := by rw [hTC]; rfl
  have hShare (v : ETm) : sharesLet fuel globals st2 lctx x AZ v tZ bZ.closeLets = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · rw [hCountEq]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hCnt
      rw [hk]
      rfl
    · rw [hAM, hTM, hTCb, hDep]
      exact hSynth
  unfold finishLetIn
  refine ite_fst_elim
    (P := fun (t : ETm) => t.size = body'.size + eVal'.size + 2 * A'.size + bodyTy.size + 4)
    (fun _ => letBetaAnn_size_eq A' eVal' body' bodyTy x _)
    (fun hNot => False.elim (hNot ?_))
  dsimp only []
  rw [hA, hb, hT]
  dsimp only []
  rw [hOpen, hShare]
  rfl

end Feijoa.Frontend.Surface
