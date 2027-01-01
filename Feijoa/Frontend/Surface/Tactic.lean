import Feijoa.Frontend.Surface.Unify
import Feijoa.Frontend.Surface.RingNorm
import Feijoa.Frontend.Surface.Linarith

/-!
# Surface Batch Cubical Tactic Engine (`Feijoa.Frontend.Surface.Tactic`)

Untrusted total goal-stack tactic interpreter for `by { ... }` blocks (`M5.4`, ADR-15):
- Valid only in `theorem` / `opaque` bodies (`Validate.lean` independently forbids
  `by { ... }` in transparent `def` bodies!).
- Implements all 12 tactics from `docs/design/elaborator.md` §6.4:
  `intro x ...`, `intro <i>`, `exact e`, `refine e`, `apply f`, `rfl`, `sym`,
  `trans m`, `ap f` / `cong f`, `split`, `cases x` / `induction x`, and
  **HoTT-respecting `rewrite p` / `rewrite <- p`** emitting explicit cubical `coe`
  (never assuming UIP/K), and `ring C` (§5), which proves a commutative-ring identity by an
  ordinary proof term over the lemmas of `lib/Hierarchy/RingTactic.fj`, and `ring F, h1, ..., hk`,
  a field identity where `inv t` cancels under `hj : Path A t z -> Empty`
  (`lib/Hierarchy/FieldTactic.fj`).
- Strictly total (`fuel : Nat`), zero `partial`, zero `String` (ADR-05).
- Uses callback factoring (`elabTermFn`) so `Tactic.lean` stays independent of `Elab.lean`.
-/

namespace Feijoa.Frontend.Surface

open Feijoa.Frontend

/-! ## 1. Subterm Abstraction & Replacement for HoTT-Respecting `rewrite` -/

/-- Replace occurrences of `needle` (under binder offsets `dDepth`, `tDepth`) with `repl`
    (appropriately shifted by `dDepth`/`tDepth`), returning `(result, hitCount)`. -/
def replaceSubtermAux (fuel : Nat) (dDepth tDepth : Nat) (needle repl : ETm) (t : ETm) : ETm × Nat :=
  match fuel with
  | 0 => (t, 0)
  | fuel + 1 =>
      let needleAt := (needle.dshift 0 dDepth).tshift 0 tDepth
      if t == needleAt then
        ((repl.dshift 0 dDepth).tshift 0 tDepth, 1)
      else
        let go := replaceSubtermAux fuel dDepth tDepth needle repl
        match t with
        | .leaf l => (.leaf l, 0)
        | .lvar i => (.lvar i, 0)
        | .loop r => (.loop r, 0)
        | .squash x y r =>
            let (x', n1) := go x
            let (y', n2) := go y
            (.squash x' y' r, n1 + n2)
        | .unOp op a =>
            let (a', n) := go a
            (.unOp op a', n)
        | .binOp op a b =>
            let (a', n1) := go a
            let (b', n2) := go b
            (.binOp op a' b', n1 + n2)
        | .pi m x A B =>
            let (A', n1) := go A
            let (B', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl B
            (.pi m x A' B', n1 + n2)
        | .sigma x A B =>
            let (A', n1) := go A
            let (B', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl B
            (.sigma x A' B', n1 + n2)
        | .cPi x a b =>
            let (a', n1) := go a
            let (b', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl b
            (.cPi x a' b', n1 + n2)
        | .cSigma x a b =>
            let (a', n1) := go a
            let (b', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl b
            (.cSigma x a' b', n1 + n2)
        | .lam x A b =>
            let (A', n1) := go A
            let (b', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl b
            (.lam x A' b', n1 + n2)
        | .plam i b =>
            let (b', n) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl b
            (.plam i b', n)
        | .papp p r =>
            let (p', n) := go p
            (.papp p' r, n)
        | .pathP i A a0 a1 =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (a0', n2) := go a0
            let (a1', n3) := go a1
            (.pathP i A' a0' a1', n1 + n2 + n3)
        | .cPathP i a a0 a1 =>
            let (a', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl a
            let (a0', n2) := go a0
            let (a1', n3) := go a1
            (.cPathP i a' a0' a1', n1 + n2 + n3)
        | .id A a0 a1 =>
            let (A', n1) := go A; let (a0', n2) := go a0; let (a1', n3) := go a1
            (.id A' a0' a1', n1 + n2 + n3)
        | .cId a a0 a1 =>
            let (a', n1) := go a; let (a0', n2) := go a0; let (a1', n3) := go a1
            (.cId a' a0' a1', n1 + n2 + n3)
        | .idIn φ p =>
            let (p', n) := go p
            (.idIn φ p', n)
        | .quot A x y R =>
            let (A', n1) := go A
            let (R', n2) := replaceSubtermAux fuel dDepth (tDepth + 2) needle repl R
            (.quot A' x y R', n1 + n2)
        | .cQuot a x y r =>
            let (a', n1) := go a
            let (r', n2) := replaceSubtermAux fuel dDepth (tDepth + 2) needle repl r
            (.cQuot a' x y r', n1 + n2)
        | .quotEq a0 a1 rel r =>
            let (a0', n1) := go a0; let (a1', n2) := go a1; let (rel', n3) := go rel
            (.quotEq a0' a1' rel' r, n1 + n2 + n3)
        | .quotTrunc x y p q r s =>
            let (x', n1) := go x; let (y', n2) := go y
            let (p', n3) := go p; let (q', n4) := go q
            (.quotTrunc x' y' p' q' r s, n1 + n2 + n3 + n4)
        | .pushout A B C f g =>
            let (A', n1) := go A; let (B', n2) := go B; let (C', n3) := go C
            let (f', n4) := go f; let (g', n5) := go g
            (.pushout A' B' C' f' g', n1 + n2 + n3 + n4 + n5)
        | .cPushout a b c f g =>
            let (a', n1) := go a; let (b', n2) := go b; let (c', n3) := go c
            let (f', n4) := go f; let (g', n5) := go g
            (.cPushout a' b' c' f' g', n1 + n2 + n3 + n4 + n5)
        | .glueP f g c r =>
            let (f', n1) := go f; let (g', n2) := go g; let (c', n3) := go c
            (.glueP f' g' c' r, n1 + n2 + n3)
        | .split φ a ψ b =>
            let (a', n1) := go a
            let (b', n2) := go b
            (.split φ a' ψ b', n1 + n2)
        | .glue φ T e B =>
            let (T', n1) := go T; let (e', n2) := go e; let (B', n3) := go B
            (.glue φ T' e' B', n1 + n2 + n3)
        | .cGlue φ a e b =>
            let (a', n1) := go a; let (e', n2) := go e; let (b', n3) := go b
            (.cGlue φ a' e' b', n1 + n2 + n3)
        | .glueTm φ T e u B a =>
            let (T', n1) := go T; let (e', n2) := go e; let (u', n3) := go u
            let (B', n4) := go B; let (a', n5) := go a
            (.glueTm φ T' e' u' B' a', n1 + n2 + n3 + n4 + n5)
        | .unglue φ e B g =>
            let (e', n1) := go e; let (B', n2) := go B; let (g', n3) := go g
            (.unglue φ e' B' g', n1 + n2 + n3)
        | .com i A r r' φ j u b =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (u', n2) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl u
            let (b', n3) := go b
            (.com i A' r r' φ j u' b', n1 + n2 + n3)
        | .fhcom A r r' φ j u b =>
            let (A', n1) := go A
            let (u', n2) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl u
            let (b', n3) := go b
            (.fhcom A' r r' φ j u' b', n1 + n2 + n3)
        | .coe i A r r' b =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (b', n2) := go b
            (.coe i A' r r' b', n1 + n2)
        | .coeTrunc i A r r' b =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (b', n2) := go b
            (.coeTrunc i A' r r' b', n1 + n2)
        | .coeId i A a0 a1 r r' b =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (a0', n2) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl a0
            let (a1', n3) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl a1
            let (b', n4) := go b
            (.coeId i A' a0' a1' r r' b', n1 + n2 + n3 + n4)
        | .coeQuot i A x y R r r' b =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (R', n2) := replaceSubtermAux fuel (dDepth + 1) (tDepth + 2) needle repl R
            let (b', n3) := go b
            (.coeQuot i A' x y R' r r' b', n1 + n2 + n3)
        | .coePushout i A B C f g r r' b =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (B', n2) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl B
            let (C', n3) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl C
            let (f', n4) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl f
            let (g', n5) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl g
            let (b', n6) := go b
            (.coePushout i A' B' C' f' g' r r' b', n1 + n2 + n3 + n4 + n5 + n6)
        | .hcom A r r' φ j u b =>
            let (A', n1) := go A
            let (u', n2) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl u
            let (b', n3) := go b
            (.hcom A' r r' φ j u' b', n1 + n2 + n3)
        | .emptyRec x C u =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (u', n2) := go u
            (.emptyRec x C' u', n1 + n2)
        | .boolRec x C u u0 u1 =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (u', n2) := go u; let (u0', n3) := go u0; let (u1', n4) := go u1
            (.boolRec x C' u' u0' u1', n1 + n2 + n3 + n4)
        | .natRec x C z k r s u =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (z', n2) := go z
            let (s', n3) := replaceSubtermAux fuel dDepth (tDepth + 2) needle repl s
            let (u', n4) := go u
            (.natRec x C' z' k r s' u', n1 + n2 + n3 + n4)
        | .sumRec x C a u0 b v u =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (u0', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl u0
            let (v', n3) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl v
            let (u', n4) := go u
            (.sumRec x C' a u0' b v' u', n1 + n2 + n3 + n4)
        | .listRec x C z h t' r col xs =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (z', n2) := go z
            let (col', n3) := replaceSubtermAux fuel dDepth (tDepth + 3) needle repl col
            let (xs', n4) := go xs
            (.listRec x C' z' h t' r col' xs', n1 + n2 + n3 + n4)
        | .s1Rec x C b i l sc =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (b', n2) := go b
            let (l', n3) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl l
            let (sc', n4) := go sc
            (.s1Rec x C' b' i l' sc', n1 + n2 + n3 + n4)
        | .truncRec x C a f sq sc =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (f', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl f
            let (sq', n3) := go sq
            let (sc', n4) := go sc
            (.truncRec x C' a f' sq' sc', n1 + n2 + n3 + n4)
        | .idRec y p C A a0 d e =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 2) needle repl C
            let (A', n2) := go A; let (a0', n3) := go a0
            let (d', n4) := go d; let (e', n5) := go e
            (.idRec y p C' A' a0' d' e', n1 + n2 + n3 + n4 + n5)
        | .quotRec x C a f eq tr sc =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (f', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl f
            let (eq', n3) := go eq; let (tr', n4) := go tr; let (sc', n5) := go sc
            (.quotRec x C' a f' eq' tr' sc', n1 + n2 + n3 + n4 + n5)
        | .pushoutRec x M a fl b fr c i fg sc =>
            let (M', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl M
            let (fl', n2) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl fl
            let (fr', n3) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl fr
            let (fg', n4) := replaceSubtermAux fuel (dDepth + 1) (tDepth + 1) needle repl fg
            let (sc', n5) := go sc
            (.pushoutRec x M' a fl' b fr' c i fg' sc', n1 + n2 + n3 + n4 + n5)
        | .emeta id ds ts =>
            let rec goList : List ETm → List ETm × Nat
              | [] => ([], 0)
              | e :: es =>
                  let (e', n1) := go e
                  let (es', n2) := goList es
                  (e' :: es', n1 + n2)
            let (ts', n) := goList ts
            (.emeta id ds ts', n)

def replaceSubterm (dDepth tDepth : Nat) (needle repl : ETm) (t : ETm) : ETm × Nat :=
  replaceSubtermAux 1024 dDepth tDepth needle repl t

/-- Build the `d + 1` cubical motive family `i. target[p @ i / needle]` by replacing occurrences
    of `needle` in `target.dshift 0 1` with `p.dshift 0 1 @ var 0`. -/
def buildRewriteFamily (needle pTerm target : ETm) : ETm × Nat :=
  let targetD := target.dshift 0 1
  let needleD := needle.dshift 0 1
  let replD := .papp (pTerm.dshift 0 1) (.var 0)
  replaceSubterm 0 0 needleD replD targetD

/-- Check whether `needle` occurs anywhere inside `t` (used to detect HoTT-unsafe self-loop `rewrite`). -/
def containsSubterm (needle t : ETm) : Bool :=
  (replaceSubterm 0 0 needle needle t).2 > 0

/-! ## 2. Tactic Execution Context & Helpers -/

structure TacticCtx where
  mod : ModName
  impMods : List ModName
  decl : Name
  span : Span
  levelParams : List Name
  globals : List GlobalInfo
  fuel : Nat

def TacticCtx.whnf (ctx : TacticCtx) (st : ElabState) (lctx : List LocalEntry) (t : ETm) :
    Except SurfaceElabErr ETm :=
  (eWhnf ctx.fuel ctx.globals ctx.mod ctx.impMods st lctx t).toExcept ctx.mod ctx.decl ctx.span

def TacticCtx.zonk (ctx : TacticCtx) (st : ElabState) (t : ETm) : Except SurfaceElabErr ETm :=
  (Feijoa.Frontend.Surface.zonk ctx.fuel st t).toExcept ctx.mod ctx.decl ctx.span

def TacticCtx.unify (ctx : TacticCtx) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except SurfaceElabErr ElabState :=
  let st := st.relyOn ctx.span d Φ lctx lhs rhs
  Feijoa.Frontend.Surface.unify ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals ctx.mod ctx.impMods d Φ lctx st lhs rhs

/-- Drain inside a tactic step. Deferred same-head pairs stay deferred (Issue #12): a later tactic
    may still supply the argument that decides the implicit, as `exact q` does after
    `apply useP h0`. -/
def TacticCtx.drain (ctx : TacticCtx) (st : ElabState) : Except SurfaceElabErr ElabState :=
  drainPostponed ctx.fuel ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals ctx.mod ctx.impMods st
    .none

/-- Drain and try the deferred same-head pairs: at the end of a tactic block, and where a step
    needs the solutions now (`ap` builds its subgoal from them). -/
def TacticCtx.drainGuess (ctx : TacticCtx) (st : ElabState) : Except SurfaceElabErr ElabState :=
  drainPostponed ctx.fuel ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals ctx.mod ctx.impMods st

/-- Drain on demand for the metavariables `ids`, guessing only the deferred pairs that mention
    one of them (`GuessMode.touching`). A drain error other than `.outOfFuel` is left for the
    final drain. -/
def TacticCtx.drainFor (ctx : TacticCtx) (st : ElabState) (ids : List Nat) :
    Except SurfaceElabErr ElabState :=
  if st.sameHeadCands.isEmpty || ids.isEmpty then .ok st
  else match drainPostponed ctx.fuel ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals
      ctx.mod ctx.impMods st (.touching ids) with
    | .ok s => .ok s
    | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
    | .error _ => .ok st

/-- `whnf` for a step that needs the shape of `t`: if it is stuck on metavariables while same-head
    pairs are deferred, drain on demand for them and normalize again (`needsOnDemand`). -/
def TacticCtx.whnfNeed (ctx : TacticCtx) (st : ElabState) (lctx : List LocalEntry) (t : ETm) :
    Except SurfaceElabErr (ElabState × ETm) := do
  let w ← ctx.whnf st lctx t
  if !needsOnDemand st w then .ok (st, w)
  else
    let st1 ← ctx.drainFor st (unsolvedMetasIn st w)
    .ok (st1, ← ctx.whnf st1 lctx t)

/-- `whnfNeed` for a tactic that inspects a shape it cannot create (`intro`, `cases`, `ap`,
    `rewrite`, …). Such a tactic fails on a bare type metavariable `?A` or `El ?A` where
    elaboration could solve it by unification, so a bare metavariable drains on demand as well
    (PR #277 review). `apply` solves the goal by unification and keeps `whnfNeed`. -/
def TacticCtx.whnfShape (ctx : TacticCtx) (st : ElabState) (lctx : List LocalEntry) (t : ETm) :
    Except SurfaceElabErr (ElabState × ETm) := do
  let w ← ctx.whnf st lctx t
  if needsOnDemand st w || (!st.sameHeadCands.isEmpty && isBareTypeMeta w) then
    let st1 ← ctx.drainFor st (unsolvedMetasIn st w)
    .ok (st1, ← ctx.whnf st1 lctx t)
  else .ok (st, w)

def tacFail (ctx : TacticCtx) (st : ElabState) (g : OpenGoal) (tacName : Name) : SurfaceElabErr :=
  .tacticFailed ctx.mod ctx.decl ctx.span tacName
    (some (etmToCoreExprDisplay st g.dctx (g.lctx.map (·.name)) g.target))

def mkChildGoal (ctx : TacticCtx) (st : ElabState) (dctx : List Name) (Φ : List ECof)
    (lctx : List LocalEntry) (target : ETm) : ElabState × ETm × OpenGoal :=
  let id := st.nextId
  let (st1, m) := freshMeta st dctx.length Φ lctx.length (some target)
  let g : OpenGoal :=
    { metaId := id, mod := ctx.mod, decl := ctx.decl, span := ctx.span,
      holeName := none, dctx := dctx, Φ := Φ, lctx := lctx, target := target }
  (st1, m, g)

def lookupLocalInGoal (x : Name) : List LocalEntry → Option (Nat × LocalEntry)
  | [] => none
  | e :: rest =>
      if nameEq e.name x then some (0, e)
      else (lookupLocalInGoal x rest).map fun (i, le) => (i + 1, le)

mutual
  /-- Collect all bound term and dimension binder names inside a list of `ETm`s in linear time. -/
  def etmBinderNamesList : List ETm → List Name → List Name
    | [], acc => acc
    | t :: ts, acc => etmBinderNamesList ts (etmBinderNamesAux acc t)

  /-- Collect all bound term and dimension binder names inside `t` in linear time (used so
      motives/families constructed over `t` never pick a binder shadowed by an inner binder of `t`). -/
  def etmBinderNamesAux (acc : List Name) : ETm → List Name
    | .leaf _ | .lvar _ | .loop _ => acc
    | .unOp _ a | .idIn _ a | .papp a _ => etmBinderNamesAux acc a
    | .binOp _ a b | .squash a b _ | .split _ a _ b =>
        etmBinderNamesAux (etmBinderNamesAux acc a) b
    | .pi _ x A B | .sigma x A B | .cPi x A B | .cSigma x A B | .lam x A B =>
        etmBinderNamesAux (etmBinderNamesAux (x :: acc) A) B
    | .pathP i A a0 a1 | .cPathP i A a0 a1 =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (i :: acc) A) a0) a1
    | .id A a0 a1 | .cId A a0 a1 | .quotEq A a0 a1 _ | .glueP A a0 a1 _
    | .glue _ A a0 a1 | .cGlue _ A a0 a1 | .unglue _ A a0 a1 =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux acc A) a0) a1
    | .quot A x y R | .cQuot A x y R =>
        etmBinderNamesAux (etmBinderNamesAux (x :: y :: acc) A) R
    | .quotTrunc x y p q _ _ =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux acc x) y) p) q
    | .pushout A B C f g | .cPushout A B C f g | .glueTm _ A B C f g =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux acc A) B) C) f) g
    | .plam i body => etmBinderNamesAux (i :: acc) body
    | .com i A _ _ _ j t b =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (i :: j :: acc) A) t) b
    | .fhcom A _ _ _ j t b | .hcom A _ _ _ j t b =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (j :: acc) A) t) b
    | .coe i A _ _ b | .coeTrunc i A _ _ b =>
        etmBinderNamesAux (etmBinderNamesAux (i :: acc) A) b
    | .coeId i A a0 a1 _ _ b =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (i :: acc) A) a0) a1) b
    | .coeQuot i A x y R _ _ b =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (i :: x :: y :: acc) A) R) b
    | .coePushout i A B C f g _ _ b =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux
          (etmBinderNamesAux (etmBinderNamesAux (i :: acc) A) B) C) f) g) b
    | .emptyRec x C t =>
        etmBinderNamesAux (etmBinderNamesAux (x :: acc) C) t
    | .boolRec x C t u0 u1 =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (x :: acc) C) t) u0) u1
    | .natRec x C z k r s t =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (x :: k :: r :: acc) C) z) s) t
    | .sumRec x C a u b v t =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (x :: a :: b :: acc) C) u) v) t
    | .listRec x C z h t r c xs =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (x :: h :: t :: r :: acc) C) z) c) xs
    | .s1Rec x C b i l sc =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (x :: i :: acc) C) b) l) sc
    | .truncRec x C a f sq sc =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (x :: a :: acc) C) f) sq) sc
    | .idRec y p C A a0 d e =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux
          (etmBinderNamesAux (y :: p :: acc) C) A) a0) d) e
    | .quotRec x C a f eq tr sc =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux
          (etmBinderNamesAux (x :: a :: acc) C) f) eq) tr) sc
    | .pushoutRec x M a fl b fr c i fg sc =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux
          (etmBinderNamesAux (x :: a :: b :: c :: i :: acc) M) fl) fr) fg) sc
    | .emeta _ _ ts => etmBinderNamesList ts acc
end

def etmBinderNames (t : ETm) : List Name :=
  etmBinderNamesAux [] t

def freshTacDimGen (depth : Nat) : Name :=
  '_' :: 'd' :: natToChars depth

/-- Pick a fresh internal dimension binder `_d<k>` avoiding `dctx` and `extraAvoid`. -/
def pickFreshTacDim (dctx : List Name) (extraAvoid : List Name := []) : Name :=
  pickFreshAvoiding freshTacDimGen (dctx ++ extraAvoid) dctx.length

def freshTacTermGen (tag : Char) (depth : Nat) : Name :=
  '_' :: tag :: natToChars depth

/-- Pick a fresh internal term binder `_<tag><k>` avoiding `g.lctx`, `ctx.globals`, `ctx.decl`,
    `g.dctx`, and `extraAvoid`. -/
def pickFreshTacTerm (tag : Char) (ctx : TacticCtx) (g : OpenGoal)
    (extraAvoid : List Name := []) : Name :=
  pickFreshGenName (freshTacTermGen tag) g.lctx ctx.globals (ctx.decl :: g.dctx ++ extraAvoid)

/-- Pick `base` for a user-visible subgoal term hypothesis (`a`, `b`, `h`, `c`, `ih`) when fresh
    against `g.lctx`, `ctx.globals`, `ctx.decl`, `g.dctx`, and `extraAvoid`, falling back to
    `base<k>` when an outer declaration or binder already uses `base` (#156). -/
def pickReadableTermBinder (base : Name) (ctx : TacticCtx) (g : OpenGoal)
    (extraAvoid : List Name := []) : Name :=
  let forbidden := g.lctx.map (·.name) ++ ctx.globals.map (·.name) ++ (ctx.decl :: g.dctx ++ extraAvoid)
  if !forbidden.any (fun z => nameEq z base) then base
  else pickFreshAvoiding (fun k => base ++ natToChars k) forbidden 0

/-- Pick `base` for a user-visible subgoal dimension binder (`i`) when fresh against `g.dctx` and
    `extraAvoid`, falling back to `base<k>` when `base` is already in `g.dctx` (#156). -/
def pickReadableDimBinder (base : Name) (g : OpenGoal)
    (extraAvoid : List Name := []) : Name :=
  let forbidden := g.dctx ++ extraAvoid
  if !forbidden.any (fun z => nameEq z base) then base
  else pickFreshAvoiding (fun k => base ++ natToChars k) forbidden 0

def dshiftGoalLctx (lctx : List LocalEntry) : List LocalEntry :=
  lctx.map fun le => { le with ty := le.ty.dshift 0 1, val? := le.val?.map (·.dshift 0 1) }

/-! ## 3. Single-Tactic Step & Sequential Tactic Block Execution -/

/-- Run a single `intro` binder (`x`) on goal `g`. -/
def runIntroOne (ctx : TacticCtx) (st : ElabState) (g : OpenGoal) (x : Name) :
    Except SurfaceElabErr (ElabState × OpenGoal) := do
  -- Each binder of `intro x y` resolves its own target: after `x`, the codomain can be stuck on a
  -- deferred pair (PR #277 review).
  let (st, targW) ← ctx.whnfShape st g.lctx g.target
  match targW with
  | .pi _ _ A B =>
      let x' := if nameEq x ['_'] then pickFreshWildName g.lctx ctx.globals (ctx.decl :: g.dctx) else x
      let (st1, m, g1) := mkChildGoal ctx st g.dctx g.Φ ({ name := x', ty := A } :: g.lctx) B
      .ok (solveMetaEntry st1 g.metaId (.lam x' A m), g1)
  | .pathP _ A _ _ =>
      let (st1, m, g1) :=
        mkChildGoal ctx st (x :: g.dctx) (g.Φ.map (·.dshift 0 1)) (dshiftGoalLctx g.lctx) A
      .ok (solveMetaEntry st1 g.metaId (.plam x m), g1)
  | _ => .error (tacFail ctx st g ['i', 'n', 't', 'r', 'o'])

def runIntroList (ctx : TacticCtx) (st : ElabState) (g : OpenGoal) :
    List Name → Except SurfaceElabErr (ElabState × OpenGoal)
  | [] => .ok (st, g)
  | x :: xs => do
      let (st1, g1) ← runIntroOne ctx st g x
      runIntroList ctx st1 g1 xs

/-- Peel leading `Pi` parameters of `f : fTy` for `apply`, unifying the conclusion with `target`. -/
def applyPeel (fuel : Nat) (ctx : TacticCtx) (g : OpenGoal)
    (st : ElabState) (f fTy : ETm) (accGoals : List OpenGoal) :
    Except SurfaceElabErr (ElabState × ETm × List OpenGoal) := do
  -- How many parameters to peel depends on the shapes of `fTy` and the goal, so a shape stuck on
  -- a deferred pair is resolved first (Issue #12).
  let (st, targW) ← ctx.whnfNeed st g.lctx g.target
  let (st, fTyW) ← ctx.whnfNeed st g.lctx fTy
  let directMatch :=
    match fTyW, targW with
    | .pi _ _ _ _, .pi _ _ _ _ => true
    | .pi _ _ _ _, _ => false
    | _, _ => true
  if directMatch then
    let st1 ← ctx.unify g.dctx.length g.Φ g.lctx st fTy g.target
    let st2 ← ctx.drain st1
    let openSubs := accGoals.reverse.filter fun sg =>
      match lookupMeta st2 sg.metaId with
      | some m => m.sol.isNone
      | none => false
    let zonkedSubs ← openSubs.mapM fun sg => do
      return { sg with target := ← ctx.zonk st2 sg.target }
    .ok (st2, f, zonkedSubs)
  else
    match fuel with
    | 0 => .error (.outOfFuel ctx.mod ctx.decl ctx.span)
    | fuel + 1 =>
        match fTyW with
        | .pi _ _ A B =>
            let (st1, m, subG) := mkChildGoal ctx st g.dctx g.Φ g.lctx A
            applyPeel fuel ctx g st1 (.binOp .app f m) (B.tsubst1 0 m) (subG :: accGoals)
        | _ => .error (tacFail ctx st g ['a', 'p', 'p', 'l', 'y'])


/-! ## 5. `ring C` -/

/-- `Hierarchy.Ring.IsCommutativeRing`, the type `ring C` requires of `C`. -/
def ringStructMod : ModName := [['H', 'i', 'e', 'r', 'a', 'r', 'c', 'h', 'y'], ['R', 'i', 'n', 'g']]
def ringStructName : Name :=
  ['I', 's', 'C', 'o', 'm', 'm', 'u', 't', 'a', 't', 'i', 'v', 'e', 'R', 'i', 'n', 'g']

/-- The type former at the head of a type in weak head normal form, when it is rigid. -/
def ringTypeShape : ETm → Option Nat
  | .leaf .empty => some 0
  | .leaf .unit => some 1
  | .leaf .bool => some 2
  | .leaf .nat => some 3
  | .leaf .s1 => some 4
  | .leaf (.u _) => some 5
  | .pi .. => some 6
  | .sigma .. => some 7
  | .pathP .. => some 8
  | .id .. => some 9
  | .quot .. => some 10
  | .pushout .. => some 11
  | .binOp .sum _ _ => some 12
  | .unOp .list _ => some 13
  | .unOp .trunc _ => some 15
  | _ => none

/-- A level without metavariables, as an author writes it. -/
def levelToSurface? : ELvl → Option SLvl
  | .zero => some (.nat 0)
  | .succ l => (levelToSurface? l).map .succ
  | .lmax a b => do some (.lmax (← levelToSurface? a) (← levelToSurface? b))
  | .lparam x => some (.var x)
  | .lmeta _ => none

/-- A ring operation as an expression in the goal's context: a global, a local that its name still
    reaches, or one of these applied to such arguments, as in `Rinv lem` (#658). Other operations (a
    lambda) are refused. An applied global is written with `@`, because `t` has its implicit arguments,
    and with its levels, which its type need not determine. -/
def ringOpExpr (lctx : List LocalEntry) (t : ETm) (applied : Bool := false) : Option SurfaceExpr :=
  match t with
  | .leaf (.gvar (some m) nm ls) => some (if applied then .noImpQVar m nm (ls.mapM levelToSurface?) else .qvar m nm)
  | .lvar k =>
      match lctx[k]? with
      | some le =>
          match lookupLocalInGoal le.name lctx with
          | some (k', _) => if k' == k then some (.var le.name) else none
          | none => none
      | none => none
  | .binOp .app f a =>
      match ringOpExpr lctx f true, ringOpExpr lctx a with
      | some f', some a' => some (.app f' a')
      | _, _ => none
  | _ => none

/-- `n` fresh local names `_r<k>` for the atoms, avoiding `avoid`. -/
def ringAtomNames (ctx : TacticCtx) (g : OpenGoal) : Nat → List Name → List Name
  | 0, _ => []
  | n + 1, avoid =>
      let x := pickFreshTacTerm 'r' ctx g avoid
      x :: ringAtomNames ctx g n (x :: avoid)

/-- Push atom `i`'s local (`x_i : carrier`) for `i = 0, 1, ...` onto `acc`, which already
    holds `i` entries above the goal's context plus the structure locals (the first call passes
    their number less one: `0` for `ring C`, `1` for `ring F, ...`, which also binds `F`). -/
def ringAtomLctx (carrier : ETm) : Nat → List Name → List LocalEntry → List LocalEntry
  | _, [], acc => acc
  | i, x :: xs, acc => ringAtomLctx carrier (i + 1) xs ({ name := x, ty := carrier.tshift 0 (i + 1) } :: acc)

/-- Substitute the atoms back for their locals: `x_{n-1}` is `lvar 0` and becomes atom `n - 1`
    shifted past the `n` locals still below it, and so on down to `x_0`. -/
def ringSubstAtoms (pf : ETm) : Nat → List ETm → ETm
  | _, [] => pf
  | i, a :: as => (ringSubstAtoms pf (i + 1) as).tsubst1 0 (a.tshift 0 (i + 1))

/-- What `p` finds in `t`, or in the first of `step t`, `step (step t)`, … where it finds something, after
    at most `n` steps. -/
def firstUnfolded {α β ε : Type} (step : α → Option α) (p : α → Except ε (Option β)) : Nat → α → Except ε (Option β)
  | 0, t => p t
  | n + 1, t =>
      match p t with
      | .ok none =>
          match step t with
          | some t' => firstUnfolded step p n t'
          | none => .ok none
      | r => r

/-- The type `t` with the definition at its head replaced by its body, once (`unfoldHead?`). The code of a
    path type becomes the path type. -/
def TacticCtx.unfoldType? (ctx : TacticCtx) (annotate : Bool) : ETm → Option ETm
  | .unOp .el (.cPathP i A a b) => some (.pathP i (.unOp .el A) a b)
  | .unOp .el t => (unfoldHead? annotate ctx.globals ctx.mod ctx.impMods t).map (.unOp .el)
  | t => unfoldHead? annotate ctx.globals ctx.mod ctx.impMods t

/-- `t` unfolded until it mentions `u`, or `t` as it is if no unfolding does. `rewrite` reads its goal so. -/
def TacticCtx.unfoldToSee (ctx : TacticCtx) (annotate : Bool) (u t : ETm) : ETm :=
  let see (t : ETm) : Except Unit (Option ETm) :=
    let t := qualifyGlobalRefs ctx.globals ctx.mod ctx.impMods t
    .ok (if containsSubterm u t then some t else none)
  match firstUnfolded (ctx.unfoldType? annotate) see ctx.fuel t with
  | .ok (some t') => t'
  | _ => t

/-- `Hierarchy.Field.IsDecField`, the type `ring F, h1, ..., hk` requires of `F`. -/
def fieldStructMod : ModName := [['H', 'i', 'e', 'r', 'a', 'r', 'c', 'h', 'y'], ['F', 'i', 'e', 'l', 'd']]
def fieldStructName : Name := ['I', 's', 'D', 'e', 'c', 'F', 'i', 'e', 'l', 'd']
/-- The projection of an `IsDecField` to its commutative ring. -/
def ringToCRing : Name :=
  ['t', 'o', 'I', 's', 'C', 'o', 'm', 'm', 'u', 't', 'a', 't', 'i', 'v', 'e', 'R', 'i', 'n', 'g']

/-- The head and arguments of an application spine. -/
def ringSpine : ETm → List ETm → ETm × List ETm
  | .binOp .app f a, acc => ringSpine f (a :: acc)
  | t, acc => (t, acc)

/-- Read `IsCommutativeRing {A} plus mult z o neg` or `IsDecField {A} plus mult z o neg inv`:
    the carrier argument, the five ring operations, and the inverse on a field. -/
def ringStructOf (t : ETm) : Option (ETm × ETm × ETm × ETm × ETm × ETm × Option ETm) :=
  match ringSpine t [] with
  | (.leaf (.gvar (some m) nm _), [a, pl, mu, ze, on, ng]) =>
      if modNameEq m ringStructMod && nameEq nm ringStructName then some (a, pl, mu, ze, on, ng, none)
      else none
  | (.leaf (.gvar (some m) nm _), [a, pl, mu, ze, on, ng, iv]) =>
      if modNameEq m fieldStructMod && nameEq nm fieldStructName then some (a, pl, mu, ze, on, ng, some iv)
      else none
  | _ => none

/-- The goal read as ring expressions, with its atoms and the partners that may cancel. -/
structure RingSetup where
  lhs : Ring.RTm
  rhs : Ring.RTm
  atoms : List ETm
  /-- `(b, p)`: atom `p` is `inv` of atom `b`, which has a non-zero hypothesis; the `q`-th pair
      gets the `q`-th hypothesis local. -/
  pairs : List (Nat × Nat)
  /-- For each pair, the index of its hypothesis among those passed. -/
  pairHyp : List Nat
  opaques : List ETm

/-- Pair each hypothesis base `t` that is an atom with the atom `inv t`, once per base. -/
def ringPairs (iv : ETm) (atoms : List ETm) :
    List ETm → Nat → List (Nat × Nat) → List Nat → List (Nat × Nat) × List Nat
  | [], _, ps, hs => (ps, hs)
  | t :: ts, j, ps, hs =>
      match atoms.findIdx? (· == t), atoms.findIdx? (· == .binOp .app iv t) with
      | some b, some p =>
          if ps.any (·.1 == b) then ringPairs iv atoms ts (j + 1) ps hs
          else ringPairs iv atoms ts (j + 1) (ps ++ [(b, p)]) (hs ++ [j])
      | _, _ => ringPairs iv atoms ts (j + 1) ps hs

/-- Read both sides, keeping the terms `opq` as atoms, and pair the inverses. -/
def ringAttempt (ops0 : Ring.ROps) (inv? : Option ETm) (lhs rhs : ETm) (bases opq : List ETm) :
    RingSetup :=
  let ops := { ops0 with opaques := opq }
  let (rl, atoms) := Ring.readRTm ops [] lhs
  let (rr, atoms) := Ring.readRTm ops atoms rhs
  let (pairs, pairHyp) := match inv? with
    | some iv => ringPairs iv atoms bases 0 [] []
    | none => ([], [])
  { lhs := rl, rhs := rr, atoms, pairs, pairHyp, opaques := opq }

/-- The pair satisfying `f`, with its position. -/
def ringFindPair : List (Nat × Nat) → Nat → (Nat × Nat → Bool) → Option (Nat × Nat × Nat)
  | [], _, _ => none
  | (b, p) :: ps, q, f => if f (b, p) then some (b, p, q) else ringFindPair ps (q + 1) f

/-- The emitted proof's view of a setup: atom `i` is the local `xs[i]`, except that a partner
    is `inv` of its base's local; a base and its partner cancel by the `q`-th hypothesis local
    `hNms[q]` and one of the two lemmas of `Hierarchy.FieldTactic` at the field local `fNm`. -/
def ringEnv (s : RingSetup) (cNm fNm : Name) (xs hNms : List Name)
    (plusE multE negE zeroE oneE : SurfaceExpr) (invE? : Option SurfaceExpr) : Ring.REnv :=
  let xE (i : Nat) : SurfaceExpr := .var (xs.getD i [])
  let fieldLem (nm : Name) (b q : Nat) : SurfaceExpr :=
    .app (.app (.app (.qvar Ring.fieldModule nm) (.var fNm)) (xE b)) (.var (hNms.getD q []))
  { cRef := .var cNm, plusE, multE, negE, zeroE, oneE,
    atomE := fun i =>
      match ringFindPair s.pairs 0 (·.2 == i), invE? with
      | some (b, _, _), some invE => .app invE (xE b)
      | _, _ => xE i
    key := fun i =>
      match ringFindPair s.pairs 0 (·.2 == i) with
      | some (b, _, _) => 2 * b + 1
      | none => 2 * i
    cancel := fun a c =>
      match ringFindPair s.pairs 0 (fun bp => bp.1 == a && bp.2 == c) with
      | some (b, _, q) => some (fieldLem Ring.fieldInvR b q)
      | none =>
          match ringFindPair s.pairs 0 (fun bp => bp.1 == c && bp.2 == a) with
          | some (b, _, q) => some (fieldLem Ring.fieldInvL b q)
          | none => none }

/-- An atom `inv u` whose `u` has no hypothesis, where `u` is an atom too or a compound term:
    the likely reason a field identity did not close. -/
def ringMissingNonzero (ops : Ring.ROps) (iv : ETm) (bases atoms : List ETm) : List ETm → Option ETm
  | [] => none
  | t :: ts =>
      match t with
      | .binOp .app f u =>
          let compound := match (Ring.readRTm ops [] u).1 with
            | .atom _ => false
            | _ => true
          if f == iv && !(bases.any (· == u)) && (compound || atoms.any (· == u)) then some u
          else ringMissingNonzero ops iv bases atoms ts
      | _ => ringMissingNonzero ops iv bases atoms ts

/-- An atom `inv u` with a hypothesis on a compound `u` (a sum or a product): such an inverse
    cancels only against `u` itself, since the tactic does not clear denominators. -/
def ringCompoundDenominator (ops : Ring.ROps) (iv : ETm) (bases : List ETm) : List ETm → Option ETm
  | [] => none
  | t :: ts =>
      match t with
      | .binOp .app f u =>
          let compound := match (Ring.readRTm ops [] u).1 with
            | .atom _ => false
            | _ => true
          if f == iv && compound && bases.any (· == u) then some u
          else ringCompoundDenominator ops iv bases ts
      | _ => ringCompoundDenominator ops iv bases ts

/-- Push the hypothesis locals `h_q : Path A x_b z -> Empty` for `(h_q, b)` in order onto `acc`,
    which holds `off` structure locals and `n` atom locals above the goal's context, plus `q`
    hypothesis locals. -/
def ringHypLctx (carrier zero : ETm) (off n : Nat) : Nat → List (Name × Nat) → List LocalEntry →
    List LocalEntry
  | _, [], acc => acc
  | q, (h, b) :: rest, acc =>
      let S := off + n + q
      let ty : ETm := .pi .explicit ['_']
        (.pathP ['_'] ((carrier.tshift 0 S).dshift 0 1) (.lvar (q + n - 1 - b)) (zero.tshift 0 S))
        (.leaf .empty)
      ringHypLctx carrier zero off n (q + 1) rest ({ name := h, ty } :: acc)

/-! ## 6. `linarith OF` -/

/-- `Hierarchy.OrderedRing.IsOrderedField`, the type `linarith OF` requires of `OF`. -/
def linStructMod : ModName :=
  [['H', 'i', 'e', 'r', 'a', 'r', 'c', 'h', 'y'], ['O', 'r', 'd', 'e', 'r', 'e', 'd', 'R', 'i', 'n', 'g']]
def linStructName : Name := ['I', 's', 'O', 'r', 'd', 'e', 'r', 'e', 'd', 'F', 'i', 'e', 'l', 'd']

/-- Read `IsOrderedField {A} plus mult z o neg inv le lt`: the carrier argument, the ring
    operations, the inverse, and the two orders. -/
def linStructOf (t : ETm) : Option (ETm × Ring.ROps × ETm × ETm × ETm) :=
  match ringSpine t [] with
  | (.leaf (.gvar (some m) nm _), [a, pl, mu, ze, on, ng, iv, le, lt]) =>
      if modNameEq m linStructMod && nameEq nm linStructName then
        some (a, { plus := pl, mult := mu, zero := ze, one := on, neg := ng }, iv, le, lt)
      else none
  | _ => none

/-- `(a, b)` when `t` is `f a b`. -/
def linRel2 (f t : ETm) : Option (ETm × ETm) :=
  match t with
  | .binOp .app (.binOp .app f' a) b => if f' == f then some (a, b) else none
  | _ => none

/-- Push the used hypotheses' locals onto `acc`, which holds the two structure locals and the
    `n` atom locals above the goal's context, plus `q` hypothesis locals: `lt a b`, `le a b` or
    `Path A a b`, with the atoms read back as their locals. -/
def linHypLctx (ops : Ring.ROps) (carrier ltZ leZ : ETm) (n : Nat) :
    Nat → List (Name × Linarith.Hyp) → List LocalEntry → List LocalEntry
  | _, [], acc => acc
  | q, (h, hy) :: rest, acc =>
      let S := 2 + n + q
      let atomT (i : Nat) : ETm := .lvar (q + n - 1 - i)
      let a := Ring.rtmToETm ops atomT S hy.lhs
      let b := Ring.rtmToETm ops atomT S hy.rhs
      let wrap (t : ETm) : ETm := if hy.el then .unOp .el t else t
      let ty : ETm := match hy.rel with
        | .lt => wrap (.binOp .app (.binOp .app (ltZ.tshift 0 S) a) b)
        | .le => wrap (.binOp .app (.binOp .app (leZ.tshift 0 S) a) b)
        | .eq => .pathP ['_'] ((carrier.tshift 0 S).dshift 0 1) a b
      linHypLctx ops carrier ltZ leZ n (q + 1) rest ({ name := h, ty } :: acc)

/-- `pf`, whose locals are `entries` above the goal's context, the innermost first, applied to their
    values, which live in the goal's context. A local marked `true` stays bound, by a beta-redex;
    any other is replaced by its value. -/
def bindCertificate (pf : ETm) (entries : List (LocalEntry × ETm × Bool)) : ETm :=
  let rec go (body : ETm) (args : List ETm) : List (LocalEntry × ETm × Bool) → ETm
    | [] => args.foldl (fun f a => .binOp .app f a) body
    | (e, v, true) :: outer => go (.lam e.name e.ty body) (v :: args) outer
    | (_, v, false) :: outer => go (body.tsubst1 0 (v.tshift 0 outer.length)) args outer
  go pf [] entries

/-- The goal of `linarith`: one of the certificate goals, or an equation (two of them). -/
inductive LinGoal where
  | one (g : Linarith.Goal)
  | eq (t s : Ring.RTm)

/-- Execute one tactic on the top goal `g`, returning `(st', newSubgoals)`. -/
def runOneTactic
    (elabTermFn : List Name → List ECof → List LocalEntry → ElabState → SurfaceExpr → Option ETm →
      Except SurfaceElabErr (ElabState × ETm × ETm))
    (ctx : TacticCtx) (st : ElabState) (g : OpenGoal) (tac : SurfaceTactic) :
    Except SurfaceElabErr (ElabState × List OpenGoal) := do
  let g := { g with target := ← ctx.zonk st g.target }
  let st ← match tac with
    | .exact _ | .refine _ | .apply _ => pure st
    | _ => do let (st1, _) ← ctx.whnfShape st g.lctx g.target; pure st1
  let g := { g with target := ← ctx.zonk st g.target }
  match tac with
  -- `runTactics` reads a position itself.
  | .at _ => .ok (st, [g])
  | .intro xs =>
      let (st1, g1) ← runIntroList ctx st g xs
      .ok (st1, [g1])
  | .introDim i =>
      match ← ctx.whnf st g.lctx g.target with
      | .pathP _ A _ _ =>
          let (st1, m, g1) :=
            mkChildGoal ctx st (i :: g.dctx) (g.Φ.map (·.dshift 0 1)) (dshiftGoalLctx g.lctx) A
          .ok (solveMetaEntry st1 g.metaId (.plam i m), [g1])
      | _ => .error (tacFail ctx st g ['i', 'n', 't', 'r', 'o'])
  | .exact e =>
      let (st1, tm, _) ← elabTermFn g.dctx g.Φ g.lctx st e (some g.target)
      let st2 ← ctx.drain st1
      .ok (solveMetaEntry st2 g.metaId tm, [])
  | .refine e =>
      let prevAllow := st.allowHoles
      let prevRec := st.recordedGoals
      let stPrep := { st with allowHoles := true, recordedGoals := [] }
      let (st1, tm, _) ← elabTermFn g.dctx g.Φ g.lctx stPrep e (some g.target)
      let st2 ← ctx.drain st1
      let newHoles := st2.recordedGoals.reverse.filter fun hg =>
        match lookupMeta st2 hg.metaId with
        | some m => m.sol.isNone
        | none => false
      let st3 := { st2 with allowHoles := prevAllow, recordedGoals := prevRec }
      let solved := solveMetaEntry st3 g.metaId tm
      let zonkedHoles ← newHoles.mapM fun hg => do
        return { hg with target := ← ctx.zonk solved hg.target }
      .ok (solved, zonkedHoles)
  | .apply e =>
      let (st1, f', fTy) ← elabTermFn g.dctx g.Φ g.lctx st e none
      let (st2, applied, subs) ← applyPeel ctx.fuel ctx g st1 f' fTy []
      .ok (solveMetaEntry st2 g.metaId applied, subs)
  | .rfl =>
      match ← ctx.whnf st g.lctx g.target with
      | .pathP _ _ a0 a1 =>
          let st1 ← ctx.unify g.dctx.length g.Φ g.lctx st a0 a1
          let a0Z ← ctx.zonk st1 a0
          .ok (solveMetaEntry st1 g.metaId (.plam ['_'] (a0Z.dshift 0 1)), [])
      | .id _ a0 a1 =>
          let st1 ← ctx.unify g.dctx.length g.Φ g.lctx st a0 a1
          let a0Z ← ctx.zonk st1 a0
          .ok (solveMetaEntry st1 g.metaId (eReflId a0Z), [])
      | _ => .error (tacFail ctx st g ['r', 'f', 'l'])
  | .sym =>
      match ← ctx.whnf st g.lctx g.target with
      | .pathP _ A a0 a1 =>
          let A0 := A.dsubst1 0 .zero
          let revTy := .pathP ['_'] (A0.dshift 0 1) a1 a0
          let (st1, g1Meta, g1) := mkChildGoal ctx st g.dctx g.Φ g.lctx revTy
          let g1Ann : ETm := .binOp .ann g1Meta revTy
          let iNm := pickFreshTacDim g.dctx
          let jNm := pickFreshTacDim (iNm :: g.dctx)
          let φi : ECof := .or (.eq (.var 0) .zero) (.eq (.var 0) .one)
          let tube : ETm :=
            .split (.eq (.var 1) .zero) (.papp (g1Ann.dshift 0 2) (.var 0))
                   (.eq (.var 1) .one) (a1.dshift 0 2)
          let pf : ETm :=
            .plam iNm (.hcom (A0.dshift 0 1) .zero .one φi jNm tube (a1.dshift 0 1))
          .ok (solveMetaEntry st1 g.metaId pf, [g1])
      | .id A a0 a1 =>
          let revTy := .id A a1 a0
          let (st1, g1Meta, g1) := mkChildGoal ctx st g.dctx g.Φ g.lctx revTy
          let g1Ann : ETm := .binOp .ann g1Meta revTy
          let C := .id (A.tshift 0 2) (.lvar 1) (a1.tshift 0 2)
          let yNm := pickFreshTacTerm 'y' ctx g
          let pNm := pickFreshTacTerm 'p' ctx g [yNm]
          let pf : ETm := .idRec yNm pNm C A a1 (eReflId a1) g1Ann
          .ok (solveMetaEntry st1 g.metaId pf, [g1])
      | _ => .error (tacFail ctx st g ['s', 'y', 'm'])
  | .trans midExpr =>
      match ← ctx.whnf st g.lctx g.target with
      | .pathP _ A a0 a1 =>
          let A0 := A.dsubst1 0 .zero
          let (st1, mid, _) ← elabTermFn g.dctx g.Φ g.lctx st midExpr (some A0)
          let ty1 := .pathP ['_'] (A0.dshift 0 1) a0 mid
          let ty2 := .pathP ['_'] (A0.dshift 0 1) mid a1
          let (st2, g1Meta, g1) := mkChildGoal ctx st1 g.dctx g.Φ g.lctx ty1
          let (st3, g2Meta, g2) := mkChildGoal ctx st2 g.dctx g.Φ g.lctx ty2
          let g1Ann : ETm := .binOp .ann g1Meta ty1
          let g2Ann : ETm := .binOp .ann g2Meta ty2
          let iNm := pickFreshTacDim g.dctx
          let jNm := pickFreshTacDim (iNm :: g.dctx)
          let φi : ECof := .or (.eq (.var 0) .zero) (.eq (.var 0) .one)
          let tube : ETm :=
            .split (.eq (.var 1) .zero) (a0.dshift 0 2)
                   (.eq (.var 1) .one) (.papp (g2Ann.dshift 0 2) (.var 0))
          let pf : ETm :=
            .plam iNm (.hcom (A0.dshift 0 1) .zero .one φi jNm tube (.papp (g1Ann.dshift 0 1) (.var 0)))
          .ok (solveMetaEntry st3 g.metaId pf, [g1, g2])
      | .id A a0 a1 =>
          let (st1, mid, _) ← elabTermFn g.dctx g.Φ g.lctx st midExpr (some A)
          let ty1 := .id A a0 mid
          let ty2 := .id A mid a1
          let (st2, g1Meta, g1) := mkChildGoal ctx st1 g.dctx g.Φ g.lctx ty1
          let (st3, g2Meta, g2) := mkChildGoal ctx st2 g.dctx g.Φ g.lctx ty2
          let g2Ann : ETm := .binOp .ann g2Meta ty2
          let C := .id (A.tshift 0 2) (a0.tshift 0 2) (.lvar 1)
          let yNm := pickFreshTacTerm 'y' ctx g
          let pNm := pickFreshTacTerm 'p' ctx g [yNm]
          let pf : ETm := .idRec yNm pNm C A mid g1Meta g2Ann
          .ok (solveMetaEntry st3 g.metaId pf, [g1, g2])
      | _ => .error (tacFail ctx st g ['t', 'r', 'a', 'n', 's'])
  | .ap fnExpr =>
      match ← ctx.whnf st g.lctx g.target with
      | .pathP _ _ lhs rhs =>
          let (st1, f', fTy) ← elabTermFn g.dctx g.Φ g.lctx st fnExpr none
          let (st1, fTyW) ← ctx.whnfShape st1 g.lctx fTy
          match fTyW with
          | .pi _ _ A _ =>
              let (st2, xMeta) := freshMeta st1 g.dctx.length g.Φ g.lctx.length (some A)
              let (st3, yMeta) := freshMeta st2 g.dctx.length g.Φ g.lctx.length (some A)
              let st4 ← ctx.unify g.dctx.length g.Φ g.lctx st3 (.binOp .app f' xMeta) lhs
              let st5 ← ctx.unify g.dctx.length g.Φ g.lctx st4 (.binOp .app f' yMeta) rhs
              let st6 ← ctx.drainGuess st5
              let AZ ← ctx.zonk st6 A
              let xZ ← ctx.zonk st6 xMeta
              let yZ ← ctx.zonk st6 yMeta
              let subTy := .pathP ['_'] (AZ.dshift 0 1) xZ yZ
              let (st7, g1Meta, g1) := mkChildGoal ctx st6 g.dctx g.Φ g.lctx subTy
              let g1Ann : ETm := .binOp .ann g1Meta subTy
              let iNm := pickFreshTacDim g.dctx
              let pf : ETm := .plam iNm (.binOp .app (f'.dshift 0 1) (.papp (g1Ann.dshift 0 1) (.var 0)))
              .ok (solveMetaEntry st7 g.metaId pf, [g1])
          | _ => .error (tacFail ctx st1 g ['a', 'p'])
      | .id B lhs rhs =>
          let (st1, f', fTy) ← elabTermFn g.dctx g.Φ g.lctx st fnExpr none
          let (st1, fTyW) ← ctx.whnfShape st1 g.lctx fTy
          match fTyW with
          | .pi _ _ A _ =>
              let (st2, xMeta) := freshMeta st1 g.dctx.length g.Φ g.lctx.length (some A)
              let (st3, yMeta) := freshMeta st2 g.dctx.length g.Φ g.lctx.length (some A)
              let st4 ← ctx.unify g.dctx.length g.Φ g.lctx st3 (.binOp .app f' xMeta) lhs
              let st5 ← ctx.unify g.dctx.length g.Φ g.lctx st4 (.binOp .app f' yMeta) rhs
              let st6 ← ctx.drainGuess st5
              let AZ ← ctx.zonk st6 A
              let BZ ← ctx.zonk st6 B
              let fZ ← ctx.zonk st6 f'
              let xZ ← ctx.zonk st6 xMeta
              let yZ ← ctx.zonk st6 yMeta
              let subTy := .id AZ xZ yZ
              let (st7, g1Meta, g1) := mkChildGoal ctx st6 g.dctx g.Φ g.lctx subTy
              let g1Ann : ETm := .binOp .ann g1Meta subTy
              let fx := ETm.binOp .app fZ xZ
              let C := .id (BZ.tshift 0 2) (fx.tshift 0 2) (.binOp .app (fZ.tshift 0 2) (.lvar 1))
              let yNm := pickFreshTacTerm 'y' ctx g
              let pNm := pickFreshTacTerm 'p' ctx g [yNm]
              let pf : ETm := .idRec yNm pNm C AZ xZ (eReflId fx) g1Ann
              .ok (solveMetaEntry st7 g.metaId pf, [g1])
          | _ => .error (tacFail ctx st1 g ['a', 'p'])
      | _ => .error (tacFail ctx st g ['a', 'p'])
  | .splitGoal =>
      match ← ctx.whnf st g.lctx g.target with
      | .sigma _ A B =>
          let (st1, g1Meta, g1) := mkChildGoal ctx st g.dctx g.Φ g.lctx A
          let (st2, g2Meta, g2) := mkChildGoal ctx st1 g.dctx g.Φ g.lctx (B.tsubst1 0 g1Meta)
          .ok (solveMetaEntry st2 g.metaId (.binOp .pair g1Meta g2Meta), [g1, g2])
      | _ => .error (tacFail ctx st g ['s', 'p', 'l', 'i', 't'])
  | .cases x | .induction x =>
      match lookupLocalInGoal x g.lctx with
      | none => .error (tacFail ctx st g ['c', 'a', 's', 'e', 's'])
      | some (idx, le) =>
          let (st, scTyW) ← ctx.whnfShape st g.lctx (le.ty.tshift 0 (idx + 1))
          let g := { g with target := ← ctx.zonk st g.target }
          let C := g.target.abstractVar 0 idx
          let mVar := pickFreshGenName freshMotiveName g.lctx ctx.globals (ctx.decl :: g.dctx ++ etmBinderNames C)
          let Cb := st.motiveAt C scTyW
          match scTyW with
          | .leaf .empty =>
              .ok (solveMetaEntry st g.metaId (.emptyRec mVar C (.lvar idx)), [])
          | .leaf .bool =>
              let (st1, m0, g0) := mkChildGoal ctx st g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .true))
              let (st2, m1, g1) := mkChildGoal ctx st1 g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .false))
              .ok (solveMetaEntry st2 g.metaId (.boolRec mVar C (.lvar idx) m0 m1), [g0, g1])
          | .leaf .nat =>
              let ihNm := pickReadableTermBinder ['i', 'h'] ctx g [x]
              let (st1, mz, gz) := mkChildGoal ctx st g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .zero))
              let stepCtx := { name := ihNm, ty := C } :: { name := x, ty := .leaf .nat } :: g.lctx
              let stepTy := (C.tshift 1 2).tsubst1 0 (.unOp .succ (.lvar 1))
              let (st2, ms, gs) := mkChildGoal ctx st1 g.dctx g.Φ stepCtx stepTy
              .ok (solveMetaEntry st2 g.metaId (.natRec mVar C mz x ihNm ms (.lvar idx)), [gz, gs])
          | .binOp .sum A B =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let bNm := pickReadableTermBinder ['b'] ctx g
              let lctxA := { name := aNm, ty := A } :: g.lctx
              let tyA := (Cb.tshift 1 1).tsubst1 0 (.unOp .inl (.lvar 0))
              let lctxB := { name := bNm, ty := B } :: g.lctx
              let tyB := (Cb.tshift 1 1).tsubst1 0 (.unOp .inr (.lvar 0))
              let (st1, mu, gu) := mkChildGoal ctx st g.dctx g.Φ lctxA tyA
              let (st2, mv, gv) := mkChildGoal ctx st1 g.dctx g.Φ lctxB tyB
              .ok (solveMetaEntry st2 g.metaId (.sumRec mVar C aNm mu bNm mv (.lvar idx)), [gu, gv])
          | .unOp .list A =>
              let hNm := pickReadableTermBinder ['h'] ctx g [x]
              let ihNm := pickReadableTermBinder ['i', 'h'] ctx g [x, hNm]
              let (st1, mz, gz) := mkChildGoal ctx st g.dctx g.Φ g.lctx (Cb.tsubst1 0 (.leaf .nil))
              let stepCtx :=
                { name := ihNm, ty := Cb.tshift 1 1 } ::
                { name := x, ty := .unOp .list (A.tshift 0 1) } ::
                { name := hNm, ty := A } :: g.lctx
              let stepTy := (Cb.tshift 1 3).tsubst1 0 (.binOp .cons (.lvar 2) (.lvar 1))
              let (st2, mc, gc) := mkChildGoal ctx st1 g.dctx g.Φ stepCtx stepTy
              .ok (solveMetaEntry st2 g.metaId (.listRec mVar C mz hNm x ihNm mc (.lvar idx)), [gz, gc])
          | .leaf .s1 =>
              let iNm := pickReadableDimBinder ['i'] g
              let (st1, mb, gb) := mkChildGoal ctx st g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .base))
              let loopTy := (C.dshift 0 1).tsubst1 0 (.loop (.var 0))
              let (st2, ml, gl) :=
                mkChildGoal ctx st1 (iNm :: g.dctx) (g.Φ.map (·.dshift 0 1)) (dshiftGoalLctx g.lctx) loopTy
              .ok (solveMetaEntry st2 g.metaId (.s1Rec mVar C mb iNm ml (.lvar idx)), [gb, gl])
          | .unOp .trunc A =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let (st1, mf, gf) :=
                mkChildGoal ctx st g.dctx g.Φ ({ name := aNm, ty := A } :: g.lctx) (eInTruncSub Cb)
              let (st2, msq, gsq) :=
                mkChildGoal ctx st1 g.dctx g.Φ g.lctx (eTruncSqTy A Cb)
              .ok (solveMetaEntry st2 g.metaId (.truncRec mVar C aNm mf msq (.lvar idx)), [gf, gsq])
          | .quot A _ _ R =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let (st1, mf, gf) :=
                mkChildGoal ctx st g.dctx g.Φ ({ name := aNm, ty := A } :: g.lctx) (eQuotInSub Cb)
              let (st2, meq, geq) :=
                mkChildGoal ctx st1 g.dctx g.Φ g.lctx (eQuotEqTy A R Cb mf)
              let (st3, mtr, gtr) :=
                mkChildGoal ctx st2 g.dctx g.Φ g.lctx (eQuotSetTy A R Cb)
              .ok (solveMetaEntry st3 g.metaId (.quotRec mVar C aNm mf meq mtr (.lvar idx)), [gf, geq, gtr])
          | .pushout A B C0 f gP =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let bNm := pickReadableTermBinder ['b'] ctx g
              let cNm := pickReadableTermBinder ['c'] ctx g
              let iNm := pickReadableDimBinder ['i'] g
              let (st1, mfl, gfl) :=
                mkChildGoal ctx st g.dctx g.Φ ({ name := aNm, ty := A } :: g.lctx) (eInlPSub Cb)
              let (st2, mfr, gfr) :=
                mkChildGoal ctx st1 g.dctx g.Φ ({ name := bNm, ty := B } :: g.lctx) (eInrPSub Cb)
              let glueCtx := { name := cNm, ty := C0.dshift 0 1 } :: dshiftGoalLctx g.lctx
              let (st3, mfg, gfg) :=
                mkChildGoal ctx st2 (iNm :: g.dctx) (g.Φ.map (·.dshift 0 1)) glueCtx (eGluePSub f gP Cb)
              .ok (solveMetaEntry st3 g.metaId
                (.pushoutRec mVar C aNm mfl bNm mfr cNm iNm mfg (.lvar idx)), [gfl, gfr, gfg])
          | _ => .error (tacFail ctx st g ['c', 'a', 's', 'e', 's'])
  | .rewrite rev pExpr =>
      let (st1, p', pTy) ← elabTermFn g.dctx g.Φ g.lctx st pExpr none
      let (st1, pTyW) ← ctx.whnfShape st1 g.lctx pTy
      let qual := qualifyGlobalRefs ctx.globals ctx.mod ctx.impMods
      let pZ := qual (← ctx.zonk st1 p')
      let targZ := qual (← ctx.zonk st1 g.target)
      match pTyW with
      | .pathP _ _ a b =>
          let aZ := qual (← ctx.zonk st1 a)
          let bZ := qual (← ctx.zonk st1 b)
          let fromTm := if rev then bZ else aZ
          let toTm := if rev then aZ else bZ
          let targZ := ctx.unfoldToSee st1.annotate fromTm targZ
          let rStart : EDim := if rev then .zero else .one
          let rEnd : EDim := if rev then .one else .zero
          -- HoTT / No-UIP guard: rewriting by a self-loop `p : a = a` when `p` occurs in the goal
          -- cannot produce a well-typed cubical family without UIP/K!
          if fromTm == toTm && containsSubterm pZ targZ then
            .error (.rewriteMotiveIllTyped ctx.mod ctx.decl ctx.span)
          else
            let (fam, hits) := buildRewriteFamily fromTm pZ targZ
            if hits == 0 then
              .error (.rewriteMotiveIllTyped ctx.mod ctx.decl ctx.span)
            else
              let (nextTarget, _) := replaceSubterm 0 0 fromTm toTm targZ
              let (st2, g1Meta, g1) := mkChildGoal ctx st1 g.dctx g.Φ g.lctx nextTarget
              let rwNm := pickFreshTacDim g.dctx (etmBinderNames fam)
              let pf : ETm := .coe rwNm fam rStart rEnd g1Meta
              .ok (solveMetaEntry st2 g.metaId pf, [g1])
      | .id A a b =>
          let AZ := qual (← ctx.zonk st1 A)
          let aZ := qual (← ctx.zonk st1 a)
          let bZ := qual (← ctx.zonk st1 b)
          let fromTm := if rev then bZ else aZ
          let toTm := if rev then aZ else bZ
          let targZ := ctx.unfoldToSee st1.annotate fromTm targZ
          -- HoTT / No-UIP guard: rewriting by a self-loop `p : Id A a a` when `p` occurs in the
          -- goal cannot form a valid `idRec` motive without UIP/K!
          if fromTm == toTm && containsSubterm pZ targZ then
            .error (.rewriteMotiveIllTyped ctx.mod ctx.decl ctx.span)
          else
            let (motiveC, hits) :=
              replaceSubterm 0 0 (fromTm.tshift 0 2) (.lvar 1) (targZ.tshift 0 2)
            if hits == 0 then
              .error (.rewriteMotiveIllTyped ctx.mod ctx.decl ctx.span)
            else
              let (nextTarget, _) := replaceSubterm 0 0 fromTm toTm targZ
              let (st2, g1Meta, g1) := mkChildGoal ctx st1 g.dctx g.Φ g.lctx nextTarget
              let exM := etmBinderNames motiveC
              let yNm := pickFreshTacTerm 'y' ctx g exM
              let pNm := pickFreshTacTerm 'p' ctx g (yNm :: exM)
              let pf : ETm :=
                if rev then
                  -- `rewrite <- p` (`b ↦ a`): direct `idRec` along `p : Id A a b` (strict β on `reflId`)
                  .idRec yNm pNm motiveC AZ aZ g1Meta pZ
                else
                  -- `rewrite p` (`a ↦ b`): invert `p` to `Id A b a`, then eliminate via `idRec` (strict β on `reflId`)
                  let symC := .id (AZ.tshift 0 2) (.lvar 1) (aZ.tshift 0 2)
                  let syNm := pickFreshTacTerm 'y' ctx g
                  let spNm := pickFreshTacTerm 'p' ctx g [syNm]
                  let symP := ETm.idRec syNm spNm symC AZ aZ (eReflId aZ) pZ
                  .idRec yNm pNm motiveC AZ bZ g1Meta symP
              .ok (solveMetaEntry st2 g.metaId pf, [g1])
      | _ => .error (tacFail ctx st1 g ['r', 'e', 'w', 'r', 'i', 't', 'e'])
  | .ring cExpr hypExprs =>
      let ringFail (st' : ElabState) (r : RingFailure) : SurfaceElabErr :=
        .ringFailed ctx.mod ctx.decl ctx.span r
          (some (etmToCoreExprDisplay st' g.dctx (g.lctx.map (·.name)) g.target))
      let qual := qualifyGlobalRefs ctx.globals ctx.mod ctx.impMods
      if (lookupGlobalQual ctx.globals ctx.mod ctx.impMods Ring.lemmaModule Ring.RLem.refl.name).isNone then
        throw (ringFail st .lemmasNotImported)
      let (st, targW) ← ctx.whnfShape st g.lctx g.target
      match targW with
      | .pathP _ A lhs rhs =>
          let A0 := A.dsubst1 0 .zero
          if !(A == A0.dshift 0 1) then throw (ringFail st .notEquation)
          let (st1, cTm, cTy) ← elabTermFn g.dctx g.Φ g.lctx st cExpr none
          let cTyZ := qual (← ctx.zonk st1 cTy)
          -- The structure's type is `IsCommutativeRing {A} plus mult z o neg` (or
          -- `IsDecField {A} plus mult z o neg inv`), or its `El` when the carrier argument is a
          -- code; the carrier type of the equation is then `El A`.
          let (spine, isEl) := match cTyZ with
            | .unOp .el sp => (sp, true)
            | sp => (sp, false)
          match ringStructOf spine with
          | none => .error (ringFail st1 .notCommRing)
          | some (carrierArg, pl, mu, ze, on, ng, inv?) =>
              if inv?.isNone && !hypExprs.isEmpty then throw (ringFail st1 .hypsNeedField)
              if inv?.isSome && (lookupGlobalQual ctx.globals ctx.mod ctx.impMods Ring.fieldModule
                  Ring.fieldInvR).isNone then
                throw (ringFail st1 .fieldLemmasNotImported)
              let carrier := if isEl then .unOp .el carrierArg else carrierArg
              -- The unifier leaves a pair without metavariables to the kernel, so `Bool` against
              -- `El Q` unifies here; two carriers of different shapes are refused first, so that
              -- the diagnostic names the cause. Any other mismatch is still the kernel's to find.
              let shapeA ← ctx.whnf st1 g.lctx A0
              let shapeC ← ctx.whnf st1 g.lctx carrier
              match ringTypeShape shapeA, ringTypeShape shapeC with
              | some k1, some k2 => if k1 != k2 then throw (ringFail st1 .notEquation)
              | _, _ => pure ()
              match ctx.unify g.dctx.length g.Φ g.lctx st1 A0 carrier with
              | .error _ => .error (ringFail st1 .notEquation)
              | .ok st2 => do
                  let z (st' : ElabState) (t : ETm) : Except SurfaceElabErr ETm := do
                    return qual (← ctx.zonk st' t)
                  let ops0 : Ring.ROps :=
                    { plus := ← z st2 pl, mult := ← z st2 mu, zero := ← z st2 ze, one := ← z st2 on,
                      neg := ← z st2 ng }
                  let carrierZ ← z st2 carrier
                  let invZ? ← match inv? with
                    | some iv => do pure (some (← z st2 iv))
                    | none => pure none
                  -- On a field the ring lemmas take `F.toIsCommutativeRing`.
                  let (st2, ringTm, ringTy) ← match inv? with
                    | none => pure (st2, cTm, cTyZ)
                    | some _ => do
                        let (s, t, ty) ← elabTermFn g.dctx g.Φ g.lctx st2 (.proj cExpr ringToCRing) none
                        pure (s, t, qual (← ctx.zonk s ty))
                  -- Each hypothesis must have type `Path A t z -> Empty`; keep `(proof, t)`.
                  let (st2, hyps) ← hypExprs.foldlM (init := (st2, ([] : List (ETm × ETm))))
                    fun (acc : ElabState × List (ETm × ETm)) (hExpr : SurfaceExpr) => do
                      let (s, hs) := acc
                      let (s, hTm, hTy) ← elabTermFn g.dctx g.Φ g.lctx s hExpr none
                      let hTyZ ← z s hTy
                      let bad := ringFail s (.badHypothesis (hs.length + 1)
                        (etmToCoreExprDisplay s g.dctx (g.lctx.map (·.name)) hTyZ))
                      match ← ctx.whnf s g.lctx hTyZ with
                      | .pi _ x dom cod =>
                          match ← ctx.whnf s ({ name := x, ty := dom } :: g.lctx) cod, ← ctx.whnf s g.lctx dom with
                          | .leaf .empty, .pathP _ Ah t zz =>
                              -- Compared up to weak head normal form, not unified: the unifier
                              -- leaves a pair without metavariables to the kernel, which would
                              -- accept `one` for `z` or `Bool` for `A` here.
                              let same (a b : ETm) : Except SurfaceElabErr Bool := do
                                if a == b then return true
                                return (← ctx.whnf s g.lctx a) == (← ctx.whnf s g.lctx b)
                              let Ah0 := Ah.dsubst1 0 .zero
                              if !(Ah == Ah0.dshift 0 1) then throw bad
                              if !(← same (← z s Ah0) carrierZ) then throw bad
                              if !(← same (← z s zz) ops0.zero) then throw bad
                              pure (s, hs ++ [(← z s hTm, ← z s t)])
                          | _, _ => throw bad
                      | _ => throw bad
                  let lhsZ ← z st2 lhs
                  let rhsZ ← z st2 rhs
                  -- The sides and the hypothesis bases with the `let`-bound locals unfolded
                  -- (issue #427), so that a name and its value are one atom; `changed` when any is.
                  let zeta (t : ETm) : Except SurfaceElabErr (ETm × Bool) := do
                    match zetaLetLocals g.lctx t with
                    | (t', true) => pure (← z st2 t', true)
                    | (_, false) => pure (t, false)
                  let (lhsU, c1) ← zeta lhsZ
                  let (rhsU, c2) ← zeta rhsZ
                  let (basesU, c3) ← hyps.foldlM (init := (([] : List ETm), false))
                      fun (acc : List ETm × Bool) (h : ETm × ETm) => do
                    let (_, t) := h
                    let (t', c) ← zeta t
                    pure (acc.1 ++ [t'], acc.2 || c)
                  let changed := c1 || c2 || c3
                  match ringOpExpr g.lctx ops0.plus, ringOpExpr g.lctx ops0.mult, ringOpExpr g.lctx ops0.neg,
                      ringOpExpr g.lctx ops0.zero, ringOpExpr g.lctx ops0.one,
                      (match invZ? with | some iv => (ringOpExpr g.lctx iv).map some | none => some none) with
                  | some plusE, some multE, some negE, some zeroE, some oneE, some invE? =>
                      let cNm := pickFreshTacTerm 'r' ctx g
                      let fNm := pickFreshTacTerm 'r' ctx g [cNm]
                      let run (lhsZ rhsZ : ETm) (bases opq : List ETm) :
                          RingSetup × List Name × List Name × Option SurfaceExpr :=
                        let s := ringAttempt ops0 invZ? lhsZ rhsZ bases opq
                        let xs := ringAtomNames ctx g s.atoms.length [cNm, fNm]
                        let hNms := ringAtomNames ctx g s.pairs.length ([cNm, fNm] ++ xs)
                        let env := ringEnv s cNm fNm xs hNms plusE multE negE zeroE oneE invE?
                        (s, xs, hNms, env.proveEq s.lhs s.rhs)
                      -- A compound hypothesis base `t` stays an atom only on a second try, so that
                      -- an identity that needs `t` expanded elsewhere still closes on the first.
                      let attempt (lhsZ rhsZ : ETm) (bases : List ETm) :
                          RingSetup × List Name × List Name × Option SurfaceExpr :=
                        let first := run lhsZ rhsZ bases []
                        match first.2.2.2 with
                        | some _ => first
                        | none => if bases.isEmpty then first else run lhsZ rhsZ bases bases
                      -- The `let`-bound locals are unfolded only when the identity does not close
                      -- as written, so that such an identity keeps its proof.
                      let basesW : List ETm := hyps.map fun (h : ETm × ETm) => h.2
                      let asWritten := attempt lhsZ rhsZ basesW
                      let (bases, (s, xs, hNms, pf?)) :
                          List ETm × RingSetup × List Name × List Name × Option SurfaceExpr :=
                        match asWritten.2.2.2 with
                        | none => if changed then (basesU, attempt lhsU rhsU basesU) else (basesW, asWritten)
                        | some _ => (basesW, asWritten)
                      match pf? with
                      | none =>
                          match invZ? with
                          | some iv =>
                              let disp (u : ETm) := etmToCoreExprDisplay st2 g.dctx (g.lctx.map (·.name)) u
                              match ringMissingNonzero ops0 iv bases s.atoms s.atoms,
                                  ringCompoundDenominator ops0 iv bases s.atoms with
                              | some u, _ => .error (ringFail st2 (.missingNonzero (disp u)))
                              | none, some u => .error (ringFail st2 (.compoundDenominator (disp u)))
                              | none, none => .error (ringFail st2 .notIdentity)
                          | none => .error (ringFail st2 .notIdentity)
                      | some pfExpr =>
                          let n := s.atoms.length
                          let k := s.pairs.length
                          let nb := if invZ?.isSome then 1 else 0
                          let T := 1 + nb + n + k
                          let ops := { ops0 with opaques := s.opaques }
                          let atomT (i : Nat) : ETm :=
                            match ringFindPair s.pairs 0 (·.2 == i), invZ? with
                            | some (b, _, _), some iv => .binOp .app (iv.tshift 0 T) (.lvar (k + n - 1 - b))
                            | _, _ => .lvar (k + n - 1 - i)
                          let lctxC : List LocalEntry := { name := cNm, ty := ringTy } :: g.lctx
                          let lctxF : List LocalEntry :=
                            if invZ?.isSome then { name := fNm, ty := cTyZ.tshift 0 1 } :: lctxC else lctxC
                          let lctxX := ringAtomLctx carrierZ nb xs lctxF
                          let lctx' := ringHypLctx carrierZ ops.zero (1 + nb) n 0
                            (hNms.zip (s.pairs.map (·.1))) lctxX
                          let expected : ETm :=
                            .pathP ['_'] ((carrierZ.tshift 0 T).dshift 0 1)
                              (Ring.rtmToETm ops atomT T s.lhs) (Ring.rtmToETm ops atomT T s.rhs)
                          let (st3, pf, _) ← elabTermFn g.dctx g.Φ lctx' st2 pfExpr (some expected)
                          let st4 ← ctx.drainGuess st3
                          let pfZ ← ctx.zonk st4 pf
                          if !(unsolvedMetasIn st4 pfZ).isEmpty then
                            throw (tacFail ctx st4 g ['r', 'i', 'n', 'g'])
                          let fVals ← if invZ?.isSome then do pure [← ctx.zonk st4 cTm] else pure []
                          let hVals := s.pairHyp.map fun j => (hyps.getD j (.leaf .unit, .leaf .unit)).1
                          let ringZ ← ctx.zonk st4 ringTm
                          let out := (ringSubstAtoms pfZ 0 (fVals ++ s.atoms ++ hVals)).tsubst1 0 ringZ
                          .ok (solveMetaEntry st4 g.metaId out, [])
                  | _, _, _, _, _, _ => .error (ringFail st2 .opsUnsupported)
      | _ => .error (ringFail st .notEquation)

  | .linarith ofExpr hypExprs =>
      let linFail (st' : ElabState) (r : LinarithFailure) : SurfaceElabErr :=
        .linarithFailed ctx.mod ctx.decl ctx.span r
          (some (etmToCoreExprDisplay st' g.dctx (g.lctx.map (·.name)) g.target))
      let qual := qualifyGlobalRefs ctx.globals ctx.mod ctx.impMods
      if (lookupGlobalQual ctx.globals ctx.mod ctx.impMods Linarith.lemmaModule Linarith.LLem.irrefl.name).isNone
          || (lookupGlobalQual ctx.globals ctx.mod ctx.impMods Ring.lemmaModule Ring.RLem.refl.name).isNone then
        throw (linFail st .lemmasNotImported)
      let z (st' : ElabState) (t : ETm) : Except SurfaceElabErr ETm := do
        return qual (← ctx.zonk st' t)
      let (st1, ofTm, ofTy) ← elabTermFn g.dctx g.Φ g.lctx st ofExpr none
      let ofTyZ ← z st1 ofTy
      let (spine, isEl) := match ofTyZ with
        | .unOp .el sp => (sp, true)
        | sp => (sp, false)
      match linStructOf spine with
      | none => .error (linFail st1 .notOrderedField)
      | some (carrierArg, ops1, iv, le, lt) => do
          let carrier := if isEl then .unOp .el carrierArg else carrierArg
          let ops0 : Ring.ROps :=
            { plus := ← z st1 ops1.plus, mult := ← z st1 ops1.mult, zero := ← z st1 ops1.zero,
              one := ← z st1 ops1.one, neg := ← z st1 ops1.neg }
          let carrierZ ← z st1 carrier
          let invZ ← z st1 iv
          let leZ ← z st1 le
          let ltZ ← z st1 lt
          -- Compared up to weak head normal form, not unified (as in `ring`).
          let same (s : ElabState) (a b : ETm) : Except SurfaceElabErr Bool := do
            if a == b then return true
            return (← ctx.whnf s g.lctx a) == (← ctx.whnf s g.lctx b)
          -- `lt a b`, `le a b` or `Path A a b` over the carrier.
          -- An order into a universe of codes appears as `El (lt a b)`; the flag records it.
          let classify1 (s : ElabState) (ty : ETm) : Except SurfaceElabErr (Option (Linarith.Rel × ETm × ETm × Bool)) := do
            let (core, el) := match ty with
              | .unOp .el t => (t, true)
              | t => (t, false)
            match linRel2 ltZ core, linRel2 leZ core, ty with
            | some (a, b), _, _ => return some (.lt, a, b, el)
            | none, some (a, b), _ => return some (.le, a, b, el)
            | none, none, .pathP _ Ah a b =>
                let Ah0 := Ah.dsubst1 0 .zero
                if Ah == Ah0.dshift 0 1 && (← same s (← z s Ah0) carrierZ) then return some (.eq, a, b, false)
                else return none
            | _, _, _ => return none
          -- A type may name such a relation instead of writing it, as `Pos x` for `lt z x` (#670).
          let classify (s : ElabState) (ty : ETm) := firstUnfolded (ctx.unfoldType? s.annotate) (classify1 s) ctx.fuel ty
          let targZ ← z st1 g.target
          -- A goal that only reduces to `Empty`, such as its code `El (cEmpty l)` under
          -- `truncRecProp isPropEmpty`, is read as `Empty` (issue #428).
          let goalShape ← match targZ with
            | .leaf .empty => pure (some none)
            | _ => do
                match ← classify st1 targZ with
                | some r => pure (some (some r))
                | none =>
                    match ← ctx.whnf st1 g.lctx targZ with
                    | .leaf .empty => pure (some none)
                    | _ => pure none
          let some goalShape := goalShape | throw (linFail st1 .notOrderGoal)
          -- The hypotheses in scope, then the terms passed.
          let inScope ← (List.range g.lctx.length).foldlM (init := ([] : List (ETm × Linarith.Rel × ETm × ETm × Bool)))
            fun acc k => do
              match g.lctx[k]? with
              | some le => do
                  let ty ← z st1 (le.ty.tshift 0 (k + 1))
                  match ← classify st1 ty with
                  | some (r, a, b, el) => pure (acc ++ [(.lvar k, r, a, b, el)])
                  | none => pure acc
              | none => pure acc
          let (st2, named) ← hypExprs.foldlM (init := (st1, ([] : List (ETm × Linarith.Rel × ETm × ETm × Bool))))
            fun (acc : ElabState × List (ETm × Linarith.Rel × ETm × ETm × Bool)) (hExpr : SurfaceExpr) => do
              let (s, hs) := acc
              let (s, hTm, hTy) ← elabTermFn g.dctx g.Φ g.lctx s hExpr none
              let hTyZ ← z s hTy
              match ← classify s hTyZ with
              | some (r, a, b, el) => pure (s, hs ++ [(← z s hTm, r, a, b, el)])
              | none =>
                  throw (linFail s (.badHypothesis (hs.length + 1)
                    (etmToCoreExprDisplay s g.dctx (g.lctx.map (·.name)) hTyZ)))
          let rawHyps := inScope ++ named
          let goalEl := match goalShape with
            | some (_, _, _, el) => el
            | none => false
          -- Read the goal, then the hypotheses, over one atom table, and search for a certificate
          -- of each goal (two for an equation).
          let readSearch (goalShape : Option (Linarith.Rel × ETm × ETm × Bool))
              (rawHyps : List (ETm × Linarith.Rel × ETm × ETm × Bool)) :
              LinGoal × List ETm × List Linarith.Hyp × List Linarith.InvAtom × List Linarith.Goal ×
                List (Option (List Linarith.Fact × List Linarith.RelInfo × List Nat × Nat)) :=
            let (lgoal, atoms) : LinGoal × List ETm := match goalShape with
              | none => (.one .empty, [])
              | some (r, t, s, _) =>
                  let (rt, at1) := Ring.readRTm ops0 [] t
                  let (rs, at2) := Ring.readRTm ops0 at1 s
                  match r with
                  | .lt => (.one (.rel true rt rs), at2)
                  | .le => (.one (.rel false rt rs), at2)
                  | .eq => (.eq rt rs, at2)
            let (hyps, atoms) := rawHyps.foldl (fun (acc : List Linarith.Hyp × List ETm) (_, r, a, b, el) =>
              let (ra, at1) := Ring.readRTm ops0 acc.2 a
              let (rb, at2) := Ring.readRTm ops0 at1 b
              (acc.1 ++ [{ rel := r, lhs := ra, rhs := rb, el }], at2)) ([], atoms)
            -- Numeral inverses: atoms `inv E` with `E` closed and of value at least 2.
            let invs : List Linarith.InvAtom := (atoms.zip (List.range atoms.length)).filterMap fun (t, i) =>
              match t with
              | .binOp .app f e =>
                  if f == invZ then
                    let (re, ats) := Ring.readRTm ops0 [] e
                    match ats, Linarith.closedVal re with
                    | [], some v => if v ≥ 2 then some { atom := i, n := v.toNat, base := re } else none
                    | _, _ => none
                  else none
              | _ => none
            let goals : List Linarith.Goal := match lgoal with
              | .one gl => [gl]
              | .eq t s => [.rel false t s, .rel false s t]
            let certs := goals.map fun gl => Linarith.search hyps gl invs
            (lgoal, atoms, hyps, invs, goals, certs)
          let first := readSearch goalShape rawHyps
          -- Without a certificate, once more with the `let`-bound locals in the sides of the goal
          -- and of each hypothesis unfolded (issue #427), so that a name and its value are one
          -- atom. Only then, so that a goal that closes as written keeps its proof.
          let zeta (t : ETm) : Except SurfaceElabErr (ETm × Bool) := do
            match zetaLetLocals g.lctx t with
            | (t', true) => pure (← z st2 t', true)
            | (_, false) => pure (t, false)
          let (lgoal, atoms, hyps, invs, goals, certs) ← do
            if !first.2.2.2.2.2.any (·.isNone) then pure first
            else
              let (goalShapeU, chG) ← match goalShape with
                | some (r, t, s, el) => do
                    let (t', c1) ← zeta t
                    let (s', c2) ← zeta s
                    pure (some (r, t', s', el), c1 || c2)
                | none => pure (none, false)
              let (rawHypsU, chH) ← rawHyps.foldlM (init := (([] : List (ETm × Linarith.Rel × ETm × ETm × Bool)), false))
                fun acc (h, r, a, b, el) => do
                  let (a', c1) ← zeta a
                  let (b', c2) ← zeta b
                  pure (acc.1 ++ [(h, r, a', b', el)], acc.2 || c1 || c2)
              if chG || chH then pure (readSearch goalShapeU rawHypsU) else pure first
          if certs.any (·.isNone) then
            let onlyNonStrict := match lgoal with
              | .one (.rel true t s) => (Linarith.search hyps (.rel false t s) invs).isSome
              | _ => false
            throw (linFail st2 (.noCertificate onlyNonStrict))
          let used := certs.foldl (fun acc c => match c with
            | some (facts, _, lam, _) =>
                (Linarith.usedHyps facts lam).foldl (fun a i => if a.contains i then a else a ++ [i]) acc
            | none => acc) []
          match ringOpExpr g.lctx ops0.plus, ringOpExpr g.lctx ops0.mult, ringOpExpr g.lctx ops0.neg,
              ringOpExpr g.lctx ops0.zero, ringOpExpr g.lctx ops0.one with
          | some plusE, some multE, some negE, some zeroE, some oneE =>
              let cNm := pickFreshTacTerm 'l' ctx g
              let ofNm := pickFreshTacTerm 'l' ctx g [cNm]
              let n := atoms.length
              let xs := ringAtomNames ctx g n [cNm, ofNm]
              let hNms := ringAtomNames ctx g used.length ([cNm, ofNm] ++ xs)
              let renv : Ring.REnv :=
                { cRef := .var cNm, plusE, multE, negE, zeroE, oneE, atomE := fun i => .var (xs.getD i []) }
              let lenv : Linarith.LEnv :=
                { ring := renv, ofRef := .var ofNm,
                  hypE := fun i => .var (hNms.getD (used.idxOf i) []) }
              let pfs := (goals.zip certs).filterMap fun (gl, c) => match c with
                | some (facts, rels, lam, cc) => lenv.buildProof hyps gl facts rels lam cc
                | none => none
              let pfExpr? : Option SurfaceExpr := match lgoal, pfs with
                | .one _, [p] => some p
                | .eq t s, [p1, p2] => some (lenv.lin .antisym [lenv.tm t, lenv.tm s, p1, p2])
                | _, _ => none
              let some pfExpr := pfExpr? | throw (linFail st2 .proofFailed)
              let m := used.length
              let T := 2 + n + m
              let (st2, ringTm, ringTy) ← do
                let (s, t, ty) ← elabTermFn g.dctx g.Φ g.lctx st2
                  (.app (.qvar Linarith.lemmaModule Linarith.LLem.cring.name) ofExpr) none
                pure (s, t, qual (← ctx.zonk s ty))
              let usedHyps := used.filterMap fun i => hyps[i]?
              let lctxC : List LocalEntry := { name := cNm, ty := ringTy } :: g.lctx
              let lctxF : List LocalEntry := { name := ofNm, ty := ofTyZ.tshift 0 1 } :: lctxC
              let lctxX := ringAtomLctx carrierZ 1 xs lctxF
              let lctx' := linHypLctx ops0 carrierZ ltZ leZ n 0 (hNms.zip usedHyps) lctxX
              let atomT (i : Nat) : ETm := .lvar (m + n - 1 - i)
              let rd (t : Ring.RTm) : ETm := Ring.rtmToETm ops0 atomT T t
              let wrapG (t : ETm) : ETm := if goalEl then .unOp .el t else t
              let expected : ETm := match lgoal with
                | .one .empty => .leaf .empty
                | .one (.rel true t s) => wrapG (.binOp .app (.binOp .app (ltZ.tshift 0 T) (rd t)) (rd s))
                | .one (.rel false t s) => wrapG (.binOp .app (.binOp .app (leZ.tshift 0 T) (rd t)) (rd s))
                | .eq t s => .pathP ['_'] ((carrierZ.tshift 0 T).dshift 0 1) (rd t) (rd s)
              let (st3, pf, _) ← elabTermFn g.dctx g.Φ lctx' st2 pfExpr (some expected)
              let st4 ← ctx.drainGuess st3
              let pfZ ← ctx.zonk st4 pf
              if !(unsolvedMetasIn st4 pfZ).isEmpty then
                throw (linFail st4 .proofFailed)
              let hVals := used.map fun i => (rawHyps.getD i (.leaf .unit, .lt, .leaf .unit, .leaf .unit, false)).1
              let ofZ ← ctx.zonk st4 ofTm
              let ringZ ← ctx.zonk st4 ringTm
              -- The two structures, the atoms and the hypotheses stay bound once each. The proof names
              -- an atom at every step, so substituting it would repeat it hundreds of times, and each
              -- `let` around the tactic reads the whole term again. The inverse of a numeral is
              -- substituted, because its field fact holds of the value and not of a variable.
              let vals := (atoms.zip (List.range n)).map fun (t, i) => (t, !invs.any (·.atom == i))
              let args := [(ringZ, true), (ofZ, true)] ++ vals ++ hVals.map (·, true)
              let out := bindCertificate pfZ (lctx'.zip args.reverse)
              .ok (solveMetaEntry st4 g.metaId out, [])
          | _, _, _, _, _ => .error (linFail st2 .opsUnsupported)

/-- Before a tactic is aimed at the first goal: if a deferred same-head pair mentions the goal's
    own metavariable, try those pairs (Issue #12). A goal they close is dropped, so the tactic
    meets the goal that `--goals` reports once the block's final drain has guessed: after
    `apply foo` with `foo (n : Nat) (h : P n) : P n` against `P zero`, the next goal is `h`. -/
def settleGoals (ctx : TacticCtx) (st : ElabState) :
    List OpenGoal → Except SurfaceElabErr (ElabState × List OpenGoal)
  | [] => .ok (st, [])
  | g :: more =>
      let solved (s : ElabState) : Bool :=
        match lookupMeta s g.metaId with
        | some m => m.sol.isSome
        | none => false
      -- One pair can solve several goals: a goal already solved is dropped even once the
      -- candidate list is empty (PR #277 review, `foo (n m : Nat) (h : P n m)`).
      if solved st then settleGoals ctx st more
      else if st.sameHeadCands.isEmpty then .ok (st, g :: more)
      else do
        let st1 ← ctx.drainFor st [g.metaId]
        if solved st1 then settleGoals ctx st1 more else .ok (st1, g :: more)

/-- Execute a list of tactics sequentially over the active goal stack. -/
def runTactics
    (elabTermFn : List Name → List ECof → List LocalEntry → ElabState → SurfaceExpr → Option ETm →
      Except SurfaceElabErr (ElabState × ETm × ETm))
    (ctx : TacticCtx) (st : ElabState) (goals : List OpenGoal) :
    List SurfaceTactic → Except SurfaceElabErr (ElabState × List OpenGoal)
  | [] => .ok (st, goals)
  -- In a located copy only: errors of the next tactic are at `sp`.
  | .at sp :: rest =>
      runTactics elabTermFn { ctx with span := sp }
        { st with places? := st.places?.map ({ · with cur := sp }) } goals rest
  | tac :: rest => do
      let (st, goals) ← settleGoals ctx st goals
      match goals with
      | [] => .error (.tacticFailed ctx.mod ctx.decl ctx.span ['e', 'x', 't', 'r', 'a'] none)
      | g :: more => do
          let (st1, newSubs) ← runOneTactic elabTermFn ctx st g tac
          runTactics elabTermFn ctx st1 (newSubs ++ more) rest

/-- Run a `by { ... }` block against expected goal type `target`.
    In batch mode (`st.allowHoles = false`), fails if any subgoal remains open;
    in `--goals` inspection mode (`st.allowHoles = true`), records all remaining open
    subgoals in `st.recordedGoals` and returns `rootMeta`. -/
def runTacticBlock
    (elabTermFn : List Name → List ECof → List LocalEntry → ElabState → SurfaceExpr → Option ETm →
      Except SurfaceElabErr (ElabState × ETm × ETm))
    (ctx : TacticCtx) (dctx : List Name) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (tacs : List SurfaceTactic) (target : ETm) :
    Except SurfaceElabErr (ElabState × ETm) := do
  let (st1, rootMeta, rootGoal) := mkChildGoal ctx st dctx Φ lctx target
  let (st2, remGoals) ← runTactics elabTermFn ctx st1 [rootGoal] tacs
  let st3 ← ctx.drainGuess st2
  let openRem := remGoals.filter fun rg =>
    match lookupMeta st3 rg.metaId with
    | some m => m.sol.isNone
    | none => false
  match openRem with
  | [] => .ok (st3, ← ctx.zonk st3 rootMeta)
  | g :: _ =>
      if st3.allowHoles then
        let updated ← openRem.mapM fun rg => do
          return { rg with target := ← ctx.zonk st3 rg.target }
        .ok ({ st3 with recordedGoals := updated.reverse ++ st3.recordedGoals }, rootMeta)
      else
        .error (tacFail ctx st3 g ['b', 'y'])

end Feijoa.Frontend.Surface
