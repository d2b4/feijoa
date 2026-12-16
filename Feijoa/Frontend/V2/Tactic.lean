import Feijoa.Frontend.V2.Unify
import Feijoa.Frontend.V2.RingNorm

/-!
# `V2` Batch Cubical Tactic Engine (`Feijoa.Frontend.V2.Tactic`)

Untrusted total goal-stack tactic interpreter for `by { ... }` blocks (`M5.4`, ADR-15):
- Valid only in `theorem` / `opaque` bodies (`Validate.lean` independently forbids
  `by { ... }` in transparent `def` bodies!).
- Implements all 12 tactics from `docs/design/v2-elaborator.md` §6.4:
  `intro x ...`, `intro <i>`, `exact e`, `refine e`, `apply f`, `rfl`, `sym`,
  `trans m`, `ap f` / `cong f`, `split`, `cases x` / `induction x`, and
  **HoTT-respecting `rewrite p` / `rewrite <- p`** emitting explicit cubical `coe`
  (never assuming UIP/K), and `ring C` (§5), which proves a commutative-ring identity by an
  ordinary proof term over the lemmas of `lib/Hierarchy/RingTactic.fj`.
- Strictly total (`fuel : Nat`), zero `partial`, zero `String` (ADR-05).
- Uses callback factoring (`elabTermFn`) so `Tactic.lean` stays independent of `Elab.lean`.
-/

namespace Feijoa.Frontend.V2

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
        | .merid a r =>
            let (a', n) := go a
            (.merid a' r, n)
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
        | .coeSusp i A r r' b =>
            let (A', n1) := replaceSubtermAux fuel (dDepth + 1) tDepth needle repl A
            let (b', n2) := go b
            (.coeSusp i A' r r' b', n1 + n2)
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
        | .suspRec x C nT sT a i m sc =>
            let (C', n1) := replaceSubtermAux fuel dDepth (tDepth + 1) needle repl C
            let (nT', n2) := go nT
            let (sT', n3) := go sT
            let (m', n4) := replaceSubtermAux fuel (dDepth + 1) (tDepth + 1) needle repl m
            let (sc', n5) := go sc
            (.suspRec x C' nT' sT' a i m' sc', n1 + n2 + n3 + n4 + n5)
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
    Except V2ElabErr ETm :=
  (eWhnf ctx.fuel ctx.globals ctx.mod ctx.impMods st lctx t).toExcept ctx.mod ctx.decl ctx.span

def TacticCtx.zonk (ctx : TacticCtx) (st : ElabState) (t : ETm) : Except V2ElabErr ETm :=
  (Feijoa.Frontend.V2.zonk ctx.fuel st t).toExcept ctx.mod ctx.decl ctx.span

def TacticCtx.unify (ctx : TacticCtx) (d : Nat) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (lhs rhs : ETm) : Except V2ElabErr ElabState :=
  Feijoa.Frontend.V2.unify ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals ctx.mod ctx.impMods d Φ lctx st lhs rhs

/-- Drain inside a tactic step. Deferred same-head pairs stay deferred (Issue #12): a later tactic
    may still supply the argument that decides the implicit, as `exact q` does after
    `apply useP h0`. -/
def TacticCtx.drain (ctx : TacticCtx) (st : ElabState) : Except V2ElabErr ElabState :=
  drainPostponed ctx.fuel ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals ctx.mod ctx.impMods st
    .none

/-- Drain and try the deferred same-head pairs: at the end of a tactic block, and where a step
    needs the solutions now (`ap` builds its subgoal from them). -/
def TacticCtx.drainGuess (ctx : TacticCtx) (st : ElabState) : Except V2ElabErr ElabState :=
  drainPostponed ctx.fuel ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals ctx.mod ctx.impMods st

/-- Drain on demand for the metavariables `ids`, guessing only the deferred pairs that mention
    one of them (`GuessMode.touching`). A drain error other than `.outOfFuel` is left for the
    final drain. -/
def TacticCtx.drainFor (ctx : TacticCtx) (st : ElabState) (ids : List Nat) :
    Except V2ElabErr ElabState :=
  if st.sameHeadCands.isEmpty || ids.isEmpty then .ok st
  else match drainPostponed ctx.fuel ctx.fuel ctx.mod ctx.decl ctx.span ctx.levelParams ctx.globals
      ctx.mod ctx.impMods st (.touching ids) with
    | .ok s => .ok s
    | .error (.outOfFuel m d s) => .error (.outOfFuel m d s)
    | .error _ => .ok st

/-- `whnf` for a step that needs the shape of `t`: if it is stuck on metavariables while same-head
    pairs are deferred, drain on demand for them and normalize again (`needsOnDemand`). -/
def TacticCtx.whnfNeed (ctx : TacticCtx) (st : ElabState) (lctx : List LocalEntry) (t : ETm) :
    Except V2ElabErr (ElabState × ETm) := do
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
    Except V2ElabErr (ElabState × ETm) := do
  let w ← ctx.whnf st lctx t
  if needsOnDemand st w || (!st.sameHeadCands.isEmpty && isBareTypeMeta w) then
    let st1 ← ctx.drainFor st (unsolvedMetasIn st w)
    .ok (st1, ← ctx.whnf st1 lctx t)
  else .ok (st, w)

def tacFail (ctx : TacticCtx) (st : ElabState) (g : OpenGoal) (tacName : Name) : V2ElabErr :=
  .tacticFailed ctx.mod ctx.decl ctx.span tacName
    (some (etmToSExprDisplay st g.dctx (g.lctx.map (·.name)) g.target))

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
    | .unOp _ a | .merid a _ | .idIn _ a | .papp a _ => etmBinderNamesAux acc a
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
    | .coe i A _ _ b | .coeSusp i A _ _ b | .coeTrunc i A _ _ b =>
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
    | .suspRec x C nT sT a i m sc =>
        etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux (etmBinderNamesAux
          (etmBinderNamesAux (x :: a :: i :: acc) C) nT) sT) m) sc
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
    Except V2ElabErr (ElabState × OpenGoal) := do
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
    List Name → Except V2ElabErr (ElabState × OpenGoal)
  | [] => .ok (st, g)
  | x :: xs => do
      let (st1, g1) ← runIntroOne ctx st g x
      runIntroList ctx st1 g1 xs

/-- Peel leading `Pi` parameters of `f : fTy` for `apply`, unifying the conclusion with `target`. -/
def applyPeel (fuel : Nat) (ctx : TacticCtx) (g : OpenGoal)
    (st : ElabState) (f fTy : ETm) (accGoals : List OpenGoal) :
    Except V2ElabErr (ElabState × ETm × List OpenGoal) := do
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
  | .unOp .susp _ => some 14
  | .unOp .trunc _ => some 15
  | _ => none

/-- The surface name of a ring operation in the goal's context: a global, or a local that its
    name still reaches. Other operations (a lambda, a partial application) are refused. -/
def ringOpExpr (lctx : List LocalEntry) : ETm → Option V2Expr
  | .leaf (.gvar (some m) nm _) => some (.qvar m nm)
  | .lvar k =>
      match lctx[k]? with
      | some le =>
          match lookupLocalInGoal le.name lctx with
          | some (k', _) => if k' == k then some (.var le.name) else none
          | none => none
      | none => none
  | _ => none

/-- `n` fresh local names `_r<k>` for the atoms, avoiding `avoid`. -/
def ringAtomNames (ctx : TacticCtx) (g : OpenGoal) : Nat → List Name → List Name
  | 0, _ => []
  | n + 1, avoid =>
      let x := pickFreshTacTerm 'r' ctx g avoid
      x :: ringAtomNames ctx g n (x :: avoid)

/-- Push atom `i`'s local (`x_i : carrier`) for `i = 0, 1, ...` onto `acc`, which already
    holds `i` entries above the goal's context plus the structure's. -/
def ringAtomLctx (carrier : ETm) : Nat → List Name → List LocalEntry → List LocalEntry
  | _, [], acc => acc
  | i, x :: xs, acc => ringAtomLctx carrier (i + 1) xs ({ name := x, ty := carrier.tshift 0 (i + 1) } :: acc)

/-- Substitute the atoms back for their locals: `x_{n-1}` is `lvar 0` and becomes atom `n - 1`
    shifted past the `n` locals still below it, and so on down to `x_0`. -/
def ringSubstAtoms (pf : ETm) : Nat → List ETm → ETm
  | _, [] => pf
  | i, a :: as => (ringSubstAtoms pf (i + 1) as).tsubst1 0 (a.tshift 0 (i + 1))

/-- Execute one tactic on the top goal `g`, returning `(st', newSubgoals)`. -/
def runOneTactic
    (elabTermFn : List Name → List ECof → List LocalEntry → ElabState → V2Expr → Option ETm →
      Except V2ElabErr (ElabState × ETm × ETm))
    (ctx : TacticCtx) (st : ElabState) (g : OpenGoal) (tac : V2Tactic) :
    Except V2ElabErr (ElabState × List OpenGoal) := do
  let g := { g with target := ← ctx.zonk st g.target }
  let st ← match tac with
    | .exact _ | .refine _ | .apply _ => pure st
    | _ => do let (st1, _) ← ctx.whnfShape st g.lctx g.target; pure st1
  let g := { g with target := ← ctx.zonk st g.target }
  match tac with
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
              let tyA := (C.tshift 1 1).tsubst1 0 (.unOp .inl (.lvar 0))
              let lctxB := { name := bNm, ty := B } :: g.lctx
              let tyB := (C.tshift 1 1).tsubst1 0 (.unOp .inr (.lvar 0))
              let (st1, mu, gu) := mkChildGoal ctx st g.dctx g.Φ lctxA tyA
              let (st2, mv, gv) := mkChildGoal ctx st1 g.dctx g.Φ lctxB tyB
              .ok (solveMetaEntry st2 g.metaId (.sumRec mVar C aNm mu bNm mv (.lvar idx)), [gu, gv])
          | .unOp .list A =>
              let hNm := pickReadableTermBinder ['h'] ctx g [x]
              let ihNm := pickReadableTermBinder ['i', 'h'] ctx g [x, hNm]
              let (st1, mz, gz) := mkChildGoal ctx st g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .nil))
              let stepCtx :=
                { name := ihNm, ty := C.tshift 1 1 } ::
                { name := x, ty := .unOp .list (A.tshift 0 1) } ::
                { name := hNm, ty := A } :: g.lctx
              let stepTy := (C.tshift 1 3).tsubst1 0 (.binOp .cons (.lvar 2) (.lvar 1))
              let (st2, mc, gc) := mkChildGoal ctx st1 g.dctx g.Φ stepCtx stepTy
              .ok (solveMetaEntry st2 g.metaId (.listRec mVar C mz hNm x ihNm mc (.lvar idx)), [gz, gc])
          | .leaf .s1 =>
              let iNm := pickReadableDimBinder ['i'] g
              let (st1, mb, gb) := mkChildGoal ctx st g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .base))
              let loopTy := (C.dshift 0 1).tsubst1 0 (.loop (.var 0))
              let (st2, ml, gl) :=
                mkChildGoal ctx st1 (iNm :: g.dctx) (g.Φ.map (·.dshift 0 1)) (dshiftGoalLctx g.lctx) loopTy
              .ok (solveMetaEntry st2 g.metaId (.s1Rec mVar C mb iNm ml (.lvar idx)), [gb, gl])
          | .unOp .susp A =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let iNm := pickReadableDimBinder ['i'] g
              let (st1, mn, gn) := mkChildGoal ctx st g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .north))
              let (st2, ms, gs) := mkChildGoal ctx st1 g.dctx g.Φ g.lctx (C.tsubst1 0 (.leaf .south))
              let meridCtx := { name := aNm, ty := A.dshift 0 1 } :: dshiftGoalLctx g.lctx
              let meridTy := ((C.dshift 0 1).tshift 1 1).tsubst1 0 (.merid (.lvar 0) (.var 0))
              let (st3, mm, gm) :=
                mkChildGoal ctx st2 (iNm :: g.dctx) (g.Φ.map (·.dshift 0 1)) meridCtx meridTy
              .ok (solveMetaEntry st3 g.metaId (.suspRec mVar C mn ms aNm iNm mm (.lvar idx)), [gn, gs, gm])
          | .unOp .trunc A =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let (st1, mf, gf) :=
                mkChildGoal ctx st g.dctx g.Φ ({ name := aNm, ty := A } :: g.lctx) (eInTruncSub C)
              let (st2, msq, gsq) :=
                mkChildGoal ctx st1 g.dctx g.Φ g.lctx (eTruncSqTy A C)
              .ok (solveMetaEntry st2 g.metaId (.truncRec mVar C aNm mf msq (.lvar idx)), [gf, gsq])
          | .quot A _ _ R =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let (st1, mf, gf) :=
                mkChildGoal ctx st g.dctx g.Φ ({ name := aNm, ty := A } :: g.lctx) (eQuotInSub C)
              let (st2, meq, geq) :=
                mkChildGoal ctx st1 g.dctx g.Φ g.lctx (eQuotEqTy A R C mf)
              let (st3, mtr, gtr) :=
                mkChildGoal ctx st2 g.dctx g.Φ g.lctx (eQuotSetTy A R C)
              .ok (solveMetaEntry st3 g.metaId (.quotRec mVar C aNm mf meq mtr (.lvar idx)), [gf, geq, gtr])
          | .pushout A B C0 f gP =>
              let aNm := pickReadableTermBinder ['a'] ctx g
              let bNm := pickReadableTermBinder ['b'] ctx g
              let cNm := pickReadableTermBinder ['c'] ctx g
              let iNm := pickReadableDimBinder ['i'] g
              let (st1, mfl, gfl) :=
                mkChildGoal ctx st g.dctx g.Φ ({ name := aNm, ty := A } :: g.lctx) (eInlPSub C)
              let (st2, mfr, gfr) :=
                mkChildGoal ctx st1 g.dctx g.Φ ({ name := bNm, ty := B } :: g.lctx) (eInrPSub C)
              let glueCtx := { name := cNm, ty := C0.dshift 0 1 } :: dshiftGoalLctx g.lctx
              let (st3, mfg, gfg) :=
                mkChildGoal ctx st2 (iNm :: g.dctx) (g.Φ.map (·.dshift 0 1)) glueCtx (eGluePSub f gP C)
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
  | .ring cExpr =>
      let ringFail (st' : ElabState) (r : RingFailure) : V2ElabErr :=
        .ringFailed ctx.mod ctx.decl ctx.span r
          (some (etmToSExprDisplay st' g.dctx (g.lctx.map (·.name)) g.target))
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
          -- The structure's type is `IsCommutativeRing {A} plus mult z o neg`, or its `El` when
          -- the carrier argument is a code; the carrier type of the equation is then `El A`.
          let (spine, isEl) := match cTyZ with
            | .unOp .el sp => (sp, true)
            | sp => (sp, false)
          match spine with
          | .binOp .app (.binOp .app (.binOp .app (.binOp .app (.binOp .app (.binOp .app
              (.leaf (.gvar (some m) nm _)) carrierArg) pl) mu) ze) on) ng =>
              let carrier := if isEl then .unOp .el carrierArg else carrierArg
              if !(modNameEq m ringStructMod && nameEq nm ringStructName) then
                throw (ringFail st1 .notCommRing)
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
                  let z (t : ETm) : Except V2ElabErr ETm := do return qual (← ctx.zonk st2 t)
                  let ops : Ring.ROps :=
                    { plus := ← z pl, mult := ← z mu, zero := ← z ze, one := ← z on, neg := ← z ng }
                  let carrierZ ← z carrier
                  let (rl, atoms) := Ring.readRTm ops [] (← z lhs)
                  let (rr, atoms) := Ring.readRTm ops atoms (← z rhs)
                  let n := atoms.length
                  match ringOpExpr g.lctx ops.plus, ringOpExpr g.lctx ops.mult, ringOpExpr g.lctx ops.neg,
                      ringOpExpr g.lctx ops.zero, ringOpExpr g.lctx ops.one with
                  | some plusE, some multE, some negE, some zeroE, some oneE =>
                      let cNm := pickFreshTacTerm 'r' ctx g
                      let xs := ringAtomNames ctx g n [cNm]
                      let env : Ring.REnv :=
                        { cRef := .var cNm, plusE, multE, negE, zeroE, oneE,
                          atomE := fun i => .var (xs.getD i []) }
                      match env.proveEq rl rr with
                      | none => .error (ringFail st2 .notIdentity)
                      | some pfExpr =>
                          let lctx' := ringAtomLctx carrierZ 0 xs ({ name := cNm, ty := cTyZ } :: g.lctx)
                          let expected : ETm :=
                            .pathP ['_'] ((carrierZ.tshift 0 (n + 1)).dshift 0 1)
                              (Ring.rtmToETm ops n (n + 1) rl) (Ring.rtmToETm ops n (n + 1) rr)
                          let (st3, pf, _) ← elabTermFn g.dctx g.Φ lctx' st2 pfExpr (some expected)
                          let st4 ← ctx.drainGuess st3
                          let pfZ ← ctx.zonk st4 pf
                          if !(unsolvedMetasIn st4 pfZ).isEmpty then
                            throw (tacFail ctx st4 g ['r', 'i', 'n', 'g'])
                          let cZ ← ctx.zonk st4 cTm
                          let out := (ringSubstAtoms pfZ 0 atoms).tsubst1 0 cZ
                          .ok (solveMetaEntry st4 g.metaId out, [])
                  | _, _, _, _, _ => .error (ringFail st2 .opsUnsupported)
          | _ => .error (ringFail st1 .notCommRing)
      | _ => .error (ringFail st .notEquation)

/-- Before a tactic is aimed at the first goal: if a deferred same-head pair mentions the goal's
    own metavariable, try those pairs (Issue #12). A goal they close is dropped, so the tactic
    meets the goal that `--goals` reports once the block's final drain has guessed: after
    `apply foo` with `foo (n : Nat) (h : P n) : P n` against `P zero`, the next goal is `h`. -/
def settleGoals (ctx : TacticCtx) (st : ElabState) :
    List OpenGoal → Except V2ElabErr (ElabState × List OpenGoal)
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
    (elabTermFn : List Name → List ECof → List LocalEntry → ElabState → V2Expr → Option ETm →
      Except V2ElabErr (ElabState × ETm × ETm))
    (ctx : TacticCtx) (st : ElabState) (goals : List OpenGoal) :
    List V2Tactic → Except V2ElabErr (ElabState × List OpenGoal)
  | [] => .ok (st, goals)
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
    (elabTermFn : List Name → List ECof → List LocalEntry → ElabState → V2Expr → Option ETm →
      Except V2ElabErr (ElabState × ETm × ETm))
    (ctx : TacticCtx) (dctx : List Name) (Φ : List ECof) (lctx : List LocalEntry)
    (st : ElabState) (tacs : List V2Tactic) (target : ETm) :
    Except V2ElabErr (ElabState × ETm) := do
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

end Feijoa.Frontend.V2
