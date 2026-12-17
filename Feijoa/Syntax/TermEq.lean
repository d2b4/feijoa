import Feijoa.Syntax.FastSubst.Counted

/-!
# Counted structural equality (`Feijoa.Syntax.TermEq`, issue #124)

`{Lvl,Cof,Ty,Tm}.beqM` decide syntactic equality of levels, cofibrations, types and terms, written
once over any `MonadTick` monad (ADR-22). The extraction reducer's `unglue` check compares a
`glue` term's cofibration, equivalence and base type with them, run in `Id` (`Cof.beqFast`,
`Tm.beqFast`, `Ty.beqFast`), in place of the derived `DecidableEq` instances, whose `decide` the
`ExtractReduce` cost ratchet forbids (issue #124, row 2).

Each function dispatches on its first argument and then matches the second (a 1-level outer
dispatch, AGENTS.md preference 8), and it compares a node's constant-time fields (operators,
dimensions, indices) before its subterms, stopping at the first difference. Ticks: one per `Lvl`,
`Cof`, `Ty`, `Tm` and level-list node of the first argument that it visits, so the count is at most
the first argument's node count (`Feijoa/Cost/TermEq.lean`). Each `_id` theorem shows that the `Id`
run is `decide (a = b)`.
-/

namespace Feijoa.Syntax

/-- Constant-time `Bool` equality on `TyUnOp`. -/
def TyUnOp.beq : TyUnOp → TyUnOp → Bool
  | .list, .list => true
  | .susp, .susp => true
  | .trunc, .trunc => true
  | _, _ => false

theorem TyUnOp.beq_eq_decide (a b : TyUnOp) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `BinderKind`. -/
def BinderKind.beq : BinderKind → BinderKind → Bool
  | .pi, .pi => true
  | .sigma, .sigma => true
  | _, _ => false

theorem BinderKind.beq_eq_decide (a b : BinderKind) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmUnOp`. -/
def TmUnOp.beq : TmUnOp → TmUnOp → Bool
  | .succ, .succ => true
  | .inl, .inl => true
  | .inr, .inr => true
  | .fst, .fst => true
  | .snd, .snd => true
  | .lift, .lift => true
  | .cList, .cList => true
  | .cSusp, .cSusp => true
  | .inTrunc, .inTrunc => true
  | .cTrunc, .cTrunc => true
  | .quotIn, .quotIn => true
  | .inlP, .inlP => true
  | .inrP, .inrP => true
  | _, _ => false

theorem TmUnOp.beq_eq_decide (a b : TmUnOp) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmBinOp`. -/
def TmBinOp.beq : TmBinOp → TmBinOp → Bool
  | .app, .app => true
  | .pair, .pair => true
  | .cSum, .cSum => true
  | .cons, .cons => true
  | _, _ => false

theorem TmBinOp.beq_eq_decide (a b : TmBinOp) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmDim1Op`. -/
def TmDim1Op.beq : TmDim1Op → TmDim1Op → Bool
  | .papp, .papp => true
  | .merid, .merid => true
  | _, _ => false

theorem TmDim1Op.beq_eq_decide (a b : TmDim1Op) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- Constant-time `Bool` equality on `TmTriDim1Op`. -/
def TmTriDim1Op.beq : TmTriDim1Op → TmTriDim1Op → Bool
  | .quotEq, .quotEq => true
  | .glueP, .glueP => true
  | _, _ => false

theorem TmTriDim1Op.beq_eq_decide (a b : TmTriDim1Op) : a.beq b = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- `decide (a = b)` on levels, counted: one step per node of `a` visited. -/
@[specialize] def Lvl.beqM {m : Type → Type} [Monad m] [MonadTick m] : Lvl → Lvl → m Bool
  | .zero, other => do
      MonadTick.tick
      match other with | .zero => pure Bool.true | _ => pure Bool.false
  | .succ a, other => do
      MonadTick.tick
      match other with | .succ b => a.beqM b | _ => pure Bool.false
  | .lmax a1 a2, other => do
      MonadTick.tick
      match other with
      | .lmax b1 b2 =>
          match ← a1.beqM b1 with
          | Bool.false => pure Bool.false
          | Bool.true => a2.beqM b2
      | _ => pure Bool.false
  | .lvar i, other => do
      MonadTick.tick
      match other with
      | .lvar j => if i = j then pure Bool.true else pure Bool.false
      | _ => pure Bool.false

/-- `decide (us = vs)` on level lists, counted: one step per list cell of `us` visited. -/
@[specialize] def Lvl.listBeqM {m : Type → Type} [Monad m] [MonadTick m] :
    List Lvl → List Lvl → m Bool
  | [], other => do
      MonadTick.tick
      match other with | [] => pure Bool.true | _ => pure Bool.false
  | l :: us, other => do
      MonadTick.tick
      match other with
      | l' :: vs =>
          match ← l.beqM l' with
          | Bool.false => pure Bool.false
          | Bool.true => Lvl.listBeqM us vs
      | [] => pure Bool.false

/-- `decide (a = b)` on cofibrations, counted: one step per node of `a` visited. -/
@[specialize] def Cof.beqM {m : Type → Type} [Monad m] [MonadTick m] {d : Nat} :
    Cof d → Cof d → m Bool
  | .ceq r s, other => do
      MonadTick.tick
      match other with
      | .ceq r' s' =>
          match Dim.beq r r' with
          | Bool.false => pure Bool.false
          | Bool.true => pure (Dim.beq s s')
      | _ => pure Bool.false
  | .cor a b, other => do
      MonadTick.tick
      match other with
      | .cor a' b' =>
          match ← a.beqM a' with
          | Bool.false => pure Bool.false
          | Bool.true => b.beqM b'
      | _ => pure Bool.false
  | .cand a b, other => do
      MonadTick.tick
      match other with
      | .cand a' b' =>
          match ← a.beqM a' with
          | Bool.false => pure Bool.false
          | Bool.true => b.beqM b'
      | _ => pure Bool.false
  | .call a, other => do
      MonadTick.tick
      match other with | .call a' => a.beqM a' | _ => pure Bool.false

/-- `decide (a = b)` on type leaves, counted: the ticks of the level comparison. -/
@[specialize] def TyLeaf.beqM {m : Type → Type} [Monad m] [MonadTick m] :
    TyLeaf → TyLeaf → m Bool
  | .empty, other => match other with | .empty => pure Bool.true | _ => pure Bool.false
  | .unit, other => match other with | .unit => pure Bool.true | _ => pure Bool.false
  | .bool, other => match other with | .bool => pure Bool.true | _ => pure Bool.false
  | .nat, other => match other with | .nat => pure Bool.true | _ => pure Bool.false
  | .s1, other => match other with | .s1 => pure Bool.true | _ => pure Bool.false
  | .u l, other => match other with | .u l' => l.beqM l' | _ => pure Bool.false

/-- `decide (a = b)` on term leaves, counted: the ticks of the level comparisons. -/
@[specialize] def TmLeaf.beqM {m : Type → Type} [Monad m] [MonadTick m] :
    TmLeaf → TmLeaf → m Bool
  | .tt, other => match other with | .tt => pure Bool.true | _ => pure Bool.false
  | .true, other => match other with | .true => pure Bool.true | _ => pure Bool.false
  | .false, other => match other with | .false => pure Bool.true | _ => pure Bool.false
  | .zero, other => match other with | .zero => pure Bool.true | _ => pure Bool.false
  | .abort, other => match other with | .abort => pure Bool.true | _ => pure Bool.false
  | .nil, other => match other with | .nil => pure Bool.true | _ => pure Bool.false
  | .base, other => match other with | .base => pure Bool.true | _ => pure Bool.false
  | .north, other => match other with | .north => pure Bool.true | _ => pure Bool.false
  | .south, other => match other with | .south => pure Bool.true | _ => pure Bool.false
  | .natLit k, other =>
      match other with
      | .natLit k' => if k = k' then pure Bool.true else pure Bool.false
      | _ => pure Bool.false
  | .cEmpty l, other => match other with | .cEmpty l' => l.beqM l' | _ => pure Bool.false
  | .cUnit l, other => match other with | .cUnit l' => l.beqM l' | _ => pure Bool.false
  | .cBool l, other => match other with | .cBool l' => l.beqM l' | _ => pure Bool.false
  | .cNat l, other => match other with | .cNat l' => l.beqM l' | _ => pure Bool.false
  | .cS1 l, other => match other with | .cS1 l' => l.beqM l' | _ => pure Bool.false
  | .cU l j, other => do
      match other with
      | .cU l' j' =>
          match ← l.beqM l' with
          | Bool.false => pure Bool.false
          | Bool.true => j.beqM j'
      | _ => pure Bool.false

mutual
  /-- `decide (A = B)` on types, counted: one step per `Ty` or `Tm` node of `A` visited, plus the
      cofibration and level comparisons' steps. -/
  @[specialize] def Ty.beqM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
      Ty d n → Ty d n → m Bool
    | .leaf k, other => do
        MonadTick.tick
        match other with
        | .leaf k' =>
            k.beqM k'
        | _ => pure Bool.false
    | .unOp op A, other => do
        MonadTick.tick
        match other with
        | .unOp op' A' =>
            match op.beq op' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                A.beqM A'
        | _ => pure Bool.false
    | .sum A B, other => do
        MonadTick.tick
        match other with
        | .sum A' B' =>
            match ← A.beqM A' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                B.beqM B'
        | _ => pure Bool.false
    | .binder op A B, other => do
        MonadTick.tick
        match other with
        | .binder op' A' B' =>
            match op.beq op' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← A.beqM A' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    B.beqM B'
        | _ => pure Bool.false
    | .pathP A a0 a1, other => do
        MonadTick.tick
        match other with
        | .pathP A' a0' a1' =>
            match ← A.beqM A' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← a0.beqM a0' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    a1.beqM a1'
        | _ => pure Bool.false
    | .el a, other => do
        MonadTick.tick
        match other with
        | .el a' =>
            a.beqM a'
        | _ => pure Bool.false
    | .glue φ T e B, other => do
        MonadTick.tick
        match other with
        | .glue φ' T' e' B' =>
            match ← φ.beqM φ' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← T.beqM T' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← e.beqM e' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        B.beqM B'
        | _ => pure Bool.false
    | .id A a0 a1, other => do
        MonadTick.tick
        match other with
        | .id A' a0' a1' =>
            match ← A.beqM A' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← a0.beqM a0' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    a1.beqM a1'
        | _ => pure Bool.false
    | .quot A R, other => do
        MonadTick.tick
        match other with
        | .quot A' R' =>
            match ← A.beqM A' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                R.beqM R'
        | _ => pure Bool.false
    | .pushout A B C f g, other => do
        MonadTick.tick
        match other with
        | .pushout A' B' C' f' g' =>
            match ← A.beqM A' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← B.beqM B' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← C.beqM C' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← f.beqM f' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            g.beqM g'
        | _ => pure Bool.false

  /-- `decide (a = b)` on terms, counted; see `Ty.beqM`. -/
  @[specialize] def Tm.beqM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
      Tm d n → Tm d n → m Bool
    | .var x, other => do
        MonadTick.tick
        match other with
        | .var x' =>
            if x.val = x'.val then
              pure Bool.true
            else pure Bool.false
        | _ => pure Bool.false
    | .const c us, other => do
        MonadTick.tick
        match other with
        | .const c' us' =>
            if c = c' then
              Lvl.listBeqM us us'
            else pure Bool.false
        | _ => pure Bool.false
    | .leaf k, other => do
        MonadTick.tick
        match other with
        | .leaf k' =>
            k.beqM k'
        | _ => pure Bool.false
    | .unOp op t, other => do
        MonadTick.tick
        match other with
        | .unOp op' t' =>
            match op.beq op' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                t.beqM t'
        | _ => pure Bool.false
    | .binOp op a b, other => do
        MonadTick.tick
        match other with
        | .binOp op' a' b' =>
            match op.beq op' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← a.beqM a' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    b.beqM b'
        | _ => pure Bool.false
    | .cBinder op a b, other => do
        MonadTick.tick
        match other with
        | .cBinder op' a' b' =>
            match op.beq op' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← a.beqM a' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    b.beqM b'
        | _ => pure Bool.false
    | .dim1 op t r, other => do
        MonadTick.tick
        match other with
        | .dim1 op' t' r' =>
            match op.beq op' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match Dim.beq r r' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    t.beqM t'
        | _ => pure Bool.false
    | .triDim1 op a b c r, other => do
        MonadTick.tick
        match other with
        | .triDim1 op' a' b' c' r' =>
            match op.beq op' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match Dim.beq r r' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← a.beqM a' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← b.beqM b' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            c.beqM c'
        | _ => pure Bool.false
    | .coeHit A r r2 b, other => do
        MonadTick.tick
        match other with
        | .coeHit A' r' r2' b' =>
            match Dim.beq r r' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match Dim.beq r2 r2' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← A.beqM A' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        b.beqM b'
        | _ => pure Bool.false
    | .emptyRec C t, other => do
        MonadTick.tick
        match other with
        | .emptyRec C' t' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                t.beqM t'
        | _ => pure Bool.false
    | .boolRec C t u0 u1, other => do
        MonadTick.tick
        match other with
        | .boolRec C' t' u0' u1' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← t.beqM t' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← u0.beqM u0' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        u1.beqM u1'
        | _ => pure Bool.false
    | .natRec C z s t, other => do
        MonadTick.tick
        match other with
        | .natRec C' z' s' t' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← z.beqM z' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← s.beqM s' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        t.beqM t'
        | _ => pure Bool.false
    | .sumRec C u v t, other => do
        MonadTick.tick
        match other with
        | .sumRec C' u' v' t' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← u.beqM u' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← v.beqM v' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        t.beqM t'
        | _ => pure Bool.false
    | .lam A t, other => do
        MonadTick.tick
        match other with
        | .lam A' t' =>
            match ← A.beqM A' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                t.beqM t'
        | _ => pure Bool.false
    | .plam t, other => do
        MonadTick.tick
        match other with
        | .plam t' =>
            t.beqM t'
        | _ => pure Bool.false
    | .split φ t ψ u, other => do
        MonadTick.tick
        match other with
        | .split φ' t' ψ' u' =>
            match ← φ.beqM φ' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← t.beqM t' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← ψ.beqM ψ' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        u.beqM u'
        | _ => pure Bool.false
    | .com A r r2 φ t b, other => do
        MonadTick.tick
        match other with
        | .com A' r' r2' φ' t' b' =>
            match Dim.beq r r' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match Dim.beq r2 r2' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← A.beqM A' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← φ.beqM φ' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            match ← t.beqM t' with
                            | Bool.false => pure Bool.false
                            | Bool.true =>
                                b.beqM b'
        | _ => pure Bool.false
    | .fhcom A r r2 φ t b, other => do
        MonadTick.tick
        match other with
        | .fhcom A' r' r2' φ' t' b' =>
            match Dim.beq r r' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match Dim.beq r2 r2' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← A.beqM A' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← φ.beqM φ' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            match ← t.beqM t' with
                            | Bool.false => pure Bool.false
                            | Bool.true =>
                                b.beqM b'
        | _ => pure Bool.false
    | .ann t A, other => do
        MonadTick.tick
        match other with
        | .ann t' A' =>
            match ← t.beqM t' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                A.beqM A'
        | _ => pure Bool.false
    | .cPathP a a0 a1, other => do
        MonadTick.tick
        match other with
        | .cPathP a' a0' a1' =>
            match ← a.beqM a' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← a0.beqM a0' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    a1.beqM a1'
        | _ => pure Bool.false
    | .cGlue φ t e b, other => do
        MonadTick.tick
        match other with
        | .cGlue φ' t' e' b' =>
            match ← φ.beqM φ' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← t.beqM t' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← e.beqM e' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        b.beqM b'
        | _ => pure Bool.false
    | .glueTm φ T e B t a, other => do
        MonadTick.tick
        match other with
        | .glueTm φ' T' e' B' t' a' =>
            match ← φ.beqM φ' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← T.beqM T' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← e.beqM e' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← B.beqM B' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            match ← t.beqM t' with
                            | Bool.false => pure Bool.false
                            | Bool.true =>
                                a.beqM a'
        | _ => pure Bool.false
    | .unglue φ e B g, other => do
        MonadTick.tick
        match other with
        | .unglue φ' e' B' g' =>
            match ← φ.beqM φ' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← e.beqM e' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← B.beqM B' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        g.beqM g'
        | _ => pure Bool.false
    | .listRec C z c xs, other => do
        MonadTick.tick
        match other with
        | .listRec C' z' c' xs' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← z.beqM z' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← c.beqM c' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        xs.beqM xs'
        | _ => pure Bool.false
    | .loop r, other => do
        MonadTick.tick
        match other with
        | .loop r' =>
            match Dim.beq r r' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                pure Bool.true
        | _ => pure Bool.false
    | .s1Rec C b l x, other => do
        MonadTick.tick
        match other with
        | .s1Rec C' b' l' x' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← b.beqM b' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← l.beqM l' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        x.beqM x'
        | _ => pure Bool.false
    | .suspRec C nT sT mt x, other => do
        MonadTick.tick
        match other with
        | .suspRec C' nT' sT' mt' x' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← nT.beqM nT' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← sT.beqM sT' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← mt.beqM mt' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            x.beqM x'
        | _ => pure Bool.false
    | .squash x y r, other => do
        MonadTick.tick
        match other with
        | .squash x' y' r' =>
            match Dim.beq r r' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← x.beqM x' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    y.beqM y'
        | _ => pure Bool.false
    | .truncRec C f sq x, other => do
        MonadTick.tick
        match other with
        | .truncRec C' f' sq' x' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← f.beqM f' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← sq.beqM sq' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        x.beqM x'
        | _ => pure Bool.false
    | .idIn φ p, other => do
        MonadTick.tick
        match other with
        | .idIn φ' p' =>
            match ← φ.beqM φ' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                p.beqM p'
        | _ => pure Bool.false
    | .idRec A a0 C dT e, other => do
        MonadTick.tick
        match other with
        | .idRec A' a0' C' dT' e' =>
            match ← A.beqM A' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← a0.beqM a0' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← C.beqM C' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← dT.beqM dT' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            e.beqM e'
        | _ => pure Bool.false
    | .cId a a0 a1, other => do
        MonadTick.tick
        match other with
        | .cId a' a0' a1' =>
            match ← a.beqM a' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← a0.beqM a0' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    a1.beqM a1'
        | _ => pure Bool.false
    | .quotTrunc x y p q r s, other => do
        MonadTick.tick
        match other with
        | .quotTrunc x' y' p' q' r' s' =>
            match Dim.beq r r' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match Dim.beq s s' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← x.beqM x' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← y.beqM y' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            match ← p.beqM p' with
                            | Bool.false => pure Bool.false
                            | Bool.true =>
                                q.beqM q'
        | _ => pure Bool.false
    | .quotRec C f eq tr x, other => do
        MonadTick.tick
        match other with
        | .quotRec C' f' eq' tr' x' =>
            match ← C.beqM C' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← f.beqM f' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← eq.beqM eq' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← tr.beqM tr' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            x.beqM x'
        | _ => pure Bool.false
    | .cQuot a r, other => do
        MonadTick.tick
        match other with
        | .cQuot a' r' =>
            match ← a.beqM a' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                r.beqM r'
        | _ => pure Bool.false
    | .pushoutRec M fl fr fg x, other => do
        MonadTick.tick
        match other with
        | .pushoutRec M' fl' fr' fg' x' =>
            match ← M.beqM M' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← fl.beqM fl' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← fr.beqM fr' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← fg.beqM fg' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            x.beqM x'
        | _ => pure Bool.false
    | .cPushout a b c f g, other => do
        MonadTick.tick
        match other with
        | .cPushout a' b' c' f' g' =>
            match ← a.beqM a' with
            | Bool.false => pure Bool.false
            | Bool.true =>
                match ← b.beqM b' with
                | Bool.false => pure Bool.false
                | Bool.true =>
                    match ← c.beqM c' with
                    | Bool.false => pure Bool.false
                    | Bool.true =>
                        match ← f.beqM f' with
                        | Bool.false => pure Bool.false
                        | Bool.true =>
                            g.beqM g'
        | _ => pure Bool.false
end

/-- `decide (a = b)` on cofibrations: `Cof.beqM` run in `Id` (`Cof.beqFast_eq`). -/
def Cof.beqFast {d : Nat} (a b : Cof d) : Bool := Id.run (a.beqM b)

/-- `decide (A = B)` on types: `Ty.beqM` run in `Id` (`Ty.beqFast_eq`). -/
def Ty.beqFast {d n : Nat} (A B : Ty d n) : Bool := Id.run (A.beqM B)

/-- `decide (a = b)` on terms: `Tm.beqM` run in `Id` (`Tm.beqFast_eq`). -/
def Tm.beqFast {d n : Nat} (a b : Tm d n) : Bool := Id.run (a.beqM b)


/-! ### The `Id` runs are `decide` -/

theorem Lvl.beqM_id : (a b : Lvl) → Id.run (a.beqM b) = decide (a = b)
  | .zero, b => by cases b <;> rfl
  | .succ a, b => by
      cases b <;> simp only [Lvl.beqM, Id.run_bind] <;> try rfl
      rename_i b; simp [Lvl.beqM_id a b]
  | .lmax a1 a2, b => by
      cases b <;> simp only [Lvl.beqM, Id.run_bind] <;> try rfl
      rename_i b1 b2
      rw [Lvl.beqM_id a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Lvl.beqM_id a2 b2]
  | .lvar i, b => by
      cases b <;> simp only [Lvl.beqM, Id.run_bind] <;> try rfl
      rename_i j; by_cases h : i = j <;> simp [h]

theorem Lvl.listBeqM_id : (us vs : List Lvl) → Id.run (Lvl.listBeqM us vs) = decide (us = vs)
  | [], vs => by cases vs <;> rfl
  | l :: us, vs => by
      cases vs <;> simp only [Lvl.listBeqM, Id.run_bind] <;> try rfl
      rename_i l' vs
      rw [Lvl.beqM_id l l']
      by_cases h : l = l' <;> simp [h, Lvl.listBeqM_id us vs]

theorem Cof.beqM_id {d : Nat} : (a b : Cof d) → Id.run (a.beqM b) = decide (a = b)
  | .ceq r s, b => by
      cases b <;> simp only [Cof.beqM, Id.run_bind] <;> try rfl
      rename_i r' s'
      rw [Dim.beq_eq_decide, Dim.beq_eq_decide]
      by_cases h : r = r' <;> simp [h]
  | .cor a1 a2, b => by
      cases b <;> simp only [Cof.beqM, Id.run_bind] <;> try rfl
      rename_i b1 b2
      rw [Cof.beqM_id a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Cof.beqM_id a2 b2]
  | .cand a1 a2, b => by
      cases b <;> simp only [Cof.beqM, Id.run_bind] <;> try rfl
      rename_i b1 b2
      rw [Cof.beqM_id a1 b1]
      by_cases h : a1 = b1 <;> simp [h, Cof.beqM_id a2 b2]
  | .call a, b => by
      cases b <;> simp only [Cof.beqM, Id.run_bind] <;> try rfl
      rename_i b; simp [Cof.beqM_id a b]

theorem TyLeaf.beqM_id (a b : TyLeaf) : Id.run (a.beqM b) = decide (a = b) := by
  cases a <;> cases b <;> simp [TyLeaf.beqM, Lvl.beqM_id]

theorem TmLeaf.beqM_id (a b : TmLeaf) : Id.run (a.beqM b) = decide (a = b) := by
  cases a <;> cases b <;> simp only [TmLeaf.beqM, Id.run_bind, Lvl.beqM_id] <;> try rfl
  all_goals first
    | (rename_i k k'; by_cases h : k = k' <;> simp [h]; done)
    | (rename_i l j l' j'; by_cases h : l = l' <;> simp [h, Lvl.beqM_id]; done)
    | simp

/-- One case of `Ty.beqM_id`/`Tm.beqM_id`: unfold one level, split on the second argument's
    constructor, then follow the comparisons in order. -/
local macro "beq_id_case" : tactic => `(tactic| (
  first | intro b | rename_i b
  first | unfold Ty.beqM | unfold Tm.beqM
  split
  all_goals try simp only [Id.run_bind, Id.run_pure, MonadTick.tick_id,
      TyLeaf.beqM_id, TmLeaf.beqM_id, Cof.beqM_id,
      Lvl.listBeqM_id, Dim.beq_eq_decide, TyUnOp.beq_eq_decide, BinderKind.beq_eq_decide,
      TmUnOp.beq_eq_decide, TmBinOp.beq_eq_decide, TmDim1Op.beq_eq_decide,
      TmTriDim1Op.beq_eq_decide, Fin.val_inj, *]
  all_goals repeat' (split <;> (try simp only [Id.run_bind, Id.run_pure, MonadTick.tick_id,
      TyLeaf.beqM_id, TmLeaf.beqM_id, Cof.beqM_id,
      Lvl.listBeqM_id, Dim.beq_eq_decide, TyUnOp.beq_eq_decide, BinderKind.beq_eq_decide,
      TmUnOp.beq_eq_decide, TmBinOp.beq_eq_decide, TmDim1Op.beq_eq_decide,
      TmTriDim1Op.beq_eq_decide, Fin.val_inj, *] at *))
  all_goals try simp_all
  all_goals (intro h; subst h; rename_i hne; first | (apply hne <;> rfl) | simp at hne)))

theorem Ty.beqM_id {d n : Nat} (A B : Ty d n) : Id.run (A.beqM B) = decide (A = B) := by
  revert B
  induction A using Ty.rec (motive_2 := fun _ _ a => ∀ b, Id.run (a.beqM b) = decide (a = b))
  all_goals beq_id_case

theorem Tm.beqM_id {d n : Nat} (a b : Tm d n) : Id.run (a.beqM b) = decide (a = b) := by
  revert b
  induction a using Tm.rec (motive_1 := fun _ _ A => ∀ B, Id.run (A.beqM B) = decide (A = B))
  all_goals beq_id_case

theorem Cof.beqFast_eq {d : Nat} (a b : Cof d) : a.beqFast b = decide (a = b) := Cof.beqM_id a b
theorem Ty.beqFast_eq {d n : Nat} (A B : Ty d n) : A.beqFast B = decide (A = B) := Ty.beqM_id A B
theorem Tm.beqFast_eq {d n : Nat} (a b : Tm d n) : a.beqFast b = decide (a = b) := Tm.beqM_id a b

end Feijoa.Syntax
