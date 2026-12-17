import Feijoa.Kernel.Eval.LitBase

/-!
# Conversion's helpers as counted sources (`Feijoa.Kernel.Conv.Helpers`, issue #340, ADR-22)

The helpers that conversion (`Feijoa/Kernel/Conv/Source.lean`) calls and that were not counted
before, each written once over any `MonadTick` monad:
- the level comparison `Lvl.eqDecM`/`Lvl.listEqDecM` (through `Lvl.nfM`, `Lvl.floorVarsM`,
  `Lvl.leDecM`);
- the literal evaluator `evalNatLitM` and its guard `hasLitArgM`;
- the lazy head simplifier `stripLazyHeadM`/`stripLazyAppM`, `applyBetaSpineM`,
  `unfoldConstHeadOnceM` and `sameFastHeadM`;
- the universe-level synthesis `inferCodeLvlM`, `inferCodeLvlExactM` and
  `inferCodeLvlExactStepM`;
- `Ctx.dsubstFastM`, `Ty.listMotiveFastM`, `Tm.reflIdFastM` and the premise types
  `truncSqTyFastM`, `quotEqTyFastM`, `quotSetTyFastM`.

Each `if a = b` of a definition is a `match` on a counted comparison, each `&&` a `match` that
stops at the first `false`, and each `Option.map`/`CheckOutcome.map` a `match` or a flat helper.
The definitions stay as the ones the proofs reason about; `Conv/Run.lean` proves each `Id` run
equals its definition, and `Feijoa/Cost/KernelConv.lean` proves the counted runs' values and
counts. The exception is the guard `sameFastHead` (`Conv/Core.lean`), which no proof reads: it is
the `Id` run of `sameFastHeadM`, as `entailsDec` is of `entailsDecM`, because the equation lemmas
of its two-argument match with twenty overlapping arms do not elaborate in reasonable time.

This module does not import `Conv/Core.lean`, which imports it.
-/

namespace Feijoa.Syntax

open Feijoa.Rules

/-! ## Levels -/

/-- `max a b` on `Nat`, as `Nat.max` unfolds: flat, with no `Max` instance. -/
def Lvl.natMax (a b : Nat) : Nat := if a ≤ b then b else a

/-- One variable entry of `leDec`'s check: `ik.1 = jm.1` and `ik.2 ≤ jm.2`. -/
def Lvl.varLe (ik jm : Nat × Nat) : Bool :=
  if ik.1 = jm.1 then (if ik.2 ≤ jm.2 then true else false) else false

/-- `vs.map fun ik => (ik.1, ik.2 + 1)`, counted: one step per entry, and one for the end. -/
@[specialize] def Lvl.varsSuccM {m : Type → Type} [Monad m] [MonadTick m] :
    List (Nat × Nat) → m (List (Nat × Nat))
  | [] => do MonadTick.tick; pure []
  | ik :: rest => do
      MonadTick.tick
      let r ← Lvl.varsSuccM rest
      pure ((ik.1, ik.2 + 1) :: r)

/-- `Lvl.nf`'s counted source: one step per node, the `succ` pass over the variables and the
    append. -/
@[specialize] def Lvl.nfM {m : Type → Type} [Monad m] [MonadTick m] :
    Lvl → m (Nat × List (Nat × Nat))
  | .zero => do MonadTick.tick; pure (0, [])
  | .succ l => do
      MonadTick.tick
      let p ← Lvl.nfM l
      let vs ← Lvl.varsSuccM p.2
      pure (p.1 + 1, vs)
  | .lmax a b => do
      MonadTick.tick
      let pa ← Lvl.nfM a
      let pb ← Lvl.nfM b
      let vs ← listAppendM pa.2 pb.2
      pure (Lvl.natMax pa.1 pb.1, vs)
  | .lvar i => do MonadTick.tick; pure (0, [(i, 0)])

/-- `Lvl.floorVars`'s counted source: one step per entry, and one for the end. -/
@[specialize] def Lvl.floorVarsM {m : Type → Type} [Monad m] [MonadTick m] :
    List (Nat × Nat) → m Nat
  | [] => do MonadTick.tick; pure 0
  | ik :: rest => do
      MonadTick.tick
      let r ← Lvl.floorVarsM rest
      pure (Lvl.natMax ik.2 r)

/-- `Lvl.leDec`'s counted source: one step, the two normal forms, the floor, and the
    variable-by-variable check, which stops at the first variable not covered. -/
@[specialize] def Lvl.leDecM {m : Type → Type} [Monad m] [MonadTick m] (a b : Lvl) : m Bool := do
  MonadTick.tick
  let pa ← Lvl.nfM a
  let pb ← Lvl.nfM b
  let fl ← Lvl.floorVarsM pb.2
  if pa.1 ≤ Lvl.natMax pb.1 fl then
    listAllM (fun ik => listAnyM (fun jm => pure (Lvl.varLe ik jm)) pb.2) pa.2
  else pure false

/-- `Lvl.eqDec`'s counted source: one step, then `leDecM` both ways, the second only when the
    first holds. -/
@[specialize] def Lvl.eqDecM {m : Type → Type} [Monad m] [MonadTick m] (a b : Lvl) : m Bool := do
  MonadTick.tick
  match ← Lvl.leDecM a b with
  | true => Lvl.leDecM b a
  | false => pure false

/-- `Lvl.listEqDec`'s counted source: one step per pair, stopping at the first mismatch. -/
@[specialize] def Lvl.listEqDecM {m : Type → Type} [Monad m] [MonadTick m] :
    List Lvl → List Lvl → m Bool
  | [], [] => do MonadTick.tick; pure true
  | a :: as, b :: bs => do
      MonadTick.tick
      match ← Lvl.eqDecM a b with
      | true => Lvl.listEqDecM as bs
      | false => pure false
  | [], _ :: _ => do MonadTick.tick; pure false
  | _ :: _, [] => do MonadTick.tick; pure false

/-! ## Contexts and premise types -/

/-- `Ctx.dsubstFast`'s counted source: one step per entry, and each entry's `Ty.dsubstFastM`. -/
@[specialize] def Ctx.dsubstFastM {m : Type → Type} [Monad m] [MonadTick m] {k d : Nat}
    (s : FastDSub k d) : {n : Nat} → Ctx d n → m (Ctx k n)
  | _, .nil => do MonadTick.tick; pure .nil
  | _, .snoc Γ A => do
      MonadTick.tick
      let Γ1 ← Ctx.dsubstFastM s Γ
      let A1 ← A.dsubstFastM s
      pure (.snoc Γ1 A1)

/-- `Ty.listMotiveFast`'s counted source: one `shiftDTM` pass. -/
@[specialize] def Ty.listMotiveFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d (n + 1)) : m (Ty d (n + 2)) :=
  A.shiftDTM 0 0 (Nat.le_refl _) 1 1 (Nat.le_refl _)

/-- `Tm.reflIdFast`'s counted source: one step and the dimension shift. -/
@[specialize] def Tm.reflIdFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (a : Tm d n) : m (Tm d n) := do
  MonadTick.tick
  let a1 ← a.dshiftFastM
  pure (.idIn .ctop (.plam a1))

/-- `truncSqTyFast`'s counted source: one step and the five passes it runs. -/
@[specialize] def truncSqTyFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (C : Ty d (n + 1)) : m (Ty d n) := do
  MonadTick.tick
  let A1 ← A.tshiftFastM
  let C1 ← C.tshiftFastM
  let C2 ← C.shiftDTM 0 0 (Nat.le_refl _) 1 1 (Nat.le_refl _)
  let C3 ← C2.tshiftFastM
  let C4 ← C.dshiftFastM
  let C5 ← C4.tsubstFastM (.head 3 (.squash (.var 3) (.var 2) (.var 0)))
  pure (.pi (.trunc A) (.pi (.trunc A1) (.pi C1 (.pi C3 (.pathP C5 (.var 1) (.var 0))))))

/-- `quotEqTyFast`'s counted source: one step and the five passes it runs. -/
@[specialize] def quotEqTyFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) (f : Tm d (n + 1)) : m (Ty d n) := do
  MonadTick.tick
  let A1 ← A.tshiftFastM
  let C1 ← C.dshiftFastM
  let C2 ← C1.tsubstFastM (.head 2 (.quotEq (.var 2) (.var 1) (.var 0) (.var 0)))
  let f1 ← f.tsubstFastM (.head 2 (.var 2))
  let f2 ← f.tsubstFastM (.head 2 (.var 1))
  pure (.pi A (.pi A1 (.pi R (.pathP C2 f1 f2))))

/-- `quotSetTyFast`'s counted source: one step and the passes it runs, each shift of `Q` and `C`
    computed as often as the definition computes it. -/
@[specialize] def quotSetTyFastM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (A : Ty d n) (R : Ty d (n + 2)) (C : Ty d (n + 1)) : m (Ty d n) := do
  MonadTick.tick
  let Q : Ty d n := .quot A R
  let Q1 ← Q.tshiftFastM
  let Qd ← Q.dshiftFastM
  let Q2 ← Qd.shiftDTM 0 0 (Nat.le_refl _) 0 2 (Nat.le_refl _)
  let Q3 ← Qd.shiftDTM 0 0 (Nat.le_refl _) 0 3 (Nat.le_refl _)
  let C3 ← C.tsubstFastM (.head 3 (.var 3))
  let C4 ← C.tsubstFastM (.head 4 (.var 3))
  let Cd ← C.dshiftFastM
  let C5 ← Cd.tsubstFastM (.head 5 (.papp (.var 3) (.var 0)))
  let C6 ← Cd.tsubstFastM (.head 6 (.papp (.var 3) (.var 0)))
  let Cdd ← Cd.dshiftFastM
  let C7 ← Cdd.tsubstFastM
    (.head 7 (.quotTrunc (.var 7) (.var 6) (.var 5) (.var 4) (.var 1) (.var 0)))
  pure (.pi Q
    (.pi Q1
      (.pi (.pathP Q2 (.var 1) (.var 0))
        (.pi (.pathP Q3 (.var 2) (.var 1))
          (.pi C3
            (.pi C4
              (.pi (.pathP C5 (.var 1) (.var 0))
                (.pi (.pathP C6 (.var 2) (.var 1))
                  (.pathP (.pathP C7 (.var 3) (.var 2)) (.var 1) (.var 0))))))))))

end Feijoa.Syntax

namespace Feijoa.Kernel

open Feijoa.Syntax
open Feijoa.Rules

/-- `a && b ()` over a monad, stopping at the first `false`. Flat: it neither ticks nor
    recurses. -/
@[inline] def andM {m : Type → Type} [Monad m] (a : m Bool) (b : Unit → m Bool) : m Bool := do
  match ← a with
  | true => b ()
  | false => pure false

/-- `a && b` as a `match`: flat, with no `and`. -/
def boolAnd (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false

/-! ## The literal evaluator -/

/-- `hasLitArg`'s counted source: one step per node visited, stopping at the first literal. -/
@[specialize] def hasLitArgM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
    Tm d n → m Bool
  | .natLit _ => do MonadTick.tick; pure true
  | .succ t => do MonadTick.tick; hasLitArgM t
  | .ann t _ => do MonadTick.tick; hasLitArgM t
  | .app f a => do
      MonadTick.tick
      match ← hasLitArgM f with
      | true => pure true
      | false => hasLitArgM a
  | .natRec _ z _ mt => do
      MonadTick.tick
      match ← hasLitArgM z with
      | true => pure true
      | false => hasLitArgM mt
  | _ => do MonadTick.tick; pure false

/-- `peelSucc`'s counted source: one step per `succ`, and one for the rest. -/
@[specialize] def peelSuccM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} (j : Nat) :
    Tm d n → m (Nat × Tm d n)
  | .succ t => do MonadTick.tick; peelSuccM (j + 1) t
  | t => do MonadTick.tick; pure (j, t)

/-- `litAdd` with no `CheckOutcome.map`/`Option.map`: flat. -/
def litAddF (j : Nat) : LitResult → LitResult
  | .ok (some p) => .ok (some (p.1 + j, p.2))
  | .ok none => .ok none
  | .error e => .error e
  | .outOfFuel s => .outOfFuel s

/-- `CheckOutcome.map (Option.map Prod.fst)` on a `LitResult`: flat. -/
def litFstF : LitResult → CheckOutcome (Option Nat)
  | .ok (some p) => .ok (some p.1)
  | .ok none => .ok none
  | .error e => .error e
  | .outOfFuel s => .outOfFuel s

/-- `litIter`'s counted source: one step per iteration, the substitution, and the callback. -/
@[specialize] def litIterM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (ev : Nat → Tm d n → m LitResult) (s : Tm d (n + 2)) :
    Nat → Nat → Nat → Nat → m LitResult
  | 0, _, r, b => do MonadTick.tick; pure (.ok (some (r, b)))
  | _ + 1, _, _, 0 => do MonadTick.tick; pure (.outOfFuel .whnf)
  | k + 1, i, r, b + 1 => do
      MonadTick.tick
      let body ← s.tsubst2FastM (.natLit i) (.natLit r)
      match ← ev b body with
      | .ok (some (r', b')) => litIterM ev s k (i + 1) r' b'
      | .ok none => pure (.ok none)
      | .error e => pure (.error e)
      | .outOfFuel st => pure (.outOfFuel st)

/-- `litRecIter`'s counted source. -/
@[specialize] def litRecIterM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (ev : Nat → Tm d n → m LitResult) (z : Tm d n) (s : Tm d (n + 2)) (cnt b : Nat) :
    m LitResult := do
  MonadTick.tick
  CheckOutcome.bindM (ev b z) fun
    | none => pure (.ok none)
    | some (r0, b1) => litIterM ev s cnt 0 r0 b1

/-- `litRec`'s counted source: the `succ` count of the step, the comparisons with the counted
    structural equality, and the two substitutions. -/
@[specialize] def litRecM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (ev : Nat → Tm d n → m LitResult) (z : Tm d n) (s : Tm d (n + 2)) (cnt b : Nat) :
    m LitResult := do
  MonadTick.tick
  let p ← peelSuccM 0 s
  match ← p.2.beqM (.var 0) with
  | true => do
      let o ← ev b z
      pure (litAddF (p.1 * cnt) o)
  | false =>
      match cnt with
      | 0 => ev b z
      | k + 1 => do
          let body0 ← s.tsubst2FastM (.natLit k) (.natLit 0)
          let body1 ← s.tsubst2FastM (.natLit k) (.natRec .nat z s (.natLit k))
          match ← body1.beqM body0 with
          | true => ev b body0
          | false => litRecIterM ev z s (k + 1) b

/-- `litHead`'s counted source: one step, the counted lookups and substitutions, and the kernel
    reducer `whnfTmM`. -/
@[specialize] def litHeadM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (ev : Nat → Tm d n → m LitResult) (b : Nat) :
    Tm d n → m LitResult
  | .natLit k => do MonadTick.tick; pure (.ok (some (k, b)))
  | .zero => do MonadTick.tick; pure (.ok (some (0, b)))
  | .natRec .nat z s mt => do
      MonadTick.tick
      CheckOutcome.bindM (ev b mt) fun
        | none => pure (.ok none)
        | some (cnt, b1) => litRecM ev z s cnt b1
  | .const c ls => do
      MonadTick.tick
      match ← S.lookupM c with
      | some ⟨_, .defDecl body, u⟩ =>
          match ← lvlListLenEqM ls u with
          | true => do
              let b1 ← body.lsubstM ls
              let b2 ← b1.closedShiftFastM
              ev b b2
          | false => pure (.ok none)
      | _ => pure (.ok none)
  | .ann e _ => do MonadTick.tick; ev b e
  | .app f a => do
      MonadTick.tick
      CheckOutcome.bindM (whnfTmM fuel true S Φ Γ f) fun
        | .lam _ body => do
            let t ← body.tsubst1FastM a
            ev b t
        | _ => pure (.ok none)
  | t => do
      MonadTick.tick
      CheckOutcome.bindM (whnfTmM fuel true S Φ Γ t) fun
        | .natLit k => pure (.ok (some (k, b)))
        | .zero => pure (.ok (some (0, b)))
        | .succ u => do
            let o ← ev b u
            pure (litAddF 1 o)
        | _ => pure (.ok none)

/-- `litStep`'s counted source. -/
@[specialize] def litStepM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (ev : Nat → Tm d n → m LitResult) (b : Nat)
    (t : Tm d n) : m LitResult := do
  MonadTick.tick
  let p ← peelSuccM 0 t
  match p.1 with
  | 0 => litHeadM fuel S Φ Γ ev b p.2
  | j + 1 => do
      let o ← litHeadM fuel S Φ Γ ev b p.2
      pure (litAddF (j + 1) o)

/-- `litAll`'s counted source: one step per fuel level entered. -/
@[specialize] def litAllM {m : Type → Type} [Monad m] [MonadTick m] (S : Sig) {d n : Nat}
    (Φ : FaceCtx d) (Γ : Ctx d n) : Nat → Nat → Tm d n → m LitResult
  | 0, _, _ => do MonadTick.tick; pure (.outOfFuel .whnf)
  | fuel + 1, b, t => do
      MonadTick.tick
      litStepM fuel S Φ Γ (litAllM S Φ Γ fuel) b t

/-- `evalNatLit`'s counted source. -/
@[specialize] def evalNatLitM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig)
    {d n : Nat} (Φ : FaceCtx d) (Γ : Ctx d n) (t : Tm d n) : m (CheckOutcome (Option Nat)) := do
  MonadTick.tick
  let o ← litAllM S Φ Γ fuel (litBudget fuel) t
  pure (litFstF o)

/-! ## The lazy head simplifier and the head checks -/

/-- `applyBetaSpine`'s counted source. -/
@[specialize] def applyBetaSpineM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (head : Tm d n) (args : List (Tm d n)) : m (Tm d n) := do
  MonadTick.tick
  match ← betaSpineStepM head ⟨[]⟩ (Eq.refl 0) args with
  | some (reduced, rem) => mkAppsM reduced rem
  | none => mkAppsM head args

mutual
  /-- `stripLazyApp`'s counted source: one step per node, the entailment checks, and the
      spine passes. -/
  @[specialize] def stripLazyAppM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
      (Φ : FaceCtx d) : Tm d n → List (Tm d n) → m (Tm d n)
    | .app f u, args => do MonadTick.tick; stripLazyAppM Φ f (u :: args)
    | .ann e _, args => do MonadTick.tick; stripLazyAppM Φ e args
    | .com A r r' φ u b, args => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => stripLazyAppM Φ b args
        | false => mkAppsM (.com A r r' φ u b) args
    | .fhcom A r r' φ u b, args => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => stripLazyAppM Φ b args
        | false => mkAppsM (.fhcom A r r' φ u b) args
    | .fst p, args => do
        MonadTick.tick
        let p' ← stripLazyHeadM Φ p
        let h := match p' with | .pair a _ => a | p'' => .fst p''
        applyBetaSpineM h args
    | .snd p, args => do
        MonadTick.tick
        let p' ← stripLazyHeadM Φ p
        let h := match p' with | .pair _ b => b | p'' => .snd p''
        applyBetaSpineM h args
    | .papp p r, args => do
        MonadTick.tick
        let p' ← stripLazyHeadM Φ p
        let h ← match p' with
          | .plam body => body.dsubst1FastM r
          | p'' => pure (.papp p'' r)
        applyBetaSpineM h args
    | .lam A body, args => do MonadTick.tick; applyBetaSpineM (.lam A body) args
    | head, args => do MonadTick.tick; mkAppsM head args

  /-- `stripLazyHead`'s counted source. -/
  @[specialize] def stripLazyHeadM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
      (Φ : FaceCtx d) : Tm d n → m (Tm d n)
    | .ann e _ => do MonadTick.tick; stripLazyHeadM Φ e
    | .com A r r' φ u b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => stripLazyHeadM Φ b
        | false => pure (.com A r r' φ u b)
    | .fhcom A r r' φ u b => do
        MonadTick.tick
        match ← entailsDecM d Φ (.ceq r r') with
        | true => stripLazyHeadM Φ b
        | false => pure (.fhcom A r r' φ u b)
    | .app f u => do MonadTick.tick; stripLazyAppM Φ f [u]
    | .fst p => do
        MonadTick.tick
        let p' ← stripLazyHeadM Φ p
        pure (match p' with | .pair a _ => a | p'' => .fst p'')
    | .snd p => do
        MonadTick.tick
        let p' ← stripLazyHeadM Φ p
        pure (match p' with | .pair _ b => b | p'' => .snd p'')
    | .papp p r => do
        MonadTick.tick
        let p' ← stripLazyHeadM Φ p
        match p' with
        | .plam body => body.dsubst1FastM r
        | p'' => pure (.papp p'' r)
    | t => do MonadTick.tick; pure t
end

/-- `unfoldConstHeadOnce`'s counted source: one step per spine node, then the lookup, the level
    check and the instantiation. -/
@[specialize] def unfoldConstHeadOnceM {m : Type → Type} [Monad m] [MonadTick m] (S : Sig)
    {d n : Nat} : Tm d n → m (Option (DeclId × Tm d n))
  | .const c ls => do
      MonadTick.tick
      match ← S.lookupM c with
      | some ⟨_, .defDecl body, u⟩ =>
          match ← lvlListLenEqM ls u with
          | true => do
              let b1 ← body.lsubstM ls
              let b2 ← b1.closedShiftFastM
              pure (some (c, b2))
          | false => pure none
      | _ => pure none
  | .app f u => do
      MonadTick.tick
      match ← unfoldConstHeadOnceM S f with
      | some (c, f') => pure (some (c, .app f' u))
      | none => pure none
  | .fst p => do
      MonadTick.tick
      match ← unfoldConstHeadOnceM S p with
      | some (c, p') => pure (some (c, .fst p'))
      | none => pure none
  | .snd p => do
      MonadTick.tick
      match ← unfoldConstHeadOnceM S p with
      | some (c, p') => pure (some (c, .snd p'))
      | none => pure none
  | .papp p r => do
      MonadTick.tick
      match ← unfoldConstHeadOnceM S p with
      | some (c, p') => pure (some (c, .papp p' r))
      | none => pure none
  | _ => do MonadTick.tick; pure none

/-- The parameters of two `coe` heads compared, as `sameFastHead` compares them: the same
    higher inductive type, with the same parameters and the same endpoints. -/
@[specialize] def sameCoeHitHeadM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat}
    (H1 H2 : Ty (d + 1) n) (r1 r1' r2 r2' : Dim d) : m Bool := do
  MonadTick.tick
  match H1, H2 with
  | .susp A1, .susp A2 =>
      andM (A1.beqM A2) fun _ => pure (boolAnd (Dim.beq r1 r2) (Dim.beq r1' r2'))
  | .trunc A1, .trunc A2 =>
      andM (A1.beqM A2) fun _ => pure (boolAnd (Dim.beq r1 r2) (Dim.beq r1' r2'))
  | .id A1 a01 a11, .id A2 a02 a12 =>
      andM (A1.beqM A2) fun _ => andM (a01.beqM a02) fun _ => andM (a11.beqM a12) fun _ =>
        pure (boolAnd (Dim.beq r1 r2) (Dim.beq r1' r2'))
  | .quot A1 R1, .quot A2 R2 =>
      andM (A1.beqM A2) fun _ => andM (R1.beqM R2) fun _ =>
        pure (boolAnd (Dim.beq r1 r2) (Dim.beq r1' r2'))
  | .pushout A1 B1 C1 f1 g1, .pushout A2 B2 C2 f2 g2 =>
      andM (A1.beqM A2) fun _ => andM (B1.beqM B2) fun _ => andM (C1.beqM C2) fun _ =>
        andM (f1.beqM f2) fun _ => andM (g1.beqM g2) fun _ =>
          pure (boolAnd (Dim.beq r1 r2) (Dim.beq r1' r2'))
  | _, _ => pure false

/-- `sameFastHead`'s counted source, which `sameFastHead` (`Conv/Core.lean`) runs in `Id`: one step
    per spine node, then the counted comparisons of the head's parameters, each stopping at the
    first difference. It splits on its first argument and then on its second, so that its
    equation lemmas stay small. -/
@[specialize] def sameFastHeadM {m : Type → Type} [Monad m] [MonadTick m] {d n : Nat} :
    Tm d n → Tm d n → m Bool
  | .const c1 ls1, u => do
      MonadTick.tick
      match u with
      | .const c2 ls2 => if c1 = c2 then Lvl.listEqDecM ls1 ls2 else pure false
      | _ => pure false
  | .var x1, u => do
      MonadTick.tick
      match u with
      | .var x2 => pure (if x1.val = x2.val then true else false)
      | _ => pure false
  | .app f1 _, u => do
      MonadTick.tick
      match u with
      | .app f2 _ => sameFastHeadM f1 f2
      | _ => pure false
  | .fst p1, u => do
      MonadTick.tick
      match u with
      | .fst p2 => sameFastHeadM p1 p2
      | _ => pure false
  | .snd p1, u => do
      MonadTick.tick
      match u with
      | .snd p2 => sameFastHeadM p1 p2
      | _ => pure false
  | .papp p1 _, u => do
      MonadTick.tick
      match u with
      | .papp p2 _ => sameFastHeadM p1 p2
      | _ => pure false
  | .com A1 _ _ _ t1 _, u => do
      MonadTick.tick
      match u with
      | .com A2 _ _ _ t2 _ => andM (A1.beqM A2) fun _ => t1.beqM t2
      | _ => pure false
  | .fhcom A1 _ _ _ t1 _, u => do
      MonadTick.tick
      match u with
      | .fhcom A2 _ _ _ t2 _ => andM (A1.beqM A2) fun _ => t1.beqM t2
      | _ => pure false
  | .natRec C1 z1 s1 _, u => do
      MonadTick.tick
      match u with
      | .natRec C2 z2 s2 _ => andM (C1.beqM C2) fun _ => andM (z1.beqM z2) fun _ => s1.beqM s2
      | _ => pure false
  | .listRec C1 z1 c1 _, u => do
      MonadTick.tick
      match u with
      | .listRec C2 z2 c2 _ => andM (C1.beqM C2) fun _ => andM (z1.beqM z2) fun _ => c1.beqM c2
      | _ => pure false
  | .s1Rec C1 b1 l1 _, u => do
      MonadTick.tick
      match u with
      | .s1Rec C2 b2 l2 _ => andM (C1.beqM C2) fun _ => andM (b1.beqM b2) fun _ => l1.beqM l2
      | _ => pure false
  | .suspRec C1 n1 s1 m1 _, u => do
      MonadTick.tick
      match u with
      | .suspRec C2 n2 s2 m2 _ =>
          andM (C1.beqM C2) fun _ => andM (n1.beqM n2) fun _ => andM (s1.beqM s2) fun _ =>
            m1.beqM m2
      | _ => pure false
  | .truncRec C1 f1 sq1 _, u => do
      MonadTick.tick
      match u with
      | .truncRec C2 f2 sq2 _ =>
          andM (C1.beqM C2) fun _ => andM (f1.beqM f2) fun _ => sq1.beqM sq2
      | _ => pure false
  | .idRec A1 a1 C1 d1 _, u => do
      MonadTick.tick
      match u with
      | .idRec A2 a2 C2 d2 _ =>
          andM (A1.beqM A2) fun _ => andM (a1.beqM a2) fun _ => andM (C1.beqM C2) fun _ =>
            d1.beqM d2
      | _ => pure false
  | .quotRec C1 f1 eq1 tr1 _, u => do
      MonadTick.tick
      match u with
      | .quotRec C2 f2 eq2 tr2 _ =>
          andM (C1.beqM C2) fun _ => andM (f1.beqM f2) fun _ => andM (eq1.beqM eq2) fun _ =>
            tr1.beqM tr2
      | _ => pure false
  | .pushoutRec M1 fl1 fr1 fg1 _, u => do
      MonadTick.tick
      match u with
      | .pushoutRec M2 fl2 fr2 fg2 _ =>
          andM (M1.beqM M2) fun _ => andM (fl1.beqM fl2) fun _ => andM (fr1.beqM fr2) fun _ =>
            fg1.beqM fg2
      | _ => pure false
  | .coeHit H1 r1 r1' _, u => do
      MonadTick.tick
      match u with
      | .coeHit H2 r2 r2' _ => sameCoeHitHeadM H1 H2 r1 r1' r2 r2'
      | _ => pure false
  | _, _ => do MonadTick.tick; pure false

/-! ## Universe-level synthesis -/

/-- `Option.map .succ` on a synthesized level: flat. -/
def lvlSuccF : CheckOutcome (Option Lvl) → CheckOutcome (Option Lvl)
  | .ok (some l) => .ok (some (.succ l))
  | .ok none => .ok none
  | .error e => .error e
  | .outOfFuel s => .outOfFuel s

/-- `inferCodeLvlExactStep`'s counted source: one step per node, the neutral type synthesis, the
    kernel reducer, and the callback `rec`. -/
@[specialize] def inferCodeLvlExactStepM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat)
    (S : Sig) (rec : {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → m (CheckOutcome (Option Lvl))) :
    {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → m (CheckOutcome (Option Lvl))
  | _, _, _, _, .cEmpty l | _, _, _, _, .cUnit l | _, _, _, _, .cBool l
  | _, _, _, _, .cNat l | _, _, _, _, .cU l _ | _, _, _, _, .cS1 l => do
      MonadTick.tick; pure (.ok (some l))
  | _, _, Φ, Γ, .cSum a b => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlExactStepM fuel S rec Φ Γ a) fun
        | none => pure (.ok none)
        | some l1 =>
            CheckOutcome.bindM (inferCodeLvlExactStepM fuel S rec Φ Γ b) fun
              | none => pure (.ok none)
              | some l2 => pure (.ok (some (.lmax l1 l2)))
  | _, _, Φ, Γ, .cPathP a _ _ => do
      MonadTick.tick
      let Φ1 ← Φ.dshiftFastM
      let Γ1 ← Γ.dshiftFastM
      inferCodeLvlExactStepM fuel S rec Φ1 Γ1 a
  | _, _, Φ, Γ, .cGlue _ _ _ b => do MonadTick.tick; inferCodeLvlExactStepM fuel S rec Φ Γ b
  | _, _, Φ, Γ, .lift a => do
      MonadTick.tick
      let o ← inferCodeLvlExactStepM fuel S rec Φ Γ a
      pure (lvlSuccF o)
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ => do
      MonadTick.tick
      inferCodeLvlExactStepM fuel S rec Φ Γ a
  | _, _, Φ, Γ, .cPushout a b c _ _ => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlExactStepM fuel S rec Φ Γ a) fun
        | none => pure (.ok none)
        | some l1 =>
            CheckOutcome.bindM (inferCodeLvlExactStepM fuel S rec Φ Γ b) fun
              | none => pure (.ok none)
              | some l2 =>
                  CheckOutcome.bindM (inferCodeLvlExactStepM fuel S rec Φ Γ c) fun
                    | none => pure (.ok none)
                    | some l3 => pure (.ok (some (.lmax l1 (.lmax l2 l3))))
  | _, _, _, _, .cPi _ _ | _, _, _, _, .cSigma _ _ | _, _, _, _, .cQuot _ _ => do
      MonadTick.tick; pure (.ok none)
  | _, _, Φ, Γ, .app f u => do
      MonadTick.tick
      match f with
      | .lam A (.var ⟨0, _⟩) =>
          CheckOutcome.bindM (whnfTyM fuel S Φ Γ A) fun
            | .u l => pure (.ok (some l))
            | _ => rec Φ Γ (.app (.lam A (.var ⟨0, Nat.zero_lt_succ _⟩)) u)
      | _ =>
          CheckOutcome.bindM (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ (.app f u)) fun
            | some T =>
                CheckOutcome.bindM (whnfTyM fuel S Φ Γ T) fun
                  | .u l => pure (.ok (some l))
                  | _ => rec Φ Γ (.app f u)
            | none => rec Φ Γ (.app f u)
  | _, _, Φ, Γ, t => do
      MonadTick.tick
      CheckOutcome.bindM (synthNeutralTyWithM (whnfTyM fuel S Φ Γ) S Γ t) fun
        | some T =>
            CheckOutcome.bindM (whnfTyM fuel S Φ Γ T) fun
              | .u l => pure (.ok (some l))
              | _ => rec Φ Γ t
        | none => rec Φ Γ t

/-- `inferCodeLvlExact`'s counted source: one step per fuel level. -/
@[specialize] def inferCodeLvlExactM {m : Type → Type} [Monad m] [MonadTick m] :
    Nat → Sig → {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → m (CheckOutcome (Option Lvl))
  | 0, S, _, _, Φ, Γ, t => do
      MonadTick.tick
      inferCodeLvlExactStepM 0 S (fun _ _ _ => pure (.outOfFuel .conv)) Φ Γ t
  | fuel + 1, S, _, _, Φ, Γ, t => do
      MonadTick.tick
      inferCodeLvlExactStepM (fuel + 1) S (fun Φ' Γ' t' =>
        CheckOutcome.bindM (whnfTmM (fuel + 1) true S Φ' Γ' t') fun t'' => do
          match ← t''.beqM t' with
          | true => pure (.ok none)
          | false => inferCodeLvlExactM fuel S Φ' Γ' t'') Φ Γ t

/-- `inferCodeLvl`'s counted source: one step per node, the counted level comparison, and
    `inferCodeLvlExactM` at the leaves. -/
@[specialize] def inferCodeLvlM {m : Type → Type} [Monad m] [MonadTick m] (fuel : Nat) (S : Sig) :
    {d n : Nat} → FaceCtx d → Ctx d n → Tm d n → m (CheckOutcome (Option Lvl))
  | _, _, _, _, .cEmpty l | _, _, _, _, .cUnit l | _, _, _, _, .cBool l
  | _, _, _, _, .cNat l | _, _, _, _, .cU l _ | _, _, _, _, .cS1 l => do
      MonadTick.tick; pure (.ok (some l))
  | _, _, Φ, Γ, .cSum a b => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a) fun
        | none => pure (.ok none)
        | some l1 =>
            CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ b) fun
              | none => pure (.ok none)
              | some l2 => pure (.ok (some (.lmax l1 l2)))
  | _, _, Φ, Γ, .cPi a b => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a) fun
        | none => pure (.ok none)
        | some l1 =>
            CheckOutcome.bindM (inferCodeLvlM fuel S Φ (.snoc Γ (.el a)) b) fun
              | none => pure (.ok none)
              | some l2 => pure (.ok (some (.lmax l1 l2)))
  | _, _, Φ, Γ, .cSigma a b => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a) fun
        | none => pure (.ok none)
        | some l1 =>
            CheckOutcome.bindM (inferCodeLvlM fuel S Φ (.snoc Γ (.el a)) b) fun
              | none => pure (.ok none)
              | some l2 => pure (.ok (some (.lmax l1 l2)))
  | _, _, Φ, Γ, .cPathP a _ _ => do
      MonadTick.tick
      let Φ1 ← Φ.dshiftFastM
      let Γ1 ← Γ.dshiftFastM
      inferCodeLvlM fuel S Φ1 Γ1 a
  | _, _, Φ, Γ, .cGlue φ t _ b => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlM fuel S (φ :: Φ) Γ t) fun
        | none => pure (.ok none)
        | some lt =>
            CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ b) fun
              | none => pure (.ok none)
              | some lb => do
                  match ← Lvl.eqDecM lt lb with
                  | true => pure (.ok (some lb))
                  | false => pure (.ok none)
  | _, _, Φ, Γ, .lift a => do
      MonadTick.tick
      let o ← inferCodeLvlM fuel S Φ Γ a
      pure (lvlSuccF o)
  | _, _, Φ, Γ, .cList a | _, _, Φ, Γ, .cSusp a | _, _, Φ, Γ, .cTrunc a
  | _, _, Φ, Γ, .cId a _ _ => do
      MonadTick.tick
      inferCodeLvlM fuel S Φ Γ a
  | _, _, Φ, Γ, .cQuot a r => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a) fun
        | none => pure (.ok none)
        | some l1 => do
            let A1 ← (Ty.el a).tshiftFastM
            CheckOutcome.bindM (inferCodeLvlM fuel S Φ (.snoc (.snoc Γ (.el a)) A1) r) fun
              | none => pure (.ok none)
              | some l2 => pure (.ok (some (.lmax l1 l2)))
  | _, _, Φ, Γ, .cPushout a b c _ _ => do
      MonadTick.tick
      CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ a) fun
        | none => pure (.ok none)
        | some l1 =>
            CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ b) fun
              | none => pure (.ok none)
              | some l2 =>
                  CheckOutcome.bindM (inferCodeLvlM fuel S Φ Γ c) fun
                    | none => pure (.ok none)
                    | some l3 => pure (.ok (some (.lmax l1 (.lmax l2 l3))))
  | _, _, Φ, Γ, t => do MonadTick.tick; inferCodeLvlExactM fuel S Φ Γ t

end Feijoa.Kernel
